//! Miri harness for `numenomics_gpu::vnext_soa` (Cascade vNext Phase 2).
//!
//! Copied to `crates/numenomics-gpu/tests/miri_vnext_soa.rs` of the source snapshot on the
//! Colab VM. It links against the REAL crate (no extracted copy) and only uses the public
//! API, so everything Miri checks here is the shipped code. Iteration counts are small
//! enough for `-Zmiri-many-seeds`.
//!
//! Sections:
//!   pool_*    lock-free `ScratchSlotPool` (the only `unsafe` in `vnext_soa.rs`)
//!   soa_*     `SoaParticleBuffer` stride / index arithmetic and slicing
//!   dekker_*  `DoubleFloat` (Dekker `hi + lo` on `f32`)
//!   csir_*    `optimal_csir_candidates` float -> `usize` cast

use std::collections::BTreeSet;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use numenomics_gpu::device::GpuError;
use numenomics_gpu::vnext_soa::{
    DoubleFloat, ScratchSlotPool, SoaParticleBuffer, optimal_csir_candidates,
};

// ---------------------------------------------------------------------------------------
// ScratchSlotPool
// ---------------------------------------------------------------------------------------

/// Capacities on both sides of the 64-bit word boundary: every slot is handed out exactly
/// once, exhaustion returns `None`, a released slot is the one handed out next, and the
/// telemetry counters are exact when single-threaded.
#[test]
fn pool_single_thread_exhaust_release_reacquire() {
    for &capacity in &[1_usize, 3, 63, 64, 65, 128, 130] {
        let pool = ScratchSlotPool::new(capacity, |i| vec![i as u64; 3]);
        assert_eq!(pool.capacity(), capacity);

        let mut guards = Vec::new();
        let mut seen = BTreeSet::new();
        for _ in 0..capacity {
            let mut g = pool.try_acquire().expect("free slot must be found");
            let idx = g.slot_index().expect("pooled guard has an index");
            assert!(g.is_pooled());
            assert!(idx < capacity, "slot index {idx} out of range for capacity {capacity}");
            assert!(seen.insert(idx), "slot {idx} handed out twice");
            assert_eq!(g[0], idx as u64, "slot payload must be the one built by init({idx})");
            g[1] = 0xDEAD_0000 + idx as u64; // exclusive write through DerefMut
            guards.push(g);
        }
        assert_eq!(seen.len(), capacity);
        assert!(pool.try_acquire().is_none(), "exhausted pool must return None");
        assert_eq!(pool.stats().in_flight, capacity);
        assert_eq!(pool.stats().exhaustions, 1);

        // Overflow path: boxed ephemeral slot, not pooled, no index.
        {
            let mut o = pool.acquire_or_overflow(|| vec![7_u64; 3]);
            assert!(!o.is_pooled());
            assert_eq!(o.slot_index(), None);
            o[2] = 1;
            assert_eq!(*o, vec![7, 7, 1]);
        }
        assert_eq!(pool.stats().exhaustions, 2);

        // Release one slot from the middle; the only free slot must be that one, and the
        // write made through the previous guard must still be there.
        let victim = capacity / 2;
        let pos = guards.iter().position(|g| g.slot_index() == Some(victim)).unwrap();
        drop(guards.swap_remove(pos));
        assert_eq!(pool.stats().in_flight, capacity - 1);
        let g = pool.try_acquire().expect("released slot is free again");
        assert_eq!(g.slot_index(), Some(victim));
        assert_eq!(g[1], 0xDEAD_0000 + victim as u64);
        drop(g);
        drop(guards);

        let s = pool.stats();
        assert_eq!(s.in_flight, 0);
        assert_eq!(s.peak_in_flight, capacity);
        assert_eq!(s.total_checkouts, capacity + 1);
        let _ = format!("{pool:?}");
    }
}

/// The atomic-ordering test. Capacity 1, two threads, each repeatedly acquires the single
/// slot, does a NON-atomic read-modify-write on the payload and releases. The threads
/// share nothing else, so the only happens-before edge between one thread's write and the
/// other thread's next access is the bitmap `fetch_and(Release)` -> `fetch_or(Acquire)`
/// pair. If those orderings were too weak, or two guards could exist for one slot, Miri
/// reports a data race on the payload (see the mutants in `../mutants/`).
#[test]
fn pool_capacity_one_handoff_is_race_free() {
    const THREADS: usize = 2;
    const ITERS: usize = 6;
    let pool = Arc::new(ScratchSlotPool::new(1, |_| [0_u64; 4]));
    let successes = Arc::new(AtomicUsize::new(0));
    let handles: Vec<_> = (0..THREADS)
        .map(|_| {
            let pool = Arc::clone(&pool);
            let successes = Arc::clone(&successes);
            thread::spawn(move || {
                let mut done = 0;
                while done < ITERS {
                    if let Some(mut g) = pool.try_acquire() {
                        let before = g[0];
                        g[0] = before + 1; // plain (non-atomic) RMW on the slot payload
                        g[3] = g[3].wrapping_add(before);
                        done += 1;
                        successes.fetch_add(1, Ordering::Relaxed);
                    } else {
                        thread::yield_now();
                    }
                }
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let g = pool.try_acquire().expect("pool is idle after join");
    assert_eq!(g[0], (THREADS * ITERS) as u64, "lost update: mutual exclusion violated");
    assert_eq!(successes.load(Ordering::Relaxed), THREADS * ITERS);
    drop(g);
    let s = pool.stats();
    assert_eq!(s.in_flight, 0);
    assert_eq!(s.peak_in_flight, 1, "capacity-1 pool can never have 2 slots in flight");
}

/// Several threads, capacity smaller than the thread count, payload with heap data.
/// Checks exclusive ownership (a stamp written under the guard is read back unchanged),
/// the overflow path under contention, and the counter identities after join.
#[test]
fn pool_contended_stress_small() {
    const THREADS: usize = 4;
    const ITERS: usize = 8;
    const CAPACITY: usize = 2;
    let pool = Arc::new(ScratchSlotPool::new(CAPACITY, |i| vec![i; 4]));
    let overflows = Arc::new(AtomicUsize::new(0));
    let handles: Vec<_> = (0..THREADS)
        .map(|tid| {
            let pool = Arc::clone(&pool);
            let overflows = Arc::clone(&overflows);
            thread::spawn(move || {
                for it in 0..ITERS {
                    let mut g = pool.acquire_or_overflow(|| {
                        overflows.fetch_add(1, Ordering::Relaxed);
                        vec![usize::MAX; 4]
                    });
                    let stamp = tid * 1000 + it;
                    g[0] = stamp;
                    g[3] = stamp ^ 0x55;
                    thread::yield_now();
                    assert_eq!(g[0], stamp, "slot mutated by another thread while owned");
                    assert_eq!(g[3], stamp ^ 0x55);
                    if let Some(idx) = g.slot_index() {
                        assert!(idx < CAPACITY);
                    }
                }
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }
    let s = pool.stats();
    assert_eq!(s.in_flight, 0);
    assert!(s.peak_in_flight <= CAPACITY, "peak {} > capacity", s.peak_in_flight);
    assert_eq!(s.total_checkouts + overflows.load(Ordering::Relaxed), THREADS * ITERS);
    assert_eq!(s.exhaustions, overflows.load(Ordering::Relaxed));
}

/// A guard is `Send`: acquire on one thread, mutate and drop on another, while the first
/// thread keeps hammering the pool. The slot released on the other thread must be handed
/// out again without a race on its payload.
#[test]
fn pool_guard_moves_across_threads() {
    let pool = ScratchSlotPool::new(2, |i| vec![i as u32; 2]);
    thread::scope(|s| {
        let g0 = pool.try_acquire().unwrap();
        let idx0 = g0.slot_index().unwrap();
        let t = s.spawn(move || {
            let mut g0 = g0;
            g0[1] = 41;
            g0[1] += 1;
            assert_eq!(g0[1], 42);
            // dropped here, on a thread that did not acquire it
        });
        let mut seen_handed_back = false;
        for _ in 0..40 {
            if let Some(mut g) = pool.try_acquire() {
                if g.slot_index() == Some(idx0) {
                    assert_eq!(g[1], 42, "must observe the other thread's final write");
                    seen_handed_back = true;
                }
                g[0] = g[0].wrapping_add(1);
            }
            if seen_handed_back {
                break;
            }
            thread::yield_now();
        }
        t.join().unwrap();
    });
    assert_eq!(pool.stats().in_flight, 0);
}

/// `ScratchSlotGuard<T>: Sync` when `T: Sync`: two threads read the payload through one
/// shared `&guard` (shared `Deref`, no mutation). Checks the `&*cell.get()` path under the
/// aliasing model with concurrent shared reborrows.
#[test]
fn pool_shared_guard_concurrent_reads() {
    let pool = ScratchSlotPool::new(1, |_| vec![3_u8, 1, 4, 1, 5]);
    let g = pool.try_acquire().unwrap();
    thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                let total: u32 = g.iter().map(|&b| u32::from(b)).sum();
                assert_eq!(total, 14);
            });
        }
    });
    drop(g);
}

/// `mem::forget` on a guard leaks the slot but is not UB; the pool can still be dropped
/// (drops every `T` exactly once: Miri's leak checker and double-free detection both see it).
#[test]
fn pool_forgotten_guard_leaks_slot_only() {
    let pool = ScratchSlotPool::new(2, |i| Box::new(i));
    let g = pool.try_acquire().unwrap();
    let leaked = g.slot_index().unwrap();
    std::mem::forget(g);
    let g2 = pool.try_acquire().unwrap();
    assert_ne!(g2.slot_index(), Some(leaked));
    assert!(pool.try_acquire().is_none());
    drop(g2);
    assert_eq!(pool.stats().in_flight, 1); // the forgotten one is never returned
}

// ---------------------------------------------------------------------------------------
// SoaParticleBuffer
// ---------------------------------------------------------------------------------------

/// Stride / index contract over a grid of shapes: `stride >= n`, `stride % align == 0`,
/// `stride < n + align`, `index` is injective and in bounds, and every slice accessor
/// returns exactly the documented window (checked by address, so an off-by-one that still
/// lands inside the `Vec` is caught).
#[test]
fn soa_stride_index_contract_grid() {
    for &dim in &[1_usize, 2, 5] {
        for &n in &[1_usize, 2, 31, 32, 33, 50] {
            for &align in &[1_usize, 3, 32, 64] {
                let mut soa = SoaParticleBuffer::new(dim, n, align).unwrap();
                let stride = soa.stride();
                assert!(stride >= n && stride % align == 0 && stride < n + align);
                assert_eq!(soa.backing_len(), dim * stride);
                assert_eq!(soa.byte_len(), dim * stride * 8);
                assert_eq!(soa.raw_slice().len(), dim * stride);

                let base = soa.raw_slice().as_ptr().addr();
                let mut seen = BTreeSet::new();
                for d in 0..dim {
                    assert_eq!(soa.coord_slice(d).len(), n);
                    assert_eq!(soa.coord_padded_slice(d).len(), stride);
                    assert_eq!(soa.coord_slice(d).as_ptr().addr(), base + 8 * d * stride);
                    for p in 0..n {
                        let idx = soa.index(d, p);
                        assert!(idx < dim * stride);
                        assert!(seen.insert(idx), "index not injective at ({d}, {p})");
                        #[allow(clippy::cast_precision_loss)]
                        soa.set(d, p, (idx as f64) + 0.5);
                    }
                }
                for d in 0..dim {
                    for p in 0..n {
                        #[allow(clippy::cast_precision_loss)]
                        let want = (soa.index(d, p) as f64) + 0.5;
                        assert_eq!(soa.get(d, p), want);
                        assert_eq!(soa.coord_slice(d)[p], want);
                    }
                    // padding stays zero
                    assert!(soa.coord_padded_slice(d)[n..].iter().all(|&x| x == 0.0));
                    soa.coord_slice_mut(d)[0] += 1.0;
                }

                let mut row = vec![0.0; dim];
                soa.read_particle(n - 1, &mut row).unwrap();
                soa.write_particle(0, &row).unwrap();
                assert!(matches!(
                    soa.read_particle(n, &mut row),
                    Err(GpuError::RowOutOfBounds { .. })
                ));
                assert!(matches!(
                    soa.write_particle(0, &row[1..]),
                    Err(GpuError::ShapeMismatch { .. })
                ));

                let aos = soa.to_aos();
                let back = SoaParticleBuffer::from_aos(&aos, n, dim, align).unwrap();
                assert_eq!(back, soa);
                let f32s = soa.to_f32_soa();
                let mut dst = vec![0.0_f32; f32s.len()];
                soa.write_f32_soa_into(&mut dst);
                assert_eq!(dst, f32s);
                assert_eq!(soa.coord_means().len(), dim);
                assert_eq!(soa.coord_vars().len(), dim);
            }
        }
    }
}

/// Constructor rejects every arithmetic overflow with an `Err` (no wrap, no panic).
#[test]
fn soa_new_rejects_arithmetic_overflow() {
    assert!(matches!(SoaParticleBuffer::new(0, 4, 32), Err(GpuError::ZeroSizedBuffer { .. })));
    assert!(matches!(SoaParticleBuffer::new(4, 0, 32), Err(GpuError::ZeroSizedBuffer { .. })));
    assert!(matches!(SoaParticleBuffer::new(4, 4, 0), Err(GpuError::InvalidLaunchShape(_))));
    // n + (align - 1) overflows usize
    assert!(matches!(
        SoaParticleBuffer::new(1, usize::MAX - 3, 32),
        Err(GpuError::LaunchDimensionOverflow { .. })
    ));
    // dim * stride overflows usize
    assert!(matches!(
        SoaParticleBuffer::new(usize::MAX / 2, 64, 32),
        Err(GpuError::LaunchDimensionOverflow { .. })
    ));
    assert!(matches!(
        SoaParticleBuffer::from_aos(&[0.0; 5], 2, 3, 32),
        Err(GpuError::ShapeMismatch { .. })
    ));
}

/// FINDING (characterization test, not UB): `dim * stride` fits in `usize` but
/// `dim * stride * 8` exceeds `isize::MAX`. `new` documents `LaunchDimensionOverflow` for
/// size overflow, but this shape gets past both `checked_*` guards and reaches
/// `vec![0.0; total_len]`, which panics with "capacity overflow".
#[test]
fn soa_new_panics_instead_of_err_when_byte_len_overflows() {
    let r = std::panic::catch_unwind(|| SoaParticleBuffer::new(1 << 31, 1 << 30, 32));
    let payload = r.expect_err("expected the documented-as-Err shape to panic today");
    let msg = payload
        .downcast_ref::<&str>()
        .map(|s| (*s).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    println!("SoaParticleBuffer::new(1<<31, 1<<30, 32) panicked with: {msg:?}");
    assert!(msg.contains("capacity overflow"), "unexpected panic message: {msg:?}");
}

/// The `(coord, particle)` contract of `get` is only a `debug_assert!`. With debug
/// assertions on (as under `cargo miri test`) an out-of-range particle panics; this test
/// pins that behaviour so a release-mode silent read of the neighbouring coordinate
/// (`get(0, stride) == get(1, 0)`) is at least documented.
#[test]
fn soa_get_out_of_range_particle_is_caught_by_debug_assert() {
    let mut soa = SoaParticleBuffer::new(2, 3, 4).unwrap();
    soa.set(1, 0, 9.0);
    let stride = soa.stride();
    let r = std::panic::catch_unwind(|| soa.get(0, stride));
    if cfg!(debug_assertions) {
        assert!(r.is_err(), "debug_assert must reject particle >= n_particles");
    } else {
        assert_eq!(r.unwrap(), 9.0, "release build aliases (0, stride) onto (1, 0)");
    }
}

// ---------------------------------------------------------------------------------------
// DoubleFloat
// ---------------------------------------------------------------------------------------

fn bits(d: DoubleFloat) -> (u32, u32) {
    (d.hi.to_bits(), d.lo.to_bits())
}

/// Deterministic xorshift so native and Miri runs see the same operands.
struct XorShift(u64);
impl XorShift {
    fn next_f64(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        // 53 uniform bits in [1, 2), then a signed power-of-two scale in 2^[-20, 20]
        #[allow(clippy::cast_precision_loss)]
        let m = 1.0 + ((self.0 >> 11) as f64) * (1.0 / 9_007_199_254_740_992.0);
        // exact power of two built from its bit pattern (no libm / `powi`, which Miri
        // perturbs on purpose)
        let e = (self.0 >> 3) % 41; // 0..=40  ->  2^(e - 20)
        let scale = f64::from_bits((1023 - 20 + e) << 52);
        let s = if self.0 & 1 == 0 { 1.0 } else { -1.0 };
        s * m * scale
    }
}

/// Accuracy against `f64` on 200 pseudo-random operand pairs spanning 2^-20..2^20, plus an
/// FNV-1a digest of every result bit pattern. Only `+ - * /` on `f32`/`f64` are involved,
/// which are exactly rounded IEEE-754 operations in both rustc codegen and Miri, so the
/// digest printed under Miri must equal the digest of the native run (compared in
/// `logs/`); a difference would mean the native build contracted or reordered the Dekker
/// error terms.
#[test]
fn dekker_ops_accuracy_and_bit_digest() {
    let mut rng = XorShift(0x9E37_79B9_7F4A_7C15);
    let mut digest: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |d: DoubleFloat| {
        let (h, l) = bits(d);
        for b in h.to_le_bytes().into_iter().chain(l.to_le_bytes()) {
            digest = (digest ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01B3);
        }
    };
    let (mut worst_add, mut worst_mul, mut worst_div, mut worst_rt) = (0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64);
    for _ in 0..200 {
        let (a, b) = (rng.next_f64(), rng.next_f64());
        let (da, db) = (DoubleFloat::from_f64(a), DoubleFloat::from_f64(b));
        worst_rt = worst_rt.max(((da.to_f64() - a) / a).abs());

        let sum = da + db;
        let dif = da - db;
        let prd = da * db;
        let quo = da / db;
        for r in [da, db, sum, dif, prd, quo, -da] {
            eat(r);
        }
        let scale = a.abs() + b.abs();
        worst_add = worst_add.max((sum.to_f64() - (a + b)).abs() / scale);
        worst_add = worst_add.max((dif.to_f64() - (a - b)).abs() / scale);
        worst_mul = worst_mul.max(((prd.to_f64() - a * b) / (a * b)).abs());
        worst_div = worst_div.max(((quo.to_f64() - a / b) / (a / b)).abs());
    }
    println!(
        "DEKKER worst rel err vs f64: from_f64 {worst_rt:.3e}, add/sub {worst_add:.3e}, mul {worst_mul:.3e}, div {worst_div:.3e}"
    );
    println!(
        "DEKKER documented `<= 1e-14` claim on this sample: from_f64 {}, add/sub {}, mul {}, div {}",
        if worst_rt <= 1e-14 { "holds" } else { "VIOLATED" },
        if worst_add <= 1e-14 { "holds" } else { "VIOLATED" },
        if worst_mul <= 1e-14 { "holds" } else { "VIOLATED" },
        if worst_div <= 1e-14 { "holds" } else { "VIOLATED" },
    );
    println!("DEKKER_DIGEST {digest:016x}");
    // Hard bound: ~44 bits. The documented 1e-14 figure is reported above, not asserted,
    // so that a violation shows up as a finding instead of hiding the bit digest.
    assert!(worst_rt <= 6e-14 && worst_add <= 6e-14 && worst_mul <= 6e-14 && worst_div <= 6e-14);
}

/// The error-free-transformation identity the type documents: after `+` and `*` the pair
/// is normalized (`hi + lo` rounds to `hi` in `f32`), i.e. `|lo| <= ulp(hi) / 2`.
#[test]
fn dekker_results_are_normalized() {
    let mut rng = XorShift(0xD1B5_4A32_D192_ED03);
    for _ in 0..200 {
        let (a, b) = (DoubleFloat::from_f64(rng.next_f64()), DoubleFloat::from_f64(rng.next_f64()));
        for r in [a, b, a + b, a - b, a * b, a / b] {
            assert_eq!((r.hi + r.lo).to_bits(), r.hi.to_bits(), "not normalized: {r:?}");
        }
    }
}

/// FINDING (characterization test, not UB): the Veltkamp split multiplies by 4097 without
/// rescaling, so `two_prod` overflows to `inf - inf = NaN` for finite operands with
/// `|x| > f32::MAX / 4097 ~ 8.3e34`, although the product itself is representable.
/// `from_f64` has the matching hole above `f32::MAX` and at infinity.
#[test]
fn dekker_split_overflow_gives_nan_for_large_finite_operands() {
    let one = DoubleFloat::from_f64(1.0);

    let safe = DoubleFloat::from_f64(8.0e34); // 8.0e34 * 4097 < f32::MAX: split is fine
    assert!((((safe * one).to_f64() - 8.0e34) / 8.0e34).abs() <= 1e-14);

    let big = DoubleFloat::from_f64(1.0e36); // finite, exactly representable as f32 pair
    assert!(big.hi.is_finite() && big.lo.is_finite());
    let prod = big * one; // true value 1e36, representable
    println!("DoubleFloat(1e36) * 1 = {prod:?} -> {}", prod.to_f64());
    assert!(prod.to_f64().is_nan(), "expected the split-overflow NaN, got {prod:?}");

    let huge = DoubleFloat::from_f64(1.0e39); // finite f64, above f32::MAX
    println!("DoubleFloat::from_f64(1e39) = {huge:?} -> {}", huge.to_f64());
    assert!(huge.to_f64().is_nan(), "from_f64 above f32::MAX yields (inf, -inf)");

    let inf = DoubleFloat::from_f64(f64::INFINITY);
    println!("DoubleFloat::from_f64(inf) = {inf:?} -> {}", inf.to_f64());
    assert!(inf.to_f64().is_nan(), "from_f64(inf) does not round-trip to inf");
}

// ---------------------------------------------------------------------------------------
// optimal_csir_candidates
// ---------------------------------------------------------------------------------------

/// Ordinary inputs and guards.
#[test]
fn csir_candidates_ordinary_and_guard_inputs() {
    assert_eq!(optimal_csir_candidates(0.0, 2.0, 1, 1.0), 3);
    assert_eq!(optimal_csir_candidates(3.0, 4.0, 1, 1.0), 7);
    assert_eq!(optimal_csir_candidates(0.5, 100.0, 10, 0.25), 1 + 11); // sqrt(120) = 10.95
    for (chi2, c_phi, n, c_block) in [
        (f64::NAN, 1.0, 1, 1.0),
        (f64::INFINITY, 1.0, 1, 1.0),
        (1.0, 0.0, 1, 1.0),
        (1.0, 1.0, 0, 1.0),
        (1.0, 1.0, 1, 0.0),
        (1.0, f64::NAN, 1, 1.0),
        (1.0, 1.0, 1, f64::NAN),
    ] {
        assert_eq!(optimal_csir_candidates(chi2, c_phi, n, c_block), 2);
    }
}

/// FINDING (characterization test): `c_phi` and `c_block` are not checked for finiteness
/// and the radicand is not capped, so `radicand.sqrt().ceil() as usize` can saturate to
/// `usize::MAX` and `1 + ..` overflows: panic in debug builds (and under Miri); in release
/// the wrapped `0` is rescued by `.max(2)`, i.e. the answer for an enormous cost ratio is
/// the minimum `K = 2`.
#[test]
fn csir_candidates_overflow_for_huge_cost_ratio() {
    for (chi2, c_phi, n, c_block) in [
        (0.0, f64::INFINITY, 1_usize, 1.0),
        (0.0, 1e300, 1, 1e-300),
        (1e20, 1e20, 1, 1.0),
    ] {
        let r = std::panic::catch_unwind(|| optimal_csir_candidates(chi2, c_phi, n, c_block));
        match r {
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<&str>()
                    .map(|s| (*s).to_owned())
                    .or_else(|| payload.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                println!("optimal_csir_candidates({chi2:e}, {c_phi:e}, {n}, {c_block:e}) PANICKED: {msg}");
                assert!(cfg!(debug_assertions) && msg.contains("overflow"), "unexpected: {msg}");
            }
            Ok(k) => {
                println!("optimal_csir_candidates({chi2:e}, {c_phi:e}, {n}, {c_block:e}) RETURNED {k}");
                assert!(!cfg!(debug_assertions));
                assert_eq!(k, 2);
            }
        }
    }
}
