//! Miri harness for `numenomics_sbi::sqrt_alloc_integer_step`, the exact discrete
//! square-root allocation rule that answers Lean finding F-1
//! (`CascadeVNext.SbiCalibration.sqrt_alloc_integer_step`). The function exists only in the
//! uncommitted working tree on top of `numenomics@5dbf238`
//! (`../patches/worktree-numenomics-sbi-on-5dbf238.patch`).
//!
//! Copied to `crates/numenomics-sbi/tests/miri_sbi_integer_step.rs`. Public API only.

use numenomics_sbi::{sqrt_alloc_integer_step, square_root_allocation_k};

fn cost(a: f64, b: f64, m: usize) -> f64 {
    #[allow(clippy::cast_precision_loss)]
    let m = m as f64;
    (a + m) * (1.0 + b / m)
}

/// The returned `m = K - 1` satisfies the Lean step rule on both sides
/// (`a b <= m (m + 1)` and, for `m > 1`, `a b > (m - 1) m`) and is a brute-force argmin of
/// `(a + m)(1 + b / m)` over `1..=m + 64`, for a grid of `(chi2, c_ratio, cached)`.
/// Grid values are dyadic so `a b` and `m (m + 1)` are exact in `f64`.
#[test]
fn integer_step_is_the_discrete_argmin() {
    let chi2s = [0.0, 0.25, 0.5, 1.0, 3.0, 7.5, 31.0, 100.0];
    let cs = [0.0, 0.125, 0.5, 1.0, 2.0, 3.0, 4.0, 8.0, 10.0, 64.0, 1000.0, 4096.0];
    let mut checked = 0;
    for &chi2 in &chi2s {
        for &c in &cs {
            for cached in [true, false] {
                let a = if cached { c } else { c + 1.0 };
                let k = sqrt_alloc_integer_step(chi2, c, cached);
                assert!(k >= 2, "K = {k} < 2 for ({chi2}, {c}, {cached})");
                if a <= 0.0 {
                    assert_eq!(k, 2);
                    continue;
                }
                let m = k - 1;
                let b = 2.0 * (1.0 + chi2);
                #[allow(clippy::cast_precision_loss)]
                let (mf, ab) = (m as f64, a * b);
                assert!(ab <= mf * (mf + 1.0), "step rule: m too small ({chi2}, {c}, {cached}) -> {m}");
                assert!(m == 1 || ab > (mf - 1.0) * mf, "step rule: m too large ({chi2}, {c}, {cached}) -> {m}");
                let best = cost(a, b, m);
                for other in 1..=m + 64 {
                    assert!(
                        best <= cost(a, b, other) * (1.0 + 1e-12),
                        "m = {m} is not optimal for ({chi2}, {c}, {cached}): m' = {other} is cheaper"
                    );
                }
                checked += 1;
            }
        }
    }
    println!("integer step rule checked on {checked} grid points");
    assert_eq!(square_root_allocation_k(3.0, 4.0), sqrt_alloc_integer_step(3.0, 4.0, true));
}

/// Guards and ties. `a b = m (m + 1)` exactly is a tie between `m` and `m + 1`; the rule
/// keeps the smaller `m`.
#[test]
fn integer_step_guards_and_ties() {
    for cached in [true, false] {
        for (chi2, c) in [(f64::NAN, 1.0), (1.0, f64::NAN), (f64::INFINITY, 1.0), (1.0, f64::INFINITY), (1.0, -1.0)] {
            assert_eq!(sqrt_alloc_integer_step(chi2, c, cached), 2);
        }
    }
    assert_eq!(sqrt_alloc_integer_step(0.0, 0.0, true), 2); // a = 0
    assert_eq!(sqrt_alloc_integer_step(0.0, 1.0, true), 2); // ab = 2 = 1*2: tie, keep m = 1
    assert_eq!(sqrt_alloc_integer_step(0.0, 3.0, true), 3); // ab = 6 = 2*3: tie, keep m = 2
    assert_eq!(sqrt_alloc_integer_step(0.0, 3.0 + 1.0 / 1024.0, true), 4); // just above the tie
    assert_eq!(sqrt_alloc_integer_step(0.0, 2.0, false), 3); // a = 3 without the cached incumbent
}

/// FINDING (characterization test): for finite inputs with `a b >= 2^128`,
/// `ab.sqrt().floor() as usize` saturates to `usize::MAX`, then `m + 1` overflows. Debug
/// builds (and Miri) panic; a release build wraps `m + 1` to 0, takes the `m += 1` branch
/// (wrapping `m` to 0) and returns `K = 1`, below the documented `K >= 2`.
#[test]
fn integer_step_overflows_for_large_finite_inputs() {
    for (chi2, c, cached) in [(1e20, 1e20, true), (0.0, 1e39, true), (0.0, 1e39, false), (1e300, 1e-200, true)] {
        let r = std::panic::catch_unwind(|| sqrt_alloc_integer_step(chi2, c, cached));
        match r {
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<&str>()
                    .map(|s| (*s).to_owned())
                    .or_else(|| payload.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                println!("sqrt_alloc_integer_step({chi2:e}, {c:e}, {cached}) PANICKED: {msg}");
                assert!(cfg!(debug_assertions) && msg.contains("overflow"), "unexpected: {msg}");
            }
            Ok(k) => {
                println!("sqrt_alloc_integer_step({chi2:e}, {c:e}, {cached}) RETURNED {k}");
                assert!(!cfg!(debug_assertions), "debug build must trap the overflow");
                assert!(k < 2, "release build returned a plausible K = {k}?");
            }
        }
    }
}
