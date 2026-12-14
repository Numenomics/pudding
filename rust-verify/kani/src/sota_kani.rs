//! Shared assertions run in ordinary tests and in the bounded Kani harnesses.

use cascade_extracted::geometry::{Affine, Geometry};
use cascade_extracted::sota::*;

fn check_split(a: u8, b: u8, p: u8, e: u8) {
    let (a, b, p, e) = (a as usize, b as usize, p as usize, e as usize);
    let mid = next_parity(p, a);
    assert_eq!(next_parity(mid, b), (p + a + b) % 2);
    assert_eq!(
        deo_edge_tries(a, p, e) + deo_edge_tries(b, mid, e),
        deo_edge_tries(a + b, p, e)
    );
    assert_eq!(deo_edge_tries(a, p, e) + deo_edge_tries(a, p, e ^ 1), a);
}

fn check_stop(warm: usize, draws: usize, at: usize) {
    let mut calls = 0;
    let progress = nuts_until(warm, draws, || {
        calls += 1;
        calls == at + 1
    });
    let completed = (at / 2).min(1 + warm + draws);
    assert_eq!(progress.started, at.div_ceil(2).min(1 + warm + draws));
    assert_eq!(progress.search_committed, completed > 0);
    assert_eq!(
        progress.retune_updates,
        completed.saturating_sub(1).min(warm)
    );
    assert_eq!(progress.draws, completed.saturating_sub(1 + warm));
    assert_eq!(calls, (at + 1).min(2 * (1 + warm + draws)));
}

fn check_reserve(warm: u64, chains: u32, share: u64, full: bool, pre: bool, expired: bool) {
    let allowed = discovery_allowance(warm, chains, share, full, pre, expired);
    let reserve = 300 + 32 * u64::from(chains);
    assert!(allowed <= warm);
    assert!(warm - allowed >= reserve.min(warm));
    if expired || (pre && !full) || warm < reserve + 32 || (full && share < 32) {
        assert_eq!(allowed, 0);
    } else if full {
        assert_eq!(allowed, (warm - reserve).min(share));
    } else {
        assert_eq!(allowed, 32);
    }
}

// Every possible eight-bit path retains exactly the prescribed two bits.
// Each output bit therefore has the fair marginal under a uniform input.
fn check_stride(path: u8, stride: usize) {
    let mut prefix = Prefix::new(stride, 2);
    let mut kept = 0;
    for i in 0..8 {
        if prefix.retain() {
            kept += 1;
            assert_eq!(i + 1, kept * stride);
            assert_eq!((path >> i) & 1, (path >> (kept * stride - 1)) & 1);
        }
    }
    assert_eq!(kept, 2);
}

fn check_bias() {
    let (mut endpoint, mut fixed) = (0, 0);
    for b in 0u8..16 {
        let path = [b & 1 != 0, b & 2 != 0, b & 4 != 0, b & 8 != 0];
        let (last, second) = budget_seven(path);
        assert_eq!(second, path[2]);
        endpoint += u8::from(last);
        fixed += u8::from(second);
    }
    assert_eq!(8 * endpoint, 5 * 16);
    assert_eq!(2 * fixed, 16);
}

fn check_geometry(x: f64, z: f64, shear: f64) {
    let g = Geometry {
        inner: Affine {
            center: [1.0, 0.5],
            lower: [2.0, shear, 2.0],
        },
        pre: Some(Affine {
            center: [-1.0, 2.0],
            lower: [2.0, -1.0, 2.0],
        }),
    };
    let y = [x, z];
    let theta = g.to_theta(y);
    assert_eq!(g.from_theta(theta), y);
    // Driver is either zero or one, so the CGTT contributes a factor of one or two.
    assert_eq!(g.abs_det(y), if x == -0.5 { 16.0 } else { 32.0 });
}

fn check_walnuts_and_folds(raw_halvings: u8, hi_bits: u8) {
    let k = walnuts_cap_halvings(raw_halvings);
    assert!(k <= 10);
    let steps = walnuts_dyadic_steps(k);
    assert!(steps >= 1 && steps <= 1024 && steps.is_power_of_two());

    let mut inside = true;
    let mut peaks = 1_usize;
    for i in 0..4 {
        let hi = (hi_bits >> i) & 1 != 0;
        peaks = fold_peaks_step(peaks, inside, false, hi);
        inside = fold_inside_step(inside, false, hi);
    }
    assert_eq!((peaks, inside), (1, true));
}

fn check_rejects_rollback(at: usize, r0: u8, r1: u8, r2: u8) {
    let per_step = [u64::from(r0), u64::from(r1), u64::from(r2)];
    let mut calls = 0;
    let (done, rejects) = production_rejects_until(3, &per_step, || {
        calls += 1;
        calls == at + 1
    });
    let expected_done = (at / 2).min(3);
    assert_eq!(done, expected_done);
    let mut expected_rejects = 0_u64;
    let mut idx = 0;
    while idx < expected_done {
        expected_rejects += per_step[idx];
        idx += 1;
    }
    assert_eq!(rejects, expected_rejects);
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn sota_deo_split() {
        check_split(kani::any(), kani::any(), kani::any(), kani::any());
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn sota_latched_stop() {
        let (w, d, at): (u8, u8, u8) = kani::any();
        kani::assume(w <= 4 && d <= 4);
        check_stop(w as usize, d as usize, at as usize);
    }

    #[kani::proof]
    fn sota_discovery_reserve() {
        check_reserve(
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
            kani::any(),
        );
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn sota_fixed_stride() {
        let s: u8 = kani::any();
        kani::assume(s >= 1 && s <= 4);
        check_stride(kani::any(), s as usize);
    }

    #[kani::proof]
    #[kani::unwind(17)]
    fn sota_thinning_bias() {
        check_bias();
    }

    #[kani::proof]
    fn sota_composite() {
        check_geometry(
            if kani::any() { -0.5 } else { 0.0 },
            if kani::any() { -1.0 } else { 0.5 },
            if kani::any() { 0.0 } else { 1.0 },
        );
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn sota_walnuts_and_fold_deadband() {
        check_walnuts_and_folds(kani::any(), kani::any());
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn sota_rejects_rollback() {
        let at: u8 = kani::any();
        kani::assume(at <= 8);
        check_rejects_rollback(at as usize, kani::any(), kani::any(), kani::any());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chunk_boundaries() {
        for a in 0..=u8::MAX {
            for b in [0, 1, 2, 255] {
                check_split(a, b, 0, 1);
                check_split(a, b, 1, 3);
            }
        }
    }

    #[test]
    fn every_stop_poll() {
        for at in 0..=18 {
            check_stop(4, 4, at);
            check_stop(0, 4, at);
        }
    }

    #[test]
    fn discovery_limits() {
        for warm in [0, 363, 364, 365, u64::MAX] {
            for full in [false, true] {
                check_reserve(warm, 1, 100, full, false, false);
                check_reserve(warm, 1, u64::MAX, full, true, false);
                check_reserve(warm, 1, u64::MAX, full, false, true);
            }
        }
    }

    #[test]
    fn all_fair_paths() {
        for path in 0..=u8::MAX {
            for stride in 1..=4 {
                check_stride(path, stride);
            }
        }
        check_bias();
    }

    #[test]
    fn dyadic_pullbacks() {
        for x in [-0.5, 0.0] {
            for z in [-1.0, 0.5] {
                for shear in [0.0, 1.0] {
                    check_geometry(x, z, shear);
                }
            }
        }
    }

    #[test]
    fn walnuts_folds_and_rollback() {
        for raw in 0..=u8::MAX {
            check_walnuts_and_folds(raw, raw);
        }
        for at in 0..=8 {
            check_rejects_rollback(at, 3, 5, 9);
        }
    }
}
