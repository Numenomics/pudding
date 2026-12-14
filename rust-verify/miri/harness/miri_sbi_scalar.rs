//! Miri harness for the scalar kernels of `numenomics-sbi` that the Lean spec treats over
//! the reals (`Cap.squareRootAllocationK`, `Conformal.orderRank`): float -> `usize` casts,
//! integer arithmetic after the cast, and slice indexing by the computed rank.
//!
//! Copied to `crates/numenomics-sbi/tests/miri_sbi_scalar.rs` of the source snapshot. Links
//! against the real crate; public API only.

use numenomics_sbi::{SplitConformalCalibrator, square_root_allocation_k};

/// Documented behaviour on ordinary inputs and on every guard branch.
#[test]
fn sqrt_alloc_ordinary_and_guard_inputs() {
    assert_eq!(square_root_allocation_k(0.0, 2.0), 3); // 1 + ceil(sqrt(4))
    assert_eq!(square_root_allocation_k(3.0, 4.0), 7); // 1 + ceil(sqrt(32))
    assert_eq!(square_root_allocation_k(-5.0, 2.0), 3); // chi2 clamped to 0
    assert_eq!(square_root_allocation_k(0.0, 1e-300), 2); // k_extra clamped to >= 1
    for (chi2, c) in [
        (f64::NAN, 1.0),
        (1.0, f64::NAN),
        (f64::INFINITY, 1.0),
        (1.0, f64::INFINITY),
        (1.0, 0.0),
        (1.0, -3.0),
    ] {
        assert_eq!(square_root_allocation_k(chi2, c), 2, "guard input ({chi2}, {c})");
    }
    // Largest radicand whose root still fits: sqrt(2 * 1 * 2^125) = 2^63.
    let two_pow_125 = f64::from_bits((1023 + 125) << 52); // exact, no `powi`
    let k = square_root_allocation_k(0.0, two_pow_125);
    assert_eq!(k, 1 + (1_usize << 63));
}

/// FINDING (characterization test): finite, positive inputs whose radicand is >= 2^128
/// pass the `is_finite` guards; `sqrt(..).ceil() as usize` saturates to `usize::MAX` and
/// `1 + k_extra` overflows. Debug builds (and Miri) panic with "attempt to add with
/// overflow"; release builds wrap and return `K = 0`, which breaks the documented
/// "always returns at least 2".
#[test]
fn sqrt_alloc_overflows_for_large_finite_inputs() {
    for (chi2, c) in [(1e20, 1e20), (0.0, 1e39), (1e300, 1e-200), (f64::MAX, f64::MIN_POSITIVE * 1e40)] {
        let radicand = 2.0 * (1.0 + chi2) * c;
        let r = std::panic::catch_unwind(|| square_root_allocation_k(chi2, c));
        match r {
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<&str>()
                    .map(|s| (*s).to_owned())
                    .or_else(|| payload.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                println!("square_root_allocation_k({chi2:e}, {c:e}) [radicand {radicand:e}] PANICKED: {msg}");
                assert!(cfg!(debug_assertions), "overflow panic without overflow checks?");
                assert!(msg.contains("overflow"), "unexpected panic: {msg}");
            }
            Ok(k) => {
                println!("square_root_allocation_k({chi2:e}, {c:e}) [radicand {radicand:e}] RETURNED {k}");
                assert!(!cfg!(debug_assertions), "debug build must trap the overflow");
                assert!(k < 2, "release build wraps to K < 2 (0 at fec635d, 1 after the F-1 rewrite)");
            }
        }
    }
}

/// `order_rank = ceil((n + 1)(1 - alpha))` is computed in `f64` and cast to `usize`, then
/// used as a slice index (`sorted[order_rank - 1]`). Structural contract over a grid:
/// `1 <= rank <= n + 1`, threshold is the rank-th order statistic or `+inf`, rank is
/// antitone in `alpha`, and the extreme representable alphas hit both ends.
#[test]
fn conformal_order_rank_contract_grid() {
    for &n in &[1_usize, 2, 9, 19, 20, 99, 255, 256, 1000] {
        #[allow(clippy::cast_precision_loss)]
        let scores: Vec<f64> = (0..n).map(|i| ((i * 7919) % n) as f64 + 0.5).collect();
        let mut sorted = scores.clone();
        sorted.sort_by(f64::total_cmp);
        let mut prev_rank = usize::MAX;
        for &alpha in &[
            f64::MIN_POSITIVE,
            1e-12,
            0.01,
            0.05,
            0.1,
            0.25,
            0.5,
            0.75,
            0.9,
            0.99,
            1.0 - f64::EPSILON / 2.0, // largest double below 1
        ] {
            let cal = SplitConformalCalibrator::from_scores(&scores, alpha).unwrap();
            let rank = cal.order_rank();
            assert!((1..=n + 1).contains(&rank), "rank {rank} outside [1, {}] (n={n}, alpha={alpha})", n + 1);
            assert!(rank <= prev_rank, "rank not antitone in alpha");
            prev_rank = rank;
            if rank <= n {
                assert_eq!(cal.threshold(), sorted[rank - 1]);
            } else {
                assert_eq!(cal.threshold(), f64::INFINITY);
            }
            assert_eq!(cal.n_calibration(), n);
            let covered = scores.iter().filter(|&&s| cal.contains(s)).count();
            assert!(covered >= rank.min(n), "empirical coverage below the order statistic");
            let _ = cal.summary();
        }
        let lo = SplitConformalCalibrator::from_scores(&scores, f64::MIN_POSITIVE).unwrap();
        assert_eq!(lo.order_rank(), n + 1);
        let hi = SplitConformalCalibrator::from_scores(&scores, 1.0 - f64::EPSILON / 2.0).unwrap();
        assert_eq!(hi.order_rank(), 1);
    }
    for bad in [0.0, 1.0, -0.1, 1.5, f64::NAN, f64::INFINITY] {
        assert!(SplitConformalCalibrator::from_scores(&[1.0, 2.0], bad).is_err());
    }
    assert!(SplitConformalCalibrator::from_scores(&[], 0.1).is_err());
    assert!(SplitConformalCalibrator::from_scores(&[1.0, f64::NAN], 0.1).is_err());
}
