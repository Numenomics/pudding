//! Float kernels, copied verbatim, to probe the boundary of anneal's supported subset.

/// `numenomics-sbi/src/calibration.rs` lines 518-519 (`n = sorted.len()` passed in).
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss, clippy::cast_precision_loss)]
pub fn order_rank(n: usize, alpha: f64) -> usize {
    let rank_f = ((n + 1) as f64) * (1.0 - alpha);
    let order_rank = rank_f.ceil() as usize;
    order_rank
}

/// `numenomics-sbi/src/cap.rs` lines 1514-1522, verbatim.
#[must_use]
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
pub fn square_root_allocation_k(chi2_hat: f64, c_ratio: f64) -> usize {
    if !chi2_hat.is_finite() || !c_ratio.is_finite() || c_ratio <= 0.0 {
        return 2;
    }
    let chi2 = chi2_hat.max(0.0);
    let inner = 2.0 * (1.0 + chi2) * c_ratio;
    let k_extra = inner.sqrt().ceil().max(1.0) as usize;
    1 + k_extra
}

/// `numenomics-gpu/src/vnext_soa.rs` lines 794-800, verbatim.
#[inline]
#[must_use]
pub fn allow_f32_forces(pred_roundoff_err: f64, integrator_err: f64) -> bool {
    pred_roundoff_err.is_finite()
        && integrator_err.is_finite()
        && pred_roundoff_err >= 0.0
        && integrator_err > 0.0
        && pred_roundoff_err < integrator_err
}

/// `DoubleFloat` (fields only) and `DoubleFloat::two_sum`, `vnext_soa.rs` lines 698-706.
pub struct DoubleFloat {
    pub hi: f32,
    pub lo: f32,
}

impl DoubleFloat {
    /// Knuth error-free two-sum (no magnitude assumption).
    #[inline]
    #[must_use]
    pub fn two_sum(lhs: f32, rhs: f32) -> Self {
        let sum = lhs + rhs;
        let virt = sum - lhs;
        let err = (lhs - (sum - virt)) + (rhs - virt);
        Self { hi: sum, lo: err }
    }
}
