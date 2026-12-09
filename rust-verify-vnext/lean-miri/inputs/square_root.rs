#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

// numenomics-sbi/src/cap.rs: exact function.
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

#[cfg(not(extreme))]
fn main() {
    let mut report = report::Report::new();
    for (chi2, ratio, expected) in [
        (1.0, 1.0, 3),
        (0.25, 2.0, 4),
        (-1.0, 0.125, 2),
        (f64::NAN, 1.0, 2),
        (2.0, 0.0, 2),
        (1.0, f64::INFINITY, 2),
    ] {
        let k = square_root_allocation_k(chi2, ratio);
        assert!(k == expected);
        report.word(k as u64);
    }
    report.flush();
}

#[cfg(extreme)]
fn main() {
    let mut report = report::Report::new();
    let k = square_root_allocation_k(f64::MAX, 1.0);
    report.word(k as u64);
    report.flush();
}
