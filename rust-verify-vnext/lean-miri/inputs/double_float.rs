#![allow(dead_code)]
#![cfg_attr(miri_entry, no_main)]

mod report;

#[cfg(miri_entry)]
#[unsafe(no_mangle)]
pub fn miri_start(_argc: isize, _argv: *const *const u8) -> isize {
    main();
    0
}

use std::ops::{Add, Mul};

// numenomics-gpu/src/vnext_soa.rs: selected DoubleFloat impl blocks.
/// Portable Dekker double-float (`hi + lo` of two IEEE-754 `f32` values, ~48-bit significand,
/// `<= 1e-14` relative error vs `f64`).
///
/// Mirrors the WGSL `vec2<f32>` double-float arithmetic in [`PERSISTENT_CHEES_HMC_SOA_WGSL`],
/// enabling exact Hamiltonian Metropolis–Hastings energy verification even on GPUs and
/// WebGPU adapters without `SHADER_F64`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct DoubleFloat {
    /// Leading `f32` component.
    pub hi: f32,
    /// Trailing error-compensation `f32` component (`|lo| <= 0.5 * ulp(hi)`).
    pub lo: f32,
}

impl DoubleFloat {
    /// Zero in double-float representation.
    pub const ZERO: Self = Self { hi: 0.0, lo: 0.0 };

    /// Construct a [`DoubleFloat`] from an `f64` by splitting into `hi + lo`.
    #[inline]
    #[must_use]
    #[allow(clippy::cast_possible_truncation)]
    pub fn from_f64(x: f64) -> Self {
        let hi = x as f32;
        let lo = (x - f64::from(hi)) as f32;
        Self { hi, lo }
    }

    /// Construct a [`DoubleFloat`] from an exact `f32`.
    #[inline]
    #[must_use]
    pub const fn from_f32(x: f32) -> Self {
        Self { hi: x, lo: 0.0 }
    }

    /// Convert back to `f64` (`f64::from(hi) + f64::from(lo)`).
    #[inline]
    #[must_use]
    pub fn to_f64(self) -> f64 {
        f64::from(self.hi) + f64::from(self.lo)
    }

    /// Dekker fast two-sum (assumes `|a| >= |b|`).
    #[inline]
    #[must_use]
    fn quick_two_sum(a: f32, b: f32) -> Self {
        let s = a + b;
        let e = b - (s - a);
        Self { hi: s, lo: e }
    }

    /// Knuth error-free two-sum (no magnitude assumption).
    #[inline]
    #[must_use]
    fn two_sum(lhs: f32, rhs: f32) -> Self {
        let sum = lhs + rhs;
        let virt = sum - lhs;
        let err = (lhs - (sum - virt)) + (rhs - virt);
        Self { hi: sum, lo: err }
    }

    /// Veltkamp 12-bit split of an `f32` (`4097 = 2^12 + 1`) for FMA-free exact `two_prod`,
    /// bit-compatible with portable WGSL shaders.
    #[inline]
    #[must_use]
    fn split_f32(a: f32) -> (f32, f32) {
        const SPLIT: f32 = 4097.0;
        let c = SPLIT * a;
        let a_hi = c - (c - a);
        let a_lo = a - a_hi;
        (a_hi, a_lo)
    }

    /// Exact error-free product of two `f32` values using Veltkamp-Dekker splitting.
    #[inline]
    #[must_use]
    fn two_prod(lhs: f32, rhs: f32) -> Self {
        let prod = lhs * rhs;
        let (lhs_hi, lhs_lo) = Self::split_f32(lhs);
        let (rhs_hi, rhs_lo) = Self::split_f32(rhs);
        let err =
            ((lhs_hi * rhs_hi - prod) + lhs_hi * rhs_lo + lhs_lo * rhs_hi) + lhs_lo * rhs_lo;
        Self { hi: prod, lo: err }
    }
}
impl Add for DoubleFloat {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        let sum = Self::two_sum(self.hi, rhs.hi);
        let tail = Self::two_sum(self.lo, rhs.lo);
        let mid = Self::quick_two_sum(sum.hi, sum.lo + tail.hi);
        Self::quick_two_sum(mid.hi, mid.lo + tail.lo)
    }
}
impl Mul for DoubleFloat {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let prod = Self::two_prod(self.hi, rhs.hi);
        let err = prod.lo + (self.hi * rhs.lo + self.lo * rhs.hi);
        Self::quick_two_sum(prod.hi, err)
    }
}

// Stable root names for the trait methods.
pub fn float_add(lhs: DoubleFloat, rhs: DoubleFloat) -> DoubleFloat { lhs + rhs }
pub fn float_mul(lhs: DoubleFloat, rhs: DoubleFloat) -> DoubleFloat { lhs * rhs }

fn emit(report: &mut report::Report, value: DoubleFloat) {
    report.word(u64::from(value.hi.to_bits()));
    report.word(u64::from(value.lo.to_bits()));
}

#[cfg(not(extreme))]
fn main() {
    let mut report = report::Report::new();
    for (lhs, rhs) in [
        (1.0, f32::from_bits(0x3300_0000)),
        (f32::from_bits(0x3f80_0001), f32::from_bits(0x3f80_0001)),
        (-2.03125, 1.0),
        (f32::MIN_POSITIVE, f32::from_bits(1)),
        (-0.0, -0.0),
    ] {
        emit(&mut report, DoubleFloat::two_sum(lhs, rhs));
        emit(&mut report, DoubleFloat::quick_two_sum(lhs, rhs));
        let (hi, lo) = DoubleFloat::split_f32(lhs);
        emit(&mut report, DoubleFloat { hi, lo });
        emit(&mut report, DoubleFloat::two_prod(lhs, rhs));
        let a = DoubleFloat { hi: lhs, lo: lhs * f32::from_bits(0x3300_0000) };
        let b = DoubleFloat { hi: rhs, lo: rhs * f32::from_bits(0x3300_0000) };
        emit(&mut report, a + b);
        emit(&mut report, a * b);
    }
    report.flush();
}

#[cfg(extreme)]
fn main() {
    let mut report = report::Report::new();
    let prod = DoubleFloat::two_prod(f32::MAX, 0.5);
    assert!(prod.hi.is_finite());
    assert!(prod.lo.is_nan());
    report.word(u64::from(prod.hi.to_bits()));
    report.word(u64::from(prod.lo.is_nan()));
    report.flush();
}
