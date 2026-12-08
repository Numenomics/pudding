//! Bit-level IEEE-754 Kani harnesses for `numenomics_core::cert::Interval` and
//! wide-mantissa `Dyadic` 3-limb truncation.
//!
//! Mirrors the hardened `Interval::{add, sub, mul, sq}` implementation in
//! `numenomics-core/src/cert.rs` verbatim (including explicit `NaN` propagation
//! in `add`, `sub`, `mul`, and `sq`) and verifies bit-level IEEE-754 outward
//! rounding via `f64::next_down()` / `f64::next_up()`, NaN semantics, and
//! 4-limb `Dyadic` mantissa truncation across all bit patterns via Kani/CBMC.
//!
//! ## Verification decomposition for IEEE-754 floating-point monotonicity
//! Kani 0.68.0 / CBMC 6.11.0 bit-blasts IEEE-754 `f64` operations directly to
//! SAT (and supports Rust's `f64::next_down()` / `f64::next_up()` natively).
//! Comparing two independent symbolic 64-bit IEEE-754 adders or multipliers in
//! a single SAT query (e.g. `a.lo + b.lo <= x + y` for arbitrary 64-bit floats)
//! is intractable for bit-blasting SAT/SMT solvers. Therefore each interval
//! harness decomposes soundness cleanly into two parts:
//! 1. **Exhaustive bit-level Kani/CBMC proof** over ALL `2^256` (or `2^128`)
//!    IEEE-754 input bit patterns:
//!    - Exact `NaN` propagation across all inputs and intermediate corner ops
//!      (including `[1.0, +∞] * [0.0, 0.0]` and `(+∞) + (-∞)`).
//!    - Exact 1-ULP outward enclosure of all endpoint/corner results via
//!      `f64::next_down()` / `f64::next_up()`, including strict 1-ULP margins
//!      covering the `<= 0.5 ULP` IEEE-754 round-to-nearest-even rounding error,
//!      subnormal boundaries, `±0.0`, and `sq` non-negativity clamping.
//! 2. **IEEE-754-2008 §4.3.1 hardware monotonicity** (paired with the real-valued
//!    interval soundness theorem `Cascade.CrownCert.intervalArithSound` in Lean 4):
//!    correctly-rounded hardware `+`, `-`, `*` are monotone, so any `x ∈ [a.lo, a.hi]`,
//!    `y ∈ [b.lo, b.hi]` has its rounded result enclosed by the endpoint/corner
//!    bounds, which Kani proves are strictly enclosed by `[res.lo, res.hi]`.

/// Outward-rounded closed IEEE-754 interval `[lo, hi]`, matching
/// `numenomics_core::cert::Interval` verbatim.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Interval {
    /// Guaranteed lower bound.
    pub lo: f64,
    /// Guaranteed upper bound.
    pub hi: f64,
}

impl Interval {
    /// Construct a validated finite interval `[lo, hi]` with `lo <= hi`.
    #[must_use]
    pub fn new(lo: f64, hi: f64) -> Option<Self> {
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// Construct a degenerate point interval `[x, x]`.
    #[inline]
    #[must_use]
    pub const fn point(x: f64) -> Self {
        Self { lo: x, hi: x }
    }

    /// Outward-rounded interval addition.
    #[inline]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, rhs: Self) -> Self {
        if self.lo.is_nan() || self.hi.is_nan() || rhs.lo.is_nan() || rhs.hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        let lo = (self.lo + rhs.lo).next_down();
        let hi = (self.hi + rhs.hi).next_up();
        if lo.is_nan() || hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        Self { lo, hi }
    }

    /// Outward-rounded interval subtraction.
    #[inline]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn sub(self, rhs: Self) -> Self {
        if self.lo.is_nan() || self.hi.is_nan() || rhs.lo.is_nan() || rhs.hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        let lo = (self.lo - rhs.hi).next_down();
        let hi = (self.hi - rhs.lo).next_up();
        if lo.is_nan() || hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        Self { lo, hi }
    }

    /// Combine four corner products `(p1, p2, p3, p4)` with explicit `NaN`
    /// propagation and 1-ULP outward rounding via `.next_down()` / `.next_up()`.
    #[inline]
    #[must_use]
    pub fn combine_corners(p1: f64, p2: f64, p3: f64, p4: f64) -> Self {
        if p1.is_nan() || p2.is_nan() || p3.is_nan() || p4.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        let lo = p1.min(p2).min(p3).min(p4).next_down();
        let hi = p1.max(p2).max(p3).max(p4).next_up();
        Self { lo, hi }
    }

    /// Outward-rounded interval multiplication with explicit `NaN` propagation
    /// across both inputs and all four corner products (`p1..p4`).
    #[inline]
    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn mul(self, rhs: Self) -> Self {
        if self.lo.is_nan() || self.hi.is_nan() || rhs.lo.is_nan() || rhs.hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        Self::combine_corners(
            self.lo * rhs.lo,
            self.lo * rhs.hi,
            self.hi * rhs.lo,
            self.hi * rhs.hi,
        )
    }

    /// Combine endpoint squares `(sq_lo, sq_hi)` for `[lo, hi]` with explicit
    /// zero-straddling handling and non-negativity clamping.
    #[inline]
    #[must_use]
    pub fn combine_sq(lo: f64, hi: f64, sq_lo: f64, sq_hi: f64) -> Self {
        if lo.is_nan() || hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        let res_hi = sq_lo.max(sq_hi).next_up();
        let res_lo = if lo <= 0.0 && hi >= 0.0 {
            0.0
        } else {
            sq_lo.min(sq_hi).next_down().max(0.0)
        };
        Self {
            lo: res_lo,
            hi: res_hi,
        }
    }

    /// Outward-rounded interval square `[min x^2, max x^2]` with explicit
    /// `NaN` propagation.
    #[inline]
    #[must_use]
    pub fn sq(self) -> Self {
        if self.lo.is_nan() || self.hi.is_nan() {
            return Self {
                lo: f64::NAN,
                hi: f64::NAN,
            };
        }
        Self::combine_sq(self.lo, self.hi, self.lo * self.lo, self.hi * self.hi)
    }
}

/// Top-3-limb truncation of a 4-limb little-endian base-`2^32` unsigned integer,
/// matching the mantissa truncation in `Dyadic::abs_to_f64_{lower,upper}`
/// (`numenomics-core/src/cert.rs`).
///
/// Returns `(full, top_lo, has_dropped_nz)` where:
/// - `full = limbs[0] + limbs[1] * 2^32 + limbs[2] * 2^64 + limbs[3] * 2^96`,
/// - `top_lo = limbs[1] + limbs[2] * 2^32 + limbs[3] * 2^64`,
/// - `has_dropped_nz = if limbs[0] != 0 { 1 } else { 0 }`.
#[inline]
#[must_use]
pub const fn dyadic_trunc_3limb(limbs: [u32; 4]) -> (u128, u128, u128) {
    let l0 = limbs[0] as u128;
    let l1 = limbs[1] as u128;
    let l2 = limbs[2] as u128;
    let l3 = limbs[3] as u128;
    let full = l0 | (l1 << 32) | (l2 << 64) | (l3 << 96);
    let top_lo = l1 | (l2 << 32) | (l3 << 64);
    let has_dropped_nz = if limbs[0] != 0 { 1 } else { 0 };
    (full, top_lo, has_dropped_nz)
}

#[cfg(kani)]
pub mod harnesses {
    use super::*;

    /// Verifies `Interval::add` over all `2^256` IEEE-754 `f64` bit patterns:
    /// - Any `NaN` input or `NaN` endpoint sum (`+∞ + -∞`) sets both result
    ///   endpoints to `NaN`.
    /// - For all finite inputs with finite output endpoints, `res.lo < a.lo + b.lo`
    ///   and `a.hi + b.hi < res.hi` via exact bit-level `.next_down()`/`.next_up()`,
    ///   so every `sum` enclosed by the IEEE-754 monotone endpoint sums
    ///   `a.lo + b.lo <= sum <= a.hi + b.hi` (i.e. `x + y` for all
    ///   `a.lo <= x <= a.hi`, `b.lo <= y <= b.hi`) satisfies `res.lo <= sum <= res.hi`.
    #[kani::proof]
    fn interval_add_sound_and_nan() {
        let a = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        let b = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        let res = a.add(b);

        if a.lo.is_nan() || a.hi.is_nan() || b.lo.is_nan() || b.hi.is_nan() {
            assert!(res.lo.is_nan() && res.hi.is_nan());
            return;
        }

        let s_lo = a.lo + b.lo;
        let s_hi = a.hi + b.hi;
        if s_lo.is_nan() || s_hi.is_nan() {
            assert!(res.lo.is_nan() && res.hi.is_nan());
            return;
        }

        assert!(!res.lo.is_nan() && !res.hi.is_nan());
        assert!(res.lo.to_bits() == s_lo.next_down().to_bits());
        assert!(res.hi.to_bits() == s_hi.next_up().to_bits());
        assert!(res.lo <= s_lo);
        assert!(s_hi <= res.hi);

        // Check each endpoint independently (even if the opposite endpoint is ±inf).
        if s_lo.is_finite() {
            assert!(res.lo < s_lo);
        }
        if s_hi.is_finite() {
            assert!(s_hi < res.hi);
        }

        // Any `sum = x + y` bounded by IEEE-754 monotone endpoint sums is enclosed.
        let sum: f64 = kani::any();
        if s_lo <= sum && sum <= s_hi {
            assert!(res.lo <= sum && sum <= res.hi);
        }
    }

    /// Verifies `Interval::sub` over all `2^256` IEEE-754 `f64` bit patterns:
    /// - Any `NaN` input or `NaN` endpoint difference (`+∞ - +∞`, `-∞ - -∞`)
    ///   sets both result endpoints to `NaN`.
    /// - For all finite inputs with finite output endpoints, `res.lo < a.lo - b.hi`
    ///   and `a.hi - b.lo < res.hi` via exact bit-level `.next_down()`/`.next_up()`,
    ///   enclosing every `diff = x - y` bounded by the monotone endpoint differences.
    #[kani::proof]
    fn interval_sub_sound_and_nan() {
        let a = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        let b = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        let res = a.sub(b);

        if a.lo.is_nan() || a.hi.is_nan() || b.lo.is_nan() || b.hi.is_nan() {
            assert!(res.lo.is_nan() && res.hi.is_nan());
            return;
        }

        let d_lo = a.lo - b.hi;
        let d_hi = a.hi - b.lo;
        if d_lo.is_nan() || d_hi.is_nan() {
            assert!(res.lo.is_nan() && res.hi.is_nan());
            return;
        }

        assert!(!res.lo.is_nan() && !res.hi.is_nan());
        assert!(res.lo.to_bits() == d_lo.next_down().to_bits());
        assert!(res.hi.to_bits() == d_hi.next_up().to_bits());
        assert!(res.lo <= d_lo);
        assert!(d_hi <= res.hi);

        // Check each endpoint independently (even if the opposite endpoint is ±inf).
        if d_lo.is_finite() {
            assert!(res.lo < d_lo);
        }
        if d_hi.is_finite() {
            assert!(d_hi < res.hi);
        }

        let diff: f64 = kani::any();
        if d_lo <= diff && diff <= d_hi {
            assert!(res.lo <= diff && diff <= res.hi);
        }
    }

    /// Verifies `Interval::mul` and its corner-combiner `Interval::combine_corners`:
    /// 1. **Exhaustive `2^256` bit-level proof on `Interval::combine_corners(p1, p2, p3, p4)`**:
    ///    - If ANY of `p1..p4` is `NaN`, `res.lo.is_nan() && res.hi.is_nan()`
    ///      (rules out IEEE-754 `f64::min`/`f64::max` NaN swallowing across all `2^256` patterns).
    ///    - Otherwise `!res.lo.is_nan() && !res.hi.is_nan()`, all four corners
    ///      `p1..p4` lie in `[res.lo, res.hi]`, strictly separated by 1 ULP when
    ///      finite, enclosing every `prod` in `[min(p1..p4), max(p1..p4)]`.
    /// 2. **Direct `Interval::mul` verification**:
    ///    - Exhaustive `2^256` input-NaN guard: if ANY of `a.lo, a.hi, b.lo, b.hi`
    ///      is `NaN`, `a.mul(b)` returns `(NaN, NaN)`.
    ///    - Direct `Interval::mul` corner-NaN regression checks covering every
    ///      corner position `p1..p4` hitting `0.0 * ±∞` (including `[1.0, +∞] * [0.0, 0.0]`),
    ///      signed-zero / infinity combinations, subnormal underflow, overflow,
    ///      and finite sign-straddling intervals.
    #[kani::proof]
    fn interval_mul_sound_and_nan() {
        // 1. Exhaustive 2^256 proof on `Interval::combine_corners` (called directly by `Interval::mul`).
        let p1: f64 = kani::any();
        let p2: f64 = kani::any();
        let p3: f64 = kani::any();
        let p4: f64 = kani::any();
        let combined = Interval::combine_corners(p1, p2, p3, p4);
        if p1.is_nan() || p2.is_nan() || p3.is_nan() || p4.is_nan() {
            assert!(combined.lo.is_nan() && combined.hi.is_nan());
        } else {
            let p_min = p1.min(p2).min(p3).min(p4);
            let p_max = p1.max(p2).max(p3).max(p4);
            assert!(!combined.lo.is_nan() && !combined.hi.is_nan());
            assert!(combined.lo.to_bits() == p_min.next_down().to_bits());
            assert!(combined.hi.to_bits() == p_max.next_up().to_bits());
            assert!(combined.lo <= p1 && p1 <= combined.hi);
            assert!(combined.lo <= p2 && p2 <= combined.hi);
            assert!(combined.lo <= p3 && p3 <= combined.hi);
            assert!(combined.lo <= p4 && p4 <= combined.hi);

            // Check each endpoint independently (even when the opposite endpoint is ±inf).
            if p_min.is_finite() {
                assert!(combined.lo < p_min);
            }
            if p_max.is_finite() {
                assert!(p_max < combined.hi);
            }

            let prod: f64 = kani::any();
            if p_min <= prod && prod <= p_max {
                assert!(combined.lo <= prod && prod <= combined.hi);
            }
        }

        // 2a. Direct `Interval::mul` input-NaN guard across all 2^256 bit patterns.
        let nan_a = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        let nan_b = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        if nan_a.lo.is_nan() || nan_a.hi.is_nan() || nan_b.lo.is_nan() || nan_b.hi.is_nan() {
            let r = nan_a.mul(nan_b);
            assert!(r.lo.is_nan() && r.hi.is_nan());
        }

        // 2b. Direct `Interval::mul` corner-NaN regression witnesses covering all 4 corner
        // positions (p1..p4) producing `0.0 * ±inf` while the remaining corners are finite.
        let corner_nan_cases: [(Interval, Interval); 6] = [
            // p3, p4 = +inf * 0.0 = NaN (primary regression from cert.rs hardening fix)
            (
                Interval {
                    lo: 1.0,
                    hi: f64::INFINITY,
                },
                Interval::point(0.0),
            ),
            // p1 = -inf * 0.0 = NaN, others finite/inf
            (
                Interval {
                    lo: f64::NEG_INFINITY,
                    hi: -1.0,
                },
                Interval { lo: 0.0, hi: 2.0 },
            ),
            // p2 = -inf * 0.0 = NaN
            (
                Interval {
                    lo: f64::NEG_INFINITY,
                    hi: -1.0,
                },
                Interval { lo: -2.0, hi: 0.0 },
            ),
            // p3 = +inf * -0.0 = NaN
            (
                Interval {
                    lo: 1.0,
                    hi: f64::INFINITY,
                },
                Interval { lo: -0.0, hi: 2.0 },
            ),
            // p4 = +inf * 0.0 = NaN
            (
                Interval {
                    lo: 1.0,
                    hi: f64::INFINITY,
                },
                Interval { lo: -2.0, hi: 0.0 },
            ),
            // Symmetric: zero in first factor, inf in second factor
            (
                Interval { lo: 0.0, hi: 1.0 },
                Interval {
                    lo: 1.0,
                    hi: f64::INFINITY,
                },
            ),
        ];
        let mut idx = 0;
        while idx < corner_nan_cases.len() {
            let (lhs, rhs) = corner_nan_cases[idx];
            let r = lhs.mul(rhs);
            assert!(r.lo.is_nan() && r.hi.is_nan());
            idx += 1;
        }

        // 2c. Direct `Interval::mul` enclosure on finite sign-straddling, subnormal, and large intervals.
        let tiny = f64::from_bits(1);
        let finite_cases: [(Interval, Interval, f64, f64); 4] = [
            (
                Interval { lo: -2.5, hi: 3.25 },
                Interval { lo: -1.75, hi: 4.5 },
                -2.5,
                4.5,
            ),
            (
                Interval { lo: -tiny, hi: tiny },
                Interval { lo: -tiny, hi: tiny },
                tiny,
                -tiny,
            ),
            (
                Interval {
                    lo: -f64::MIN_POSITIVE,
                    hi: f64::MIN_POSITIVE,
                },
                Interval { lo: 0.5, hi: 1.5 },
                f64::MIN_POSITIVE,
                0.5,
            ),
            (
                Interval { lo: 1.0, hi: 1.0 + f64::EPSILON },
                Interval { lo: 1.0, hi: 1.0 + f64::EPSILON },
                1.0 + f64::EPSILON,
                1.0 + f64::EPSILON,
            ),
        ];
        let mut j = 0;
        while j < finite_cases.len() {
            let (lhs, rhs, x, y) = finite_cases[j];
            let r = lhs.mul(rhs);
            let xy = x * y;
            assert!(r.lo.is_finite() && r.hi.is_finite());
            assert!(r.lo <= xy && xy <= r.hi);
            j += 1;
        }
    }

    /// Verifies `Interval::sq` and `Interval::combine_sq` over all `2^128`
    /// IEEE-754 `f64` bit patterns:
    /// 1. Direct `Interval::sq` input-NaN guard across all `2^128` bit patterns.
    /// 2. Exhaustive bit-level proof on `Interval::combine_sq(lo, hi, sq_lo, sq_hi)`
    ///    across all `2^256` bit patterns where `sq_lo >= 0.0 && sq_hi >= 0.0`:
    ///    `0.0 <= res.lo`, `res.lo == 0.0` when `lo <= 0.0 && hi >= 0.0`,
    ///    `res.lo <= sq_lo, sq_hi <= res.hi`, strict upper 1-ULP margin when
    ///    finite, and full enclosure `0.0 <= res.lo <= sq <= res.hi` for every
    ///    `sq` in the monotone square range.
    /// 3. Direct `Interval::sq` verification on sign-straddling, negative, positive,
    ///    subnormal, zero, and infinite intervals.
    #[kani::proof]
    fn interval_sq_sound_and_nan() {
        // 1. Direct `Interval::sq` input-NaN guard across all 2^128 bit patterns.
        let a = Interval {
            lo: kani::any(),
            hi: kani::any(),
        };
        if a.lo.is_nan() || a.hi.is_nan() {
            let r = a.sq();
            assert!(r.lo.is_nan() && r.hi.is_nan());
            return;
        }

        // 2. Exhaustive bit-level proof on `Interval::combine_sq` for any non-negative squares.
        let sq_lo: f64 = kani::any();
        let sq_hi: f64 = kani::any();
        if sq_lo >= 0.0 && sq_hi >= 0.0 {
            let res = Interval::combine_sq(a.lo, a.hi, sq_lo, sq_hi);
            assert!(!res.lo.is_nan() && !res.hi.is_nan());
            assert!(0.0 <= res.lo);
            assert!(res.lo <= sq_lo && sq_lo <= res.hi);
            assert!(res.lo <= sq_hi && sq_hi <= res.hi);

            let straddles_zero = a.lo <= 0.0 && a.hi >= 0.0;
            let min_sq = if straddles_zero {
                0.0
            } else {
                sq_lo.min(sq_hi)
            };
            let max_sq = sq_lo.max(sq_hi);
            let expected_lo = if straddles_zero {
                0.0
            } else {
                min_sq.next_down().max(0.0)
            };
            // Exact clamped outward rounding on both endpoints, checked independently
            // (including when the opposite endpoint is +inf).
            assert!(res.lo.to_bits() == expected_lo.to_bits());
            assert!(res.hi.to_bits() == max_sq.next_up().to_bits());
            if straddles_zero {
                assert!(res.lo == 0.0);
            } else if min_sq.is_finite() && min_sq > 0.0 {
                assert!(res.lo < min_sq);
            }
            if max_sq.is_finite() {
                assert!(max_sq < res.hi);
            }

            let sq: f64 = kani::any();
            if min_sq <= sq && sq <= max_sq {
                assert!(0.0 <= res.lo && res.lo <= sq && sq <= res.hi);
            }
        }

        // 3. Direct `Interval::sq` verification on representative sign/subnormal/inf intervals.
        let tiny = f64::from_bits(1);
        let sq_cases: [(Interval, f64); 6] = [
            (Interval { lo: -3.5, hi: 2.0 }, -3.5),
            (Interval { lo: -3.5, hi: 2.0 }, 0.0),
            (Interval { lo: -4.0, hi: -1.5 }, -2.25),
            (Interval { lo: 1.5, hi: 4.0 }, 2.25),
            (Interval { lo: tiny, hi: tiny }, tiny),
            (Interval { lo: -tiny, hi: tiny }, 0.0),
        ];
        let mut k = 0;
        while k < sq_cases.len() {
            let (iv, x) = sq_cases[k];
            let r = iv.sq();
            let x2 = x * x;
            assert!(r.lo.is_finite() && r.hi.is_finite());
            assert!(0.0 <= r.lo && r.lo <= x2 && x2 <= r.hi);
            k += 1;
        }
        let inf_sq = Interval {
            lo: f64::NEG_INFINITY,
            hi: f64::INFINITY,
        }
        .sq();
        assert!(inf_sq.lo == 0.0 && inf_sq.hi == f64::INFINITY);
    }

    /// Exact bit-level Kani proof for 4-limb base-`2^32` unsigned integers
    /// (`[u32; 4]`) showing top-3-limb truncation satisfies
    /// `top_lo * 2^32 <= full <= (top_lo + has_dropped_nz) * 2^32` in `u128`
    /// across ALL `2^128` possible bit patterns (zero `kani::assume`).
    #[kani::proof]
    fn dyadic_trunc_3limb_bounds() {
        let limbs: [u32; 4] = kani::any();
        let (full, top_lo, has_dropped_nz) = dyadic_trunc_3limb(limbs);

        // Lower bound: top_lo * 2^32 <= full (never overflows u128 because top_lo < 2^96).
        let lb = top_lo << 32;
        assert!(lb <= full);

        // Exact remainder relation: full - top_lo * 2^32 == limbs[0] < 2^32.
        let rem = full - lb;
        assert_eq!(rem, u128::from(limbs[0]));
        assert!(rem < (1u128 << 32));

        // Upper bound: full <= (top_lo + has_dropped_nz) * 2^32 across all 2^128 bit patterns.
        // top_hi <= 2^96, so (top_hi * 2^32) fits in u128 except in the single carry-out case
        // top_lo == 2^96 - 1 && limbs[0] != 0, where the exact upper bound is 2^128 > u128::MAX >= full.
        let top_hi = top_lo + has_dropped_nz;
        match top_hi.checked_mul(1u128 << 32) {
            Some(ub) => {
                assert!(full <= ub);
            }
            None => {
                assert_eq!(top_hi, 1u128 << 96);
                assert!(limbs[0] != 0);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interval_basic_enclosure() {
        let a = Interval::new(-1.5, 2.25).unwrap();
        let b = Interval::new(-0.75, 3.5).unwrap();
        let s = a.add(b);
        assert!(s.lo <= -1.5 - 0.75 && 2.25 + 3.5 <= s.hi);
        let d = a.sub(b);
        assert!(d.lo <= -1.5 - 3.5 && 2.25 - (-0.75) <= d.hi);
        let m = a.mul(b);
        assert!(m.lo <= -1.5 * 3.5 && 2.25 * 3.5 <= m.hi);
        let q = a.sq();
        assert_eq!(q.lo, 0.0);
        assert!(2.25 * 2.25 <= q.hi);
    }

    #[test]
    fn interval_nan_propagation() {
        let inf_zero = Interval {
            lo: 1.0,
            hi: f64::INFINITY,
        }
        .mul(Interval::point(0.0));
        assert!(inf_zero.lo.is_nan() && inf_zero.hi.is_nan());

        let inf_add = Interval {
            lo: f64::INFINITY,
            hi: f64::INFINITY,
        }
        .add(Interval {
            lo: f64::NEG_INFINITY,
            hi: f64::NEG_INFINITY,
        });
        assert!(inf_add.lo.is_nan() && inf_add.hi.is_nan());

        let inf_sub = Interval {
            lo: f64::INFINITY,
            hi: f64::INFINITY,
        }
        .sub(Interval {
            lo: f64::INFINITY,
            hi: f64::INFINITY,
        });
        assert!(inf_sub.lo.is_nan() && inf_sub.hi.is_nan());

        let nan_a = Interval {
            lo: f64::NAN,
            hi: 1.0,
        };
        let one = Interval::point(1.0);
        assert!(nan_a.add(one).lo.is_nan() && nan_a.add(one).hi.is_nan());
        assert!(nan_a.sub(one).lo.is_nan() && nan_a.sub(one).hi.is_nan());
        assert!(nan_a.mul(one).lo.is_nan() && nan_a.mul(one).hi.is_nan());
        assert!(nan_a.sq().lo.is_nan() && nan_a.sq().hi.is_nan());
    }

    #[test]
    fn interval_subnormal_and_zero_edges() {
        let tiny = f64::from_bits(1);
        let z = Interval::point(0.0);
        let neg_z = Interval::point(-0.0);
        let s = z.add(neg_z);
        assert!(s.lo < 0.0 && 0.0 < s.hi);

        let q = Interval::new(tiny, tiny).unwrap().sq();
        assert_eq!(q.lo, 0.0);
        assert!(q.hi > 0.0);

        let q2 = Interval::new(-tiny, tiny).unwrap().sq();
        assert_eq!(q2.lo, 0.0);
        assert!(q2.hi > 0.0);
    }

    #[test]
    fn dyadic_trunc_edge_cases() {
        for limbs in [
            [0, 0, 0, 0],
            [1, 0, 0, 0],
            [u32::MAX, 0, 0, 0],
            [0, u32::MAX, u32::MAX, u32::MAX],
            [1, u32::MAX, u32::MAX, u32::MAX],
            [u32::MAX, u32::MAX, u32::MAX, u32::MAX],
        ] {
            let (full, top_lo, has_dropped_nz) = dyadic_trunc_3limb(limbs);
            assert!(top_lo << 32 <= full);
            let top_hi = top_lo + has_dropped_nz;
            match top_hi.checked_mul(1u128 << 32) {
                Some(ub) => assert!(full <= ub),
                None => assert_eq!(top_hi, 1u128 << 96),
            }
        }
    }
}
