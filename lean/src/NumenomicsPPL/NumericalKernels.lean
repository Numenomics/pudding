import NumenomicsPPL.FpRewrite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Verified Real Identities & Tail Bounds for Herbie-Audited FP64 Numerical Kernels

Proves the exact real-arithmetic equivalences, derivative identities, strict range
invariants, and quantitative asymptotic truncation bounds for every floating-point
stability rewrite adopted from the Herbie + 250-bit oracle FP64 kernel audit:

1. **Cauchit inverse link (`cauchit_inv`)**: exact negative-tail reciprocal rewrite
   `1/2 + arctan(x)/π = arctan(-1/x)/π` for `x < 0`, positive-tail complement
   `1 - (1/2 + arctan(x)/π) = arctan(1/x)/π` for `x > 0`, strict open range `(0, 1/2)`
   on `(-∞, 0)` and `(0, 1)` on `ℝ`, and matching derivative `1 / (π (1 + x²))`.
2. **Cauchy & Student-t large-`|z|` overflow-free rewrite**: exact identities
   `log(1 + z²/ν) = 2 log|z| - log ν + log(1 + (√ν / |z|)²)` for `z ≠ 0, ν > 0`
   (where forming `√ν / |z|` and `1 / |z|` before squaring avoids FP64 `z²` overflow
   for `|z| > 1.34e154`), the `z / √ν` scaled form `log(1 + (z / √ν)²) = log(1 + z²/ν)`,
   the Cauchy specialization `ν = 1`, and exact derivative agreement
   `(2 z / ν) / (1 + z² / ν) = (2 / z) / (1 + ν / z²)`.
3. **Kumaraswamy inverse CDF & log-PDF tail**: exact log-space / `logDiffExp` rewrite
   `(1 - (1 - u)^(1/b))^(1/a) = exp(logDiffExp 0 (log(1 - u) / b) / a)`
   with strict membership in `(0, 1)` for all `u ∈ (0, 1), a > 0, b > 0`, and
   `log(1 - y^a) = logDiffExp 0 (a log y)` for `y ∈ (0, 1), a > 0`.
4. **Logistic & log-space regime splits and asymptotic truncation bounds**:
   exact identities `log1pExp x = max x 0 + log1p(exp(-|x|))`,
   `log(sigmoid x) = -log1pExp(-x) = x - log1pExp x` with derivative `sigmoid(-x)`,
   `log(exp a + exp b) = max a b + log1pExp(-|a - b|)`, and both Mächler branches of
   `logDiffExp a b`; plus exact quantitative truncation bounds for the asymptotic
   branches of `log_softplus(x) = log(log1pExp x)`:
   `log(1 - exp x / 2) ≤ log(log1pExp x) - x < 0` for `exp x < 2` (justifying the
   `x < -37` branch `x`) and `0 < log(log1pExp x) - log x ≤ exp(-x) / x` for `x > 0`
   (justifying the `x > 37` branch `log x`).

As in `NumenomicsPPL.FpRewrite` and `NumenomicsPPL.BijectorStability`, all theorems are
over `ℝ`; IEEE-754 rounding and subnormal flush thresholds are audited numerically.
-/

noncomputable section

namespace NumenomicsPPL

/-! ## 1. Cauchit inverse link (`cauchit_inv`) -/

/-- Inverse Cauchy link `1/2 + arctan(x) / π`. -/
def cauchitInv (x : ℝ) : ℝ := 1 / 2 + Real.arctan x / Real.pi

/-- Reciprocal arctangent identity on `(0, ∞)`: `arctan(x) + arctan(1/x) = π/2`. -/
theorem arctan_add_arctan_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan (1 / x) = Real.pi / 2 := by
  have h0 : 0 < Real.arctan x := Real.arctan_pos.mpr hx
  have hlt : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hmem_lo : -(Real.pi / 2) < Real.pi / 2 - Real.arctan x := by linarith [Real.pi_pos]
  have hmem_hi : Real.pi / 2 - Real.arctan x < Real.pi / 2 := by linarith
  have htan : Real.tan (Real.pi / 2 - Real.arctan x) = 1 / x := by
    rw [Real.tan_pi_div_two_sub, Real.tan_arctan, one_div]
  have hrec : Real.arctan (1 / x) = Real.pi / 2 - Real.arctan x := by
    rw [← htan, Real.arctan_tan hmem_lo hmem_hi]
  linarith

/-- Reciprocal arctangent identity on `(-∞, 0)`: `arctan(x) + arctan(1/x) = -π/2`. -/
theorem arctan_add_arctan_inv_of_neg {x : ℝ} (hx : x < 0) :
    Real.arctan x + Real.arctan (1 / x) = -(Real.pi / 2) := by
  have h := arctan_add_arctan_inv_of_pos (neg_pos.mpr hx)
  rw [Real.arctan_neg, show (1 : ℝ) / (-x) = -(1 / x) by ring, Real.arctan_neg] at h
  linarith

/-- Negative-tail cancellation-free rewrite for `cauchit_inv`:
for `x < 0`, `1/2 + arctan(x)/π = arctan(-1/x)/π`. -/
theorem cauchitInv_neg_tail {x : ℝ} (hx : x < 0) :
    cauchitInv x = Real.arctan (-1 / x) / Real.pi := by
  have h := arctan_add_arctan_inv_of_neg hx
  have hneg : Real.arctan (-1 / x) = -Real.arctan (1 / x) := by
    rw [show (-1 : ℝ) / x = -(1 / x) by ring, Real.arctan_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [cauchitInv, hneg]
  field_simp [hpi]
  linarith

/-- Strict range `(0, 1/2)` of `cauchit_inv` on `(-∞, 0)`. -/
theorem cauchitInv_neg_mem_Ioo {x : ℝ} (hx : x < 0) :
    0 < cauchitInv x ∧ cauchitInv x < 1 / 2 := by
  rw [cauchitInv_neg_tail hx]
  have harg : 0 < -1 / x := div_pos_of_neg_of_neg (by norm_num) hx
  have hpos : 0 < Real.arctan (-1 / x) := Real.arctan_pos.mpr harg
  have hlt : Real.arctan (-1 / x) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  refine ⟨div_pos hpos Real.pi_pos, ?_⟩
  rw [div_lt_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Strict range `(0, 1)` of `cauchit_inv` on all of `ℝ`. -/
theorem cauchitInv_mem_Ioo (x : ℝ) : 0 < cauchitInv x ∧ cauchitInv x < 1 := by
  have hlo : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have hhi : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold cauchitInv
  constructor
  · have : -(1 / 2 : ℝ) < Real.arctan x / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    linarith
  · have : Real.arctan x / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    linarith

/-- Positive-tail complementary identity for `cauchit_inv`:
for `x > 0`, `1 - (1/2 + arctan(x)/π) = arctan(1/x)/π`. -/
theorem cauchitInv_pos_complement {x : ℝ} (hx : 0 < x) :
    1 - cauchitInv x = Real.arctan (1 / x) / Real.pi := by
  have h := arctan_add_arctan_inv_of_pos hx
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [cauchitInv]
  field_simp [hpi]
  linarith

/-- Exact derivative of `cauchitInv` on all of `ℝ`. -/
theorem hasDerivAt_cauchitInv (x : ℝ) :
    HasDerivAt cauchitInv (1 / (Real.pi * (1 + x ^ 2))) x := by
  have h1 : HasDerivAt (fun t => Real.arctan t / Real.pi) (1 / (1 + x ^ 2) / Real.pi) x :=
    (Real.hasDerivAt_arctan x).div_const Real.pi
  have h2 : HasDerivAt (fun t => 1 / 2 + Real.arctan t / Real.pi) (1 / (1 + x ^ 2) / Real.pi) x :=
    h1.const_add (1 / 2 : ℝ)
  have heq : (1 / (1 + x ^ 2) / Real.pi) = 1 / (Real.pi * (1 + x ^ 2)) := by
    rw [div_div, mul_comm]
  rw [heq] at h2
  exact h2

/-- The negative-tail rewrite `arctan(-1/x)/π` has the exact same derivative for `x < 0`. -/
theorem hasDerivAt_cauchitInv_neg_tail {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun t => Real.arctan (-1 / t) / Real.pi) (1 / (Real.pi * (1 + x ^ 2))) x := by
  have hxne : x ≠ 0 := hx.ne
  have hinv : HasDerivAt (fun t => (-1 : ℝ) / t) (1 / x ^ 2) x := by
    have h := (hasDerivAt_inv hxne).const_mul (-1 : ℝ)
    convert h using 1
    · funext t; ring
    · field_simp [hxne]
  have hatan : HasDerivAt (fun t => Real.arctan (-1 / t))
      (1 / (1 + (-1 / x) ^ 2) * (1 / x ^ 2)) x :=
    (Real.hasDerivAt_arctan (-1 / x)).comp x hinv
  have hdiv := hatan.div_const Real.pi
  convert hdiv using 1
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have hpos2 : (1 : ℝ) + (-1 / x) ^ 2 ≠ 0 := by positivity
  field_simp [hxne, hpos, hpos2]
  ring

/-! ## 2. Cauchy & Student-t large-`|z|` overflow-free rewrite -/

/-- Exact scaling equivalence `log(1 + (z / √ν)²) = log(1 + z² / ν)` for `ν > 0`. -/
theorem studentT_log1p_sqrt_ratio {z ν : ℝ} (hν : 0 < ν) :
    Real.log (1 + (z / Real.sqrt ν) ^ 2) = Real.log (1 + z ^ 2 / ν) := by
  rw [div_pow, Real.sq_sqrt hν.le]

/-- Algebraic large-`|z|` identity for Student-t log-density:
for `z ≠ 0` and `ν > 0`, `log(1 + z²/ν) = 2 log|z| - log ν + log(1 + ν/z²)`.
See `studentT_log1p_large_z_sqrt` for the `(√ν / |z|)²` form that avoids FP64 `z²` overflow
for `|z| > 1.34e154`. -/
theorem studentT_log1p_large_z {z ν : ℝ} (hz : z ≠ 0) (hν : 0 < ν) :
    Real.log (1 + z ^ 2 / ν) =
      2 * Real.log |z| - Real.log ν + Real.log (1 + ν / z ^ 2) := by
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hfact : 1 + z ^ 2 / ν = (z ^ 2 / ν) * (1 + ν / z ^ 2) := by
    field_simp [hz2.ne', hν.ne']
    ring
  rw [hfact, Real.log_mul (div_pos hz2 hν).ne' (by positivity),
    Real.log_div hz2.ne' hν.ne', ← sq_abs z, Real.log_pow]
  norm_num

/-- Overflow-free square-root-ratio form used in `CompiledDensity` and `RefInterpreter`:
`log(1 + z²/ν) = 2 log|z| - log ν + log(1 + (√ν / |z|)²)`, forming `√ν / |z|` before squaring
so `|z| > 1.34e154` never overflows `z²` in FP64. -/
theorem studentT_log1p_large_z_sqrt {z ν : ℝ} (hz : z ≠ 0) (hν : 0 < ν) :
    Real.log (1 + z ^ 2 / ν) =
      2 * Real.log |z| - Real.log ν + Real.log (1 + (Real.sqrt ν / |z|) ^ 2) := by
  rw [div_pow, Real.sq_sqrt hν.le, sq_abs]
  exact studentT_log1p_large_z hz hν

/-- Algebraic large-`|z|` identity for Cauchy log-density (`ν = 1`):
for `z ≠ 0`, `log(1 + z²) = 2 log|z| + log(1 + 1/z²)`.
See `cauchy_log1p_large_z_recip` for the `(1 / |z|)²` form that avoids FP64 `z²` overflow
for `|z| > 1.34e154`. -/
theorem cauchy_log1p_large_z {z : ℝ} (hz : z ≠ 0) :
    Real.log (1 + z ^ 2) = 2 * Real.log |z| + Real.log (1 + 1 / z ^ 2) := by
  simpa [Real.log_one] using studentT_log1p_large_z hz one_pos

/-- Overflow-free reciprocal-square form for Cauchy:
for `z ≠ 0`, `log(1 + z²) = 2 log|z| + log(1 + (1 / |z|)²)`, forming `1 / |z|` before squaring
so `|z| > 1.34e154` never overflows `z²` in FP64. -/
theorem cauchy_log1p_large_z_recip {z : ℝ} (hz : z ≠ 0) :
    Real.log (1 + z ^ 2) = 2 * Real.log |z| + Real.log (1 + (1 / |z|) ^ 2) := by
  rw [div_pow, one_pow, sq_abs]
  exact cauchy_log1p_large_z hz

/-- Algebraic derivative equivalence for Student-t:
`(2 z / ν) / (1 + z² / ν) = (2 / z) / (1 + ν / z²)` for `z ≠ 0, ν > 0`. -/
theorem studentT_log1p_deriv_eq {z ν : ℝ} (hz : z ≠ 0) (hν : 0 < ν) :
    (2 * z / ν) / (1 + z ^ 2 / ν) = (2 / z) / (1 + ν / z ^ 2) := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hd1 : (1 : ℝ) + z ^ 2 / ν ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + ν / z ^ 2 ≠ 0 := by positivity
  field_simp [hz, hz2, hν.ne', hd1, hd2]
  ring

/-- Algebraic derivative equivalence for Cauchy (`ν = 1`):
`(2 z) / (1 + z²) = (2 / z) / (1 + 1 / z²)` for `z ≠ 0`. -/
theorem cauchy_log1p_deriv_eq {z : ℝ} (hz : z ≠ 0) :
    (2 * z) / (1 + z ^ 2) = (2 / z) / (1 + 1 / z ^ 2) := by
  simpa using studentT_log1p_deriv_eq hz one_pos

/-- Exact derivative of the standard form `z ↦ log(1 + z² / ν)` for `ν > 0`. -/
theorem hasDerivAt_studentT_log1p {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    HasDerivAt (fun t => Real.log (1 + t ^ 2 / ν)) ((2 * z / ν) / (1 + z ^ 2 / ν)) z := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / ν) (2 * z / ν) z :=
    (hsq.div_const ν).const_add 1
  have hpos : (1 : ℝ) + z ^ 2 / ν ≠ 0 := by positivity
  exact hinner.log hpos

/-- Exact derivative of the large-`|z|` algebraic rewrite `z ↦ 2 log|z| - log ν + log(1 + ν / z²)`
for `z ≠ 0, ν > 0`, matching `(2 / z) / (1 + ν / z²)`. (By `studentT_log1p_large_z_sqrt`, the
runtime evaluates `ν / z²` as `(√ν / |z|)²` to avoid `z²` overflow in FP64.) -/
theorem hasDerivAt_studentT_log1p_large {ν : ℝ} (hν : 0 < ν) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t => 2 * Real.log |t| - Real.log ν + Real.log (1 + ν / t ^ 2))
      ((2 / z) / (1 + ν / z ^ 2)) z := by
  have hlogabs : HasDerivAt (fun t : ℝ => Real.log |t|) z⁻¹ z := by
    have h := Real.hasDerivAt_log hz
    have heq : (fun t : ℝ => Real.log |t|) = Real.log := funext Real.log_abs
    rw [heq]
    exact h
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.log |t| - Real.log ν) (2 * z⁻¹) z :=
    (hlogabs.const_mul 2).sub_const (Real.log ν)
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hdiv : HasDerivAt (fun t : ℝ => ν / t ^ 2) (-(ν * (2 * z)) / (z ^ 2) ^ 2) z := by
    have h := (hsq.inv hz2).const_mul ν
    convert h using 1
    · funext t; simp [div_eq_mul_inv]
    · field_simp [hz, hz2]
  have hinner : HasDerivAt (fun t : ℝ => 1 + ν / t ^ 2) (-(ν * (2 * z)) / (z ^ 2) ^ 2) z :=
    hdiv.const_add 1
  have hpos : (1 : ℝ) + ν / z ^ 2 ≠ 0 := by positivity
  have h2 := hinner.log hpos
  convert h1.add h2 using 1
  field_simp [hz, hz2, hpos]
  ring

/-! ## 3. Kumaraswamy inverse CDF & log-PDF tail -/

/-- For `u ∈ (0, 1)` and `b > 0`, `log(1 - u) / b < 0`. -/
theorem kumaraswamy_log_arg_neg {u b : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hb : 0 < b) :
    Real.log (1 - u) / b < 0 :=
  div_neg_of_neg_of_pos (Real.log_neg (sub_pos.mpr hu1) (by linarith)) hb

/-- Log-space equivalence for the Kumaraswamy inverse CDF:
for `u ∈ (0, 1), a > 0, b > 0`,
`(1 - (1 - u)^(1/b))^(1/a) = exp((1/a) * log(1 - exp((1/b) * log(1 - u))))`. -/
theorem kumaraswamy_icdf_log_space {u a b : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (_ha : 0 < a) (hb : 0 < b) :
    (1 - (1 - u) ^ (1 / b)) ^ (1 / a) =
      Real.exp ((1 / a) * Real.log (1 - Real.exp ((1 / b) * Real.log (1 - u)))) := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hpow : (1 - u) ^ (1 / b) = Real.exp ((1 / b) * Real.log (1 - u)) := by
    rw [Real.rpow_def_of_pos h1mu, mul_comm]
  have hlt1 : Real.exp ((1 / b) * Real.log (1 - u)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hb) (Real.log_neg h1mu (by linarith))
  have hinner : 0 < 1 - (1 - u) ^ (1 / b) := by linarith
  rw [Real.rpow_def_of_pos hinner, hpow, mul_comm]

/-- Strict open-interval invariant: in exact real arithmetic, the Kumaraswamy inverse CDF
always maps `(0, 1)` strictly inside `(0, 1)`. -/
theorem kumaraswamy_icdf_mem_Ioo {u a b : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - (1 - u) ^ (1 / b)) ^ (1 / a) ∧ (1 - (1 - u) ^ (1 / b)) ^ (1 / a) < 1 := by
  rw [kumaraswamy_icdf_log_space hu0 hu1 ha hb]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hexp_pos : 0 < Real.exp ((1 / b) * Real.log (1 - u)) := Real.exp_pos _
  have hexp_lt1 : Real.exp ((1 / b) * Real.log (1 - u)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hb) (Real.log_neg h1mu (by linarith))
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr ha) (Real.log_neg (by linarith) (by linarith))

/-- Equivalence of the Kumaraswamy inverse CDF with the Mächler `logDiffExp 0` kernel
used in `dist_sample.rs`. -/
theorem kumaraswamy_icdf_logDiffExp {u a b : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (ha : 0 < a) (hb : 0 < b) :
    (1 - (1 - u) ^ (1 / b)) ^ (1 / a) =
      Real.exp (logDiffExp 0 (Real.log (1 - u) / b) / a) := by
  rw [kumaraswamy_icdf_log_space hu0 hu1 ha hb, logDiffExp, Real.exp_zero]
  congr 1
  ring_nf

/-- Equivalence of the Kumaraswamy log-PDF tail `log(1 - y^a)` with `logDiffExp 0 (a log y)`,
matching `RefInterpreter` and `CompiledDensity` across both Mächler branches. -/
theorem kumaraswamy_lpdf_tail_eq_logDiffExp {y a : ℝ}
    (hy0 : 0 < y) (_hy1 : y < 1) (_ha : 0 < a) :
    Real.log (1 - y ^ a) = logDiffExp 0 (a * Real.log y) := by
  rw [logDiffExp, Real.exp_zero, Real.rpow_def_of_pos hy0, mul_comm]

theorem kumaraswamy_lpdf_tail_branches {y a : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (ha : 0 < a) :
    Real.log (1 - y ^ a) = Real.log (-expm1 (a * Real.log y)) ∧
    Real.log (1 - y ^ a) = log1p (-Real.exp (a * Real.log y)) := by
  have hd : a * Real.log y < 0 := mul_neg_of_pos_of_neg ha (Real.log_neg hy0 hy1)
  rw [kumaraswamy_lpdf_tail_eq_logDiffExp hy0 hy1 ha]
  constructor
  · rw [logDiffExp]
    simpa only [zero_add, sub_zero] using fp_log_diff_exp_stable hd
  · simpa only [zero_add, sub_zero] using fp_log_diff_exp_log1p hd

/-! ## 4. Logistic, `log_sigmoid`, `log_softplus`, and log-space regime splits -/

/-- Exact positive-branch shift identity for `softplus`:
`log(1 + exp x) = x + log(1 + exp(-x))`. -/
theorem softplus_shift_identity (x : ℝ) :
    Real.log (1 + Real.exp x) = x + Real.log (1 + Real.exp (-x)) := by
  simpa [log1pExp, log1p, add_comm] using fp_log_add_exp_shift x 0

/-- Unified overflow-free regime split used by `special::softplus_and_sigmoid`:
`log1pExp x = max x 0 + log1p(exp(-|x|))`. -/
theorem softplus_max_abs_split (x : ℝ) :
    log1pExp x = max x 0 + log1p (Real.exp (-|x|)) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]
    exact softplus_shift_identity x
  · push Not at hx
    rw [max_eq_right hx.le, abs_of_neg hx, neg_neg, zero_add]
    rfl

/-- Exact equivalence between the cancellation-free form `-log1pExp(-x)` and the naive
subtraction `x - log1pExp x`, justifying the `UnOp::LogSigmoid` IR rewrite in `program.rs`. -/
theorem log_sigmoid_eq_sub_softplus (x : ℝ) :
    -log1pExp (-x) = x - log1pExp x := by
  have h := softplus_shift_identity x
  change Real.log (1 + Real.exp x) = x + log1pExp (-x) at h
  change -log1pExp (-x) = x - Real.log (1 + Real.exp x)
  linarith

/-- Exact derivative of `-log1pExp(-x)` is `sigmoid(-x)`, avoiding `1 - sigmoid(x)` cancellation. -/
theorem hasDerivAt_log_sigmoid (x : ℝ) :
    HasDerivAt (fun t => -log1pExp (-t)) (sigmoid (-x)) x := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h1 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-x)) x :=
    hexp.const_add 1
  have hpos : (1 : ℝ) + Real.exp (-x) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => log1pExp (-t)) (-Real.exp (-x) / (1 + Real.exp (-x))) x :=
    h1.log hpos
  convert hlog.neg using 1
  unfold sigmoid
  rw [neg_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [Real.exp_neg]
  field_simp [he]
  ring

/-- Exact decomposition of `log(log1pExp x)`:
`log(log1pExp x) = x + log(log1p(exp x) / exp x)`.
Combined with `log_softplus_neg_tail_bound`, this quantifies the truncation error of the
asymptotic branch `x` for `x < -37`. -/
theorem log_softplus_asymp_split (x : ℝ) :
    Real.log (log1pExp x) = x + Real.log (log1p (Real.exp x) / Real.exp x) := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have hsp : 0 < log1p (Real.exp x) := Real.log_pos (by linarith)
  rw [log1pExp, Real.log_div hsp.ne' he.ne', Real.log_exp]
  ring

/-- The asymptotic correction ratio `log(1 + exp x) / exp x` lies strictly in `(0, 1)` on all of `ℝ`. -/
theorem log_softplus_ratio_mem_Ioo (x : ℝ) :
    0 < log1p (Real.exp x) / Real.exp x ∧ log1p (Real.exp x) / Real.exp x < 1 := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have hsp : 0 < log1p (Real.exp x) := Real.log_pos (by linarith)
  refine ⟨div_pos hsp he, ?_⟩
  rw [div_lt_one he, log1p]
  have hlt := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Real.exp x)
    (by linarith : (1 : ℝ) + Real.exp x ≠ 1)
  linarith

/-- Second-order lower bound `t - t² / 2 ≤ log(1 + t)` for all `t ≥ 0`. -/
theorem log_one_add_ge_sub_half_sq {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u) - (u - u ^ 2 / 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt f (u ^ 2 / (1 + u)) u := by
    intro u hu
    have hpos : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log hpos
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2) (1 - u) u := by
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1
        ring
      exact (hasDerivAt_id u).sub hsq
    convert hlog.sub hpoly using 1
    field_simp [hpos]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu)
      rw [(hderiv u hu0).deriv]
      positivity
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, add_zero, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero] at h0
  linarith

/-- Quantitative lower bound on the `log_softplus` correction ratio:
`1 - exp x / 2 ≤ log(1 + exp x) / exp x` for all `x ∈ ℝ`. -/
theorem log_softplus_ratio_lower_bound (x : ℝ) :
    1 - Real.exp x / 2 ≤ log1p (Real.exp x) / Real.exp x := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have h := log_one_add_ge_sub_half_sq he.le
  rw [le_div_iff₀ he, log1p]
  nlinarith

/-- Quantitative negative-tail truncation bound for `log_softplus(x)`:
whenever `exp x < 2` (in particular for all `x ≤ 0`),
`log(1 - exp x / 2) ≤ log(log1pExp x) - x < 0`.
At `x < -37`, `exp x / 2 < 4.3e-17`, justifying returning `x` in FP64. -/
theorem log_softplus_neg_tail_bound {x : ℝ} (hx : Real.exp x < 2) :
    Real.log (1 - Real.exp x / 2) ≤ Real.log (log1pExp x) - x ∧
      Real.log (log1pExp x) - x < 0 := by
  have hsplit := log_softplus_asymp_split x
  have hratio_mem := log_softplus_ratio_mem_Ioo x
  have hratio_lb := log_softplus_ratio_lower_bound x
  have h1m : 0 < 1 - Real.exp x / 2 := by linarith
  have hdiff : Real.log (log1pExp x) - x = Real.log (log1p (Real.exp x) / Real.exp x) := by
    linarith
  rw [hdiff]
  exact ⟨Real.log_le_log h1m hratio_lb, Real.log_neg hratio_mem.1 hratio_mem.2⟩

/-- Quantitative positive-tail truncation bound for `log_softplus(x)`:
for all `x > 0`, `0 < log(log1pExp x) - log x ≤ exp(-x) / x`.
At `x > 37`, `exp(-x) / x < 2.3e-18`, justifying returning `log x` in FP64. -/
theorem log_softplus_pos_tail_bound {x : ℝ} (hx : 0 < x) :
    0 < Real.log (log1pExp x) - Real.log x ∧
      Real.log (log1pExp x) - Real.log x ≤ Real.exp (-x) / x := by
  have hsp_eq : log1pExp x = x + log1p (Real.exp (-x)) := softplus_shift_identity x
  have htail_pos : 0 < log1p (Real.exp (-x)) := Real.log_pos (by linarith [Real.exp_pos (-x)])
  have hsp_gt : x < log1pExp x := by linarith
  have hsp_pos : 0 < log1pExp x := by linarith
  constructor
  · linarith [Real.log_lt_log hx hsp_gt]
  · have hdiv : log1pExp x / x = 1 + log1p (Real.exp (-x)) / x := by
      rw [hsp_eq, add_div, div_self hx.ne']
    rw [← Real.log_div hsp_pos.ne' hx.ne', hdiv]
    have hlog1 : Real.log (1 + log1p (Real.exp (-x)) / x) ≤ log1p (Real.exp (-x)) / x := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + log1p (Real.exp (-x)) / x)
      linarith
    have hlog2 : log1p (Real.exp (-x)) ≤ Real.exp (-x) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-x))
      rw [log1p]
      linarith
    exact hlog1.trans (div_le_div_of_nonneg_right hlog2 hx.le)

/-- Symmetric `max` / `abs` form of `log_add_exp`:
`log(exp a + exp b) = max a b + log1pExp(-|a - b|)`. -/
theorem log_add_exp_max_abs (a b : ℝ) :
    Real.log (Real.exp a + Real.exp b) = max a b + log1pExp (-|a - b|) := by
  by_cases h : b ≤ a
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa [neg_sub] using fp_log_add_exp_shift a b
  · push Not at h
    rw [max_eq_right h.le, abs_of_neg (sub_neg.mpr h), neg_neg, add_comm (Real.exp a)]
    simpa [sub_eq_add_neg] using fp_log_add_exp_shift b a

/-- Both Mächler branches of `log_diff_exp` agree identically with `log(exp a - exp b)` for `b < a`. -/
theorem log_diff_exp_both_branches {a b : ℝ} (h : b < a) :
    logDiffExp a b = a + Real.log (-expm1 (b - a)) ∧
    logDiffExp a b = a + log1p (-Real.exp (b - a)) :=
  ⟨fp_log_diff_exp_stable h, fp_log_diff_exp_log1p h⟩

end NumenomicsPPL
