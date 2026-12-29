import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Bridge Log-Evidence Bounds, Tilted Gaussian Moments, and Gamma Ratio Shifts

Adapted from `constantterm/gln` at commit `9924a353b78b2920c20fdf585ae0e302d6206451`
(Apache License, Version 2.0). Modified and reorganized into a self-contained `Cascade`
module with uncentered `log Z` shift bounds, real-valued tilted Gaussian and Student-t
Gamma ratio corollaries, and concrete non-vacuity witnesses.

Upstream sources ported and extended:
- `AutomorphicForms/EigenvalueOneQuarter/ExactProducts/Model/LaplaceExpansion.lean`
  (ported: `abs_exp_sub_one_sub_le`, `one_add_sq_sq_le`, `exists_integral_exp_sub_one_mul_le`;
  new Cascade results derived from them: `abs_exp_sub_one_sub_le_posPart`,
  `one_add_le_exp_le_quadratic_posPart`, `centered_log_evidence`, `shifted_log_evidence`,
  and `shifted_log_evidence_abs_err`)
- `ForMathlib/Analysis/Fourier/MellinExp.lean`
  (log-scale positive-support change of variables `x = exp y`)
- `ForMathlib/Analysis/SpecialFunctions/GaussianMoments.lean`
  (parametric differentiation under exponential tilting, multivariate tilted Gaussian
  integrability, exact tilted Gaussian integral and first moment)
- `ArtinConjecture/SolubleLayers/AutomorphicForms/RankinSelberg/GammaShift.lean`
  (uniform Stirling-type Gamma shift bounds, specialized to real Gamma shifts and
  Student-t normalizing constant ratios)

## Main Results

1. **Elementary exponential remainder & log-scale change of variables:**
   - `abs_exp_sub_one_sub_le` & `abs_exp_sub_one_sub_le_posPart`:
     `|exp u - 1 - u| ≤ u^2 * exp (max u 0)`.
   - `one_add_le_exp_le_quadratic_posPart`:
     `1 + r ≤ exp r ≤ 1 + r + r^2 * exp (max r 0)`.
   - `integrableOn_Ioi_iff_integrable_exp_smul` & `integral_Ioi_eq_integral_exp_smul`:
     log-scale positive-support transform `x = exp y` on `(0, ∞)`.

2. **One-sided `log Z` / bridge evidence bounds:**
   - `centered_log_evidence`: for any probability measure `μ` and centered residual `r`
     (`∫ r ∂μ = 0`) with integrable one-sided exponential second moment,
     `0 ≤ log (∫ exp r ∂μ) ≤ ∫ r^2 * exp (max r 0) ∂μ`.
   - `shifted_log_evidence` & `shifted_log_evidence_abs_err`: for arbitrary `μ`-integrable `r`
     with mean `m = ∫ r ∂μ` and integrable one-sided exponential second moment,
     `m ≤ log (∫ exp r ∂μ) ≤ m + ∫ (r - m)^2 * exp (max (r - m) 0) ∂μ`.

3. **Small-tilt quadratic upper bound:**
   - `exists_integral_exp_sub_one_mul_le`: uniform `O(ε^2)` upper bound for exponential tilting
     of exponentially-tailed integrands.

4. **Tilted Gaussian integral & moment identities:**
   - `hasDerivAt_integral_mul_pow_mul_cexp`, `integral_mul_pow_mul_cexp_eq`,
     `integrable_exp_neg_mul_sq_norm_add_mul_norm`, `integral_gaussian_mul_cexp`,
     `integral_gaussian_mul_self_mul_cexp`, plus real-valued proposal corollaries
     `integral_real_gaussian_mul_exp` and `integral_real_gaussian_mul_self_mul_exp`.

5. **Uniform Gamma ratio shifts & Student-t normalizing ratio:**
   - `stirling_norm_gamma_add_bounds`, `real_gamma_shift_bounds`, and
     `studentT_gamma_ratio_bounds`.

6. **Concrete non-vacuity witnesses:**
   - `witness_rademacher_centered_and_shifted_log_evidence` (two-point ±1/2 Rademacher
     residual proving all integrability and positivity hypotheses are jointly satisfiable,
     including strict Jensen gap `0 < log Z`).
   - `witness_tilted_gaussian_and_studentT_gamma` (concrete tilted Gaussian and Student-t
     Gamma ratio witness).
-/

noncomputable section

namespace Cascade.Transforms.OneSidedBridgeEvidence

open MeasureTheory Filter Topology Finset
open scoped Nat Real ENNReal

/-! ## Part 1: Elementary Exponential Remainder & Log-Scale Change of Variables -/

/-- Two-sided quadratic-exponential Taylor remainder for `exp u` around `0`. -/
theorem abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have lower := Real.add_one_le_exp u
  have upper : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  rw [abs_of_nonneg (by linarith)]
  rcases le_total 0 u with pos | neg
  · rw [abs_of_nonneg pos]
    nlinarith [mul_le_mul_of_nonneg_left upper pos]
  · have one : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg u),
      mul_le_mul_of_nonneg_left lower (neg_nonneg.2 neg)]

/-- One-sided exponential Taylor remainder: the negative half-line only requires a
second-moment factor `u^2`, since `exp (max u 0) = 1` for `u ≤ 0`. -/
theorem abs_exp_sub_one_sub_le_posPart (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp (max u 0) := by
  rcases le_total 0 u with h | h
  · simpa only [max_eq_left h, abs_of_nonneg h] using abs_exp_sub_one_sub_le u
  have lower := Real.add_one_le_exp u
  have upper : Real.exp u - 1 ≤ u * Real.exp u := by
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith
  rw [max_eq_right h, Real.exp_zero, mul_one, abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonpos_left lower h]

/-- Pointwise two-sided envelope `1 + r ≤ exp r ≤ 1 + r + r^2 * exp (max r 0)`. -/
theorem one_add_le_exp_le_quadratic_posPart (r : ℝ) :
    1 + r ≤ Real.exp r ∧ Real.exp r ≤ 1 + r + r ^ 2 * Real.exp (max r 0) := by
  have hlo : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hrem := (le_abs_self (Real.exp r - 1 - r)).trans (abs_exp_sub_one_sub_le_posPart r)
  exact ⟨hlo, by linarith⟩

/-- Log-scale integrability equivalence on `(0, ∞)` under the substitution `x = exp y`. -/
theorem integrableOn_Ioi_iff_integrable_exp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    IntegrableOn g (Set.Ioi 0) ↔ Integrable (fun y => Real.exp y • g (Real.exp y)) := by
  rw [← Real.range_exp, ← Set.image_univ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    integrableOn_univ]
  simp only [Real.abs_exp]

/-- Log-scale change of variables on `(0, ∞)` under `x = exp y`. -/
theorem integral_Ioi_eq_integral_exp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x in Set.Ioi 0, g x = ∫ y, Real.exp y • g (Real.exp y) := by
  rw [← Real.range_exp, ← Set.image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  simp only [Real.abs_exp]

/-! ## Part 2: Centered and Shifted One-Sided `log Z` / Bridge Evidence Bounds -/

/-- For a centered log-density residual `r` (`∫ r ∂μ = 0`) under a probability measure `μ`
with integrable one-sided exponential second moment, the log-normalizer correction
`log (∫ exp r ∂μ)` is nonnegative and bounded above by `∫ r^2 * exp (max r 0) ∂μ`. -/
theorem centered_log_evidence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {r : X → ℝ}
    (hr : Integrable r μ) (hc : ∫ x, r x ∂μ = 0)
    (ht : Integrable (fun x => r x ^ 2 * Real.exp (max (r x) 0)) μ) :
    Integrable (fun x => Real.exp (r x)) μ ∧
    0 ≤ Real.log (∫ x, Real.exp (r x) ∂μ) ∧
    Real.log (∫ x, Real.exp (r x) ∂μ) ≤ ∫ x, r x ^ 2 * Real.exp (max (r x) 0) ∂μ := by
  let e (x : X) := Real.exp (r x) - 1 - r x
  have he : Integrable e μ := ht.mono'
    (((Real.continuous_exp.comp_aestronglyMeasurable hr.aestronglyMeasurable).sub
      aestronglyMeasurable_const).sub hr.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_exp_sub_one_sub_le_posPart (r x))
  have exp_eq : (fun x => Real.exp (r x)) = fun x => e x + r x + 1 := by
    funext x
    dsimp [e]
    ring
  have int : Integrable (fun x => Real.exp (r x)) μ := by
    rw [exp_eq]
    exact (he.add hr).add (integrable_const 1)
  have eq : ∫ x, Real.exp (r x) ∂μ = (∫ x, e x ∂μ) + 1 := by
    rw [exp_eq,
      integral_add (show Integrable (fun x => e x + r x) μ from he.add hr) (integrable_const 1),
      integral_add he hr, hc]
    simp
  have hlo : 0 ≤ ∫ x, e x ∂μ := integral_nonneg fun x => by
    dsimp [e]
    linarith [Real.add_one_le_exp (r x)]
  have hhi := integral_mono he ht (fun x =>
    (le_abs_self (e x)).trans (abs_exp_sub_one_sub_le_posPart (r x)))
  refine ⟨int, ?_⟩
  rw [eq]
  exact ⟨Real.log_nonneg (by linarith),
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩

/-- General (uncentered) shift corollary for Laplace-bridge and importance-sampling `log Z`
error bounds: for arbitrary `μ`-integrable `r` with mean `m = ∫ r ∂μ` and integrable
one-sided exponential second moment,
`m ≤ log (∫ exp r ∂μ) ≤ m + ∫ (r - m)^2 * exp (max (r - m) 0) ∂μ`. -/
theorem shifted_log_evidence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {r : X → ℝ}
    (hr : Integrable r μ)
    (ht : Integrable (fun x => (r x - ∫ y, r y ∂μ) ^ 2 *
      Real.exp (max (r x - ∫ y, r y ∂μ) 0)) μ) :
    let m := ∫ y, r y ∂μ
    Integrable (fun x => Real.exp (r x)) μ ∧
    m ≤ Real.log (∫ x, Real.exp (r x) ∂μ) ∧
    Real.log (∫ x, Real.exp (r x) ∂μ) ≤
      m + ∫ x, (r x - m) ^ 2 * Real.exp (max (r x - m) 0) ∂μ := by
  intro m
  let r₀ : X → ℝ := fun x => r x - m
  have hr₀ : Integrable r₀ μ := hr.sub (integrable_const m)
  have hc₀ : ∫ x, r₀ x ∂μ = 0 := by
    dsimp [r₀, m]
    rw [integral_sub hr (integrable_const _)]
    simp
  obtain ⟨hint₀, hlo₀, hhi₀⟩ := centered_log_evidence hr₀ hc₀ ht
  have hexp_factor : (fun x => Real.exp (r x)) = fun x => Real.exp m * Real.exp (r₀ x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    dsimp [r₀]
    ring
  have hint : Integrable (fun x => Real.exp (r x)) μ := by
    rw [hexp_factor]
    exact hint₀.const_mul (Real.exp m)
  have hge1 : 1 ≤ ∫ x, Real.exp (r₀ x) ∂μ := by
    have h1 : Integrable (fun x => 1 + r₀ x) μ := (integrable_const 1).add hr₀
    have hmono := integral_mono h1 hint₀ (fun x => (one_add_le_exp_le_quadratic_posPart (r₀ x)).1)
    rw [integral_add (integrable_const 1) hr₀, hc₀] at hmono
    simpa using hmono
  have hpos₀ : 0 < ∫ x, Real.exp (r₀ x) ∂μ := by linarith
  have hlog : Real.log (∫ x, Real.exp (r x) ∂μ) = m + Real.log (∫ x, Real.exp (r₀ x) ∂μ) := by
    rw [hexp_factor, integral_const_mul,
      Real.log_mul (Real.exp_pos m).ne' hpos₀.ne', Real.log_exp]
  refine ⟨hint, ?_, ?_⟩ <;> rw [hlog] <;> linarith

/-- Absolute error between the exact log-evidence `log (∫ exp r ∂μ)` and the mean residual
`m = ∫ r ∂μ` is bounded by the centered one-sided exponential second moment. -/
theorem shifted_log_evidence_abs_err {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {r : X → ℝ}
    (hr : Integrable r μ)
    (ht : Integrable (fun x => (r x - ∫ y, r y ∂μ) ^ 2 *
      Real.exp (max (r x - ∫ y, r y ∂μ) 0)) μ) :
    let m := ∫ y, r y ∂μ
    |Real.log (∫ x, Real.exp (r x) ∂μ) - m| ≤
      ∫ x, (r x - m) ^ 2 * Real.exp (max (r x - m) 0) ∂μ := by
  intro m
  obtain ⟨_, hlo, hhi⟩ := shifted_log_evidence hr ht
  rw [abs_of_nonneg (sub_nonneg.2 hlo)]
  linarith

/-! ## Part 3: Small-Tilt Quadratic Remainder Bound -/

/-- Elementary quartic-versus-exponential domination `(1 + a^2)^2 ≤ 401 * exp (|a| / 2)`. -/
theorem one_add_sq_sq_le (a : ℝ) : (1 + a ^ 2) ^ 2 ≤ 401 * Real.exp (|a| / 2) := by
  have nonneg : 0 ≤ |a| / 2 := by positivity
  have two := Real.pow_div_factorial_le_exp _ nonneg 2
  have four := Real.pow_div_factorial_le_exp _ nonneg 4
  have one : 1 ≤ Real.exp (|a| / 2) := Real.one_le_exp nonneg
  rw [← sq_abs a]
  norm_num [Nat.factorial, -sq_abs] at two four
  nlinarith

/-- Small-tilt quadratic remainder bound: for any exponentially-tailed integrand `l`
satisfying `0 ≤ a * l a` and `|l a| ≤ exp (D - |a|)`, there is a uniform constant `D'` such
that for every `ε ∈ (0, 1/2]`, `∫ (exp (ε a) - 1) * l a ≤ ε * ∫ a * l a + D' * ε^2`. -/
theorem exists_integral_exp_sub_one_mul_le {l : ℝ → ℝ} {D : ℝ}
    (meas : AEStronglyMeasurable l volume)
    (sign : ∀ a, 0 ≤ a * l a)
    (tails : ∀ a, |l a| ≤ Real.exp (D - |a|)) :
    ∃ D' : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Integrable (fun a => (Real.exp (ε * a) - 1) * l a) ∧
        ∫ a, (Real.exp (ε * a) - 1) * l a ≤ ε * (∫ a, a * l a) + D' * ε ^ 2 := by
  let g (a : ℝ) := 401 * Real.exp D * (1 + a ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have bound (a : ℝ) : (1 + a ^ 2) * Real.exp (|a| / 2) * |l a| ≤ g a := by
    have pos : 0 < 1 + a ^ 2 := by positivity
    have split : Real.exp (|a| / 2) * (Real.exp (|a| / 2) * Real.exp (D - |a|)) = Real.exp D := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [g]
    rw [le_mul_inv_iff₀ pos]
    calc _ = (1 + a ^ 2) ^ 2 * (Real.exp (|a| / 2) * |l a|) := by ring
      _ ≤ 401 * Real.exp (|a| / 2) * (Real.exp (|a| / 2) * Real.exp (D - |a|)) := by
          gcongr
          exacts [one_add_sq_sq_le a, tails a]
      _ = _ := by rw [mul_assoc, split]
  have first : Integrable fun a => a * l a := by
    refine hg.mono' (aestronglyMeasurable_id.mul meas) (.of_forall fun a => ?_)
    have one : 1 ≤ Real.exp (|a| / 2) := Real.one_le_exp (by positivity)
    have le : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a, sq_nonneg (|a| - 1)]
    rw [Real.norm_of_nonneg (sign a)]
    refine (le_abs_self _).trans (.trans ?_ (bound a))
    rw [abs_mul]
    gcongr
    exact le.trans (le_mul_of_one_le_right (by positivity) one)
  refine ⟨∫ a, g a, fun ε pos small => ?_⟩
  let r (a : ℝ) := (Real.exp (ε * a) - 1 - ε * a) * l a
  have near (a : ℝ) : |r a| ≤ ε ^ 2 * g a := by
    have le : |ε * a| ≤ |a| / 2 := by
      rw [abs_mul, abs_of_pos pos]
      nlinarith [abs_nonneg a]
    calc _ = |Real.exp (ε * a) - 1 - ε * a| * |l a| := abs_mul ..
      _ ≤ (ε * a) ^ 2 * Real.exp |ε * a| * |l a| := by
          gcongr
          exact abs_exp_sub_one_sub_le _
      _ = ε ^ 2 * (a ^ 2 * Real.exp |ε * a| * |l a|) := by ring
      _ ≤ ε ^ 2 * ((1 + a ^ 2) * Real.exp (|a| / 2) * |l a|) := by
          gcongr
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound a) (sq_nonneg ε)
  have rest : Integrable r := (hg.const_mul _).mono'
    ((show Continuous (fun a : ℝ => Real.exp (ε * a) - 1 - ε * a) by fun_prop).aestronglyMeasurable.mul meas)
    (.of_forall near)
  have sum : (fun a => (Real.exp (ε * a) - 1) * l a) = fun a => ε * (a * l a) + r a := by
    funext a
    simp only [r]
    ring
  rw [sum]
  refine ⟨(first.const_mul ε).add rest, ?_⟩
  have le := integral_mono rest (hg.const_mul (ε ^ 2)) fun a => (le_abs_self _).trans (near a)
  rw [integral_const_mul] at le
  rw [integral_add (first.const_mul ε) rest, integral_const_mul]
  linarith

/-! ## Part 4: Tilted Gaussian Moments and MGF Identities -/

/-- Uniform domination bound for polynomial-times-exponential tilting. -/
theorem norm_mul_pow_mul_cexp_le (k : ℕ) (α : ℂ) (R : ℝ) (h : ‖α‖ ≤ R) (a b : ℂ) :
    ‖a * b ^ k * Complex.exp (α * b)‖ ≤ (k ! : ℝ) * (‖a‖ * Real.exp ((R + 1) * ‖b‖)) := by
  have h1 := Real.pow_div_factorial_le_exp ‖b‖ (norm_nonneg _) k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : ‖Complex.exp (α * b)‖ ≤ Real.exp (R * ‖b‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    gcongr
  rw [norm_mul, norm_mul, norm_pow, add_mul, one_mul, Real.exp_add]
  calc ‖a‖ * ‖b‖ ^ k * ‖Complex.exp (α * b)‖
      ≤ ‖a‖ * (Real.exp ‖b‖ * k !) * Real.exp (R * ‖b‖) := by gcongr
    _ = _ := by ring

/-- Parametric differentiation under the integral sign for exponentially tilted moments. -/
theorem hasDerivAt_integral_mul_pow_mul_cexp {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g s : X → ℂ} (hg : Measurable g) (hs : Measurable s)
    (h : ∀ R : ℝ, Integrable (fun x => ‖g x‖ * Real.exp (R * ‖s x‖)) μ) (k : ℕ) (α : ℂ) :
    HasDerivAt (fun a : ℂ => ∫ x, g x * s x ^ k * Complex.exp (a * s x) ∂μ)
      (∫ x, g x * s x ^ (k + 1) * Complex.exp (α * s x) ∂μ) α := by
  have hm : ∀ (k : ℕ) (a : ℂ),
      AEStronglyMeasurable (fun x => g x * s x ^ k * Complex.exp (a * s x)) μ :=
    fun k a =>
      (by fun_prop : Measurable fun x => g x * s x ^ k * Complex.exp (a * s x)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a x => g x * s x ^ k * Complex.exp (a * s x))
    (F' := fun a x => g x * s x ^ (k + 1) * Complex.exp (a * s x))
    (Metric.ball_mem_nhds α one_pos)
    (Eventually.of_forall (hm k)) ?_ (hm _ _)
    (bound := fun x => ((k + 1)! : ℝ) * (‖g x‖ * Real.exp ((‖α‖ + 1 + 1) * ‖s x‖)))
    (Eventually.of_forall fun x a ha => ?_) ((h _).const_mul _)
    (Eventually.of_forall fun x a _ => ?_)).2
  · exact ((h (‖α‖ + 1)).const_mul (k ! : ℝ)).mono' (hm _ _)
      (Eventually.of_forall fun x => norm_mul_pow_mul_cexp_le k α _ le_rfl _ _)
  · refine norm_mul_pow_mul_cexp_le _ _ _ ?_ _ _
    have := norm_le_norm_add_norm_sub' a α
    rw [mem_ball_iff_norm] at ha
    linarith
  · have := (((hasDerivAt_id a).mul_const (s x)).cexp).const_mul (g x * s x ^ k)
    simp only [id, one_mul] at this
    exact this.congr_deriv (by ring)

/-- Exact `k`-th moment identity for exponential tilting with linear log-normalizer. -/
theorem integral_mul_pow_mul_cexp_eq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g s : X → ℂ} (hg : Measurable g) (hs : Measurable s)
    (h : ∀ R : ℝ, Integrable (fun x => ‖g x‖ * Real.exp (R * ‖s x‖)) μ) (A B : ℂ)
    (h0 : ∀ a : ℂ, ∫ x, g x * Complex.exp (a * s x) ∂μ = A * Complex.exp (a * B))
    (k : ℕ) (α : ℂ) :
    ∫ x, g x * s x ^ k * Complex.exp (α * s x) ∂μ = A * B ^ k * Complex.exp (α * B) := by
  induction k generalizing α with
  | zero => simpa using h0 α
  | succ k ih =>
    have h1 := hasDerivAt_integral_mul_pow_mul_cexp hg hs h k α
    rw [funext ih] at h1
    have h2 := (((hasDerivAt_id α).mul_const B).cexp).const_mul (A * B ^ k)
    simp only [id, one_mul] at h2
    rw [h1.unique h2]
    ring

/-- Integrability of linearly tilted isotropic Gaussian kernels on any finite-dimensional real
inner product space `V` (`0 < a`). -/
theorem integrable_exp_neg_mul_sq_norm_add_mul_norm {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Integrable fun v : V => Real.exp (-a * ‖v‖ ^ 2 + R * ‖v‖) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := ((a / 2 : ℝ) : ℂ))
    (by simpa using ha) 0 0).norm.const_mul (Real.exp (R ^ 2 / (2 * a)))
  refine h.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : (-((a / 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 +
      0 * ((inner ℝ (0 : V) v : ℝ) : ℂ)).re = -(a / 2) * ‖v‖ ^ 2 := by
    rw [zero_mul, add_zero]
    norm_cast
  rw [e]
  have : 0 ≤ (a * ‖v‖ - R) ^ 2 / (2 * a) := by positivity
  have e2 : (a * ‖v‖ - R) ^ 2 / (2 * a) = R ^ 2 / (2 * a) + a / 2 * ‖v‖ ^ 2 - R * ‖v‖ := by
    field_simp
    ring
  linarith

/-- Exact complex-tilted 1D Gaussian integral. -/
theorem integral_gaussian_mul_cexp {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x : ℝ, Complex.exp (-a * x ^ 2) * Complex.exp (α * x) =
      (√(π / a) : ℝ) * Complex.exp (α ^ 2 / (4 * a)) := by
  have h := integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) α 0
  simp only [add_zero, neg_neg, zero_sub] at h
  simp_rw [← Complex.exp_add]
  rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2
  ring

/-- Exact first moment of a complex-tilted 1D Gaussian kernel. -/
theorem integral_gaussian_mul_self_mul_cexp {a : ℝ} (ha : 0 < a) (α : ℂ) :
    ∫ x : ℝ, Complex.exp (-a * x ^ 2) * x * Complex.exp (α * x) =
      (√(π / a) : ℝ) * (α / (2 * a)) * Complex.exp (α ^ 2 / (4 * a)) := by
  have h1 := hasDerivAt_integral_mul_pow_mul_cexp (μ := volume)
    (g := fun x : ℝ => Complex.exp (-a * x ^ 2)) (s := fun x : ℝ => (x : ℂ))
    (by fun_prop) (by fun_prop)
    (fun R => (integrable_exp_neg_mul_sq_norm_add_mul_norm (V := ℝ) ha R).congr
      (Eventually.of_forall fun x => by
        simp only [Complex.norm_exp, Real.exp_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        congr 2
        norm_cast))
    0 α
  simp only [pow_zero, mul_one, zero_add, pow_one] at h1
  rw [funext (integral_gaussian_mul_cexp ha)] at h1
  have h2 := ((((hasDerivAt_id α).pow 2).div_const (4 * (a : ℂ))).cexp).const_mul
    ((√(π / a) : ℝ) : ℂ)
  have h3 := h1.unique h2
  rw [h3]
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [Pi.pow_apply, id]
  field_simp
  norm_num
  ring

/-- Real-valued tilted Gaussian normalizing integral for precision `2 a > 0` and tilt `α ∈ ℝ`. -/
theorem integral_real_gaussian_mul_exp {a : ℝ} (ha : 0 < a) (α : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.exp (α * x) =
      Real.sqrt (Real.pi / a) * Real.exp (α ^ 2 / (4 * a)) := by
  have hc := congrArg Complex.re (integral_gaussian_mul_cexp ha (α : ℂ))
  have hcast : (fun x : ℝ => Complex.exp (-a * x ^ 2) * Complex.exp ((α : ℂ) * x)) =
      fun x : ℝ => ((Real.exp (-a * x ^ 2) * Real.exp (α * x) : ℝ) : ℂ) := by
    funext x
    simp [Complex.ofReal_exp]
  have hre : (∫ x : ℝ, Complex.exp (-a * x ^ 2) * Complex.exp ((α : ℂ) * x)).re =
      ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.exp (α * x) := by
    rw [hcast]
    have hof := integral_ofReal (𝕜 := ℂ) (μ := volume)
      (f := fun x : ℝ => Real.exp (-a * x ^ 2) * Real.exp (α * x))
    simpa using congrArg Complex.re hof
  rw [hre] at hc
  rw [hc]
  have hrhs : (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp ((α : ℂ) ^ 2 / (4 * (a : ℂ)))) =
      ((Real.sqrt (Real.pi / a) * Real.exp (α ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    simp [Complex.ofReal_exp]
  rw [hrhs, Complex.ofReal_re]

/-- Real-valued first moment of a linearly tilted Gaussian kernel:
`∫ x * exp (-a x^2 + α x) dx = √(π / a) * (α / (2 a)) * exp (α^2 / (4 a))`. -/
theorem integral_real_gaussian_mul_self_mul_exp {a : ℝ} (ha : 0 < a) (α : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * x * Real.exp (α * x) =
      Real.sqrt (Real.pi / a) * (α / (2 * a)) * Real.exp (α ^ 2 / (4 * a)) := by
  have hc := congrArg Complex.re (integral_gaussian_mul_self_mul_cexp ha (α : ℂ))
  have hcast : (fun x : ℝ => Complex.exp (-a * x ^ 2) * (x : ℂ) * Complex.exp ((α : ℂ) * x)) =
      fun x : ℝ => ((Real.exp (-a * x ^ 2) * x * Real.exp (α * x) : ℝ) : ℂ) := by
    funext x
    simp [Complex.ofReal_exp]
  have hre : (∫ x : ℝ, Complex.exp (-a * x ^ 2) * (x : ℂ) * Complex.exp ((α : ℂ) * x)).re =
      ∫ x : ℝ, Real.exp (-a * x ^ 2) * x * Real.exp (α * x) := by
    rw [hcast]
    have hof := integral_ofReal (𝕜 := ℂ) (μ := volume)
      (f := fun x : ℝ => Real.exp (-a * x ^ 2) * x * Real.exp (α * x))
    simpa using congrArg Complex.re hof
  rw [hre] at hc
  rw [hc]
  have hrhs : (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * ((α : ℂ) / (2 * (a : ℂ))) *
      Complex.exp ((α : ℂ) ^ 2 / (4 * (a : ℂ)))) =
      ((Real.sqrt (Real.pi / a) * (α / (2 * a)) * Real.exp (α ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    simp [Complex.ofReal_exp]
  rw [hrhs, Complex.ofReal_re]

/-! ## Part 5: Uniform Gamma Shift Bounds & Student-t Normalizing Ratio -/

/-- Second-order Taylor error bound for `log ‖w + d‖ - log ‖w‖` on the right half-plane
`Re(w) ≥ m > 0`, `Re(w) + d ≥ m`. -/
theorem log_norm_shift_taylor {w : ℂ} {d m : ℝ} (m0 : 0 < m)
    (h : m ≤ w.re) (k : m ≤ w.re + d) :
    |Real.log ‖w + d‖ - Real.log ‖w‖ - d * (w.re / ‖w‖ ^ 2)| ≤ 2 * d ^ 2 * (m ^ 2)⁻¹ := by
  have l (x : ℝ) : Real.log x = Real.log (x ^ 2) / 2 := by simp
  have ea : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have eb : ‖w + d‖ ^ 2 = (w.re + d) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [l ‖w‖, l ‖w + d‖]
  generalize ‖w‖ ^ 2 = a at *
  generalize ‖w + d‖ ^ 2 = b at *
  have la : m ^ 2 ≤ a := by nlinarith
  have lb : m ^ 2 ≤ b := by nlinarith
  have a0 := (pow_pos m0 2).trans_le la
  have b0 := (pow_pos m0 2).trans_le lb
  have u := Real.log_le_sub_one_of_pos (div_pos b0 a0)
  have v := Real.log_le_sub_one_of_pos (div_pos a0 b0)
  rw [Real.log_div (by positivity) (by positivity)] at u v
  have e : b / a - 1 = 2 * (d * (w.re / a)) + d ^ 2 * a⁻¹ := by
    field_simp
    rw [ea, eb]
    ring
  have f : a / b + b / a - 2 + d ^ 2 * (d ^ 2 + 4 * w.im ^ 2) / (a * b) =
      2 * (d ^ 2 * a⁻¹ + d ^ 2 * b⁻¹) := by
    field_simp
    rw [ea, eb]
    ring
  have : 0 ≤ d ^ 2 * (d ^ 2 + 4 * w.im ^ 2) / (a * b) := by positivity
  have : d ^ 2 * a⁻¹ ≤ d ^ 2 * (m ^ 2)⁻¹ := by gcongr
  have : d ^ 2 * b⁻¹ ≤ d ^ 2 * (m ^ 2)⁻¹ := by gcongr
  have : 0 ≤ d ^ 2 * a⁻¹ := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Euler product limit for `log ‖Γ(z)‖` on `Re(z) > 0`. -/
theorem tendsto_log_norm_gamma {z : ℂ} (h : 0 < z.re) :
    Tendsto (fun n : ℕ => z.re * Real.log n + Real.log n.factorial -
      ∑ j ∈ range (n + 1), Real.log ‖z + j‖) atTop (𝓝 (Real.log ‖Complex.Gamma z‖)) := by
  refine ((Complex.GammaSeq_tendsto_Gamma z).norm.log
    (norm_ne_zero_iff.2 (Complex.Gamma_ne_zero_of_re_pos h))).congr'
    ((eventually_gt_atTop 0).mono fun n n0 => ?_)
  have k (j : ℕ) (_ : j ∈ range (n + 1)) : ‖z + j‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Complex.ne_zero_of_re_pos (by simp; positivity))
  simp only [Complex.GammaSeq, norm_div, norm_mul, norm_prod,
    Complex.norm_natCast_cpow_of_pos n0, Complex.norm_natCast]
  rw [Real.log_div (by positivity) (prod_ne_zero_iff.2 k), Real.log_prod k,
    Real.log_mul, Real.log_rpow] <;> positivity

/-- Uniform logarithmic Stirling shift error bound for `Γ(z + d) / Γ(z)` on `Re(z), Re(z + d) ≥ m`. -/
theorem log_norm_gamma_shift_bound (A : ℝ) {m : ℝ} (m0 : 0 < m) :
    ∃ K, ∀ (z : ℂ) (d : ℝ), |d| ≤ A → m ≤ z.re → m ≤ z.re + d →
      |Real.log ‖Complex.Gamma (z + d)‖ - Real.log ‖Complex.Gamma z‖ - d * Real.log ‖z‖| ≤ K := by
  have s : Summable fun j : ℕ => ((j + m) ^ 2)⁻¹ := by
    simpa using (Real.summable_one_div_nat_add_rpow m 2).2 one_lt_two
  obtain ⟨K, s⟩ := s.mul_left (2 * A + 2 * A ^ 2)
  refine ⟨K, fun z d le h k => ?_⟩
  have A0 := (abs_nonneg _).trans le
  have t := (((tendsto_log_norm_gamma (z := z + d) (m0.trans_le k)).sub
    (tendsto_log_norm_gamma (m0.trans_le h))).sub
    ((((tendsto_natCast_div_add_atTop (1 + z)).norm.log (by simp)).add_const
      (Real.log ‖z‖)).const_mul d)).abs
  rw [norm_one, Real.log_one, zero_add] at t
  refine le_of_tendsto t ((eventually_gt_atTop 0).mono fun n n0 =>
    le_trans ?_ (sum_le_hasSum (range (n + 1)) (fun _ _ => by positivity) s))
  refine le_of_eq_of_le (congrArg _ ?_) ((abs_sum_le_sum_abs
    (fun j : ℕ => d * (Real.log ‖z + (j + 1 : ℕ)‖ - Real.log ‖z + j‖) -
      (Real.log ‖z + d + j‖ - Real.log ‖z + j‖)) _).trans (sum_le_sum fun j _ => ?_))
  · have := m0.trans_le h
    rw [sum_sub_distrib, ← mul_sum, sum_range_sub fun j : ℕ => Real.log ‖z + j‖,
      Nat.cast_zero, add_zero, sum_sub_distrib, norm_div, Complex.norm_natCast,
      Real.log_div (by positivity)
        (norm_ne_zero_iff.2 (Complex.ne_zero_of_re_pos (by simp; positivity))),
      Complex.add_re, Complex.ofReal_re,
      show z + (n + 1 : ℕ) = n + (1 + z) by push_cast; ring]
    ring
  have p : 0 < j + m := by positivity
  have a := log_norm_shift_taylor (w := z + j) (d := d) p (by simp; linarith) (by simp; linarith)
  have b := log_norm_shift_taylor (w := z + j) (d := 1) p (by simp; linarith) (by simp; linarith)
  rw [← sq_abs d] at a
  grw [le] at a
  have := (abs_sub _ _).trans (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul le b (abs_nonneg _) A0)) a)
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans_eq (by ring))
  push_cast
  rw [add_right_comm z d, ← add_assoc]
  ring

/-- Uniform two-sided Stirling shift bounds for `‖Γ(z + d)‖ / ‖Γ(z)‖` in terms of
`(1 + ‖z‖)^d`. -/
theorem stirling_norm_gamma_add_bounds (A : ℝ) (A0 : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (d : ℝ), |d| ≤ A → A⁻¹ ≤ z.re → A⁻¹ ≤ z.re + d →
      C⁻¹ * (1 + ‖z‖) ^ d * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + d)‖ ∧
      ‖Complex.Gamma (z + d)‖ ≤ C * (1 + ‖z‖) ^ d * ‖Complex.Gamma z‖ := by
  have m0 := inv_pos.2 A0
  obtain ⟨K, hK⟩ := log_norm_gamma_shift_bound A m0
  refine ⟨_, Real.exp_pos (K + A * A), fun z d le h k => ?_⟩
  have n := h.trans (Complex.re_le_norm z)
  have z0 := m0.trans_le n
  have : |Real.log (1 + ‖z‖) - Real.log ‖z‖| ≤ A := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log z0 (by simp))),
      ← Real.log_div (by positivity) z0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans
      (le_of_eq_of_le (by field_simp; ring) (inv_le_of_inv_le₀ A0 n))
  have ⟨_, _⟩ := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul le this (abs_nonneg _) A0.le))
  have ⟨_, _⟩ := abs_le.1 (hK z d le h k)
  have e {z : ℂ} (h : A⁻¹ ≤ z.re) :=
    Real.exp_log (norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos (m0.trans_le h)))
  rw [← e h, ← e (z := z + d) k, Real.rpow_def_of_pos (by positivity)]
  simp only [← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  constructor <;> linarith

/-- Real-valued Gamma shift ratio bounds on `x ≥ A⁻¹`, `x + d ≥ A⁻¹`, `|d| ≤ A`. -/
theorem real_gamma_shift_bounds (A : ℝ) (A0 : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x d : ℝ), |d| ≤ A → A⁻¹ ≤ x → A⁻¹ ≤ x + d →
      C⁻¹ * (1 + x) ^ d * Real.Gamma x ≤ Real.Gamma (x + d) ∧
      Real.Gamma (x + d) ≤ C * (1 + x) ^ d * Real.Gamma x := by
  obtain ⟨C, hC, hst⟩ := stirling_norm_gamma_add_bounds A A0
  refine ⟨C, hC, fun x d hd hx hxd => ?_⟩
  have hx_pos : 0 < x := (inv_pos.2 A0).trans_le hx
  have hxd_pos : 0 < x + d := (inv_pos.2 A0).trans_le hxd
  have hspec := hst (x : ℂ) d hd (by simpa using hx) (by simpa using hxd)
  have hnorm_x : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hGx : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx_pos).le]
  have hGxd : ‖Complex.Gamma ((x : ℂ) + (d : ℂ))‖ = Real.Gamma (x + d) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hxd_pos).le]
  rw [hnorm_x, hGx, hGxd] at hspec
  exact hspec

/-- Uniform two-sided Student-t normalizing constant Gamma ratio bounds:
for fixed dimension `p > 0` and all degrees of freedom `ν ≥ 4 / p`,
`C⁻¹ * (1 + ν / 2)^(p / 2) ≤ Γ((ν + p) / 2) / Γ(ν / 2) ≤ C * (1 + ν / 2)^(p / 2)`. -/
theorem studentT_gamma_ratio_bounds (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 4 / p ≤ ν →
      C⁻¹ * (1 + ν / 2) ^ (p / 2) ≤ Real.Gamma ((ν + p) / 2) / Real.Gamma (ν / 2) ∧
      Real.Gamma ((ν + p) / 2) / Real.Gamma (ν / 2) ≤ C * (1 + ν / 2) ^ (p / 2) := by
  have hA : 0 < p / 2 := half_pos hp
  obtain ⟨C, hC, hreal⟩ := real_gamma_shift_bounds (p / 2) hA
  refine ⟨C, hC, fun ν hν => ?_⟩
  have hinv : (p / 2)⁻¹ ≤ ν / 2 := by
    rw [inv_div]
    have hdiv : 2 / p = (4 / p) / 2 := by ring
    linarith
  have hxd : (p / 2)⁻¹ ≤ ν / 2 + p / 2 := by linarith
  have hd : |p / 2| ≤ p / 2 := by rw [abs_of_pos hA]
  have hbounds := hreal (ν / 2) (p / 2) hd hinv hxd
  have hGpos : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos ((inv_pos.2 hA).trans_le hinv)
  have hsum : ν / 2 + p / 2 = (ν + p) / 2 := by ring
  rw [hsum] at hbounds
  constructor
  · rw [le_div_iff₀ hGpos]
    exact hbounds.1
  · rw [div_le_iff₀ hGpos]
    exact hbounds.2

/-! ## Part 6: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness instantiating both `centered_log_evidence` and
`shifted_log_evidence` on a non-degenerate symmetric two-point Rademacher distribution
`r ∈ {-1/2, +1/2}` (and shifted `r' = 3 + r`). Proves all integrability and probability
hypotheses are jointly satisfiable, with strict Jensen gap `0 < log (∫ exp r ∂μ)` and
explicit finite upper bound `(1 / 8) * exp (1 / 2) + 1 / 8`. -/
theorem witness_rademacher_centered_and_shifted_log_evidence :
    let μ : Measure Bool :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
    let r : Bool → ℝ := fun b => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let r' : Bool → ℝ := fun b => 3 + r b
    IsProbabilityMeasure μ ∧
    Integrable r μ ∧
    ∫ b, r b ∂μ = 0 ∧
    Integrable (fun b => r b ^ 2 * Real.exp (max (r b) 0)) μ ∧
    0 < Real.log (∫ b, Real.exp (r b) ∂μ) ∧
    Real.log (∫ b, Real.exp (r b) ∂μ) ≤ (1 / 8 : ℝ) * Real.exp (1 / 2) + 1 / 8 ∧
    3 ≤ Real.log (∫ b, Real.exp (r' b) ∂μ) ∧
    Real.log (∫ b, Real.exp (r' b) ∂μ) ≤ 3 + ((1 / 8 : ℝ) * Real.exp (1 / 2) + 1 / 8) := by
  let μ : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
  let r : Bool → ℝ := fun b => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let r' : Bool → ℝ := fun b => 3 + r b
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have : IsProbabilityMeasure μ := hprob
  have hint_fn : ∀ f : Bool → ℝ, Integrable f μ := fun f => Integrable.of_finite
  have hint_val : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    change ∫ b, f b ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac true) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false)) = _
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hr : Integrable r μ := hint_fn r
  have hc : ∫ b, r b ∂μ = 0 := by
    rw [hint_val]
    norm_num [r]
  have ht : Integrable (fun b => r b ^ 2 * Real.exp (max (r b) 0)) μ := hint_fn _
  have hbound_val : ∫ b, r b ^ 2 * Real.exp (max (r b) 0) ∂μ =
      (1 / 8 : ℝ) * Real.exp (1 / 2) + 1 / 8 := by
    rw [hint_val]
    simp only [r, ite_true, Bool.false_eq_true, ite_false]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 0), Real.exp_zero]
    ring
  obtain ⟨_, _, hhi⟩ := centered_log_evidence hr hc ht
  rw [hbound_val] at hhi
  have hstrict : 0 < Real.log (∫ b, Real.exp (r b) ∂μ) := by
    rw [hint_val]
    simp only [r, ite_true, Bool.false_eq_true, ite_false]
    have hgt1 : 1 < (1 / 2 : ℝ) * Real.exp (1 / 2) + (1 / 2 : ℝ) * Real.exp (-(1 / 2)) := by
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hne : Real.exp (1 / 2) ≠ 1 := by
        intro h1
        have := congrArg Real.log h1
        rw [Real.log_exp, Real.log_one] at this
        norm_num at this
      have hsq : 0 < (Real.exp (1 / 2) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      rw [Real.exp_neg]
      have : (1 / 2 : ℝ) * Real.exp (1 / 2) + (1 / 2 : ℝ) * (Real.exp (1 / 2))⁻¹ - 1 =
          (Real.exp (1 / 2) - 1) ^ 2 / (2 * Real.exp (1 / 2)) := by
        field_simp
        ring
      have hdiv : 0 < (Real.exp (1 / 2) - 1) ^ 2 / (2 * Real.exp (1 / 2)) := by positivity
      linarith
    exact Real.log_pos hgt1
  have hr' : Integrable r' μ := hint_fn r'
  have hmean' : ∫ b, r' b ∂μ = 3 := by
    rw [hint_val]
    norm_num [r', r]
  have ht' : Integrable (fun b => (r' b - ∫ y, r' y ∂μ) ^ 2 *
      Real.exp (max (r' b - ∫ y, r' y ∂μ) 0)) μ := hint_fn _
  obtain ⟨_, hlo', hhi'⟩ := shifted_log_evidence hr' ht'
  have hsub : (fun b => r' b - ∫ y, r' y ∂μ) = r := by
    funext b
    rw [hmean']
    dsimp [r']
    ring
  rw [hmean'] at hlo' hhi'
  have hbound_val' : ∫ b, (r' b - 3) ^ 2 * Real.exp (max (r' b - 3) 0) ∂μ =
      (1 / 8 : ℝ) * Real.exp (1 / 2) + 1 / 8 := by
    have hfun : (fun b => (r' b - 3) ^ 2 * Real.exp (max (r' b - 3) 0)) =
        fun b => r b ^ 2 * Real.exp (max (r b) 0) := by
      funext b
      dsimp [r']
      ring_nf
    rw [hfun, hbound_val]
  rw [hbound_val'] at hhi'
  exact ⟨hprob, hr, hc, ht, hstrict, hhi, hlo', hhi'⟩

/-- Concrete non-vacuity witness instantiating the real tilted Gaussian integral and first
moment at `(a, α) = (1/2, 1)` (standard normal tilted by `e^x`) and the uniform Student-t
Gamma ratio bounds at dimension `p = 2` for all `ν ≥ 2`. -/
theorem witness_tilted_gaussian_and_studentT_gamma :
    (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (1 * x) =
      Real.sqrt (2 * Real.pi) * Real.exp (1 / 2)) ∧
    (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) * x * Real.exp (1 * x) =
      Real.sqrt (2 * Real.pi) * Real.exp (1 / 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 2 ≤ ν →
      C⁻¹ * (1 + ν / 2) ≤ Real.Gamma ((ν + 2) / 2) / Real.Gamma (ν / 2) ∧
      Real.Gamma ((ν + 2) / 2) / Real.Gamma (ν / 2) ≤ C * (1 + ν / 2)) := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hg0 := integral_real_gaussian_mul_exp ha 1
  have hg1 := integral_real_gaussian_mul_self_mul_exp ha 1
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  have hexp : (1 : ℝ) ^ 2 / (4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hmean : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hpi, hexp] at hg0 hg1
  rw [hmean, mul_one] at hg1
  obtain ⟨C, hC, hst⟩ := studentT_gamma_ratio_bounds 2 (by norm_num)
  refine ⟨hg0, hg1, C, hC, fun ν hν => ?_⟩
  have hν' : 4 / (2 : ℝ) ≤ ν := by linarith
  have hbound := hst ν hν'
  have hone : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hone, Real.rpow_one] at hbound
  exact hbound

end Cascade.Transforms.OneSidedBridgeEvidence
