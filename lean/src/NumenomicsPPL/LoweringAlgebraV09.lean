import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import NumenomicsPPL.AlgRewrite

/-!
# `NumenomicsPPL.LoweringAlgebraV09` — `v0.9.0` Lowering Algebra & Ranged `select()` Soundness

Formalizes the real-analytic (`ℝ`), measure-theoretic (`expTiltMeasure`), and partial-evaluation
(`Option ℝ`) soundness foundations backing `v0.9.0` lowering greenlights #1 and #2:

## Part 1 — `#348` Branchless Guard Hoisting, `Stage::Data` Hoisting & Plate-Batch SIMD Tiling
- `guardedPlateWeight`, `branchlessPlateWeight`, `condBranch_to_assertPosFinite_eq`,
  `condBranch_to_assertPosFinite_measure_eq`: under proved data-domain and parameter-domain
  predicates implying `inDomain θ (y i)`, per-element guarded plate weights collapse identically
  to branchless `expTiltMeasure` over exact `ℝ`.
- `exp_bijector_discharges_pos_guards`: positivity facts for `Real.exp` over `ℝ`.
- `unsafe_guard_drop_corrupts_measure`: counterexample showing that dropping a positivity guard
  without proving `dataOk` corrupts the weight on out-of-domain data.
- `stageData_hoist_fderiv_eq`, `stageData_hoist_expTilt_mul`: hoisting any `θ`-independent
  constant leaves `fderiv ℝ` unchanged and scales `expTiltMeasure` by `ENNReal.ofReal (Real.exp c)`.
- `plate_batch_sum_eq`, `plate_batch_measure_eq`: tiling a length `B * W` sum into `B` blocks of
  width `W` preserves exact log-density sums and `expTiltMeasure` via `AlgCert`.
- `exp_real_range_and_extremes`: real-valued range bounds on `[-700, 700]` and global
  unboundedness/positivity extremes of `Real.exp` (IEEE-754 `f64` overflow/underflow remains
  outside the real-valued theorem boundary).

## Part 2 — Greenlight #1 Real-Crate Algebraic & AD Identities
- Branchless `softplus` / `logAddExp`: `softplus_branchless_eq`, `logAddExp_branchless_eq`,
  `softplus_branchless_hasDerivAt`.
- `UnOp::Log1pSq` value and scalar first/second derivatives over `ℝ` underlying VJP/HVP
  formulas: `log1pSq_overflow_free_eq`, `hasDerivAt_log1pSq`, `hasDerivAt_log1pSq_deriv`.
- `Beta` mean–precision `log Γ` cancellation and upward recurrence:
  `beta_mean_prec_logGamma_cancel_eq`, `vmath_logGamma_recurrence_eq`.
- `LogNormal` QR sufficient-statistic reduction: `logNormalPdf`, `logNormalPdf_eq_ofReal_exp`,
  `logNormal_qr_suffstat_eq`, `logNormal_qr_suffstat_expTilt_eq`,
  `logNormal_qr_suffstat_measure_eq`.

## Part 3 — Greenlight #2 Ranged Plated `select()` Mask-Equivalence & Input-Masking Soundness
- Real-valued plated `select()` & strict tie semantics (`strictPosMask`):
  `strictPosMask_zero`, `strictPosMask_eq_true_iff`, `strictPosMask_eq_false_iff`,
  `ranged_select_sum_partition`, `ranged_select_indicator_blend`,
  `ranged_select_sum_indicator_blend`, `ranged_select_measure_eq`,
  `ranged_select_partition_measure_eq`.
- Branch-local Fréchet derivatives away from ties (where the branch mask is locally constant):
  `ranged_select_fderiv_eq`, `ranged_select_stageData_fderiv_eq`,
  `strictPosMask_eventuallyEq_of_ne_zero`, `ranged_select_strictPos_fderiv_eq`.
- Partial / faulting `Val := Option ℝ` semantics (`none` = domain fault / `NaN`):
  `addVal`, `mulVal`, `selectVal`, `blendVal`, `safeLogVal`, `safeDivVal`, `safeSqrtVal`,
  `adjointSelectVal`, proving `blendVal_eq_selectVal_of_nonfaulting`,
  `input_mask_safeLogVal_sound`, `input_mask_safeDivVal_sound`, `input_mask_safeSqrtVal_sound`,
  `input_mask_safeLogVal_blend_sound`, `input_mask_safeDivVal_blend_sound`,
  `input_mask_safeSqrtVal_blend_sound`, `adjointSelectVal_sound`,
  `adjointSelectVal_avoids_zero_mul_fault`, and the counterexample
  `output_only_mask_faults_on_unselected_branch`.

**Modeling boundary:** All continuous identities in Parts 1–2 and the real-valued theorems in
Part 3 are proved over exact real numbers `ℝ` (not IEEE-754 `f64` rounding/overflow/NaN). Part 3
additionally formalizes a discrete `Option ℝ` fault-propagation model (`none` representing a
domain fault or `NaN`), proving conditional sufficiency of input-masking for `safeLogVal`,
`safeDivVal`, and `safeSqrtVal`, together with a counterexample showing arithmetic output-only
masking fails on `0 * none = none`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Part 1: `#348` Branchless Guard Hoisting, `Stage::Data` Hoisting & Plate-Batch SIMD Tiling -/

/-- Guarded per-element observation plate weight: assigns `ENNReal.ofReal (Real.exp (body θ (y i)))`
when `inDomain θ (y i)` holds and `0` otherwise. -/
def guardedPlateWeight {Θ Y : Type*} {N : ℕ}
    (inDomain : Θ → Y → Prop) [∀ θ y, Decidable (inDomain θ y)]
    (body : Θ → Y → ℝ) (y : Fin N → Y) (θ : Θ) : ℝ≥0∞ :=
  ∏ i : Fin N, if inDomain θ (y i) then ENNReal.ofReal (Real.exp (body θ (y i))) else 0

/-- Branchless plate weight: `ENNReal.ofReal (Real.exp (∑ i : Fin N, body θ (y i)))`. -/
def branchlessPlateWeight {Θ Y : Type*} {N : ℕ}
    (body : Θ → Y → ℝ) (y : Fin N → Y) (θ : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i : Fin N, body θ (y i)))

/-- **Pointwise `CondBranch → AssertPosFinite` Guard Hoisting (over `ℝ`):**
Whenever `dataOk (y i)` holds for every `i : Fin N`, `paramOk θ` holds for every `θ`, and
`paramOk θ → dataOk yi → inDomain θ yi`, the per-element guarded plate weight equals the
branchless plate weight at every `θ`. -/
theorem condBranch_to_assertPosFinite_eq {Θ Y : Type*} {N : ℕ}
    (inDomain : Θ → Y → Prop) [∀ θ y, Decidable (inDomain θ y)]
    (dataOk : Y → Prop) (paramOk : Θ → Prop)
    (body : Θ → Y → ℝ) (y : Fin N → Y)
    (hdata : ∀ i, dataOk (y i))
    (hparam : ∀ θ, paramOk θ)
    (himp : ∀ θ yi, paramOk θ → dataOk yi → inDomain θ yi)
    (θ : Θ) :
    guardedPlateWeight inDomain body y θ = branchlessPlateWeight body y θ := by
  unfold guardedPlateWeight branchlessPlateWeight
  have hterm : ∀ i : Fin N,
      (if inDomain θ (y i) then ENNReal.ofReal (Real.exp (body θ (y i))) else 0) =
        ENNReal.ofReal (Real.exp (body θ (y i))) := fun i => by
    simp [himp θ (y i) (hparam θ) (hdata i)]
  simp_rw [hterm]
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

/-- **Measure-Level `CondBranch → AssertPosFinite` Guard Hoisting (over exact `ℝ`):**
Under the same hypotheses as `condBranch_to_assertPosFinite_eq`, tilting `base` by
`guardedPlateWeight` produces the exact same measure as `expTiltMeasure base (fun θ => ∑ i, body θ (y i))`.
Note: over IEEE-754 `f64` (outside this theorem), `exp` can underflow to `0.0` or overflow to
`+∞`, so lowered floating-point runtimes still retain a finite-positive check. -/
theorem condBranch_to_assertPosFinite_measure_eq {Θ Y : Type*} [MeasurableSpace Θ] {N : ℕ}
    (base : Measure Θ)
    (inDomain : Θ → Y → Prop) [∀ θ y, Decidable (inDomain θ y)]
    (dataOk : Y → Prop) (paramOk : Θ → Prop)
    (body : Θ → Y → ℝ) (y : Fin N → Y)
    (hdata : ∀ i, dataOk (y i))
    (hparam : ∀ θ, paramOk θ)
    (himp : ∀ θ yi, paramOk θ → dataOk yi → inDomain θ yi) :
    base.withDensity (guardedPlateWeight inDomain body y) =
      expTiltMeasure base (fun θ => ∑ i : Fin N, body θ (y i)) := by
  unfold expTiltMeasure
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  exact condBranch_to_assertPosFinite_eq inDomain dataOk paramOk body y hdata hparam himp θ

/-- **Real Exponential Positivity for Domain-Guard Discharge:**
Over exact `ℝ`, `Real.exp η₁ > 0` and `Real.exp η₂ > 0` unconditionally, combining with
observation predicates `0 < y`, `0 < y ∧ y < 1`, or `0 ≤ y` to satisfy joint positivity/support
conditions. -/
theorem exp_bijector_discharges_pos_guards (η₁ η₂ y : ℝ) :
    0 < Real.exp η₁ ∧
    (0 < y → 0 < Real.exp η₁ ∧ 0 < Real.exp η₂ ∧ 0 < y) ∧
    (0 < y ∧ y < 1 → 0 < Real.exp η₁ ∧ 0 < Real.exp η₂ ∧ 0 < y ∧ y < 1) ∧
    (0 ≤ y → 0 < Real.exp η₁ ∧ 0 ≤ y) := by
  refine ⟨Real.exp_pos η₁, fun hy => ⟨Real.exp_pos η₁, Real.exp_pos η₂, hy⟩,
    fun hy => ⟨Real.exp_pos η₁, Real.exp_pos η₂, hy.1, hy.2⟩,
    fun hy => ⟨Real.exp_pos η₁, hy⟩⟩

/-- **Counterexample (`unsafe_guard_drop_corrupts_measure`):**
For `inDomain _ yi := 0 < yi`, `body _ _ := 0`, and `y _ := -1`, the guarded plate weight (`0`)
differs from the branchless plate weight (`1`), demonstrating that dropping the positivity guard
without a data-domain proof changes the density weight. -/
theorem unsafe_guard_drop_corrupts_measure :
    let inDomain : Unit → ℝ → Prop := fun _ yi => 0 < yi
    let body : Unit → ℝ → ℝ := fun _ _ => 0
    let y : Fin 1 → ℝ := fun _ => -1
    guardedPlateWeight inDomain body y () ≠ branchlessPlateWeight body y () := by
  intro inDomain body y h
  have hnot : ¬ (0 < (-1 : ℝ)) := by norm_num
  simp [guardedPlateWeight, branchlessPlateWeight, inDomain, body, y, hnot] at h

/-- **Gradient Invariance Under `Stage::Data` Constant Hoisting (`stageData_hoist_fderiv_eq`):**
For any constant `c : ℝ` and function `f : (Fin d → ℝ) → ℝ` differentiable at `θ`,
`fderiv ℝ (fun x => c + f x) θ = fderiv ℝ f θ`. -/
theorem stageData_hoist_fderiv_eq {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (hf : DifferentiableAt ℝ f θ) :
    fderiv ℝ (fun x => c + f x) θ = fderiv ℝ f θ := by
  have hc : HasFDerivAt (fun _ : Fin d → ℝ => c) (0 : (Fin d → ℝ) →L[ℝ] ℝ) θ :=
    hasFDerivAt_const c θ
  have hsum : HasFDerivAt (fun x => c + f x) (0 + fderiv ℝ f θ) θ :=
    hc.add hf.hasFDerivAt
  rw [zero_add] at hsum
  exact hsum.fderiv

/-- **Measure Scaling Under `Stage::Data` Hoisting (`stageData_hoist_expTilt_mul`):**
Adding a `θ`-independent constant `c : ℝ` to the log-density scales `expTiltMeasure base f` by
`ENNReal.ofReal (Real.exp c)`. -/
theorem stageData_hoist_expTilt_mul {X : Type*} [MeasurableSpace X]
    (base : Measure X) (c : ℝ) (f : X → ℝ) :
    expTiltMeasure base (fun x => c + f x) =
      ENNReal.ofReal (Real.exp c) • expTiltMeasure base f := by
  unfold expTiltMeasure
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos c).le]

/-- **Plate-Batch Tiling Sum Identity (`plate_batch_sum_eq`):**
Reindexing a length `B * W` sum via `finProdFinEquiv` into `B` outer blocks of width `W`
preserves the exact real sum. -/
theorem plate_batch_sum_eq {B W : ℕ} (f : Fin (B * W) → ℝ) :
    (∑ b : Fin B, ∑ w : Fin W, f (finProdFinEquiv (b, w))) = ∑ k : Fin (B * W), f k := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv f

/-- **Measure-Level Plate-Batch Tiling Soundness (`plate_batch_measure_eq`):**
Lifted via `AlgCert.ofEq`: tiling a length `B * W` plate sum into `B` width-`W` blocks preserves
`expTiltMeasure` identically. -/
theorem plate_batch_measure_eq {X : Type*} [MeasurableSpace X] {B W : ℕ}
    (base : Measure X) (term : Fin (B * W) → X → ℝ) :
    expTiltMeasure base (fun x => ∑ b : Fin B, ∑ w : Fin W, term (finProdFinEquiv (b, w)) x) =
      expTiltMeasure base (fun x => ∑ k : Fin (B * W), term k x) := by
  exact (AlgCert.ofEq (base := base) fun x => plate_batch_sum_eq (fun k => term k x)).withDensity_eq

/-- **Real `exp` Range & Unbounded Extremes (`exp_real_range_and_extremes`):**
Three elementary facts about `Real.exp` over exact `ℝ`:
1. For `η ∈ [-700, 700]`, `0 < Real.exp (-700) ≤ Real.exp η ≤ Real.exp 700`.
2. For every `M > 0`, there exists `η : ℝ` with `M < Real.exp η`.
3. For every `ε > 0`, there exists `η : ℝ` with `Real.exp η < ε`.
Note (outside this real-valued theorem): in IEEE-754 `f64`, extreme exponents overflow to `+∞`
or underflow to `0.0`, which is why lowered `f64` kernels keep runtime `AssertPosFinite`. -/
theorem exp_real_range_and_extremes :
    (∀ η : ℝ, -700 ≤ η → η ≤ 700 →
      0 < Real.exp (-700) ∧ Real.exp (-700) ≤ Real.exp η ∧ Real.exp η ≤ Real.exp 700) ∧
    (∀ M : ℝ, 0 < M → ∃ η : ℝ, M < Real.exp η) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, Real.exp η < ε) := by
  refine ⟨fun η hlo hhi => ⟨Real.exp_pos (-700), Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩,
    fun M hM => ⟨Real.log M + 1, ?_⟩, fun ε hε => ⟨Real.log ε - 1, ?_⟩⟩
  · calc M = Real.exp (Real.log M) := (Real.exp_log hM).symm
      _ < Real.exp (Real.log M + 1) := Real.exp_lt_exp.mpr (by linarith)
  · calc Real.exp (Real.log ε - 1) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε

/-! ## Part 2: Greenlight #1 Real-Crate Algebraic & AD Identities -/

/-- **Branchless `softplus` Algebraic Identity (`softplus_branchless_eq`):**
Over exact `ℝ`, `max 0 x + Real.log (1 + Real.exp (-|x|)) = Real.log (1 + Real.exp x)` for all
`x : ℝ`. (In IEEE-754 `f64`, the non-positive exponent `-|x| ≤ 0` avoids `exp(x)` overflow for
large positive `x`.) -/
theorem softplus_branchless_eq (x : ℝ) :
    max 0 x + Real.log (1 + Real.exp (-|x|)) = Real.log (1 + Real.exp x) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, abs_of_nonneg hx]
    have hpos1 : 0 < Real.exp x := Real.exp_pos x
    have hpos2 : 0 < 1 + Real.exp (-x) := by positivity
    conv_lhs => arg 1; rw [← Real.log_exp x]
    rw [← Real.log_mul hpos1.ne' hpos2.ne']
    congr 1
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  · have hlt : x < 0 := lt_of_not_ge hx
    rw [max_eq_left hlt.le, abs_of_neg hlt, neg_neg, zero_add]

/-- **Branchless `logAddExp` Algebraic Identity (`logAddExp_branchless_eq`):**
Over exact `ℝ`, `max a b + Real.log (1 + Real.exp (-|a - b|)) = Real.log (Real.exp a + Real.exp b)`
for all `a b : ℝ`. -/
theorem logAddExp_branchless_eq (a b : ℝ) :
    max a b + Real.log (1 + Real.exp (-|a - b|)) = Real.log (Real.exp a + Real.exp b) := by
  by_cases h : b ≤ a
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hpos1 : 0 < Real.exp a := Real.exp_pos a
    have hpos2 : 0 < 1 + Real.exp (-(a - b)) := by positivity
    conv_lhs => arg 1; rw [← Real.log_exp a]
    rw [← Real.log_mul hpos1.ne' hpos2.ne']
    congr 1
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  · have hlt : a < b := lt_of_not_ge h
    rw [max_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt), neg_neg]
    have hpos1 : 0 < Real.exp b := Real.exp_pos b
    have hpos2 : 0 < 1 + Real.exp (a - b) := by positivity
    conv_lhs => arg 1; rw [← Real.log_exp b]
    rw [← Real.log_mul hpos1.ne' hpos2.ne']
    congr 1
    rw [mul_add, mul_one, ← Real.exp_add]
    have hba : b + (a - b) = a := by ring
    rw [hba, add_comm]

/-- **Exact Derivative of Branchless `softplus` (`softplus_branchless_hasDerivAt`):**
At every `x : ℝ` (including `x = 0`), `t ↦ max 0 t + Real.log (1 + Real.exp (-|t|))` has exact
derivative `Real.exp x / (1 + Real.exp x)`. -/
theorem softplus_branchless_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t => max 0 t + Real.log (1 + Real.exp (-|t|)))
      (Real.exp x / (1 + Real.exp x)) x := by
  have heq : (fun t => max 0 t + Real.log (1 + Real.exp (-|t|))) =
      fun t => Real.log (1 + Real.exp t) := funext softplus_branchless_eq
  rw [heq]
  have hinner : HasDerivAt (fun t : ℝ => (1 : ℝ) + Real.exp t) (0 + Real.exp x) x :=
    (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)
  rw [zero_add] at hinner
  have hpos : (1 : ℝ) + Real.exp x ≠ 0 := by positivity
  simpa [div_eq_mul_inv, mul_comm] using hinner.log hpos

/-- **Overflow-Free `UnOp::Log1pSq` Algebraic Identity (`log1pSq_overflow_free_eq`):**
For every `x ≠ 0`, `2 * Real.log |x| + Real.log (1 + (1 / x) ^ 2) = Real.log (1 + x ^ 2)` over
exact `ℝ`. (In IEEE-754 `f64`, the reciprocal form avoids `x^2` overflow for large `|x|`.) -/
theorem log1pSq_overflow_free_eq {x : ℝ} (hx : x ≠ 0) :
    2 * Real.log |x| + Real.log (1 + (1 / x) ^ 2) = Real.log (1 + x ^ 2) := by
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have h1_pos : 0 < 1 + (1 / x) ^ 2 := by positivity
  have h2log : 2 * Real.log |x| = Real.log (x ^ 2) := by
    rw [← sq_abs x, Real.log_pow]; norm_num
  rw [h2log, ← Real.log_mul hx2_pos.ne' h1_pos.ne']
  congr 1
  field_simp
  ring

/-- **Exact First Derivative (VJP) for `UnOp::Log1pSq` (`hasDerivAt_log1pSq`):**
For every `x : ℝ`, `d/dx [Real.log (1 + x ^ 2)] = 2 * x / (1 + x ^ 2)`. -/
theorem hasDerivAt_log1pSq (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) (2 * x / (1 + x ^ 2)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hinner : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2) (0 + 2 * x) x :=
    (hasDerivAt_const x (1 : ℝ)).add hpow
  rw [zero_add] at hinner
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  simpa [div_eq_mul_inv, mul_comm] using hinner.log hpos

/-- **Exact Second Derivative (HVP) for `UnOp::Log1pSq` (`hasDerivAt_log1pSq_deriv`):**
For every `x : ℝ`, `d/dx [2 * x / (1 + x ^ 2)] = 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2`. -/
theorem hasDerivAt_log1pSq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2))
      (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hden : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2) (0 + 2 * x) x :=
    (hasDerivAt_const x (1 : ℝ)).add hpow
  rw [zero_add] at hden
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  convert hnum.div hden hpos using 1
  ring

/-- **`Beta` Mean–Precision `log Γ` Cancellation (`beta_mean_prec_logGamma_cancel_eq`):**
For all real `c p : ℝ`, `Real.log (Real.Gamma (c * p + c * (1 - p))) = Real.log (Real.Gamma c)`.
Under the positive-domain Beta mean–precision parameterization `c > 0`, `p ∈ (0, 1)` with
`(α, β) = (c * p, c * (1 - p))`, this shows `log Γ(α + β) = log Γ(c)` is independent of `p`. -/
theorem beta_mean_prec_logGamma_cancel_eq (c p : ℝ) :
    Real.log (Real.Gamma (c * p + c * (1 - p))) = Real.log (Real.Gamma c) := by
  congr 2
  ring

/-- **`vmath::lgamma` Upward Recurrence Shift Identity (`vmath_logGamma_recurrence_eq`):**
For any `x > 0` and `n : ℕ`,
`Real.log (Real.Gamma (x + n)) = Real.log (Real.Gamma x) + ∑ k ∈ Finset.range n, Real.log (x + k)`. -/
theorem vmath_logGamma_recurrence_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (Real.Gamma (x + n)) =
      Real.log (Real.Gamma x) + ∑ k ∈ Finset.range n, Real.log (x + k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hxm_pos : 0 < x + (m : ℝ) := by positivity
    have hgam_pos : 0 < Real.Gamma (x + (m : ℝ)) := Real.Gamma_pos_of_pos hxm_pos
    have hcast : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_add_one hxm_pos.ne', Real.log_mul hxm_pos.ne' hgam_pos.ne',
      ih, Finset.sum_range_succ]
    ring

/-- Guarded `LogNormal(μ, σ)` density at observation `y`: equals
`ENNReal.ofReal ((y * (σ * √(2π)))⁻¹ * exp(-((log y - μ)² / (2 σ²))))` when `0 < y ∧ 0 < σ`,
and `0` outside the positive support. -/
def logNormalPdf (μ σ y : ℝ) : ℝ≥0∞ :=
  if 0 < y ∧ 0 < σ then
    ENNReal.ofReal
      ((y * (σ * Real.sqrt (2 * Real.pi)))⁻¹ *
        Real.exp (-((Real.log y - μ) ^ 2 / (2 * σ ^ 2))))
  else 0

/-- For positive `y > 0` and `σ > 0`, `logNormalPdf μ σ y` equals `ENNReal.ofReal ∘ Real.exp` of
the standard `LogNormal` log-density `-log y - log (σ √(2π)) - (log y - μ)² / (2 σ²)`. -/
theorem logNormalPdf_eq_ofReal_exp {μ σ y : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    logNormalPdf μ σ y =
      ENNReal.ofReal
        (Real.exp (-Real.log y - Real.log (σ * Real.sqrt (2 * Real.pi)) -
          (Real.log y - μ) ^ 2 / (2 * σ ^ 2))) := by
  unfold logNormalPdf
  simp only [hy, hσ, and_self, ↓reduceIte]
  congr 1
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hscale : 0 < σ * Real.sqrt (2 * Real.pi) := mul_pos hσ hsqrt
  have hexp :
      -Real.log y - Real.log (σ * Real.sqrt (2 * Real.pi)) - (Real.log y - μ) ^ 2 / (2 * σ ^ 2) =
        (-Real.log y + -Real.log (σ * Real.sqrt (2 * Real.pi))) +
          -((Real.log y - μ) ^ 2 / (2 * σ ^ 2)) := by
    ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log y),
    Real.exp_neg (Real.log (σ * Real.sqrt (2 * Real.pi))),
    Real.exp_log hy, Real.exp_log hscale, mul_inv]

/-- **Exact `LogNormal` QR Sufficient-Statistic Algebraic Identity (`logNormal_qr_suffstat_eq`):**
Unconditional real-algebraic identity over Mathlib's `Real.log`: given `Rᵀ R = Xᵀ X` and normal
equations `∑ i, X i j * (Real.log (y i) - (X.mulVec βHat) i) = 0` for all `j : Fin d`, the
`N`-term `LogNormal` log-density sum equals the QR sufficient-statistic form (which gives
`O(d²)` per-parameter evaluation once the data-only statistics are precomputed).
Domain positivity (`0 < y i`, `0 < σ`) linking this log-density sum to the true guarded
`LogNormal` density is enforced in `logNormalPdf_eq_ofReal_exp` and
`logNormal_qr_suffstat_measure_eq`. -/
theorem logNormal_qr_suffstat_eq {N d : ℕ}
    (y : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (β βHat : Fin d → ℝ) (σ : ℝ)
    (hQR : R.transpose * R = X.transpose * X)
    (hnorm : ∀ j : Fin d, ∑ i : Fin N, X i j * (Real.log (y i) - (X.mulVec βHat) i) = 0) :
    (∑ i : Fin N,
      (-Real.log (y i) - Real.log (σ * Real.sqrt (2 * Real.pi)) -
        (Real.log (y i) - (X.mulVec β) i) ^ 2 / (2 * σ ^ 2))) =
    (-∑ i : Fin N, Real.log (y i)) - (N : ℝ) * Real.log (σ * Real.sqrt (2 * Real.pi)) -
      ((∑ i : Fin N, (Real.log (y i) - (X.mulVec βHat) i) ^ 2) +
        ∑ j : Fin d, ((R.mulVec (β - βHat)) j) ^ 2) / (2 * σ ^ 2) := by
  let r : Fin N → ℝ := fun i => Real.log (y i) - (X.mulVec βHat) i
  let δ : Fin d → ℝ := β - βHat
  have hβ_split : X.mulVec β = X.mulVec βHat + X.mulVec δ := by
    have hadd : β = βHat + δ := by ext j; simp [δ]
    conv_lhs => rw [hadd]
    exact Matrix.mulVec_add X βHat δ
  have hres_split : ∀ i : Fin N, Real.log (y i) - (X.mulVec β) i = r i - (X.mulVec δ) i := by
    intro i
    have hi : (X.mulVec β) i = (X.mulVec βHat) i + (X.mulVec δ) i := congrFun hβ_split i
    dsimp only [r]
    linarith
  have hcross : ∑ i : Fin N, r i * (X.mulVec δ) i = 0 := by
    calc ∑ i : Fin N, r i * (X.mulVec δ) i
        = ∑ i : Fin N, ∑ j : Fin d, r i * (X i j * δ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin d, ∑ i : Fin N, r i * (X i j * δ j) := Finset.sum_comm
      _ = ∑ j : Fin d, δ j * (∑ i : Fin N, X i j * r i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hnorm j, mul_zero]
  have hquad_eq : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ),
      ∑ i : Fin m, ((A.mulVec δ) i) ^ 2 = dotProduct δ ((A.transpose * A).mulVec δ) := by
    intro m A
    have hsq : (∑ i : Fin m, ((A.mulVec δ) i) ^ 2) = dotProduct (A.mulVec δ) (A.mulVec δ) := by
      simp only [dotProduct, sq]
    rw [hsq, ← Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
  have hQR_quad : (∑ i : Fin N, ((X.mulVec δ) i) ^ 2) = ∑ j : Fin d, ((R.mulVec δ) j) ^ 2 := by
    rw [hquad_eq X, hquad_eq R, hQR]
  have hsq_sum : (∑ i : Fin N, (Real.log (y i) - (X.mulVec β) i) ^ 2) =
      (∑ i : Fin N, r i ^ 2) + ∑ j : Fin d, ((R.mulVec δ) j) ^ 2 := by
    calc ∑ i : Fin N, (Real.log (y i) - (X.mulVec β) i) ^ 2
        = ∑ i : Fin N, (r i ^ 2 - 2 * (r i * (X.mulVec δ) i) + ((X.mulVec δ) i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hres_split i]; ring
      _ = (∑ i : Fin N, r i ^ 2) - 2 * (∑ i : Fin N, r i * (X.mulVec δ) i) +
            ∑ i : Fin N, ((X.mulVec δ) i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin N, r i ^ 2) + ∑ j : Fin d, ((R.mulVec δ) j) ^ 2 := by
          rw [hcross, mul_zero, sub_zero, hQR_quad]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsq_sum]
  rfl

/-- **`expTiltMeasure` Equality for `LogNormal` QR Reduction (`logNormal_qr_suffstat_expTilt_eq`):**
Lifts `logNormal_qr_suffstat_eq` directly through `AlgCert.ofEq` to equality of `expTiltMeasure`
for any parameter-dependent regression coefficients `β : Θ → Fin d → ℝ` and scale `σ : Θ → ℝ`. -/
theorem logNormal_qr_suffstat_expTilt_eq {Θ : Type*} [MeasurableSpace Θ] {N d : ℕ}
    (base : Measure Θ)
    (y : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (β : Θ → Fin d → ℝ) (βHat : Fin d → ℝ) (σ : Θ → ℝ)
    (hQR : R.transpose * R = X.transpose * X)
    (hnorm : ∀ j : Fin d, ∑ i : Fin N, X i j * (Real.log (y i) - (X.mulVec βHat) i) = 0) :
    expTiltMeasure base (fun θ =>
      ∑ i : Fin N,
        (-Real.log (y i) - Real.log (σ θ * Real.sqrt (2 * Real.pi)) -
          (Real.log (y i) - (X.mulVec (β θ)) i) ^ 2 / (2 * (σ θ) ^ 2))) =
    expTiltMeasure base (fun θ =>
      (-∑ i : Fin N, Real.log (y i)) - (N : ℝ) * Real.log (σ θ * Real.sqrt (2 * Real.pi)) -
        ((∑ i : Fin N, (Real.log (y i) - (X.mulVec βHat) i) ^ 2) +
          ∑ j : Fin d, ((R.mulVec (β θ - βHat)) j) ^ 2) / (2 * (σ θ) ^ 2)) := by
  exact (AlgCert.ofEq (base := base) fun θ =>
    logNormal_qr_suffstat_eq y X R (β θ) βHat (σ θ) hQR hnorm).withDensity_eq

/-- **Measure-Level Guarded `LogNormal` QR Sufficient-Statistic Soundness (`logNormal_qr_suffstat_measure_eq`):**
Under strictly positive observations (`∀ i, 0 < y i`), strictly positive scale (`∀ θ, 0 < σ θ`),
the Gram identity `hQR : Rᵀ R = Xᵀ X`, and the normal equations `hnorm`, the unnormalized
posterior measure formed by the guarded product of `logNormalPdf` densities equals the QR
sufficient-statistic `expTiltMeasure` identically (enabling `O(d²)` per-parameter evaluation
once the data-only statistics are precomputed). -/
theorem logNormal_qr_suffstat_measure_eq {Θ : Type*} [MeasurableSpace Θ] {N d : ℕ}
    (base : Measure Θ)
    (y : Fin N → ℝ) (X : Matrix (Fin N) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (β : Θ → Fin d → ℝ) (βHat : Fin d → ℝ) (σ : Θ → ℝ)
    (hy : ∀ i, 0 < y i) (hσ : ∀ θ, 0 < σ θ)
    (hQR : R.transpose * R = X.transpose * X)
    (hnorm : ∀ j : Fin d, ∑ i : Fin N, X i j * (Real.log (y i) - (X.mulVec βHat) i) = 0) :
    base.withDensity (fun θ => ∏ i : Fin N, logNormalPdf ((X.mulVec (β θ)) i) (σ θ) (y i)) =
      expTiltMeasure base (fun θ =>
        (-∑ i : Fin N, Real.log (y i)) - (N : ℝ) * Real.log (σ θ * Real.sqrt (2 * Real.pi)) -
          ((∑ i : Fin N, (Real.log (y i) - (X.mulVec βHat) i) ^ 2) +
            ∑ j : Fin d, ((R.mulVec (β θ - βHat)) j) ^ 2) / (2 * (σ θ) ^ 2)) := by
  unfold expTiltMeasure
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have hterm : ∀ i : Fin N,
      logNormalPdf ((X.mulVec (β θ)) i) (σ θ) (y i) =
        ENNReal.ofReal
          (Real.exp (-Real.log (y i) - Real.log (σ θ * Real.sqrt (2 * Real.pi)) -
            (Real.log (y i) - (X.mulVec (β θ)) i) ^ 2 / (2 * (σ θ) ^ 2))) := fun i =>
    logNormalPdf_eq_ofReal_exp (hy i) (hσ θ)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    logNormal_qr_suffstat_eq y X R (β θ) βHat (σ θ) hQR hnorm]

/-! ## Part 3: Greenlight #2 Ranged Plated `select()` Mask-Equivalence & Input-Masking Soundness -/

/-! ### Section 3.1: Real-Valued Plated `select()`, Strict Ties, Measure & Branch-Local `fderiv` -/

/-- Strict positive threshold mask matching IEEE `r > 0.0`: returns `true` iff `0 < r`, routing
exact ties `r = 0` deterministically to `false`. -/
def strictPosMask (r : ℝ) : Bool :=
  decide (0 < r)

/-- Exact tie `r = 0` routes deterministically to the `false` branch under `strictPosMask`. -/
theorem strictPosMask_zero : strictPosMask 0 = false := by
  simp [strictPosMask]

/-- `strictPosMask r = true ↔ 0 < r`. -/
theorem strictPosMask_eq_true_iff (r : ℝ) : strictPosMask r = true ↔ 0 < r := by
  simp [strictPosMask]

/-- `strictPosMask r = false ↔ r ≤ 0`. -/
theorem strictPosMask_eq_false_iff (r : ℝ) : strictPosMask r = false ↔ r ≤ 0 := by
  simp [strictPosMask]

/-- Real `0/1` indicator corresponding to a Boolean mask bit (`true ↦ 1`, `false ↦ 0`). -/
def maskIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

/-- **Plated `select()` Sum Partition (`ranged_select_sum_partition`):**
Summing `if cond i then a i else b i` over `Fin N` partitions identically into the sum of `a`
over the `cond i = true` indices plus the sum of `b` over the `cond i = false` indices. -/
theorem ranged_select_sum_partition {N : ℕ} (cond : Fin N → Bool) (a b : Fin N → ℝ) :
    (∑ i : Fin N, if cond i then a i else b i) =
      (∑ i ∈ Finset.univ.filter (fun i => cond i = true), a i) +
      (∑ i ∈ Finset.univ.filter (fun i => cond i = false), b i) := by
  rw [Finset.sum_ite]
  have hfalse : Finset.univ.filter (fun i : Fin N => ¬ cond i = true) =
      Finset.univ.filter (fun i : Fin N => cond i = false) := by
    ext i
    simp
  rw [hfalse]

/-- **Pointwise Indicator-Blend Equivalence (`ranged_select_indicator_blend`):**
Over exact `ℝ`, `if c then a else b` equals `maskIndicator c * a + (1 - maskIndicator c) * b`. -/
theorem ranged_select_indicator_blend (c : Bool) (a b : ℝ) :
    (if c then a else b) = maskIndicator c * a + (1 - maskIndicator c) * b := by
  cases c <;> simp [maskIndicator]

/-- **Plated Sum Indicator-Blend Equivalence (`ranged_select_sum_indicator_blend`):**
Over exact `ℝ`, summing `if cond i then a i else b i` over `Fin N` equals summing the `0/1`
indicator blend `maskIndicator (cond i) * a i + (1 - maskIndicator (cond i)) * b i`. -/
theorem ranged_select_sum_indicator_blend {N : ℕ} (cond : Fin N → Bool) (a b : Fin N → ℝ) :
    (∑ i : Fin N, if cond i then a i else b i) =
      ∑ i : Fin N, (maskIndicator (cond i) * a i + (1 - maskIndicator (cond i)) * b i) := by
  refine Finset.sum_congr rfl fun i _ => ranged_select_indicator_blend (cond i) (a i) (b i)

/-- **Measure-Level Plated `select()` Indicator-Blend Invariance (`ranged_select_measure_eq`):**
Over exact `ℝ`, replacing plated `if cond θ i then a i θ else b i θ` log-density sums with the
`0/1` indicator-blended sum preserves `expTiltMeasure` identically via `AlgCert.ofEq`. -/
theorem ranged_select_measure_eq {Θ : Type*} [MeasurableSpace Θ] {N : ℕ}
    (base : Measure Θ) (cond : Θ → Fin N → Bool) (a b : Fin N → Θ → ℝ) :
    expTiltMeasure base (fun θ => ∑ i : Fin N, if cond θ i then a i θ else b i θ) =
      expTiltMeasure base (fun θ =>
        ∑ i : Fin N,
          (maskIndicator (cond θ i) * a i θ + (1 - maskIndicator (cond θ i)) * b i θ)) := by
  exact (AlgCert.ofEq (base := base) fun θ =>
    ranged_select_sum_indicator_blend (cond θ) (fun i => a i θ) (fun i => b i θ)).withDensity_eq

/-- **Measure-Level Plated `select()` Partition Invariance (`ranged_select_partition_measure_eq`):**
Over exact `ℝ`, partitioning a plated `select()` sum into `true`-masked and `false`-masked
sub-sums preserves `expTiltMeasure` identically via `AlgCert.ofEq`. -/
theorem ranged_select_partition_measure_eq {Θ : Type*} [MeasurableSpace Θ] {N : ℕ}
    (base : Measure Θ) (cond : Θ → Fin N → Bool) (a b : Fin N → Θ → ℝ) :
    expTiltMeasure base (fun θ => ∑ i : Fin N, if cond θ i then a i θ else b i θ) =
      expTiltMeasure base (fun θ =>
        (∑ i ∈ Finset.univ.filter (fun i => cond θ i = true), a i θ) +
        (∑ i ∈ Finset.univ.filter (fun i => cond θ i = false), b i θ)) := by
  exact (AlgCert.ofEq (base := base) fun θ =>
    ranged_select_sum_partition (cond θ) (fun i => a i θ) (fun i => b i θ)).withDensity_eq

/-- **Branch-Local Fréchet Derivative of Plated `select()` (`ranged_select_fderiv_eq`):**
At any point `θ` where every mask bit `x ↦ cond x i` is locally constant in a neighborhood of `θ`
(`EventuallyEq` along `nhds θ`) and each active branch (`a i` when `cond θ i = true`, `b i` when
`cond θ i = false`) is differentiable at `θ`, the Fréchet derivative `fderiv ℝ` of the plated
`select()` sum equals the branch-selected sum of branch `fderiv`s.
Note: this theorem requires local constancy of `cond` at `θ` and does NOT claim differentiability
at threshold tie points where `cond` switches branches. -/
theorem ranged_select_fderiv_eq {d N : ℕ}
    (cond : (Fin d → ℝ) → Fin N → Bool)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (hconst : ∀ i : Fin N, (fun x => cond x i) =ᶠ[nhds θ] (fun _ => cond θ i))
    (ha : ∀ i : Fin N, cond θ i = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, cond θ i = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if cond x i then a i x else b i x) θ =
      ∑ i : Fin N, if cond θ i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun x => if cond x i then a i x else b i x)
        (if cond θ i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ) θ := by
    intro i _
    have heq : (fun x => if cond x i then a i x else b i x) =ᶠ[nhds θ]
        (fun x => if cond θ i then a i x else b i x) :=
      (hconst i).mono fun x hx => by simp [hx]
    have hbase : HasFDerivAt (fun x => if cond θ i then a i x else b i x)
        (if cond θ i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ) θ := by
      cases hc : cond θ i
      · simpa using (hb i hc).hasFDerivAt
      · simpa using (ha i hc).hasFDerivAt
    exact hbase.congr_of_eventuallyEq heq
  exact (HasFDerivAt.fun_sum hterm).fderiv

/-- **Branch-Local Fréchet Derivative for `Stage::Data` Masks (`ranged_select_stageData_fderiv_eq`):**
Specialization of `ranged_select_fderiv_eq` to a `θ`-independent (`Stage::Data`) mask
`cond : Fin N → Bool`, holding at every `θ` where the active branches are differentiable. -/
theorem ranged_select_stageData_fderiv_eq {d N : ℕ}
    (cond : Fin N → Bool)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (ha : ∀ i : Fin N, cond i = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, cond i = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if cond i then a i x else b i x) θ =
      ∑ i : Fin N, if cond i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ :=
  ranged_select_fderiv_eq (fun _ => cond) a b θ (fun _ => Filter.EventuallyEq.rfl) ha hb

/-- **Local Constancy of `strictPosMask ∘ r` Away From Ties (`strictPosMask_eventuallyEq_of_ne_zero`):**
If `r` is continuous at `θ` and `r θ ≠ 0`, then `x ↦ strictPosMask (r x)` is locally constant
in a neighborhood of `θ`. -/
theorem strictPosMask_eventuallyEq_of_ne_zero {d : ℕ}
    (r : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    (hcont : ContinuousAt r θ) (hne : r θ ≠ 0) :
    (fun x => strictPosMask (r x)) =ᶠ[nhds θ] (fun _ => strictPosMask (r θ)) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmem : r ⁻¹' Set.Iio 0 ∈ nhds θ :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
    exact Filter.mem_of_superset hmem fun x hx => by
      change strictPosMask (r x) = strictPosMask (r θ)
      have hxle : r x ≤ 0 := le_of_lt (Set.mem_Iio.mp hx)
      have hθle : r θ ≤ 0 := le_of_lt hneg
      rw [(strictPosMask_eq_false_iff (r x)).mpr hxle, (strictPosMask_eq_false_iff (r θ)).mpr hθle]
  · have hmem : r ⁻¹' Set.Ioi 0 ∈ nhds θ :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    exact Filter.mem_of_superset hmem fun x hx => by
      change strictPosMask (r x) = strictPosMask (r θ)
      have hxpos : 0 < r x := Set.mem_Ioi.mp hx
      rw [(strictPosMask_eq_true_iff (r x)).mpr hxpos, (strictPosMask_eq_true_iff (r θ)).mpr hpos]

/-- **Branch-Local Fréchet Derivative for Strict Threshold `r_i(θ) > 0` Away From Ties
(`ranged_select_strictPos_fderiv_eq`):**
For continuous thresholds `r i` satisfying the non-tie hypothesis `∀ i, r i θ ≠ 0`, together
with active-branch differentiability (`ha` on `true` lanes and `hb` on `false` lanes), the
Fréchet derivative of `∑ i, if strictPosMask (r i x) then a i x else b i x` at `θ` equals the
branch-selected sum of branch `fderiv`s. Tie points `r i θ = 0` are explicitly excluded. -/
theorem ranged_select_strictPos_fderiv_eq {d N : ℕ}
    (r : Fin N → (Fin d → ℝ) → ℝ)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (hcont : ∀ i : Fin N, ContinuousAt (r i) θ)
    (hnotie : ∀ i : Fin N, r i θ ≠ 0)
    (ha : ∀ i : Fin N, strictPosMask (r i θ) = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, strictPosMask (r i θ) = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if strictPosMask (r i x) then a i x else b i x) θ =
      ∑ i : Fin N, if strictPosMask (r i θ) then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ :=
  ranged_select_fderiv_eq (fun x i => strictPosMask (r i x)) a b θ
    (fun i => strictPosMask_eventuallyEq_of_ne_zero (r i) θ (hcont i) (hnotie i)) ha hb

/-! ### Section 3.2: Partial / Faulting `Option ℝ` Model & Input-Masking Soundness -/

/-- Partial real value: `some r` denotes a finite real value and `none` models a domain fault,
`NaN`, or non-finite value. -/
abbrev Val := Option ℝ

/-- Strict fault-propagating addition on `Val`: returns `none` if either operand is `none`. -/
def addVal : Val → Val → Val
  | some x, some y => some (x + y)
  | _, _ => none

/-- Strict fault-propagating multiplication on `Val`: returns `none` if either operand is `none`
(so `mulVal (some 0) none = none`, modeling IEEE-754 `0.0 * NaN = NaN`). -/
def mulVal : Val → Val → Val
  | some x, some y => some (x * y)
  | _, _ => none

/-- Fault-non-propagating lane-select semantics on `Option Bool` and already-supplied `Val`
arguments (modeling value-level fault isolation rather than operational call-by-name skipping):
- `some true` returns `t` without propagating a fault (`none`) in `f`,
- `some false` returns `f` without propagating a fault (`none`) in `t`,
- `none` (`NaN` condition) propagates `none`. -/
def selectVal : Option Bool → Val → Val → Val
  | some true, t, _ => t
  | some false, _, f => f
  | none, _, _ => none

/-- Strict arithmetic `0/1` output-blend on `Val` (`m * t + (1 - m) * f`): unlike `selectVal`,
this evaluates `mulVal (some 0)` against the unselected branch and therefore faults (`none`) if
an unselected branch produces `none`. -/
def blendVal : Option Bool → Val → Val → Val
  | some true, t, f => addVal (mulVal (some 1) t) (mulVal (some 0) f)
  | some false, t, f => addVal (mulVal (some 0) t) (mulVal (some 1) f)
  | none, _, _ => none

/-- Domain-guarded logarithm on `Val`: returns `some (Real.log r)` iff input is `some r` with
`0 < r`, and `none` otherwise. -/
def safeLogVal : Val → Val
  | some r => if 0 < r then some (Real.log r) else none
  | none => none

/-- Domain-guarded division on `Val`: returns `some (a / b)` iff inputs are `some a`, `some b`
with `b ≠ 0`, and `none` otherwise. -/
def safeDivVal : Val → Val → Val
  | some a, some b => if b ≠ 0 then some (a / b) else none
  | _, _ => none

/-- Domain-guarded square root on `Val`: returns `some (Real.sqrt r)` iff input is `some r` with
`0 ≤ r`, and `none` otherwise. -/
def safeSqrtVal : Val → Val
  | some r => if 0 ≤ r then some (Real.sqrt r) else none
  | none => none

/-- Masked adjoint branch selector: routes adjoints via `selectVal` rather than multiplying an
unselected branch adjoint by `0`. -/
def adjointSelectVal (c : Option Bool) (gt gf : Val) : Val :=
  selectVal c gt gf

/-- **Sufficiency of Non-Faulting Unselected Branches for Arithmetic `blendVal`:**
Whenever the unselected branch is guaranteed non-faulting (`t.isSome` when `c = some false`, and
`f.isSome` when `c = some true`), strict arithmetic `0/1` blending `blendVal c t f` equals lazy
`selectVal c t f` identically (including `c = none` and faults on the selected branch). -/
theorem blendVal_eq_selectVal_of_nonfaulting (c : Option Bool) (t f : Val)
    (ht : c = some false → t.isSome = true) (hf : c = some true → f.isSome = true) :
    blendVal c t f = selectVal c t f := by
  cases c with
  | none => rfl
  | some b =>
    cases b
    · have ht' : t.isSome = true := ht rfl
      cases t with
      | none => simp at ht'
      | some xt =>
        cases f with
        | none => rfl
        | some xf => simp [blendVal, selectVal, addVal, mulVal]
    · have hf' : f.isSome = true := hf rfl
      cases f with
      | none => simp at hf'
      | some xf =>
        cases t with
        | none => rfl
        | some xt => simp [blendVal, selectVal, addVal, mulVal]

/-- **Input-Masking Soundness for `safeLogVal` (`input_mask_safeLogVal_sound`):**
For any safe dummy input `x_safe > 0` and any `c : Option Bool`, `x y : Val`:
1. Evaluating `safeLogVal` on the masked input `selectVal c x (some x_safe)` and selecting the
   output equals lazy `selectVal c (safeLogVal x) y` across `some true`, `some false` (even when
   `x` is non-positive or `none`), and `none`.
2. On the unselected branch (`c = some false`), the eager masked evaluation
   `safeLogVal (selectVal c x (some x_safe))` is guaranteed non-faulting (`isSome = true`). -/
theorem input_mask_safeLogVal_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 < x_safe) :
    selectVal c (safeLogVal (selectVal c x (some x_safe))) y =
      selectVal c (safeLogVal x) y ∧
    (c = some false → (safeLogVal (selectVal c x (some x_safe))).isSome = true) := by
  cases c with
  | none => simp [selectVal]
  | some b =>
    cases b <;> simp [selectVal, safeLogVal, hsafe]

/-- **Input-Masking Soundness for `safeDivVal` (`input_mask_safeDivVal_sound`):**
For any safe dummy inputs `a_safe, b_safe : ℝ` with `b_safe ≠ 0` and any `c : Option Bool`,
`a b y : Val`:
1. Evaluating `safeDivVal` on masked inputs `(selectVal c a (some a_safe), selectVal c b (some b_safe))`
   and selecting the output equals lazy `selectVal c (safeDivVal a b) y` across all `c`.
2. On the unselected branch (`c = some false`), the eager masked division is guaranteed
   non-faulting (`isSome = true`). -/
theorem input_mask_safeDivVal_sound (c : Option Bool) (a b y : Val)
    (a_safe b_safe : ℝ) (hbsafe : b_safe ≠ 0) :
    selectVal c
      (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))) y =
      selectVal c (safeDivVal a b) y ∧
    (c = some false →
      (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))).isSome = true) := by
  cases c with
  | none => simp [selectVal]
  | some flag =>
    cases flag <;> simp [selectVal, safeDivVal, hbsafe]

/-- **Input-Masking Soundness for `safeSqrtVal` (`input_mask_safeSqrtVal_sound`):**
For any safe dummy input `x_safe ≥ 0` and any `c : Option Bool`, `x y : Val`:
1. Evaluating `safeSqrtVal` on the masked input `selectVal c x (some x_safe)` and selecting the
   output equals lazy `selectVal c (safeSqrtVal x) y` across all `c`.
2. On the unselected branch (`c = some false`), the eager masked square root is guaranteed
   non-faulting (`isSome = true`). -/
theorem input_mask_safeSqrtVal_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 ≤ x_safe) :
    selectVal c (safeSqrtVal (selectVal c x (some x_safe))) y =
      selectVal c (safeSqrtVal x) y ∧
    (c = some false → (safeSqrtVal (selectVal c x (some x_safe))).isSome = true) := by
  cases c with
  | none => simp [selectVal]
  | some b =>
    cases b <;> simp [selectVal, safeSqrtVal, hsafe]

/-- **Input-Masked Arithmetic Blend Soundness for `safeLogVal` (`input_mask_safeLogVal_blend_sound`):**
With `x_safe > 0` and a non-faulting `false`-branch output on active `true` lanes
(`hy : c = some true → y.isSome = true`), even strict arithmetic `blendVal` of input-masked
`safeLogVal` equals lazy `selectVal c (safeLogVal x) y` identically. -/
theorem input_mask_safeLogVal_blend_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 < x_safe) (hy : c = some true → y.isSome = true) :
    blendVal c (safeLogVal (selectVal c x (some x_safe))) y =
      selectVal c (safeLogVal x) y := by
  have h := input_mask_safeLogVal_sound c x y x_safe hsafe
  rw [blendVal_eq_selectVal_of_nonfaulting c _ y h.2 hy, h.1]

/-- **Input-Masked Arithmetic Blend Soundness for `safeDivVal` (`input_mask_safeDivVal_blend_sound`):**
With `b_safe ≠ 0` and `hy : c = some true → y.isSome = true`, strict arithmetic `blendVal` of
input-masked `safeDivVal` equals lazy `selectVal c (safeDivVal a b) y` identically. -/
theorem input_mask_safeDivVal_blend_sound (c : Option Bool) (a b y : Val)
    (a_safe b_safe : ℝ) (hbsafe : b_safe ≠ 0) (hy : c = some true → y.isSome = true) :
    blendVal c (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))) y =
      selectVal c (safeDivVal a b) y := by
  have h := input_mask_safeDivVal_sound c a b y a_safe b_safe hbsafe
  rw [blendVal_eq_selectVal_of_nonfaulting c _ y h.2 hy, h.1]

/-- **Input-Masked Arithmetic Blend Soundness for `safeSqrtVal` (`input_mask_safeSqrtVal_blend_sound`):**
With `x_safe ≥ 0` and `hy : c = some true → y.isSome = true`, strict arithmetic `blendVal` of
input-masked `safeSqrtVal` equals lazy `selectVal c (safeSqrtVal x) y` identically. -/
theorem input_mask_safeSqrtVal_blend_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 ≤ x_safe) (hy : c = some true → y.isSome = true) :
    blendVal c (safeSqrtVal (selectVal c x (some x_safe))) y =
      selectVal c (safeSqrtVal x) y := by
  have h := input_mask_safeSqrtVal_sound c x y x_safe hsafe
  rw [blendVal_eq_selectVal_of_nonfaulting c _ y h.2 hy, h.1]

/-- **Masked Adjoint Selection Soundness (`adjointSelectVal_sound`):**
`adjointSelectVal` returns `gt` when `c = some true` (ignoring any fault in `gf`), `gf` when
`c = some false` (ignoring any fault in `gt`), and `none` when `c = none`. -/
theorem adjointSelectVal_sound (gt gf : Val) :
    adjointSelectVal (some true) gt gf = gt ∧
    adjointSelectVal (some false) gt gf = gf ∧
    adjointSelectVal none gt gf = none :=
  ⟨rfl, rfl, rfl⟩

/-- **Adjoint Selection Avoids `0 * none` Corruption (`adjointSelectVal_avoids_zero_mul_fault`):**
When the `true` branch adjoint faults (`none`) on a `false` lane (`c = some false`),
`adjointSelectVal` preserves `some g`, whereas arithmetic `0 * none + 1 * g` collapses to `none`. -/
theorem adjointSelectVal_avoids_zero_mul_fault (g : ℝ) :
    adjointSelectVal (some false) none (some g) = some g ∧
    addVal (mulVal (some 0) none) (mulVal (some 1) (some g)) = none :=
  ⟨rfl, rfl⟩

/-- **Counterexample (`output_only_mask_faults_on_unselected_branch`):**
Masking only the output by multiplying the unselected branch by `0` fails on out-of-domain inputs:
`mulVal (some 0) (safeLogVal (some (-1))) = none ≠ some 0`, modeling IEEE-754 `0.0 * NaN = NaN`
and ruling out naive arithmetic `0/1` output masking without prior input-masking or
`CondBranch` fallback before domain-partial ops. -/
theorem output_only_mask_faults_on_unselected_branch :
    mulVal (some 0) (safeLogVal (some (-1))) = none ∧
    mulVal (some 0) (safeLogVal (some (-1))) ≠ some 0 := by
  have hnot : ¬ (0 < (-1 : ℝ)) := by norm_num
  simp [safeLogVal, mulVal, hnot]

end NumenomicsPPL
