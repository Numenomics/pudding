import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import NumenomicsPPL.AlgRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.LoweringAlgebraV09`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Part 1: `#348` Branchless Guard Hoisting, `Stage::Data` Hoisting & Plate-Batch SIMD Tiling -/

def guardedPlateWeight {Θ Y : Type*} {N : ℕ}
    (inDomain : Θ → Y → Prop) [∀ θ y, Decidable (inDomain θ y)]
    (body : Θ → Y → ℝ) (y : Fin N → Y) (θ : Θ) : ℝ≥0∞ :=
  ∏ i : Fin N, if inDomain θ (y i) then ENNReal.ofReal (Real.exp (body θ (y i))) else 0

def branchlessPlateWeight {Θ Y : Type*} {N : ℕ}
    (body : Θ → Y → ℝ) (y : Fin N → Y) (θ : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i : Fin N, body θ (y i)))

theorem condBranch_to_assertPosFinite_eq {Θ Y : Type*} {N : ℕ}
    (inDomain : Θ → Y → Prop) [∀ θ y, Decidable (inDomain θ y)]
    (dataOk : Y → Prop) (paramOk : Θ → Prop)
    (body : Θ → Y → ℝ) (y : Fin N → Y)
    (hdata : ∀ i, dataOk (y i))
    (hparam : ∀ θ, paramOk θ)
    (himp : ∀ θ yi, paramOk θ → dataOk yi → inDomain θ yi)
    (θ : Θ) :
    guardedPlateWeight inDomain body y θ = branchlessPlateWeight body y θ := by
  sorry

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
  sorry

theorem exp_bijector_discharges_pos_guards (η₁ η₂ y : ℝ) :
    0 < Real.exp η₁ ∧
    (0 < y → 0 < Real.exp η₁ ∧ 0 < Real.exp η₂ ∧ 0 < y) ∧
    (0 < y ∧ y < 1 → 0 < Real.exp η₁ ∧ 0 < Real.exp η₂ ∧ 0 < y ∧ y < 1) ∧
    (0 ≤ y → 0 < Real.exp η₁ ∧ 0 ≤ y) := by
  sorry

theorem unsafe_guard_drop_corrupts_measure :
    let inDomain : Unit → ℝ → Prop := fun _ yi => 0 < yi
    let body : Unit → ℝ → ℝ := fun _ _ => 0
    let y : Fin 1 → ℝ := fun _ => -1
    guardedPlateWeight inDomain body y () ≠ branchlessPlateWeight body y () := by
  sorry

theorem stageData_hoist_fderiv_eq {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (hf : DifferentiableAt ℝ f θ) :
    fderiv ℝ (fun x => c + f x) θ = fderiv ℝ f θ := by
  sorry

theorem stageData_hoist_expTilt_mul {X : Type*} [MeasurableSpace X]
    (base : Measure X) (c : ℝ) (f : X → ℝ) :
    expTiltMeasure base (fun x => c + f x) =
      ENNReal.ofReal (Real.exp c) • expTiltMeasure base f := by
  sorry

theorem plate_batch_sum_eq {B W : ℕ} (f : Fin (B * W) → ℝ) :
    (∑ b : Fin B, ∑ w : Fin W, f (finProdFinEquiv (b, w))) = ∑ k : Fin (B * W), f k := by
  sorry

theorem plate_batch_measure_eq {X : Type*} [MeasurableSpace X] {B W : ℕ}
    (base : Measure X) (term : Fin (B * W) → X → ℝ) :
    expTiltMeasure base (fun x => ∑ b : Fin B, ∑ w : Fin W, term (finProdFinEquiv (b, w)) x) =
      expTiltMeasure base (fun x => ∑ k : Fin (B * W), term k x) := by
  sorry

theorem exp_real_range_and_extremes :
    (∀ η : ℝ, -700 ≤ η → η ≤ 700 →
      0 < Real.exp (-700) ∧ Real.exp (-700) ≤ Real.exp η ∧ Real.exp η ≤ Real.exp 700) ∧
    (∀ M : ℝ, 0 < M → ∃ η : ℝ, M < Real.exp η) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, Real.exp η < ε) := by
  sorry

/-! ## Part 2: Greenlight #1 Real-Crate Algebraic & AD Identities -/

theorem softplus_branchless_eq (x : ℝ) :
    max 0 x + Real.log (1 + Real.exp (-|x|)) = Real.log (1 + Real.exp x) := by
  sorry

theorem logAddExp_branchless_eq (a b : ℝ) :
    max a b + Real.log (1 + Real.exp (-|a - b|)) = Real.log (Real.exp a + Real.exp b) := by
  sorry

theorem softplus_branchless_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t => max 0 t + Real.log (1 + Real.exp (-|t|)))
      (Real.exp x / (1 + Real.exp x)) x := by
  sorry

theorem log1pSq_overflow_free_eq {x : ℝ} (hx : x ≠ 0) :
    2 * Real.log |x| + Real.log (1 + (1 / x) ^ 2) = Real.log (1 + x ^ 2) := by
  sorry

theorem hasDerivAt_log1pSq (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) (2 * x / (1 + x ^ 2)) x := by
  sorry

theorem hasDerivAt_log1pSq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2))
      (2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  sorry

theorem beta_mean_prec_logGamma_cancel_eq (c p : ℝ) :
    Real.log (Real.Gamma (c * p + c * (1 - p))) = Real.log (Real.Gamma c) := by
  sorry

theorem vmath_logGamma_recurrence_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (Real.Gamma (x + n)) =
      Real.log (Real.Gamma x) + ∑ k ∈ Finset.range n, Real.log (x + k) := by
  sorry

def logNormalPdf (μ σ y : ℝ) : ℝ≥0∞ :=
  if 0 < y ∧ 0 < σ then
    ENNReal.ofReal
      ((y * (σ * Real.sqrt (2 * Real.pi)))⁻¹ *
        Real.exp (-((Real.log y - μ) ^ 2 / (2 * σ ^ 2))))
  else 0

theorem logNormalPdf_eq_ofReal_exp {μ σ y : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    logNormalPdf μ σ y =
      ENNReal.ofReal
        (Real.exp (-Real.log y - Real.log (σ * Real.sqrt (2 * Real.pi)) -
          (Real.log y - μ) ^ 2 / (2 * σ ^ 2))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ## Part 3: Greenlight #2 Ranged Plated `select()` Mask-Equivalence & Input-Masking Soundness -/

/-! ### Section 3.1: Real-Valued Plated `select()`, Strict Ties, Measure & Branch-Local `fderiv` -/

def strictPosMask (r : ℝ) : Bool :=
  decide (0 < r)

theorem strictPosMask_zero : strictPosMask 0 = false := by
  sorry

theorem strictPosMask_eq_true_iff (r : ℝ) : strictPosMask r = true ↔ 0 < r := by
  sorry

theorem strictPosMask_eq_false_iff (r : ℝ) : strictPosMask r = false ↔ r ≤ 0 := by
  sorry

def maskIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

theorem ranged_select_sum_partition {N : ℕ} (cond : Fin N → Bool) (a b : Fin N → ℝ) :
    (∑ i : Fin N, if cond i then a i else b i) =
      (∑ i ∈ Finset.univ.filter (fun i => cond i = true), a i) +
      (∑ i ∈ Finset.univ.filter (fun i => cond i = false), b i) := by
  sorry

theorem ranged_select_indicator_blend (c : Bool) (a b : ℝ) :
    (if c then a else b) = maskIndicator c * a + (1 - maskIndicator c) * b := by
  sorry

theorem ranged_select_sum_indicator_blend {N : ℕ} (cond : Fin N → Bool) (a b : Fin N → ℝ) :
    (∑ i : Fin N, if cond i then a i else b i) =
      ∑ i : Fin N, (maskIndicator (cond i) * a i + (1 - maskIndicator (cond i)) * b i) := by
  sorry

theorem ranged_select_measure_eq {Θ : Type*} [MeasurableSpace Θ] {N : ℕ}
    (base : Measure Θ) (cond : Θ → Fin N → Bool) (a b : Fin N → Θ → ℝ) :
    expTiltMeasure base (fun θ => ∑ i : Fin N, if cond θ i then a i θ else b i θ) =
      expTiltMeasure base (fun θ =>
        ∑ i : Fin N,
          (maskIndicator (cond θ i) * a i θ + (1 - maskIndicator (cond θ i)) * b i θ)) := by
  sorry

theorem ranged_select_partition_measure_eq {Θ : Type*} [MeasurableSpace Θ] {N : ℕ}
    (base : Measure Θ) (cond : Θ → Fin N → Bool) (a b : Fin N → Θ → ℝ) :
    expTiltMeasure base (fun θ => ∑ i : Fin N, if cond θ i then a i θ else b i θ) =
      expTiltMeasure base (fun θ =>
        (∑ i ∈ Finset.univ.filter (fun i => cond θ i = true), a i θ) +
        (∑ i ∈ Finset.univ.filter (fun i => cond θ i = false), b i θ)) := by
  sorry

theorem ranged_select_fderiv_eq {d N : ℕ}
    (cond : (Fin d → ℝ) → Fin N → Bool)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (hconst : ∀ i : Fin N, (fun x => cond x i) =ᶠ[nhds θ] (fun _ => cond θ i))
    (ha : ∀ i : Fin N, cond θ i = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, cond θ i = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if cond x i then a i x else b i x) θ =
      ∑ i : Fin N, if cond θ i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ := by
  sorry

theorem ranged_select_stageData_fderiv_eq {d N : ℕ}
    (cond : Fin N → Bool)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (ha : ∀ i : Fin N, cond i = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, cond i = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if cond i then a i x else b i x) θ =
      ∑ i : Fin N, if cond i then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ := by
  sorry

theorem strictPosMask_eventuallyEq_of_ne_zero {d : ℕ}
    (r : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    (hcont : ContinuousAt r θ) (hne : r θ ≠ 0) :
    (fun x => strictPosMask (r x)) =ᶠ[nhds θ] (fun _ => strictPosMask (r θ)) := by
  sorry

theorem ranged_select_strictPos_fderiv_eq {d N : ℕ}
    (r : Fin N → (Fin d → ℝ) → ℝ)
    (a b : Fin N → (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ)
    (hcont : ∀ i : Fin N, ContinuousAt (r i) θ)
    (hnotie : ∀ i : Fin N, r i θ ≠ 0)
    (ha : ∀ i : Fin N, strictPosMask (r i θ) = true → DifferentiableAt ℝ (a i) θ)
    (hb : ∀ i : Fin N, strictPosMask (r i θ) = false → DifferentiableAt ℝ (b i) θ) :
    fderiv ℝ (fun x => ∑ i : Fin N, if strictPosMask (r i x) then a i x else b i x) θ =
      ∑ i : Fin N, if strictPosMask (r i θ) then fderiv ℝ (a i) θ else fderiv ℝ (b i) θ := by
  sorry

/-! ### Section 3.2: Partial / Faulting `Option ℝ` Model & Input-Masking Soundness -/

abbrev Val := Option ℝ

def addVal : Val → Val → Val
  | some x, some y => some (x + y)
  | _, _ => none

def mulVal : Val → Val → Val
  | some x, some y => some (x * y)
  | _, _ => none

def selectVal : Option Bool → Val → Val → Val
  | some true, t, _ => t
  | some false, _, f => f
  | none, _, _ => none

def blendVal : Option Bool → Val → Val → Val
  | some true, t, f => addVal (mulVal (some 1) t) (mulVal (some 0) f)
  | some false, t, f => addVal (mulVal (some 0) t) (mulVal (some 1) f)
  | none, _, _ => none

def safeLogVal : Val → Val
  | some r => if 0 < r then some (Real.log r) else none
  | none => none

def safeDivVal : Val → Val → Val
  | some a, some b => if b ≠ 0 then some (a / b) else none
  | _, _ => none

def safeSqrtVal : Val → Val
  | some r => if 0 ≤ r then some (Real.sqrt r) else none
  | none => none

def adjointSelectVal (c : Option Bool) (gt gf : Val) : Val :=
  selectVal c gt gf

theorem blendVal_eq_selectVal_of_nonfaulting (c : Option Bool) (t f : Val)
    (ht : c = some false → t.isSome = true) (hf : c = some true → f.isSome = true) :
    blendVal c t f = selectVal c t f := by
  sorry

theorem input_mask_safeLogVal_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 < x_safe) :
    selectVal c (safeLogVal (selectVal c x (some x_safe))) y =
      selectVal c (safeLogVal x) y ∧
    (c = some false → (safeLogVal (selectVal c x (some x_safe))).isSome = true) := by
  sorry

theorem input_mask_safeDivVal_sound (c : Option Bool) (a b y : Val)
    (a_safe b_safe : ℝ) (hbsafe : b_safe ≠ 0) :
    selectVal c
      (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))) y =
      selectVal c (safeDivVal a b) y ∧
    (c = some false →
      (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))).isSome = true) := by
  sorry

theorem input_mask_safeSqrtVal_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 ≤ x_safe) :
    selectVal c (safeSqrtVal (selectVal c x (some x_safe))) y =
      selectVal c (safeSqrtVal x) y ∧
    (c = some false → (safeSqrtVal (selectVal c x (some x_safe))).isSome = true) := by
  sorry

theorem input_mask_safeLogVal_blend_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 < x_safe) (hy : c = some true → y.isSome = true) :
    blendVal c (safeLogVal (selectVal c x (some x_safe))) y =
      selectVal c (safeLogVal x) y := by
  sorry

theorem input_mask_safeDivVal_blend_sound (c : Option Bool) (a b y : Val)
    (a_safe b_safe : ℝ) (hbsafe : b_safe ≠ 0) (hy : c = some true → y.isSome = true) :
    blendVal c (safeDivVal (selectVal c a (some a_safe)) (selectVal c b (some b_safe))) y =
      selectVal c (safeDivVal a b) y := by
  sorry

theorem input_mask_safeSqrtVal_blend_sound (c : Option Bool) (x y : Val)
    (x_safe : ℝ) (hsafe : 0 ≤ x_safe) (hy : c = some true → y.isSome = true) :
    blendVal c (safeSqrtVal (selectVal c x (some x_safe))) y =
      selectVal c (safeSqrtVal x) y := by
  sorry

theorem adjointSelectVal_sound (gt gf : Val) :
    adjointSelectVal (some true) gt gf = gt ∧
    adjointSelectVal (some false) gt gf = gf ∧
    adjointSelectVal none gt gf = none := by
  sorry

theorem adjointSelectVal_avoids_zero_mul_fault (g : ℝ) :
    adjointSelectVal (some false) none (some g) = some g ∧
    addVal (mulVal (some 0) none) (mulVal (some 1) (some g)) = none := by
  sorry

theorem output_only_mask_faults_on_unselected_branch :
    mulVal (some 0) (safeLogVal (some (-1))) = none ∧
    mulVal (some 0) (safeLogVal (some (-1))) ≠ some 0 := by
  sorry

end NumenomicsPPL
