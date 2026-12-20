import Cascade.Specs.Milestone3Spec

/-!
Statement-only comparator challenge for `Cascade.Bridges.MultiChartTailBridge`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` because `Cascade.Specs.*` are not yet Lean `module` files.
-/

noncomputable section
open Real MeasureTheory Set
open scoped BigOperators ENNReal
namespace Cascade.MultiChartTailBridge
open Cascade

def radialF (R b r : ℝ) : ℝ :=
  if r ≤ R then r
  else r + (Real.exp (b * (r - R)) - 1 - b * (r - R) - (b * (r - R)) ^ 2 / 2) / (b ^ 2)

def radialFDeriv (R b r : ℝ) : ℝ :=
  if r ≤ R then 1
  else 1 + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / b

def radialFDeriv2 (R b r : ℝ) : ℝ :=
  if r ≤ R then 0
  else Real.exp (b * (r - R)) - 1

theorem radialF_at_R (R b : ℝ) : radialF R b R = R := by
  sorry

theorem radialFDeriv_at_R (R b : ℝ) : radialFDeriv R b R = 1 := by
  sorry

theorem radialFDeriv2_at_R (R b : ℝ) : radialFDeriv2 R b R = 0 := by
  sorry

theorem radialFDeriv_ge_one (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    1 ≤ radialFDeriv R b r := by
  sorry

theorem radialFDeriv2_eq_max (R b r : ℝ) :
    radialFDeriv2 R b r = Real.exp (b * max 0 (r - R)) - 1 := by
  sorry

theorem radialFDeriv2_continuous (R b : ℝ) : Continuous (radialFDeriv2 R b) := by
  sorry

theorem radialFDeriv_eq_max (R b r : ℝ) :
    radialFDeriv R b r =
      1 + (Real.exp (b * max 0 (r - R)) - 1 - b * max 0 (r - R)) / b := by
  sorry

theorem radialFDeriv_continuous (R b : ℝ) : Continuous (radialFDeriv R b) := by
  sorry

theorem radialF_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (radialF R b) (radialFDeriv R b r) r := by
  sorry

theorem radialFDeriv_hasDerivAt (R : ℝ) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    HasDerivAt (radialFDeriv R b) (radialFDeriv2 R b r) r := by
  sorry

theorem radialF_contDiff_two (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 2 (radialF R b) := by
  sorry

theorem radialF_strictMono (R : ℝ) {b : ℝ} (hb : 0 < b) :
    StrictMono (radialF R b) := by
  sorry

def radialFNaiveC1 (R b r : ℝ) : ℝ :=
  if r ≤ R then r else r + (Real.exp (b * (r - R)) - 1 - b * (r - R)) / (b ^ 2)

def radialFNaiveC1Deriv (R b r : ℝ) : ℝ :=
  if r ≤ R then 1 else 1 + (Real.exp (b * (r - R)) - 1) / b

theorem radialFNaiveC1Deriv_not_differentiableAt_R (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ¬ DifferentiableAt ℝ (radialFNaiveC1Deriv R b) R := by
  sorry

def augWeight {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (β : ℝ) (j : Fin B) (z : Vec d) : ℝ :=
  w j * φ z * Real.exp (β * res j z)

def modeJumpAlpha {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (j k : Fin B) (z : Vec d) : ℝ :=
  min 1 ((augWeight w φ res β k z * K k j) / (augWeight w φ res β j z * K j k))

def modeJumpKernel {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (z : Vec d) (j k : Fin B) : ℝ :=
  if k = j then
    1 - ∑ l : Fin B, (if l = j then 0 else K j l * modeJumpAlpha w φ res K β j l z)
  else
    K j k * modeJumpAlpha w φ res K β j k z

theorem modeJumpAlpha_indep_phi {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (j k : Fin B) (z : Vec d) (hφ : 0 < φ z) :
    modeJumpAlpha w φ res K β j k z =
      min 1 ((w k * Real.exp (β * res k z) * K k j) /
        (w j * Real.exp (β * res j z) * K j k)) := by
  sorry

theorem modeJump_detailed_balance {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (j k : Fin B) (z : Vec d) :
    augWeight w φ res β j z * K j k * modeJumpAlpha w φ res K β j k z =
      augWeight w φ res β k z * K k j * modeJumpAlpha w φ res K β k j z := by
  sorry

theorem modeJumpKernel_row_sum {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (z : Vec d) (j : Fin B) :
    ∑ k : Fin B, modeJumpKernel w φ res K β z j k = 1 := by
  sorry

theorem modeJumpKernel_detailed_balance {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (z : Vec d) (j k : Fin B) :
    augWeight w φ res β j z * modeJumpKernel w φ res K β z j k =
      augWeight w φ res β k z * modeJumpKernel w φ res K β z k j := by
  sorry

theorem modeJumpKernel_invariant {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (hw : ∀ j, 0 < w j) (hK : ∀ j k, 0 < K j k) (hφ : ∀ z, 0 ≤ φ z)
    (z : Vec d) (k : Fin B) :
    ∑ j : Fin B, augWeight w φ res β j z * modeJumpKernel w φ res K β z j k =
      augWeight w φ res β k z := by
  sorry

theorem modeJump_zero_weight_flux_zero {B d : ℕ} (w : Fin B → ℝ) (φ : Vec d → ℝ)
    (res : Fin B → Vec d → ℝ) (K : Fin B → Fin B → ℝ) (β : ℝ)
    (k : Fin B) (hwk : w k = 0) (j : Fin B) (z : Vec d) :
    augWeight w φ res β k z = 0 ∧
      augWeight w φ res β j z * K j k * modeJumpAlpha w φ res K β j k z = 0 ∧
      (j ≠ k → modeJumpKernel w φ res K β z j k = 0) := by
  sorry

theorem pushforward_stein_unbiased {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (T : α → β) (hT : AEMeasurable T μ)
    (h : β → ℝ) (hh : Integrable h (Measure.map T μ))
    (ψ : α → ℝ) (hψ : Integrable ψ μ) (hψ0 : ∫ z, ψ z ∂μ = 0) :
    ∫ z, (h (T z) - ψ z) ∂μ = ∫ θ, h θ ∂(Measure.map T μ) := by
  sorry

theorem sq_integral_ne_integral_sq_of_symmetric_pos_var (μ : Measure ℝ)
    (hmean : ∫ z, z ∂μ = 0) (hvar : 0 < ∫ z, z ^ 2 ∂μ) :
    (∫ z, z ∂μ) ^ 2 ≠ ∫ z, z ^ 2 ∂μ := by
  sorry

def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

theorem rademacherMeasure_isProbability : IsProbabilityMeasure rademacherMeasure := by
  sorry

theorem rademacherMeasure_symmetric :
    Measure.map (fun z : ℝ => -z) rademacherMeasure = rademacherMeasure := by
  sorry

theorem rademacher_sq_integral_ne_integral_sq :
    (∫ z : ℝ, z ∂rademacherMeasure) = 0 ∧
      (∫ z : ℝ, z ^ 2 ∂rademacherMeasure) = 1 ∧
      (∫ z : ℝ, z ∂rademacherMeasure) ^ 2 ≠ ∫ z : ℝ, z ^ 2 ∂rademacherMeasure := by
  sorry
end Cascade.MultiChartTailBridge
