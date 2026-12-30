import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
import Cascade.Transforms.WoodburyExpressionCollapse
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DenseGpMatheron
import NumenomicsPPL.EvidencePreservation
import NumenomicsPPL.HoistedGramHsgp
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.WoodburyMatVecDot`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators

namespace NumenomicsPPL

/-! ## Definitions -/

def woodburyCov {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) + X * Matrix.diagonal d * Xᵀ

def woodburyPrec {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  Matrix.diagonal (fun j => (d j)⁻¹) + (σ ^ 2)⁻¹ • (Xᵀ * X)

def woodburyGain {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) :
    Matrix (Fin P) (Fin N) ℝ :=
  Matrix.diagonal d * Xᵀ * (woodburyCov X d σ)⁻¹

def woodburyMatheron {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (r : Fin N → ℝ) (z : (Fin P → ℝ) × (Fin N → ℝ)) : Fin P → ℝ :=
  z.1 + (woodburyGain X d σ).mulVec (r - X.mulVec z.1 - z.2)

def woodburyDenseLogQuad {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (r : Fin N → ℝ)
    (d : Fin P → ℝ) (σ : ℝ) : LogQuadMv P where
  P := woodburyPrec X d σ
  b := (σ ^ 2)⁻¹ • Xᵀ.mulVec r
  c := -(1 / 2 : ℝ) * (σ ^ 2)⁻¹ * (r ⬝ᵥ r) -
    (1 / 2 : ℝ) * (∑ j : Fin P, Real.log (d j)) -
    (N : ℝ) * Real.log σ -
    ((P : ℝ) + (N : ℝ)) / 2 * Real.log (2 * Real.pi)

/-! ## Part B.1: Strict Positive Definiteness of `M` and `P_prec` -/

theorem woodburyCov_posDef {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Fin P → ℝ) (σ : ℝ) (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyCov X d σ).PosDef := by
  sorry

theorem woodburyPrec_posDef {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Fin P → ℝ) (σ : ℝ) (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyPrec X d σ).PosDef := by
  sorry

/-! ## Part B.2: Sherman–Morrison–Woodbury Inverse, Determinant, and Quadratic-Form Identities -/

theorem woodbury_prec_mul_gain {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    woodburyPrec X d σ * woodburyGain X d σ = (σ ^ 2)⁻¹ • Xᵀ := by
  sorry

theorem woodbury_matVecDot_inv {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    let D := Matrix.diagonal d
    let M := woodburyCov X d σ
    let Pprec := woodburyPrec X d σ
    Pprec⁻¹ = D - D * Xᵀ * M⁻¹ * X * D ∧
      M⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ((σ ^ 2)⁻¹) ^ 2 • (X * Pprec⁻¹ * Xᵀ) := by
  sorry

theorem woodbury_matVecDot_det {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyPrec X d σ).det * (∏ j : Fin P, d j) * (σ ^ 2) ^ N =
      (woodburyCov X d σ).det := by
  sorry

theorem woodbury_matVecDot_logDet {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    Real.log (woodburyPrec X d σ).det + (∑ j : Fin P, Real.log (d j)) +
        2 * (N : ℝ) * Real.log σ =
      Real.log (woodburyCov X d σ).det := by
  sorry

theorem woodbury_matVecDot_quadForm {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    r ⬝ᵥ (woodburyCov X d σ)⁻¹.mulVec r =
      (σ ^ 2)⁻¹ * (r ⬝ᵥ r) -
        ((σ ^ 2)⁻¹) ^ 2 * ((Xᵀ.mulVec r) ⬝ᵥ (woodburyPrec X d σ)⁻¹.mulVec (Xᵀ.mulVec r)) := by
  sorry

theorem woodbury_matVecDot_mode_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    (woodburyGain X d σ).mulVec r =
      (woodburyPrec X d σ)⁻¹.mulVec ((σ ^ 2)⁻¹ • Xᵀ.mulVec r) := by
  sorry

theorem woodbury_matVecDot_joint_eq_logQuad {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ) (β : Fin P → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.logPdf (Matrix.diagonal d) β +
        DenseGp.logPdf (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r - X.mulVec β) =
      (woodburyDenseLogQuad X r d σ).eval β := by
  sorry

theorem woodbury_matVecDot_marginalLogZ_eq {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.logPdf (woodburyCov X d σ) r =
      (woodburyDenseLogQuad X r d σ).marginalLogZPosDef := by
  sorry

theorem woodbury_matVecDot_pdf_factorization {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ) (β : Fin P → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    DenseGp.pdf (Matrix.diagonal d) β *
        DenseGp.pdf (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r - X.mulVec β) =
      DenseGp.pdf (woodburyCov X d σ) r *
        DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r) := by
  sorry

/-! ## Part B.3: Measure-Level Matheron Conditional Gaussian Law (`N × P` Rectangular Design) -/

theorem woodbury_matheron_map {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Fin P → ℝ) (σ : ℝ) (r : Fin N → ℝ)
    (hd : ∀ j, 0 < d j) (hσ : 0 < σ) :
    let D := Matrix.diagonal d
    let S := σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)
    ((volume.withDensity (DenseGp.pdf D)).prod (volume.withDensity (DenseGp.pdf S))).map
        (woodburyMatheron X d σ r) =
      volume.withDensity (fun β =>
        DenseGp.pdf (woodburyPrec X d σ)⁻¹ (β - (woodburyGain X d σ).mulVec r)) := by
  sorry

/-! ## Part B.4: Measure-Level `FiberwiseSoundRewrite` & Equivalence to Dense Marginal -/

private lemma measurable_woodburyPrec_entry {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd : Measurable d) (hσ : Measurable σ) (i j : Fin P) :
    Measurable (fun θ => woodburyPrec X (d θ) (σ θ) i j) := by
  sorry

private lemma measurable_woodburyGain_entry {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd : Measurable d) (hσ : Measurable σ) (i : Fin P) (j : Fin N) :
    Measurable (fun θ => woodburyGain X (d θ) (σ θ) i j) := by
  sorry

private lemma measurable_woodbury_logPdf_param {α : Type*} [MeasurableSpace α] {K : ℕ}
    {A : α → Matrix (Fin K) (Fin K) ℝ} {v : α → Fin K → ℝ}
    (hA : ∀ i j, Measurable (fun a => A a i j)) (hv : Measurable v) :
    Measurable (fun a => DenseGp.logPdf (A a) (v a)) := by
  sorry

def woodburyMatheronKernel {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    Kernel Θ (Fin P → ℝ) where
  toFun θ :=
    ((volume.withDensity (DenseGp.pdf (Matrix.diagonal (d θ)))).prod
      (volume.withDensity (DenseGp.pdf (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))))).map
      (woodburyMatheron X (d θ) (σ θ) (r θ))
  measurable' := by
    have hPinv : ∀ i j, Measurable (fun θ => (woodburyPrec X (d θ) (σ θ))⁻¹ i j) :=
      fun i j => measurable_matrix_inv_entry (measurable_woodburyPrec_entry X d σ hd_meas hσ_meas) i j
    have hG : ∀ i j, Measurable (fun θ => woodburyGain X (d θ) (σ θ) i j) :=
      measurable_woodburyGain_entry X d σ hd_meas hσ_meas
    have hGr : Measurable (fun θ => (woodburyGain X (d θ) (σ θ)).mulVec (r θ)) := by
      refine measurable_pi_iff.mpr fun i => ?_
      change Measurable (fun θ => ∑ j : Fin N, woodburyGain X (d θ) (σ θ) i j * r θ j)
      exact Finset.measurable_sum _ fun j _ => (hG i j).mul ((measurable_pi_apply j).comp hr_meas)
    have hcond : Measurable (fun p : Θ × (Fin P → ℝ) =>
        DenseGp.pdf (woodburyPrec X (d p.1) (σ p.1))⁻¹
          (p.2 - (woodburyGain X (d p.1) (σ p.1)).mulVec (r p.1))) :=
      (measurable_woodbury_logPdf_param
        (fun i j => (hPinv i j).comp measurable_fst)
        (measurable_snd.sub (hGr.comp measurable_fst))).exp.ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : ∀ θ,
        (((volume.withDensity (DenseGp.pdf (Matrix.diagonal (d θ)))).prod
          (volume.withDensity (DenseGp.pdf (σ θ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))))).map
          (woodburyMatheron X (d θ) (σ θ) (r θ))) s =
        ∫⁻ β : Fin P → ℝ,
          (Set.univ ×ˢ s : Set (Θ × (Fin P → ℝ))).indicator
            (fun p => DenseGp.pdf (woodburyPrec X (d p.1) (σ p.1))⁻¹
              (p.2 - (woodburyGain X (d p.1) (σ p.1)).mulVec (r p.1))) (θ, β) := fun θ => by
      rw [woodbury_matheron_map X (d θ) (σ θ) (r θ) (hd_pos θ) (hσ_pos θ),
        withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr fun β => ?_
      by_cases hβ : β ∈ s <;> simp [hβ]
    simp_rw [heq]
    exact (hcond.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'

theorem woodburyMatheronKernel_apply {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) (θ : Θ) :
    woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos θ =
      volume.withDensity (fun β =>
        DenseGp.pdf (woodburyPrec X (d θ) (σ θ))⁻¹
          (β - (woodburyGain X (d θ) (σ θ)).mulVec (r θ))) := by
  sorry

lemma isMarkovKernel_woodburyMatheronKernel {Θ : Type*} [MeasurableSpace Θ] {N P : ℕ}
    (X : Matrix (Fin N) (Fin P) ℝ)
    (d : Θ → Fin P → ℝ) (σ : Θ → ℝ) (r : Θ → Fin N → ℝ)
    (hd_meas : Measurable d) (hσ_meas : Measurable σ) (hr_meas : Measurable r)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    IsMarkovKernel (woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos) := by
  sorry

theorem woodbury_matVecDot_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hc_meas : Measurable c) (hd_meas : Measurable d) (hσ_meas : Measurable σ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let r : Θ → Fin N → ℝ := fun θ => y - c θ
    have hr_meas : Measurable r := measurable_const.sub hc_meas
    FiberwiseSoundRewrite
      ((μΘ.prod (volume : Measure (Fin P → ℝ))).withDensity fun p =>
        DenseGp.pdf (Matrix.diagonal (d p.1)) p.2 *
          DenseGp.pdf (σ p.1 ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))
            (r p.1 - X.mulVec p.2))
      (μΘ.withDensity fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ))
      (Kernel.id ×ₖ woodburyMatheronKernel X d σ r hd_meas hσ_meas hr_meas hd_pos hσ_pos) := by
  sorry

theorem woodbury_matVecDot_marginal_eq_dense {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    μΘ.withDensity (fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (y - c θ)) =
      μΘ.withDensity (fun θ =>
        ENNReal.ofReal (Real.exp
          (woodburyDenseLogQuad X (y - c θ) (d θ) (σ θ)).marginalLogZPosDef)) := by
  sorry

theorem woodbury_matVecDot_evidence {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    {N P : ℕ} (X : Matrix (Fin N) (Fin P) ℝ) (y : Fin N → ℝ)
    (c : Θ → Fin N → ℝ) (d : Θ → Fin P → ℝ) (σ : Θ → ℝ)
    (hc_meas : Measurable c) (hd_meas : Measurable d) (hσ_meas : Measurable σ)
    (hd_pos : ∀ θ j, 0 < d θ j) (hσ_pos : ∀ θ, 0 < σ θ) :
    let r : Θ → Fin N → ℝ := fun θ => y - c θ
    let μ := (μΘ.prod (volume : Measure (Fin P → ℝ))).withDensity fun p =>
      DenseGp.pdf (Matrix.diagonal (d p.1)) p.2 *
        DenseGp.pdf (σ p.1 ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) (r p.1 - X.mulVec p.2)
    let ν_woodbury := μΘ.withDensity fun θ => DenseGp.pdf (woodburyCov X (d θ) (σ θ)) (r θ)
    let ν_dense := μΘ.withDensity fun θ =>
      ENNReal.ofReal (Real.exp (woodburyDenseLogQuad X (r θ) (d θ) (σ θ)).marginalLogZPosDef)
    ν_woodbury = ν_dense ∧
      ν_woodbury Set.univ = μ Set.univ ∧
      ENNReal.log (ν_woodbury Set.univ) = ENNReal.log (μ Set.univ) ∧
      μ.map Prod.fst = ν_woodbury := by
  sorry

end NumenomicsPPL
