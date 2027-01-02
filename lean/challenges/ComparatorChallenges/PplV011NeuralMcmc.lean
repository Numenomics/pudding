import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.OrderedSoftplus
import NumenomicsPPL.SoaReversibility
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.V010EllipticalAsis
import NumenomicsPPL.V010MixtureImhSuwaTodo
import NumenomicsPPL.V010OmelyanSymplectic
import NumenomicsPPL.V011TargetEssStopping

/-!
Statement-only comparator challenge for `NumenomicsPPL.V011NeuralMcmc`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/


noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: `H1` — Marginalized Defensive Mixture MH (`EpistemicBarker1NFE`) -/
/-! ### 1.1 Exact `O(rD)` Householder-Rotated SPD Preconditioner `L = Q(V) diag(d)` -/
def householderApply {D : ℕ} (v x : Fin D → ℝ) : Fin D → ℝ :=
  x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v

def householderMat {D : ℕ} (v : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

def householderProdApply {D : ℕ} : List (Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ)
  | [], x => x
  | v :: vs, x => householderProdApply vs (householderApply v x)

def householderProdMat {D : ℕ} : List (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ
  | [] => 1
  | v :: vs => householderProdMat vs * householderMat v

def householderPrecond {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  householderProdMat V * Matrix.diagonal d

def householderPrecondInv {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (fun j => (d j)⁻¹) * (householderProdMat V)ᵀ

theorem householderMat_mulVec {D : ℕ} (v x : Fin D → ℝ) :
    householderMat v *ᵥ x = householderApply v x := by
  sorry

theorem householderApply_involutive {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x : Fin D → ℝ) :
    householderApply v (householderApply v x) = x := by
  sorry

theorem householderApply_dotProduct {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x y : Fin D → ℝ) :
    householderApply v x ⬝ᵥ householderApply v y = x ⬝ᵥ y := by
  sorry

theorem householderApply_norm_sq {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) (x : Fin D → ℝ) :
    householderApply v x ⬝ᵥ householderApply v x = x ⬝ᵥ x := by
  sorry

theorem householderMat_symm {D : ℕ} (v : Fin D → ℝ) :
    (householderMat v)ᵀ = householderMat v := by
  sorry

theorem householderMat_mul_self {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    householderMat v * householderMat v = 1 := by
  sorry

theorem householderMat_orthogonal {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    (householderMat v)ᵀ * householderMat v = 1 := by
  sorry

theorem householderMat_det {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    (householderMat v).det = -1 := by
  sorry

theorem householderMat_abs_det {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    |(householderMat v).det| = 1 := by
  sorry

theorem householderProdMat_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (x : Fin D → ℝ) :
    householderProdMat V *ᵥ x = householderProdApply V x := by
  sorry

theorem householderProdMat_append {D : ℕ} (V₁ V₂ : List (Fin D → ℝ)) :
    householderProdMat (V₁ ++ V₂) = householderProdMat V₂ * householderProdMat V₁ := by
  sorry

theorem householderProdMat_transpose {D : ℕ} (V : List (Fin D → ℝ)) :
    (householderProdMat V)ᵀ = householderProdMat V.reverse := by
  sorry

theorem householderProdMat_orthogonal {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    (householderProdMat V)ᵀ * householderProdMat V = 1 := by
  sorry

theorem householderProdApply_reverse_inv {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) (x : Fin D → ℝ) :
    householderProdApply V.reverse (householderProdApply V x) = x := by
  sorry

theorem householderProdMat_det {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    (householderProdMat V).det = (-1 : ℝ) ^ V.length := by
  sorry

theorem householderProdMat_abs_det {D : ℕ} (V : List (Fin D → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0) :
    |(householderProdMat V).det| = 1 := by
  sorry

theorem householderPrecond_mul_inv {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    householderPrecond V d * householderPrecondInv V d = 1 ∧
      householderPrecondInv V d * householderPrecond V d = 1 := by
  sorry

theorem householderPrecond_inv_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) (x : Fin D → ℝ) :
    (householderPrecond V d)⁻¹ *ᵥ x =
      fun j => (d j)⁻¹ * householderProdApply V.reverse x j := by
  sorry

theorem householderPrecond_transpose_mulVec {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (g : Fin D → ℝ) :
    (householderPrecond V d)ᵀ *ᵥ g =
      fun j => d j * householderProdApply V.reverse g j := by
  sorry

theorem householderPrecond_cov_eq_and_posDef {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    householderPrecond V d * (householderPrecond V d)ᵀ =
        householderProdMat V * Matrix.diagonal (fun j => (d j) ^ 2) * (householderProdMat V)ᵀ ∧
      (householderPrecond V d * (householderPrecond V d)ᵀ).PosDef := by
  sorry

theorem householderPrecond_abs_det_and_logAbsDet {D : ℕ} (V : List (Fin D → ℝ)) (d : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    |(householderPrecond V d).det| = (∏ j : Fin D, d j) ∧
      Real.log |(householderPrecond V d).det| = ∑ j : Fin D, Real.log (d j) := by
  sorry

/-! ### 1.2 Barker Local Proposal Normalization & Sign-Flip Sampling Law -/
def barker1DPdf (s u : ℝ) : ℝ :=
  2 * ProbabilityTheory.gaussianPDFReal 0 1 u * sigmoidSp (s * u)

def barkerLocalPdf {D : ℕ} (V : List (Fin D → ℝ)) (d s θ θ' : Fin D → ℝ) : ℝ :=
  (∏ j : Fin D, barker1DPdf (s j) ((householderPrecondInv V d *ᵥ (θ' - θ)) j)) /
    (∏ j : Fin D, d j)

theorem barker1DPdf_pos (s u : ℝ) : 0 < barker1DPdf s u := by
  sorry

theorem barker_sigmoid_reflect (s u : ℝ) :
    sigmoidSp (s * u) + sigmoidSp (s * (-u)) = 1 := by
  sorry

theorem barker1DPdf_integral_eq_one (s : ℝ) :
    ∫ u : ℝ, barker1DPdf s u = 1 := by
  sorry

theorem barker1DPdf_log_eq (s u : ℝ) :
    Real.log (barker1DPdf s u) =
      Real.log 2 - (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) -
        softplus (-(s * u)) := by
  sorry

theorem barker1D_signFlip_expectation (s : ℝ) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable (fun u : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 u * |h u|)
      (volume : Measure ℝ)) :
    ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 u *
        (sigmoidSp (s * u) * h u + (1 - sigmoidSp (s * u)) * h (-u)) =
      ∫ u : ℝ, h u * barker1DPdf s u := by
  sorry

theorem barkerLocalPdf_pos {D : ℕ} (V : List (Fin D → ℝ)) (d s θ θ' : Fin D → ℝ)
    (hd : ∀ j, 0 < d j) :
    0 < barkerLocalPdf V d s θ θ' := by
  sorry

theorem barkerLocalPdf_integral_eq_one {D : ℕ} (V : List (Fin D → ℝ)) (d s θ : Fin D → ℝ)
    (hV : ∀ v ∈ V, v ≠ 0) (hd : ∀ j, 0 < d j) :
    ∫ θ' : Fin D → ℝ, barkerLocalPdf V d s θ θ' = 1 := by
  sorry

/-! ### 1.3 Marginalized `M`-Member Ensemble + Global Mixture + Epistemic Gate `ε(θ) ∈ (0, 1)` -/
def epistemicGateWeight (epsMin β τ uEpi : ℝ) : ℝ :=
  max epsMin (min (1 - epsMin) (epsMin + (1 - epsMin) * sigmoidSp (β * (uEpi - τ))))

def ensembleMemberPdf {Θ : Type*} (γ : ℝ)
    (qLoc : Θ → Θ → ℝ) (qGlob : Θ → ℝ) (θ θ' : Θ) : ℝ :=
  (1 - γ) * qLoc θ θ' + γ * qGlob θ'

def epistemicMixturePdf {Θ : Type*} {M : ℕ}
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ) : ℝ :=
  (1 - eps θ) * ((1 / (M : ℝ)) * ∑ m : Fin M, ensembleMemberPdf γ (qLoc m) (qGlob m) θ θ') +
    eps θ * qDef θ θ'

def mhAccept {Θ : Type*} (π : Θ → ℝ) (q : Θ → Θ → ℝ) (θ θ' : Θ) : ℝ :=
  min 1 ((π θ' * q θ' θ) / (π θ * q θ θ'))

def mhKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q)) :
    Kernel Θ Θ where
  toFun θ :=
    μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) +
      (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ
  measurable' := by
    have hq_rev : Measurable (fun p : Θ × Θ => q p.2 p.1) :=
      hq_meas.comp measurable_swap
    have hα : Measurable (fun p : Θ × Θ => mhAccept π q p.1 p.2) := by
      unfold mhAccept
      exact measurable_const.min
        (((hπ_meas.comp measurable_snd).mul hq_rev).div
          ((hπ_meas.comp measurable_fst).mul hq_meas))
    have hkern : Measurable (fun p : Θ × Θ => ENNReal.ofReal (q p.1 p.2 * mhAccept π q p.1 p.2)) :=
      (hq_meas.mul hα).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h1 : Measurable (fun θ : Θ =>
        (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S) := by
      have hrew : (fun θ : Θ =>
          (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S) =
          fun θ => ∫⁻ θ', S.indicator (fun θ' =>
            ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) θ' ∂μ := by
        funext θ
        rw [withDensity_apply _ hS, ← lintegral_indicator hS]
      rw [hrew]
      have hprod : Measurable (fun p : Θ × Θ =>
          S.indicator (fun θ' => ENNReal.ofReal (q p.1 θ' * mhAccept π q p.1 θ')) p.2) := by
        have hset : MeasurableSet ((Set.univ : Set Θ) ×ˢ S) := MeasurableSet.univ.prod hS
        have heq : (fun p : Θ × Θ =>
            S.indicator (fun θ' => ENNReal.ofReal (q p.1 θ' * mhAccept π q p.1 θ')) p.2) =
            ((Set.univ : Set Θ) ×ˢ S).indicator (fun p : Θ × Θ =>
              ENNReal.ofReal (q p.1 p.2 * mhAccept π q p.1 p.2)) := by
          ext ⟨θ, θ'⟩
          by_cases hmem : θ' ∈ S <;> simp [hmem]
        rw [heq]
        exact hkern.indicator hset
      exact hprod.lintegral_prod_right'
    have hacc_tot : Measurable (fun θ : Θ =>
        ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) :=
      hkern.lintegral_prod_right'
    have h2 : Measurable (fun θ : Θ =>
        ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) := by
      have hrew : (fun θ : Θ =>
          ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) =
          fun θ => (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) *
            S.indicator 1 θ := by
        funext θ
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact (measurable_const.sub hacc_tot).mul (measurable_const.indicator hS)
    have hsum : (fun θ : Θ =>
        (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ')) +
          (1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S) =
        fun θ =>
          (μ.withDensity (fun θ' => ENNReal.ofReal (q θ θ' * mhAccept π q θ θ'))) S +
          ((1 - ∫⁻ θ', ENNReal.ofReal (q θ θ' * mhAccept π q θ θ') ∂μ) • Measure.dirac θ) S := by
      funext θ; simp
    rw [hsum]
    exact h1.add h2

def finMhKernel {N : ℕ} (π : Fin N → ℝ) (q : Fin N → Fin N → ℝ) (θ θ' : Fin N) : ℝ :=
  q θ θ' * mhAccept π q θ θ' +
    if θ' = θ then (1 - ∑ u : Fin N, q θ u * mhAccept π q θ u) else 0

theorem epistemicGateWeight_bounds {epsMin : ℝ} (hpos : 0 < epsMin) (hhalf : epsMin < 1 / 2)
    (β τ uEpi : ℝ) :
    epsMin ≤ epistemicGateWeight epsMin β τ uEpi ∧
      epistemicGateWeight epsMin β τ uEpi ≤ 1 - epsMin ∧
      0 < epistemicGateWeight epsMin β τ uEpi ∧
      epistemicGateWeight epsMin β τ uEpi < 1 := by
  sorry

theorem epistemicMixturePdf_pos {Θ : Type*} {M : ℕ} (hM : 0 < M)
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (heps0 : 0 < eps θ) (heps1 : eps θ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m, 0 ≤ qLoc m θ θ') (hGlob : ∀ m, 0 ≤ qGlob m θ')
    (hDef : 0 < qDef θ θ') :
    0 < epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' := by
  sorry

theorem epistemicMixturePdf_defensive_floor {Θ : Type*} {M : ℕ}
    (eps : Θ → ℝ) (epsMin γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (heps_lb : epsMin ≤ eps θ) (heps_ub : eps θ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m, 0 ≤ qLoc m θ θ') (hGlob : ∀ m, 0 ≤ qGlob m θ')
    (hDef : 0 ≤ qDef θ θ') :
    epsMin * qDef θ θ' ≤ epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' := by
  sorry

theorem epistemicMixturePdf_integral_eq_one {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (μ : Measure Θ) (hM : 0 < M)
    (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ : Θ)
    (hLoc_int : ∀ m, Integrable (qLoc m θ) μ) (hLoc_one : ∀ m, ∫ θ', qLoc m θ θ' ∂μ = 1)
    (hGlob_int : ∀ m, Integrable (qGlob m) μ) (hGlob_one : ∀ m, ∫ θ', qGlob m θ' ∂μ = 1)
    (hDef_int : Integrable (qDef θ) μ) (hDef_one : ∫ θ', qDef θ θ' ∂μ = 1) :
    ∫ θ', epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' ∂μ = 1 := by
  sorry

theorem epistemicMixturePdf_fin_sum_eq_one {N M : ℕ} (hM : 0 < M)
    (eps : Fin N → ℝ) (γ : ℝ)
    (qLoc : Fin M → Fin N → Fin N → ℝ) (qGlob : Fin M → Fin N → ℝ) (qDef : Fin N → Fin N → ℝ)
    (θ : Fin N)
    (hLoc_one : ∀ m, ∑ θ' : Fin N, qLoc m θ θ' = 1)
    (hGlob_one : ∀ m, ∑ θ' : Fin N, qGlob m θ' = 1)
    (hDef_one : ∑ θ' : Fin N, qDef θ θ' = 1) :
    ∑ θ' : Fin N, epistemicMixturePdf eps γ qLoc qGlob qDef θ θ' = 1 := by
  sorry

theorem epistemicMixture_mh_detailed_balance {Θ : Type*} {M : ℕ}
    (π : Θ → ℝ) (eps : Θ → ℝ) (γ : ℝ)
    (qLoc : Fin M → Θ → Θ → ℝ) (qGlob : Fin M → Θ → ℝ) (qDef : Θ → Θ → ℝ)
    (θ θ' : Θ)
    (hπθ : 0 ≤ π θ) (hπθ' : 0 ≤ π θ')
    (hepsθ : 0 ≤ eps θ ∧ eps θ ≤ 1) (hepsθ' : 0 ≤ eps θ' ∧ eps θ' ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc : ∀ m x y, 0 ≤ qLoc m x y) (hGlob : ∀ m x, 0 ≤ qGlob m x)
    (hDef : ∀ x y, 0 ≤ qDef x y) :
    let qMix := epistemicMixturePdf eps γ qLoc qGlob qDef
    π θ * qMix θ θ' * mhAccept π qMix θ θ' = π θ' * qMix θ' θ * mhAccept π qMix θ' θ := by
  sorry

theorem mhKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_norm : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ = 1) :
    IsMarkovKernel (mhKernel μ π hπ_meas q hq_meas) := by
  sorry

theorem mhKernel_integral_detailed_balance {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (f : Θ → Θ → ℝ≥0∞) (hf_meas : Measurable (Function.uncurry f)) :
    ∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * f θ θ' ∂μ ∂μ =
      ∫⁻ θ, ∫⁻ θ', ENNReal.ofReal (π θ * q θ θ' * mhAccept π q θ θ') * f θ' θ ∂μ ∂μ := by
  sorry

theorem mhKernel_stationary {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (q : Θ → Θ → ℝ) (hq_meas : Measurable (Function.uncurry q))
    (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_norm : ∀ θ, ∫⁻ θ', ENNReal.ofReal (q θ θ') ∂μ = 1) :
    let πMeas := μ.withDensity (fun θ => ENNReal.ofReal (π θ))
    πMeas.bind (mhKernel μ π hπ_meas q hq_meas) = πMeas := by
  sorry

theorem epistemicMixture_mh_soundRewrite {Θ : Type*} [MeasurableSpace Θ] {M : ℕ}
    (μ : Measure Θ) [SigmaFinite μ] (hM : 0 < M)
    (π : Θ → ℝ) (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    (eps : Θ → ℝ) (heps_mem : ∀ θ, 0 ≤ eps θ ∧ eps θ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (qLoc : Fin M → Θ → Θ → ℝ)
    (hLoc_nn : ∀ m θ θ', 0 ≤ qLoc m θ θ')
    (hLoc_int : ∀ m θ, Integrable (qLoc m θ) μ) (hLoc_one : ∀ m θ, ∫ θ', qLoc m θ θ' ∂μ = 1)
    (qGlob : Fin M → Θ → ℝ)
    (hGlob_nn : ∀ m θ', 0 ≤ qGlob m θ')
    (hGlob_int : ∀ m, Integrable (qGlob m) μ) (hGlob_one : ∀ m, ∫ θ', qGlob m θ' ∂μ = 1)
    (qDef : Θ → Θ → ℝ)
    (hDef_nn : ∀ θ θ', 0 ≤ qDef θ θ')
    (hDef_int : ∀ θ, Integrable (qDef θ) μ) (hDef_one : ∀ θ, ∫ θ', qDef θ θ' ∂μ = 1)
    (hqMix_meas : Measurable (Function.uncurry (epistemicMixturePdf eps γ qLoc qGlob qDef))) :
    let πMeas := μ.withDensity (fun θ => ENNReal.ofReal (π θ))
    SoundRewrite πMeas πMeas
      (mhKernel μ π hπ_meas (epistemicMixturePdf eps γ qLoc qGlob qDef) hqMix_meas) := by
  sorry

theorem epistemicMixture_finMhKernel_balance_and_stationary {N M : ℕ} (hM : 0 < M)
    (π : Fin N → ℝ) (eps : Fin N → ℝ) (γ : ℝ)
    (qLoc : Fin M → Fin N → Fin N → ℝ) (qGlob : Fin M → Fin N → ℝ) (qDef : Fin N → Fin N → ℝ)
    (hπ : ∀ θ, 0 ≤ π θ)
    (heps : ∀ θ, 0 ≤ eps θ ∧ eps θ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hLoc_nn : ∀ m θ θ', 0 ≤ qLoc m θ θ') (hGlob_nn : ∀ m θ', 0 ≤ qGlob m θ')
    (hDef_nn : ∀ θ θ', 0 ≤ qDef θ θ')
    (hLoc_one : ∀ m θ, ∑ θ' : Fin N, qLoc m θ θ' = 1)
    (hGlob_one : ∀ m, ∑ θ' : Fin N, qGlob m θ' = 1)
    (hDef_one : ∀ θ, ∑ θ' : Fin N, qDef θ θ' = 1) :
    let qMix := epistemicMixturePdf eps γ qLoc qGlob qDef
    let K := finMhKernel π qMix
    (∀ θ θ', 0 ≤ K θ θ') ∧
    (∀ θ, ∑ θ' : Fin N, K θ θ' = 1) ∧
    (∀ θ θ', π θ * K θ θ' = π θ' * K θ' θ) ∧
    (∀ θ', ∑ θ : Fin N, π θ * K θ θ' = π θ') := by
  sorry

theorem epistemicMixture_asymmetric_eps_breaks_balance :
    let π : Fin 2 → ℝ := fun _ => 1 / 2
    let eps : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let qLoc : Fin 2 → Fin 2 → Fin 2 → ℝ :=
      ![![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]], ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]]
    let qGlob : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    let qDef : Fin 2 → Fin 2 → ℝ := ![![1 / 10, 9 / 10], ![9 / 10, 1 / 10]]
    let qMix := epistemicMixturePdf eps 0 qLoc qGlob qDef
    let qFakeRev (θ θ' : Fin 2) : ℝ :=
      epistemicMixturePdf (fun _ => eps θ) 0 qLoc qGlob qDef θ' θ
    let αBuggyEps (θ θ' : Fin 2) : ℝ := min 1 ((π θ' * qFakeRev θ θ') / (π θ * qMix θ θ'))
    let kBuggyEps (θ θ' : Fin 2) : ℝ :=
      qMix θ θ' * αBuggyEps θ θ' + if θ' = θ then (1 - ∑ u : Fin 2, qMix θ u * αBuggyEps θ u) else 0
    let αBuggySingle (m : Fin 2) (θ θ' : Fin 2) : ℝ :=
      min 1 ((π θ' * qLoc m θ' θ) / (π θ * qLoc m θ θ'))
    let accSingle (θ u : Fin 2) : ℝ :=
      (1 - eps θ) * ((1 / 2 : ℝ) * ∑ m : Fin 2, qLoc m θ u * αBuggySingle m θ u) +
        eps θ * qDef θ u * min 1 ((π u * qDef u θ) / (π θ * qDef θ u))
    let kBuggySingle (θ θ' : Fin 2) : ℝ :=
      accSingle θ θ' + if θ' = θ then (1 - ∑ u : Fin 2, accSingle θ u) else 0
    (π 0 * kBuggyEps 0 1 ≠ π 1 * kBuggyEps 1 0) ∧
    (∑ θ : Fin 2, π θ * kBuggyEps θ 0 ≠ π 0) ∧
    (π 0 * kBuggySingle 0 1 ≠ π 1 * kBuggySingle 1 0) ∧
    (∑ θ : Fin 2, π θ * kBuggySingle θ 0 ≠ π 0) := by
  sorry

/-! ## Section 2: `H5a` — Independent Multimodal Multiple-Try MH (`Indep-MTM`, `K`-Try Reuse) -/
def imtmWeight {Θ : Type*} (π q : Θ → ℝ) (z : Θ) : ℝ :=
  π z / q z

def imtmPoolSum {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (y : Fin K → Θ) : ℝ :=
  ∑ k : Fin K, w (y k)

def imtmSelectProb {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (y : Fin K → Θ) (j : Fin K) : ℝ :=
  w (y j) / imtmPoolSum w y

def imtmAccept {Θ : Type*} {K : ℕ} (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K) : ℝ :=
  min 1 (imtmPoolSum w y / imtmPoolSum w (Function.update y j x))

theorem imtm_slot_replacement_sum {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K) :
    imtmPoolSum w (Function.update y j x) =
      w x + ∑ k ∈ Finset.univ.erase j, w (y k) := by
  sorry

theorem imtm_slot_replacement_pos {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwx : 0 < w x) (hwy : ∀ k ≠ j, 0 ≤ w (y k)) :
    0 < imtmPoolSum w (Function.update y j x) := by
  sorry

theorem imtm_log_accept_eq {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hw : ∀ z, 0 < w z) :
    Real.log (imtmAccept w x y j) =
      min 0 (Real.log (∑ k : Fin K, Real.exp (Real.log (w (y k)))) -
        Real.log (∑ k : Fin K, Real.exp (Real.log (w (Function.update y j x k))))) := by
  sorry

theorem imtm_selectProb_sum_one {Θ : Type*} {K : ℕ} (hK : 0 < K)
    (w : Θ → ℝ) (y : Fin K → Θ) (hw : ∀ k, 0 < w (y k)) :
    ∑ j : Fin K, imtmSelectProb w y j = 1 := by
  sorry

theorem imtm_accept_bounds {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwx : 0 < w x) (hwy : ∀ k, 0 < w (y k)) :
    0 < imtmAccept w x y j ∧ imtmAccept w x y j ≤ 1 := by
  sorry

theorem imtm_swapped_pool_detailed_balance {Θ : Type*} {K : ℕ}
    (π q : Θ → ℝ) (x z : Θ) (y : Fin K → Θ) (j : Fin K)
    (hπx : 0 < π x) (hπz : 0 < π z) (hqx : 0 < q x) (hqz : 0 < q z)
    (hwy : ∀ k ≠ j, 0 ≤ imtmWeight π q (y k)) :
    let w := imtmWeight π q
    let yz := Function.update y j z
    let yx := Function.update y j x
    π x * q z * imtmSelectProb w yz j * imtmAccept w x yz j =
      π z * q x * imtmSelectProb w yx j * imtmAccept w z yx j := by
  sorry

def imtmFinAcceptFlow {N K : ℕ} (π q : Fin N → ℝ) (x z : Fin N) : ℝ :=
  ∑ y : Fin K → Fin N, (∏ k : Fin K, q (y k)) *
    ∑ j : Fin K, if y j = z then
      imtmSelectProb (imtmWeight π q) y j * imtmAccept (imtmWeight π q) x y j
    else 0

def imtmFinKernel {N K : ℕ} (π q : Fin N → ℝ) (x z : Fin N) : ℝ :=
  imtmFinAcceptFlow (K := K) π q x z +
    if z = x then (1 - ∑ u : Fin N, imtmFinAcceptFlow (K := K) π q x u) else 0

theorem imtmFinAcceptFlow_detailed_balance {N K : ℕ}
    (π q : Fin N → ℝ) (hπ : ∀ u, 0 < π u) (hq : ∀ u, 0 < q u) (x z : Fin N) :
    π x * imtmFinAcceptFlow (K := K) π q x z = π z * imtmFinAcceptFlow (K := K) π q z x := by
  sorry

theorem imtmFinKernel_balance_and_stationary {N K : ℕ}
    (π q : Fin N → ℝ) (hπ : ∀ u, 0 < π u) (hq : ∀ u, 0 < q u) :
    (∀ x, ∑ z : Fin N, imtmFinKernel (K := K) π q x z = 1) ∧
    (∀ x z, π x * imtmFinKernel (K := K) π q x z = π z * imtmFinKernel (K := K) π q z x) ∧
    (∀ z, ∑ x : Fin N, π x * imtmFinKernel (K := K) π q x z = π z) := by
  sorry

def imtmKernel {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    Kernel Θ Θ where
  toFun x :=
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    let accFun (j : Fin (m + 1)) (y : Fin (m + 1) → Θ) : ℝ≥0∞ :=
      ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j)
    let accMeasure : Measure Θ :=
      Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (accFun j)).map (fun y => y j))
    accMeasure + (1 - accMeasure Set.univ) • Measure.dirac x
  measurable' := by
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    have : IsProbabilityMeasure Q := hQ_prob
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    have hw_meas : Measurable w := hπ_meas.div hq_meas
    have hpool_meas : Measurable (fun y : Fin (m + 1) → Θ => imtmPoolSum w y) :=
      Finset.measurable_sum Finset.univ fun k _ => hw_meas.comp (measurable_pi_apply k)
    have hacc_prod : ∀ j : Fin (m + 1),
        Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) := by
      intro j
      have hsel : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmSelectProb w p.2 j) :=
        ((hw_meas.comp (measurable_pi_apply j)).div hpool_meas).comp measurable_snd
      have hupd : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          imtmPoolSum w (Function.update p.2 j p.1)) := by
        have hrew : (fun p : Θ × (Fin (m + 1) → Θ) => imtmPoolSum w (Function.update p.2 j p.1)) =
            fun p => w p.1 + ∑ k ∈ Finset.univ.erase j, w (p.2 k) := by
          funext p; exact imtm_slot_replacement_sum w p.1 p.2 j
        rw [hrew]
        exact (hw_meas.comp measurable_fst).add
          (Finset.measurable_sum _ fun k _ =>
            hw_meas.comp ((measurable_pi_apply k).comp measurable_snd))
      have hacc : Measurable (fun p : Θ × (Fin (m + 1) → Θ) => imtmAccept w p.1 p.2 j) := by
        unfold imtmAccept
        exact measurable_const.min ((hpool_meas.comp measurable_snd).div hupd)
      exact (hsel.mul hacc).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hterm_meas : ∀ j : Fin (m + 1),
        Measurable (fun x : Θ =>
          ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S) := by
      intro j
      have hrew : (fun x : Θ =>
          ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S) =
          fun x => ∫⁻ y, S.indicator 1 (y j) *
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK := by
        funext x
        rw [Measure.map_apply (measurable_pi_apply j) hS,
          withDensity_apply _ ((measurable_pi_apply j) hS),
          ← lintegral_indicator ((measurable_pi_apply j) hS)]
        refine lintegral_congr fun y => ?_
        by_cases hmem : y j ∈ S <;> simp [hmem]
      rw [hrew]
      have hprod : Measurable (fun p : Θ × (Fin (m + 1) → Θ) =>
          S.indicator (1 : Θ → ℝ≥0∞) (p.2 j) *
            ENNReal.ofReal (imtmSelectProb w p.2 j * imtmAccept w p.1 p.2 j)) :=
        ((measurable_const.indicator hS).comp ((measurable_pi_apply j).comp measurable_snd)).mul
          (hacc_prod j)
      exact hprod.lintegral_prod_right'
    have hacc_S : Measurable (fun x : Θ =>
        (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S) := by
      have hrew : (fun x : Θ =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S) =
          fun x => ∑ j : Fin (m + 1), ((QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j)) S := by
        funext x
        rw [Measure.sum_apply _ hS, tsum_fintype]
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun j _ => hterm_meas j
    have hacc_univ : Measurable (fun x : Θ =>
        (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) := by
      have hrew : (fun x : Θ =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) =
          fun x => ∑ j : Fin (m + 1), ∫⁻ y,
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK := by
        funext x
        rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun j _ => (hacc_prod j).lintegral_prod_right'
    have hdir : Measurable (fun x : Θ =>
        ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
          ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
            Measure.dirac x) S) := by
      have hrew : (fun x : Θ =>
          ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S) =
          fun x => (1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) *
              S.indicator 1 x := by
        funext x
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact (measurable_const.sub hacc_univ).mul (measurable_const.indicator hS)
    have htot : (fun x : Θ =>
        ((Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) +
          (1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S) =
        fun x =>
          (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) S +
          ((1 - (Measure.sum (fun j : Fin (m + 1) => (QK.withDensity (fun y =>
            ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j))).map (fun y => y j))) Set.univ) •
              Measure.dirac x) S := by
      funext x; simp
    rw [htot]
    exact hacc_S.add hdir

theorem imtmKernel_isMarkov {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    IsMarkovKernel (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) := by
  sorry

theorem imtmKernel_integral_detailed_balance {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z))))
    (f : Θ → Θ → ℝ≥0∞) (hf_meas : Measurable (Function.uncurry f)) :
    let Q := μ.withDensity (fun z => ENNReal.ofReal (q z))
    let QK : Measure (Fin (m + 1) → Θ) := Measure.pi (fun _ : Fin (m + 1) => Q)
    let w := imtmWeight π q
    ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f x (y j) * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ =
      ∫⁻ x, ENNReal.ofReal (π x) *
        (∫⁻ y, ∑ j : Fin (m + 1),
          f (y j) x * ENNReal.ofReal (imtmSelectProb w y j * imtmAccept w x y j) ∂QK) ∂μ := by
  sorry

theorem imtmKernel_stationary {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    let πMeas := μ.withDensity (fun x => ENNReal.ofReal (π x))
    πMeas.bind (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) = πMeas := by
  sorry

theorem imtmKernel_soundRewrite {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [SigmaFinite μ]
    (π q : Θ → ℝ) (hπ_meas : Measurable π) (hq_meas : Measurable q)
    (hπ_pos : ∀ z, 0 < π z) (hq_pos : ∀ z, 0 < q z)
    (m : ℕ) (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (q z)))) :
    let πMeas := μ.withDensity (fun x => ENNReal.ofReal (π x))
    SoundRewrite πMeas πMeas (imtmKernel μ π q hπ_meas hq_meas m hQ_prob) := by
  sorry

theorem imtmAccept_one_eq_imh {Θ : Type*} (π q : Θ → ℝ) (x : Θ) (y : Fin 1 → Θ)
    (hπx : 0 < π x) (hqx : 0 < q x) (hqy : 0 < q (y 0)) :
    imtmAccept (imtmWeight π q) x y 0 = imhAccept π q x (y 0) ∧
      imtmAccept (imtmWeight π q) x y 0 =
        min 1 (imtmWeight π q (y 0) / imtmWeight π q x) := by
  sorry

theorem imtmAccept_ge_imh_of_le {Θ : Type*} {K : ℕ}
    (w : Θ → ℝ) (x : Θ) (y : Fin K → Θ) (j : Fin K)
    (hwyj : 0 < w (y j)) (hle : w (y j) ≤ w x) (haux : ∀ k ≠ j, 0 ≤ w (y k)) :
    min 1 (w (y j) / w x) ≤ imtmAccept w x y j := by
  sorry

theorem imtm_wrong_reverse_denom_breaks_balance :
    let π : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w := imtmWeight π q
    let badAccept (x : Fin 2) (y : Fin 2 → Fin 2) : ℝ :=
      min 1 (imtmPoolSum w y / (2 * w x))
    let badFlow (x z : Fin 2) : ℝ :=
      ∑ y : Fin 2 → Fin 2, (∏ k : Fin 2, q (y k)) *
        ∑ j : Fin 2, if y j = z then imtmSelectProb w y j * badAccept x y else 0
    let badKernel (x z : Fin 2) : ℝ :=
      badFlow x z + if z = x then (1 - ∑ u : Fin 2, badFlow x u) else 0
    (π 0 * badKernel 0 1 ≠ π 1 * badKernel 1 0) ∧
      (∑ x : Fin 2, π x * badKernel x 0 ≠ π 0) := by
  sorry

/-! ## Section 3: `H4` — `FreezeGuard` Two-Phase Stationarity & Rotated Householder-HMC Invariance -/
/-! ### 3.1 Exact Householder-Rotated HMC Leapfrog Invariance (`_rotated_hmc_step_inplace`) -/
def rotKickStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (δ : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  (s.1, s.2 - δ • (Lᵀ *ᵥ gradU s.1))

def rotDriftStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ) (δ : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  (s.1 + δ • (L *ᵥ s.2), s.2)

def rotLeapfrogStep {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  rotKickStep L gradU (ε / 2) (rotDriftStep L ε (rotKickStep L gradU (ε / 2) s))

def rotLeapfrogRollout {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ℕ → (Fin D → ℝ) × (Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ)
  | 0, s => s
  | n + 1, s => rotLeapfrogStep L gradU ε (rotLeapfrogRollout L gradU ε n s)

def rotHamiltonian {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  U s.1 + (1 / 2 : ℝ) * (s.2 ⬝ᵥ s.2)

def rotDeltaH {D : ℕ} (U : (Fin D → ℝ) → ℝ) (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) (n : ℕ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  rotHamiltonian U (rotLeapfrogRollout L gradU ε n s) - rotHamiltonian U s

def adaptedSymplecticForm {D : ℕ} (Linv : Matrix (Fin D) (Fin D) ℝ)
    (v w : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  (Linv *ᵥ v.1) ⬝ᵥ w.2 - v.2 ⬝ᵥ (Linv *ᵥ w.1)

def rotStdGaussPdf {D : ℕ} (p : Fin D → ℝ) : ℝ :=
  ∏ j : Fin D, ProbabilityTheory.gaussianPDFReal 0 1 (p j)

theorem rotLeapfrogStep_reversible {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    momFlip (rotLeapfrogStep L gradU ε (momFlip (rotLeapfrogStep L gradU ε s))) = s := by
  sorry

theorem rotLeapfrogRollout_reversible {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ∀ (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)),
      momFlip (rotLeapfrogRollout L gradU ε n
        (momFlip (rotLeapfrogRollout L gradU ε n s))) = s := by
  sorry

theorem rotLeapfrogStep_measurePreserving {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU) (ε : ℝ) :
    MeasurePreserving (rotLeapfrogStep L gradU ε)
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))) := by
  sorry

theorem rotLeapfrogRollout_measurePreserving {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU) (ε : ℝ) :
    ∀ n : ℕ,
      MeasurePreserving (rotLeapfrogRollout L gradU ε n)
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ)))
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))) := by
  sorry

theorem rotLeapfrogStep_whitened_conjugacy {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ)
    (u p : Fin D → ℝ) :
    let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
    let res := rotLeapfrogStep 1 gradTilde ε (u, p)
    rotLeapfrogStep L gradU ε (L *ᵥ u, p) = (L *ᵥ res.1, res.2) := by
  sorry

theorem rotLeapfrogRollout_whitened_conjugacy {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) :
    ∀ (n : ℕ) (u p : Fin D → ℝ),
      let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
      let res := rotLeapfrogRollout 1 gradTilde ε n (u, p)
      rotLeapfrogRollout L gradU ε n (L *ᵥ u, p) = (L *ᵥ res.1, res.2) := by
  sorry

theorem rotLeapfrogRollout_whitened_hasFDerivAt_symplectic {D : ℕ}
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (H : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    let gradTilde : (Fin D → ℝ) → (Fin D → ℝ) := fun w => Lᵀ *ᵥ gradU (L *ᵥ w)
    ∃ dΦ : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)),
      HasFDerivAt (rotLeapfrogRollout 1 gradTilde ε n) dΦ s ∧
      ∀ v w, symplecticForm (dΦ v) (dΦ w) = symplecticForm v w := by
  sorry

theorem rotLeapfrogRollout_adapted_hasFDerivAt_symplectic {D : ℕ}
    (L Linv : Matrix (Fin D) (Fin D) ℝ)
    (hLLinv : L * Linv = 1) (hLinvL : Linv * L = 1)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (H : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hgrad : ∀ q, HasFDerivAt gradU (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (H q))) q)
    (hHsym : ∀ q, (H q)ᵀ = H q)
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    ∃ dΦ : ((Fin D → ℝ) × (Fin D → ℝ)) →L[ℝ] ((Fin D → ℝ) × (Fin D → ℝ)),
      HasFDerivAt (rotLeapfrogRollout L gradU ε n) dΦ s ∧
      ∀ v w, adaptedSymplecticForm Linv (dΦ v) (dΦ w) = adaptedSymplecticForm Linv v w := by
  sorry

theorem rotHamiltonian_momFlip {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    rotHamiltonian U (momFlip s) = rotHamiltonian U s := by
  sorry

theorem rotDeltaH_rev {D : ℕ} (U : (Fin D → ℝ) → ℝ) (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (ε : ℝ) (n : ℕ)
    (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    rotDeltaH U L gradU ε n (momFlip (rotLeapfrogRollout L gradU ε n s)) =
      -rotDeltaH U L gradU ε n s := by
  sorry

theorem rotHmc_mh_detailed_balance {D : ℕ} (U : (Fin D → ℝ) → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ) (gradU : (Fin D → ℝ) → (Fin D → ℝ))
    (ε : ℝ) (n : ℕ) (s : (Fin D → ℝ) × (Fin D → ℝ)) :
    let s' := rotLeapfrogRollout L gradU ε n s
    let dH := rotDeltaH U L gradU ε n s
    let dHrev := rotDeltaH U L gradU ε n (momFlip s')
    Real.exp (-rotHamiltonian U s) * min 1 (Real.exp (-dH)) =
      Real.exp (-rotHamiltonian U (momFlip s')) * min 1 (Real.exp (-dHrev)) := by
  sorry

theorem rotHmc_integral_detailed_balance {D : ℕ}
    (U : (Fin D → ℝ) → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ)
    (f : ((Fin D → ℝ) × (Fin D → ℝ)) → ((Fin D → ℝ) × (Fin D → ℝ)) → ℝ≥0∞) :
    let Φ := rotLeapfrogRollout L gradU ε n
    let μ := (volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin D → ℝ))
    let w : ((Fin D → ℝ) × (Fin D → ℝ)) → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.exp (-rotHamiltonian U s) *
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s)))
    ∫⁻ s, w s * f s (Φ s) ∂μ = ∫⁻ s, w s * f (momFlip (Φ s)) (momFlip s) ∂μ := by
  sorry

def rotHmcKernel {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    Kernel (Fin D → ℝ) (Fin D → ℝ) where
  toFun q :=
    let Φ := rotLeapfrogRollout L gradU ε n
    let α : (Fin D → ℝ) × (Fin D → ℝ) → ℝ := fun s =>
      min 1 (Real.exp (-rotDeltaH U L gradU ε n s))
    let pGauss : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
    (pGauss.withDensity (fun p => ENNReal.ofReal (α (q, p)))).map (fun p => (Φ (q, p)).1) +
      (∫⁻ p, ENNReal.ofReal (1 - α (q, p)) ∂pGauss) • Measure.dirac q
  measurable' := by
    let Φ := rotLeapfrogRollout L gradU ε n
    have hΦ_meas : Measurable Φ :=
      (rotLeapfrogRollout_measurePreserving L gradU hgrad ε n).measurable
    have hH_meas : Measurable (rotHamiltonian U) := by
      unfold rotHamiltonian
      have hsq : Measurable (fun p : Fin D → ℝ => p ⬝ᵥ p) := by
        unfold dotProduct
        exact Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).mul (measurable_pi_apply i)
      exact (hU.comp measurable_fst).add (measurable_const.mul (hsq.comp measurable_snd))
    have hα_meas : Measurable (fun s : (Fin D → ℝ) × (Fin D → ℝ) =>
        min 1 (Real.exp (-rotDeltaH U L gradU ε n s))) :=
      measurable_const.min
        (Real.continuous_exp.measurable.comp ((hH_meas.comp hΦ_meas).sub hH_meas).neg)
    let pGauss : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun p => ENNReal.ofReal (rotStdGaussPdf p))
    have hp_prob : IsProbabilityMeasure pGauss := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hind : ∀ k : ℕ, ∫⁻ p : Fin k → ℝ, ENNReal.ofReal (rotStdGaussPdf p) = 1 := by
        intro k
        induction k with
        | zero =>
          simp [rotStdGaussPdf, volume_pi]
        | succ k ih =>
          have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
            (fun _ : Fin (k + 1) => ℝ) 0
          rw [← hmp.symm.lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurableEmbedding]
          have hfact : ∀ x : ℝ × (Fin k → ℝ),
              ENNReal.ofReal (rotStdGaussPdf
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm x)) =
              ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
                ENNReal.ofReal (rotStdGaussPdf x.2) := by
            intro ⟨u, rest⟩
            unfold rotStdGaussPdf
            rw [Fin.prod_univ_succ,
              ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)]
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [lintegral_congr hfact]
          have hmeas_prod : Measurable (fun x : ℝ × (Fin k → ℝ) =>
              ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x.1) *
                ENNReal.ofReal (rotStdGaussPdf x.2)) :=
            ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp measurable_fst).ennreal_ofReal.mul
              ((Finset.measurable_prod Finset.univ fun j _ =>
                (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)).comp
                measurable_snd).ennreal_ofReal
          rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih, mul_one]
          exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
      exact hind D
    have : IsProbabilityMeasure pGauss := hp_prob
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h1 : Measurable (fun q : Fin D → ℝ =>
        ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
          (fun p => (Φ (q, p)).1)) S) := by
      have hrew : (fun q : Fin D → ℝ =>
          ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) S) =
          fun q => ∫⁻ p, S.indicator 1 (Φ (q, p)).1 *
            ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss := by
        funext q
        have hqΦ : Measurable (fun p : Fin D → ℝ => (Φ (q, p)).1) :=
          measurable_fst.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
        rw [Measure.map_apply hqΦ hS, withDensity_apply _ (hqΦ hS), ← lintegral_indicator (hqΦ hS)]
        refine lintegral_congr fun p => ?_
        by_cases hmem : (Φ (q, p)).1 ∈ S <;> simp [hmem]
      rw [hrew]
      exact (((measurable_const.indicator hS).comp (measurable_fst.comp hΦ_meas)).mul
        hα_meas.ennreal_ofReal).lintegral_prod_right'
    have hrej : Measurable (fun q : Fin D → ℝ =>
        ∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) :=
      ((measurable_const.sub hα_meas).ennreal_ofReal).lintegral_prod_right'
    have h2 : Measurable (fun q : Fin D → ℝ =>
        ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
          Measure.dirac q) S) := by
      have hrew : (fun q : Fin D → ℝ =>
          ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S) =
          fun q => (∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) *
            S.indicator 1 q := by
        funext q
        simp [smul_eq_mul, Measure.dirac_apply' _ hS]
      rw [hrew]
      exact hrej.mul (measurable_const.indicator hS)
    have htot : (fun q : Fin D → ℝ =>
        (((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) +
          (∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S) =
        fun q =>
          ((pGauss.withDensity (fun p => ENNReal.ofReal (min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))))).map
            (fun p => (Φ (q, p)).1)) S +
          ((∫⁻ p, ENNReal.ofReal (1 - min 1 (Real.exp (-rotDeltaH U L gradU ε n (q, p)))) ∂pGauss) •
            Measure.dirac q) S := by
      funext q; simp
    rw [htot]
    exact h1.add h2

theorem rotHmcKernel_isMarkov {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    IsMarkovKernel (rotHmcKernel U hU L gradU hgrad ε n) := by
  sorry

theorem rotHmcKernel_pi_invariant {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    πMeas.bind (rotHmcKernel U hU L gradU hgrad ε n) = πMeas := by
  sorry

theorem rotHmcKernel_soundRewrite {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (ε : ℝ) (n : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    SoundRewrite πMeas πMeas (rotHmcKernel U hU L gradU hgrad ε n) := by
  sorry

/-! ### 3.2 `FreezeGuard` Two-Phase Stationarity Theorem -/
def frozenProductionKernel {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X) (ω₁ : Ω₁) : Kernel X X :=
  K (Θ ω₁)

theorem freezeGuard_conditional_iter_invariant {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (ω₁ : Ω₁) :
    ∀ T : ℕ, π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T) = π := by
  sorry

theorem freezeGuard_soundRewrite {Ω₁ 𝒱 X : Type*} [MeasurableSpace X]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    [∀ θ : 𝒱, IsMarkovKernel (K θ)]
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (ω₁ : Ω₁) (T : ℕ) :
    SoundRewrite π π (iterKernel (frozenProductionKernel Θ K ω₁) T) := by
  sorry

theorem freezeGuard_unconditional_invariant {Ω₁ 𝒱 X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π) (T : ℕ) (A : Set X) :
    ∫⁻ ω₁, (π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)) A ∂μ₁ = π A := by
  sorry

theorem freezeGuard_observable_unbiased {Ω₁ 𝒱 X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace X]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (π : Measure X) (Θ : Ω₁ → 𝒱) (K : 𝒱 → Kernel X X)
    [∀ θ : 𝒱, IsMarkovKernel (K θ)]
    (hinv : ∀ θ : 𝒱, π.bind (K θ) = π)
    (T : ℕ) (f : X → ℝ) (hf : Integrable f π) :
    (∀ ω₁, ∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T)) = ∫ x, f x ∂π) ∧
    (∫ ω₁, (∫ x, f x ∂(π.bind (iterKernel (frozenProductionKernel Θ K ω₁) T))) ∂μ₁ = ∫ x, f x ∂π) ∧
    (∀ ω₁, ∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T) =
      ∫ x, f x ∂π) ∧
    (∫ ω₁, (∫ xs, pathSampleMean f xs ∂(markovChainLaw π (frozenProductionKernel Θ K ω₁) T)) ∂μ₁ =
      ∫ x, f x ∂π) := by
  sorry

theorem freezeGuard_householderHmc_invariant {Ω₁ : Type*} {D : ℕ}
    (U : (Fin D → ℝ) → ℝ) (hU : Measurable U)
    (gradU : (Fin D → ℝ) → (Fin D → ℝ)) (hgrad : Measurable gradU)
    (Θ : Ω₁ → List (Fin D → ℝ) × (Fin D → ℝ) × ℝ × ℕ)
    (ω₁ : Ω₁) (T : ℕ) :
    let πMeas : Measure (Fin D → ℝ) :=
      (volume : Measure (Fin D → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    let K : (List (Fin D → ℝ) × (Fin D → ℝ) × ℝ × ℕ) → Kernel (Fin D → ℝ) (Fin D → ℝ) :=
      fun p => rotHmcKernel U hU (householderPrecond p.1 p.2.1) gradU hgrad p.2.2.1 p.2.2.2
    πMeas.bind (iterKernel (frozenProductionKernel Θ K ω₁) T) = πMeas := by
  sorry

/-! ### 3.3 Negative Control (`H4`) — Post-Freeze Adaptation Leakage Breaks Stationarity -/
theorem postFreezeAdaptationLeakage_breaks_stationarity :
    let π : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let K : Bool → Fin 2 → Fin 2 → ℝ := fun θ i j =>
      if θ then
        -- Frozen parameter `true`: full Metropolis swap for `π = (2/3, 1/3)`
        if i = 0 then (if j = 0 then 1 / 2 else 1 / 2)
        else (if j = 0 then 1 else 0)
      else
        -- Frozen parameter `false`: lazy identity kernel
        if i = j then 1 else 0
    let adapt : Fin 2 → Bool := fun i => decide (i = 1)
    let K_adapt : Fin 2 → Fin 2 → ℝ := fun i j => K (adapt i) i j
    (∀ θ i, ∑ j : Fin 2, K θ i j = 1) ∧
    (∀ θ j, ∑ i : Fin 2, π i * K θ i j = π j) ∧
    (∑ i : Fin 2, π i * K_adapt i 0 ≠ π 0) := by
  sorry

/-! ## Section 4: Concrete Non-Vacuity Witnesses (`H1`, `H5a`, `H4`) -/
theorem witness_h1_householder_barker_epistemic_mixture :
    let V : List (Fin 2 → ℝ) := [![1, 0], ![1, 1]]
    let d : Fin 2 → ℝ := ![2, 3]
    let s : Fin 2 → ℝ := ![1 / 2, -(1 / 4)]
    let θ₀ : Fin 2 → ℝ := ![0, 0]
    |(householderPrecond V d).det| = 6 ∧
    (householderPrecond V d * (householderPrecond V d)ᵀ).PosDef ∧
    (∫ θ' : Fin 2 → ℝ, barkerLocalPdf V d s θ₀ θ' = 1) ∧
    (0 < epistemicGateWeight (1 / 10) 2 1 (3 / 2) ∧
      epistemicGateWeight (1 / 10) 2 1 (3 / 2) < 1) := by
  sorry

theorem witness_h5a_indep_mtm :
    let π : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ x, ∑ z : Fin 2, imtmFinKernel (K := 3) π q x z = 1) ∧
    (∀ x z, π x * imtmFinKernel (K := 3) π q x z = π z * imtmFinKernel (K := 3) π q z x) ∧
    (∀ z, ∑ x : Fin 2, π x * imtmFinKernel (K := 3) π q x z = π z) := by
  sorry

theorem witness_h4_freezeGuard_rotated_hmc :
    let U : (Fin 2 → ℝ) → ℝ := fun q => (1 / 2 : ℝ) * (q ⬝ᵥ q)
    let gradU : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q => q
    let V : List (Fin 2 → ℝ) := [![1, 1]]
    let d : Fin 2 → ℝ := ![2, 1 / 2]
    let L := householderPrecond V d
    let πMeas : Measure (Fin 2 → ℝ) :=
      (volume : Measure (Fin 2 → ℝ)).withDensity (fun q => ENNReal.ofReal (Real.exp (-U q)))
    (∀ s, momFlip (rotLeapfrogRollout L gradU (1 / 4) 2
        (momFlip (rotLeapfrogRollout L gradU (1 / 4) 2 s))) = s) ∧
    MeasurePreserving (rotLeapfrogRollout L gradU (1 / 4) 2)
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure (Fin 2 → ℝ))) ∧
    (∃ (hU : Measurable U) (hgrad : Measurable gradU),
      SoundRewrite πMeas πMeas (iterKernel (rotHmcKernel U hU L gradU hgrad (1 / 4) 2) 3)) := by
  sorry

end NumenomicsPPL
