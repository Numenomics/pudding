import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.DenseGpDensity
import NumenomicsPPL.DistributionsV010
import NumenomicsPPL.KroneckerGpV010
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.V011CirculantSkewT`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped BigOperators ENNReal Kronecker MatrixOrder

namespace NumenomicsPPL

/-! ## Section 1: Exact 1D & 2D Circulant-Embedding Spectral Whitening & Periodic FAHMC -/

def circulantCov {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Q * diagonal lam * Qᵀ

def circulantSqrtFactor {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Q * diagonal (fun k => Real.sqrt (lam k))

def circulantWhiteningMap {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    Matrix (Fin D) (Fin M) ℝ :=
  P * circulantSqrtFactor Q lam

def circulantEmbed2DCov {M₁ M₂ : ℕ}
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) :
    Matrix (Fin M₁ × Fin M₂) (Fin M₁ × Fin M₂) ℝ :=
  (Q₁ ⊗ₖ Q₂) * diagonal lam * (Q₁ ⊗ₖ Q₂)ᵀ

def circulantWhitening2DMap {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) :
    Matrix (Fin D₁ × Fin D₂) (Fin M₁ × Fin M₂) ℝ :=
  (P₁ ⊗ₖ P₂) * ((Q₁ ⊗ₖ Q₂) * diagonal (fun p => Real.sqrt (lam p)))

def fahmcFourierMass {M : ℕ} (lam : Fin M → ℝ) (hBar : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 + hBar • diagonal lam

def fahmcFieldMass {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (hBar : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  C⁻¹ + hBar • 1

def IsToeplitz {D : ℕ} (K : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ i j i' j' : Fin D, (i : ℤ) - (j : ℤ) = (i' : ℤ) - (j' : ℤ) → K i j = K i' j'

def IsCirculant {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ i j i' j' : Fin M,
    ((i : ℕ) + M - (j : ℕ)) % M = ((i' : ℕ) + M - (j' : ℕ)) % M → C i j = C i' j'

def prefixProj (D M : ℕ) (_hDM : D ≤ M) : Matrix (Fin D) (Fin M) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

def irregularGridCov3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, (1 / 2 : ℝ), (1 / 8 : ℝ);
     (1 / 2 : ℝ), 1, (1 / 4 : ℝ);
     (1 / 8 : ℝ), (1 / 4 : ℝ), 1]

def realDft4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 1 / Real.sqrt 2, (1 / 2 : ℝ), 0;
     (1 / 2 : ℝ), 0, -(1 / 2 : ℝ), 1 / Real.sqrt 2;
     (1 / 2 : ℝ), -(1 / Real.sqrt 2), (1 / 2 : ℝ), 0;
     (1 / 2 : ℝ), 0, -(1 / 2 : ℝ), -(1 / Real.sqrt 2)]

def circulantLam4 : Fin 4 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 2

theorem circulantCov_symm {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) :
    (circulantCov Q lam)ᵀ = circulantCov Q lam := by
  sorry

theorem circulantCov_posDef {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantCov Q lam).PosDef := by
  sorry

theorem circulantCov_inv {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantCov Q lam)⁻¹ = Q * diagonal (fun k => (lam k)⁻¹) * Qᵀ := by
  sorry

theorem circulantCov_det {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hQ : Qᵀ * Q = 1) :
    (circulantCov Q lam).det = ∏ k : Fin M, lam k := by
  sorry

theorem circulantCov_logDet {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    Real.log (circulantCov Q lam).det = ∑ k : Fin M, Real.log (lam k) := by
  sorry

theorem circulantSqrtFactor_mul_transpose {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    circulantSqrtFactor Q lam * (circulantSqrtFactor Q lam)ᵀ = circulantCov Q lam := by
  sorry

theorem circulantSqrtFactor_quadForm {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    (circulantSqrtFactor Q lam *ᵥ w) ⬝ᵥ
        ((circulantCov Q lam)⁻¹ *ᵥ (circulantSqrtFactor Q lam *ᵥ w)) = w ⬝ᵥ w := by
  sorry

theorem circulantSqrtFactor_logPdf_jacobian {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    DenseGp.logPdf (circulantCov Q lam) (circulantSqrtFactor Q lam *ᵥ w) +
        Real.log |(circulantSqrtFactor Q lam).det| =
      DenseGp.logPdf (1 : Matrix (Fin M) (Fin M) ℝ) w := by
  sorry

theorem circulantWhiteningMap_mul_transpose {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) :
    circulantWhiteningMap P Q lam * (circulantWhiteningMap P Q lam)ᵀ =
      P * circulantCov Q lam * Pᵀ := by
  sorry

theorem circulantWhiteningMap_cov_parity {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hproj : P * circulantCov Q lam * Pᵀ = K) :
    circulantWhiteningMap P Q lam * (circulantWhiteningMap P Q lam)ᵀ = K := by
  sorry

theorem circulantWhiteningMap_adjoint {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (w : Fin M → ℝ) (g : Fin D → ℝ) :
    (circulantWhiteningMap P Q lam *ᵥ w) ⬝ᵥ g =
      w ⬝ᵥ ((circulantWhiteningMap P Q lam)ᵀ *ᵥ g) := by
  sorry

theorem circulantWhiteningMap_pullback_factor {D M : ℕ}
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (g : Fin D → ℝ) :
    (circulantWhiteningMap P Q lam)ᵀ *ᵥ g =
      diagonal (fun k => Real.sqrt (lam k)) *ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ g)) := by
  sorry

theorem gauss_linear_pushforward_of_gram {D M : ℕ} (hDM : D ≤ M)
    (A : Matrix (Fin D) (Fin M) ℝ) (K : Matrix (Fin D) (Fin D) ℝ)
    (hK : K.PosDef) (hA : A * Aᵀ = K) :
    ((volume : Measure (Fin M → ℝ)).withDensity (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).map
        (fun w : Fin M → ℝ => A *ᵥ w) =
      (volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K) := by
  sorry

theorem circulantWhitening_pushforward_gauss {D M : ℕ} (hDM : D ≤ M)
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hK : K.PosDef) (hproj : P * circulantCov Q lam * Pᵀ = K) :
    ((volume : Measure (Fin M → ℝ)).withDensity (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).map
        (fun w : Fin M → ℝ => circulantWhiteningMap P Q lam *ᵥ w) =
      (volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K) := by
  sorry

theorem circulantWhitening_posterior_soundRewrite {D M : ℕ} (hDM : D ≤ M)
    (P : Matrix (Fin D) (Fin M) ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (K : Matrix (Fin D) (Fin D) ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hK : K.PosDef) (hproj : P * circulantCov Q lam * Pᵀ = K)
    (lik : (Fin D → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    SoundRewrite
      (((volume : Measure (Fin D → ℝ)).withDensity (DenseGp.pdf K)).withDensity lik)
      (((volume : Measure (Fin M → ℝ)).withDensity
          (DenseGp.pdf (1 : Matrix (Fin M) (Fin M) ℝ))).withDensity
        (fun w => lik (circulantWhiteningMap P Q lam *ᵥ w)))
      (Kernel.deterministic (fun w => circulantWhiteningMap P Q lam *ᵥ w)
        (LinearMap.continuous_of_finiteDimensional
          (Matrix.mulVecLin (circulantWhiteningMap P Q lam))).measurable) := by
  sorry

theorem circulantEmbed2D_posDef {M₁ M₂ : ℕ}
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hlam : ∀ p, 0 < lam p) :
    (circulantEmbed2DCov Q₁ Q₂ lam).PosDef := by
  sorry

theorem circulantWhitening2D_mul_transpose {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) (hlam : ∀ p, 0 ≤ lam p) :
    circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam * (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ =
      (P₁ ⊗ₖ P₂) * circulantEmbed2DCov Q₁ Q₂ lam * (P₁ ⊗ₖ P₂)ᵀ := by
  sorry

theorem circulantWhitening2D_cov_parity {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ) (K : Matrix (Fin D₁ × Fin D₂) (Fin D₁ × Fin D₂) ℝ)
    (hlam : ∀ p, 0 ≤ lam p)
    (hproj : (P₁ ⊗ₖ P₂) * circulantEmbed2DCov Q₁ Q₂ lam * (P₁ ⊗ₖ P₂)ᵀ = K) :
    circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam * (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ = K := by
  sorry

theorem circulantWhitening2D_adjoint {D₁ M₁ D₂ M₂ : ℕ}
    (P₁ : Matrix (Fin D₁) (Fin M₁) ℝ) (P₂ : Matrix (Fin D₂) (Fin M₂) ℝ)
    (Q₁ : Matrix (Fin M₁) (Fin M₁) ℝ) (Q₂ : Matrix (Fin M₂) (Fin M₂) ℝ)
    (lam : Fin M₁ × Fin M₂ → ℝ)
    (w : Fin M₁ × Fin M₂ → ℝ) (g : Fin D₁ × Fin D₂ → ℝ) :
    (circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam *ᵥ w) ⬝ᵥ g =
      w ⬝ᵥ ((circulantWhitening2DMap P₁ P₂ Q₁ Q₂ lam)ᵀ *ᵥ g) := by
  sorry

theorem periodicWhitening_gram_diagonal {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 ≤ lam k) :
    (circulantSqrtFactor Q lam)ᵀ * circulantSqrtFactor Q lam = diagonal lam := by
  sorry

theorem fahmcFourierMass_eq_diagonal {M : ℕ} (lam : Fin M → ℝ) (hBar : ℝ) :
    fahmcFourierMass lam hBar = diagonal (fun k => 1 + hBar * lam k) := by
  sorry

theorem fahmcFourierMass_posDef {M : ℕ} (lam : Fin M → ℝ) {hBar : ℝ}
    (hlam : ∀ k, 0 < lam k) (hhBar : 0 ≤ hBar) :
    (fahmcFourierMass lam hBar).PosDef := by
  sorry

theorem fahmcFourierMass_inv {M : ℕ} (lam : Fin M → ℝ) {hBar : ℝ}
    (hlam : ∀ k, 0 < lam k) (hhBar : 0 ≤ hBar) :
    (fahmcFourierMass lam hBar)⁻¹ = diagonal (fun k => (1 + hBar * lam k)⁻¹) := by
  sorry

theorem fahmc_mass_congruence {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hBar : ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) :
    (circulantSqrtFactor Q lam)ᵀ * fahmcFieldMass (circulantCov Q lam) hBar *
        circulantSqrtFactor Q lam =
      fahmcFourierMass lam hBar := by
  sorry

theorem fahmc_mass_quadForm {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℝ) (lam : Fin M → ℝ) (hBar : ℝ)
    (hQ : Qᵀ * Q = 1) (hlam : ∀ k, 0 < lam k) (w : Fin M → ℝ) :
    (circulantSqrtFactor Q lam *ᵥ w) ⬝ᵥ
        (fahmcFieldMass (circulantCov Q lam) hBar *ᵥ (circulantSqrtFactor Q lam *ᵥ w)) =
      w ⬝ᵥ (fahmcFourierMass lam hBar *ᵥ w) := by
  sorry

theorem circulant_prefix_isToeplitz {D M : ℕ} (hDM : D ≤ M)
    (C : Matrix (Fin M) (Fin M) ℝ) (hC : IsCirculant C) :
    IsToeplitz (prefixProj D M hDM * C * (prefixProj D M hDM)ᵀ) := by
  sorry

theorem nonToeplitz_not_circulant_embeddable :
    ¬ ∃ (M : ℕ) (hDM : 3 ≤ M) (C : Matrix (Fin M) (Fin M) ℝ),
        IsCirculant C ∧
          prefixProj 3 M hDM * C * (prefixProj 3 M hDM)ᵀ = irregularGridCov3 := by
  sorry

theorem realDft4_orthogonal : realDft4ᵀ * realDft4 = 1 := by
  sorry

theorem paddedWhitening_gram_not_diagonal :
    IsCirculant (circulantCov realDft4 circulantLam4) ∧
      (circulantCov realDft4 circulantLam4).PosDef ∧
      ((circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4)ᵀ *
          circulantWhiteningMap (prefixProj 2 4 (by omega)) realDft4 circulantLam4) 0 1 ≠ 0 := by
  sorry

/-! ## Section 2: Wang–Boyer–Genton Student-t-Dominated 3rd-Order Skewness Edgeworth Proposal -/

def skewSigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

def skewTilt (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g u)

def skewDensity {d : ℕ} (t : (Fin d → ℝ) → ℝ) (δ : ℝ) (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  t u * skewTilt δ g u

def dampedCubicJet {d : ℕ} (c3 : (Fin d → ℝ) → ℝ) (γ : ℝ) (u : Fin d → ℝ) : ℝ :=
  c3 u / (1 + γ * (u ⬝ᵥ u))

def skewSignFlipKeepProb (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  skewTilt δ g u / 2

def skewSignFlipExpectation {d : ℕ} (t : (Fin d → ℝ) → ℝ) (δ : ℝ)
    (g : (Fin d → ℝ) → ℝ) (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ u : Fin d → ℝ,
    t u * (skewSignFlipKeepProb δ g u * φ u + (1 - skewSignFlipKeepProb δ g u) * φ (-u))

def skewTilt1D (δ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * g s)

def dampedCubic1D (c γ s : ℝ) : ℝ :=
  c * s ^ 3 / (1 + γ * s ^ 2)

def naiveEdgeworthFactor (c u : ℝ) : ℝ :=
  1 + c * u ^ 3

def mvStudentTPdf {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : ℝ :=
  Real.exp (mvStudentTLogPdf ν 0 S u)

theorem skewSigmoid_pos (z : ℝ) : 0 < skewSigmoid z := by
  sorry

theorem skewSigmoid_lt_one (z : ℝ) : skewSigmoid z < 1 := by
  sorry

theorem skewSigmoid_zero : skewSigmoid 0 = 1 / 2 := by
  sorry

theorem skewSigmoid_reflect (z : ℝ) : skewSigmoid (-z) + skewSigmoid z = 1 := by
  sorry

theorem skewTilt_reflect (δ : ℝ) {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg : ∀ u, g (-u) = -g u) (u : Fin d → ℝ) :
    skewTilt δ g u + skewTilt δ g (-u) = 2 := by
  sorry

theorem dampedCubicJet_odd {d : ℕ} (c3 : (Fin d → ℝ) → ℝ) (γ : ℝ)
    (hc3 : ∀ u, c3 (-u) = -c3 u) (u : Fin d → ℝ) :
    dampedCubicJet c3 γ (-u) = -dampedCubicJet c3 γ u := by
  sorry

theorem skewTilt_bounds {δ : ℝ} (hδ1 : δ < 1) {d : ℕ} (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :
    δ < skewTilt δ g u ∧ skewTilt δ g u < 2 - δ := by
  sorry

theorem skewDensity_pos {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ) {u : Fin d → ℝ} (ht : 0 < t u) :
    0 < skewDensity t δ g u := by
  sorry

theorem skewDensity_envelope {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ) {u : Fin d → ℝ} (ht : 0 ≤ t u) :
    δ * t u ≤ skewDensity t δ g u ∧ skewDensity t δ g u ≤ (2 - δ) * t u := by
  sorry

theorem skewDensity_integrable {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_nn : ∀ u, 0 ≤ t u) (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g) :
    Integrable (skewDensity t δ g) (volume : Measure (Fin d → ℝ)) := by
  sorry

theorem skewDensity_integral_eq {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫ u : Fin d → ℝ, skewDensity t δ g u = ∫ u : Fin d → ℝ, t u := by
  sorry

theorem skewDensity_integral_eq_one {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    (ht_one : ∫ u : Fin d → ℝ, t u = 1)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫ u : Fin d → ℝ, skewDensity t δ g u = 1 := by
  sorry

theorem skewDensity_lintegral_eq_one {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u)
    (ht_int : Integrable t (volume : Measure (Fin d → ℝ)))
    (ht_one : ∫ u : Fin d → ℝ, t u = 1)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g) :
    ∫⁻ u : Fin d → ℝ, ENNReal.ofReal (skewDensity t δ g u) = 1 := by
  sorry

theorem skewImportanceWeight_le {d : ℕ} {t π : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (g : (Fin d → ℝ) → ℝ)
    {u : Fin d → ℝ} (ht : 0 < t u) (hπ : 0 ≤ π u) :
    π u / skewDensity t δ g u ≤ (1 / δ) * (π u / t u) := by
  sorry

theorem skewImportanceWeight_sq_bound {d : ℕ} {t π : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_pos : ∀ u, 0 < t u)
    (ht_meas : Measurable t) (hπ_meas : Measurable π)
    {g : (Fin d → ℝ) → ℝ} (hg_meas : Measurable g)
    (hL2 : Integrable (fun u : Fin d → ℝ => (π u / t u) ^ 2 * t u)
      (volume : Measure (Fin d → ℝ))) :
    Integrable (fun u : Fin d → ℝ =>
        (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u)
      (volume : Measure (Fin d → ℝ)) ∧
    ∫ u : Fin d → ℝ, (π u / skewDensity t δ g u) ^ 2 * skewDensity t δ g u ≤
      (1 / δ) * ∫ u : Fin d → ℝ, (π u / t u) ^ 2 * t u := by
  sorry

theorem skewSignFlipKeepProb_bounds_and_compl {δ : ℝ} (hδ1 : δ < 1) {d : ℕ}
    (g : (Fin d → ℝ) → ℝ) (hg_odd : ∀ u, g (-u) = -g u) (u : Fin d → ℝ) :
    δ / 2 < skewSignFlipKeepProb δ g u ∧
      skewSignFlipKeepProb δ g u < 1 - δ / 2 ∧
      1 - skewSignFlipKeepProb δ g u = skewSignFlipKeepProb δ g (-u) := by
  sorry

theorem skewSignFlip_expectation_eq {d : ℕ} {t : (Fin d → ℝ) → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (ht_even : ∀ u, t (-u) = t u) (ht_nn : ∀ u, 0 ≤ t u) (ht_meas : Measurable t)
    {g : (Fin d → ℝ) → ℝ} (hg_odd : ∀ u, g (-u) = -g u) (hg_meas : Measurable g)
    {φ : (Fin d → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun u : Fin d → ℝ => t u * |φ u|) (volume : Measure (Fin d → ℝ))) :
    skewSignFlipExpectation t δ g φ =
      ∫ u : Fin d → ℝ, φ u * skewDensity t δ g u := by
  sorry

theorem skewTilt1D_zero (δ : ℝ) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    skewTilt1D δ g 0 = 1 ∧ Real.log (skewTilt1D δ g 0) = 0 := by
  sorry

def skewLogTiltLink (δ y : ℝ) : ℝ :=
  Real.log (δ + 2 * (1 - δ) * skewSigmoid (2 / (1 - δ) * y))

theorem hasDerivAt_log_skewTilt1D_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {g : ℝ → ℝ} {g' : ℝ} (hg0 : g 0 = 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun s => Real.log (skewTilt1D δ g s)) g' 0 := by
  sorry

theorem dampedCubic_log_skewTilt_second_deriv_zero {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s))) 0 0 := by
  sorry

theorem dampedCubic_log_skewTilt_third_deriv_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (deriv (deriv (fun s => Real.log (skewTilt1D δ (dampedCubic1D c γ) s))))
      (6 * c) 0 := by
  sorry

theorem dampedCubic_log_skewTilt_isBigO_pow_five {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun s : ℝ => Real.log (skewTilt1D δ (dampedCubic1D c γ) s) - c * s ^ 3) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 5) := by
  sorry

theorem dampedCubicJet_log_skewTilt_ray_isBigO_pow_five {d : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c3 : (Fin d → ℝ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (v : Fin d → ℝ) (hcube : ∀ s : ℝ, c3 (s • v) = s ^ 3 * c3 v) :
    (fun s : ℝ => Real.log (skewTilt δ (dampedCubicJet c3 γ) (s • v)) - c3 v * s ^ 3) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 5) := by
  sorry

theorem naiveEdgeworth_negative_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ∃ u : ℝ, naiveEdgeworthFactor c u < 0 := by
  sorry

theorem naiveEdgeworth_witness_neg :
    naiveEdgeworthFactor 1 (-2) = -7 ∧ naiveEdgeworthFactor 1 (-2) < 0 := by
  sorry

theorem mvStudentTPdf_even_and_pos {d : ℕ} (ν : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) :
    mvStudentTPdf ν S (-u) = mvStudentTPdf ν S u ∧ 0 < mvStudentTPdf ν S u := by
  sorry

theorem mvStudentT_skewDensity_cauchy_witness :
    let t : (Fin 1 → ℝ) → ℝ := mvStudentTPdf 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let g : (Fin 1 → ℝ) → ℝ := dampedCubicJet (fun u => (u 0) ^ 3) 1
    (∀ u, 0 < skewDensity t (1 / 4) g u) ∧
      (∀ u, (1 / 4 : ℝ) * t u ≤ skewDensity t (1 / 4) g u ∧
        skewDensity t (1 / 4) g u ≤ (7 / 4 : ℝ) * t u) ∧
      ∫ u : Fin 1 → ℝ, skewDensity t (1 / 4) g u = 1 := by
  sorry

end NumenomicsPPL
