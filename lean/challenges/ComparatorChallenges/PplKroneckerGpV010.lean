import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import NumenomicsPPL.DenseGpKernel

/-!
Statement-only comparator challenge for `NumenomicsPPL.KroneckerGpV010`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set
open scoped BigOperators Kronecker

namespace NumenomicsPPL

/-! ## Section 1: Kronecker 2D GP (`K₁ ⊗ₖ K₂ + σ² • 1`) -/

theorem kron_mul_kron {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin n₁) (Fin p₁) ℝ)
    (C : Matrix (Fin m₂) (Fin n₂) ℝ) (D : Matrix (Fin n₂) (Fin p₂) ℝ) :
    (A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D) := by
  sorry

theorem kron_transpose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  sorry

theorem kron_orthogonal {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    (U₁ ⊗ₖ U₂)ᵀ * (U₁ ⊗ₖ U₂) = 1 := by
  sorry

theorem kron_orthogonal_mul_transpose {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    (U₁ ⊗ₖ U₂) * (U₁ ⊗ₖ U₂)ᵀ = 1 := by
  sorry

theorem kron_orthogonal_abs_det {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    |(U₁ ⊗ₖ U₂).det| = 1 := by
  sorry

theorem kron_diag_add_noise {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (σ : ℝ) :
    K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) =
      (U₁ ⊗ₖ U₂) * diagonal (fun p : Fin n₁ × Fin n₂ => lam₁ p.1 * lam₂ p.2 + σ ^ 2) *
        (U₁ ⊗ₖ U₂)ᵀ := by
  sorry

theorem kron_add_noise_posDef {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ) :
    (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).PosDef := by
  sorry

theorem kron_add_noise_inv {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ) :
    (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ))⁻¹ =
      (U₁ ⊗ₖ U₂) * diagonal (fun p : Fin n₁ × Fin n₂ => (lam₁ p.1 * lam₂ p.2 + σ ^ 2)⁻¹) *
        (U₁ ⊗ₖ U₂)ᵀ := by
  sorry

theorem kron_add_noise_det {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (σ : ℝ) :
    (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).det =
      ∏ i : Fin n₁, ∏ j : Fin n₂, (lam₁ i * lam₂ j + σ ^ 2) := by
  sorry

theorem kron_add_noise_logDet {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).det =
      ∑ i : Fin n₁, ∑ j : Fin n₂, Real.log (lam₁ i * lam₂ j + σ ^ 2) := by
  sorry

theorem kron_add_noise_quadForm {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n₁ × Fin n₂ → ℝ) :
    y ⬝ᵥ ((K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ))⁻¹ *ᵥ y) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        (((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j)) ^ 2 / (lam₁ i * lam₂ j + σ ^ 2) := by
  sorry

theorem kron_mulVec_eq_matrix_sandwich {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (y : Fin n₁ × Fin n₂ → ℝ) (i : Fin n₁) (j : Fin n₂) :
    ((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j) =
      (U₁ᵀ * Matrix.of (fun a b => y (a, b)) * U₂) i j := by
  sorry

/-! ## Section 2: Dense GP Kernel PSD Extensions -/

/-! ### 2.1 Periodic Kernel -/

def periodicKernel {n : ℕ} (x : Fin n → ℝ) (p ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-2 * (Real.sin (Real.pi * (x i - x j) / p)) ^ 2 / ℓ ^ 2)

def periodicPrior {n : ℕ} (x : Fin n → ℝ) (α p ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • periodicKernel x p ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem periodicKernel_posSemidef {n : ℕ} (x : Fin n → ℝ) (p ℓ : ℝ) :
    (periodicKernel x p ℓ).PosSemidef := by
  sorry

theorem periodicPrior_posDef {n : ℕ} (x : Fin n → ℝ) (α p ℓ : ℝ) {jitter : ℝ} (hj : 0 < jitter) :
    (periodicPrior x α p ℓ jitter).PosDef := by
  sorry

/-! ### 2.2 Gaussian Scale-Mixture Integral Identities for Matérn-1/2, Matérn-3/2, Matérn-5/2 -/

theorem gaussianScaleMix0 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (Real.sqrt Real.pi / 2) * Real.exp (-a) := by
  sorry

theorem gaussianScaleMix1 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (Real.sqrt Real.pi / 4) * (1 + a) * Real.exp (-a) := by
  sorry

theorem gaussianScaleMix2 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (3 * Real.sqrt Real.pi / 8) * (1 + a + a ^ 2 / 3) * Real.exp (-a) := by
  sorry

/-! ### 2.3 Matérn-1/2 (Ornstein–Uhlenbeck / Exponential) Kernel -/

def matern12Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ)

def matern12Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern12Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

def ouKernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-|x i - x j| / ℓ)

def ouPrior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • ouKernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem matern12Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern12Kernel X ℓ).PosSemidef := by
  sorry

theorem matern12Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern12Prior X α ℓ jitter).PosDef := by
  sorry

theorem ouKernel1D_eq_matern12 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    ouKernel1D x ℓ = matern12Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  sorry

theorem ouKernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (ouKernel1D x ℓ).PosSemidef := by
  sorry

theorem ouPrior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (ouPrior1D x α ℓ jitter).PosDef := by
  sorry

/-! ### 2.4 Matérn-3/2 Kernel -/

def matern32Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 3 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ
    (1 + a) * Real.exp (-a)

def matern32Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern32Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

def matern32Kernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 3 * |x i - x j| / ℓ
    (1 + a) * Real.exp (-a)

def matern32Prior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern32Kernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem matern32Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern32Kernel X ℓ).PosSemidef := by
  sorry

theorem matern32Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern32Prior X α ℓ jitter).PosDef := by
  sorry

theorem matern32Kernel1D_eq_matern32 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    matern32Kernel1D x ℓ = matern32Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  sorry

theorem matern32Kernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern32Kernel1D x ℓ).PosSemidef := by
  sorry

theorem matern32Prior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern32Prior1D x α ℓ jitter).PosDef := by
  sorry

/-! ### 2.5 Matérn-5/2 Kernel -/

def matern52Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 5 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ
    (1 + a + a ^ 2 / 3) * Real.exp (-a)

def matern52Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern52Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

def matern52Kernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 5 * |x i - x j| / ℓ
    (1 + a + a ^ 2 / 3) * Real.exp (-a)

def matern52Prior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern52Kernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem matern52Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern52Kernel X ℓ).PosSemidef := by
  sorry

theorem matern52Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern52Prior X α ℓ jitter).PosDef := by
  sorry

theorem matern52Kernel1D_eq_matern52 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    matern52Kernel1D x ℓ = matern52Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  sorry

theorem matern52Kernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern52Kernel1D x ℓ).PosSemidef := by
  sorry

theorem matern52Prior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern52Prior1D x α ℓ jitter).PosDef := by
  sorry

end NumenomicsPPL
