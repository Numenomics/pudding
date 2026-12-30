import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import NumenomicsPPL.DenseGpKernel

/-!
# `NumenomicsPPL.KroneckerGpV010` — Kronecker 2D GP & Matérn/OU/Periodic Kernel PSD (`v0.10.0`)

Formalizes exact linear-algebraic factorizations for separable 2D Kronecker Gaussian processes
and positive-semidefiniteness / positive-definiteness of the v0.10.0 dense GP kernel family
(importing `NumenomicsPPL.DenseGpKernel` without modifying any comparator-pinned file):

## Section 1 — Kronecker 2D GP (`K₁ ⊗ₖ K₂ + σ² • 1`)
* `kron_mul_kron`, `kron_transpose`, `kron_orthogonal`, `kron_orthogonal_mul_transpose`,
  `kron_orthogonal_abs_det` — mixed-product, transpose, and orthogonality closure of
  `Matrix.kroneckerMap (· * ·)`.
* `kron_diag_add_noise` — given orthogonal eigendecompositions
  `K₁ = U₁ * diagonal lam₁ * U₁ᵀ` and `K₂ = U₂ * diagonal lam₂ * U₂ᵀ`,
  `K₁ ⊗ₖ K₂ + σ² • 1 = (U₁ ⊗ₖ U₂) * diagonal (fun (i, j) => lam₁ i * lam₂ j + σ²) * (U₁ ⊗ₖ U₂)ᵀ`.
* `kron_add_noise_posDef`, `kron_add_noise_inv`, `kron_add_noise_det`, `kron_add_noise_logDet`,
  `kron_add_noise_quadForm`, `kron_mulVec_eq_matrix_sandwich` — for `∀ i, 0 ≤ lam₁ i`,
  `∀ j, 0 ≤ lam₂ j`, and `0 < σ`, strict positive definiteness, exact inverse, exact `det`,
  exact `log det`, exact spectral quadratic form, and the `O(n₁ n₂ (n₁ + n₂))` matrix-sandwich
  contraction `((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j) = (U₁ᵀ * Y * U₂) i j`.

## Section 2 — Dense GP Kernel PSD Extensions (Periodic, OU / Matérn-1/2, Matérn-3/2, Matérn-5/2)
* **Periodic kernel:** `periodicKernel_posSemidef`, `periodicPrior_posDef` (for `0 < jitter`)
  via the exact identity `2 sin²(θ) = 1 - cos(2θ)` and Schur-product exponential closure.
* **Matérn-1/2 (Ornstein–Uhlenbeck), Matérn-3/2, and Matérn-5/2 kernels (arbitrary Euclidean
  dimension `d` and 1D specializations):**
  * Exact Gaussian scale-mixture integral identities over `u ∈ (0, ∞)` (`gaussianScaleMix0`,
    `gaussianScaleMix1`, `gaussianScaleMix2`) proven via Cauchy–Schlömilch change of variables
    and two integration-by-parts identities.
  * Reusing `DenseGp.rbf_posSemidef` at every scale `u > 0`, establishes `PosSemidef` (for
    `0 < ℓ`) and `PosDef` after `+ jitter • 1` (for `0 < jitter`):
    * `matern12Kernel_posSemidef`, `matern12Prior_posDef`, `ouKernel1D_eq_matern12`,
      `ouKernel1D_posSemidef`, `ouPrior1D_posDef`
    * `matern32Kernel_posSemidef`, `matern32Prior_posDef`, `matern32Kernel1D_eq_matern32`,
      `matern32Kernel1D_posSemidef`, `matern32Prior1D_posDef`
    * `matern52Kernel_posSemidef`, `matern52Prior_posDef`, `matern52Kernel1D_eq_matern52`,
      `matern52Kernel1D_posSemidef`, `matern52Prior1D_posDef`
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set
open scoped BigOperators Kronecker

namespace NumenomicsPPL

/-! ## Section 1: Kronecker 2D GP (`K₁ ⊗ₖ K₂ + σ² • 1`) -/

/-- Mixed-product property for real Kronecker products:
`(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)`. -/
theorem kron_mul_kron {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin n₁) (Fin p₁) ℝ)
    (C : Matrix (Fin m₂) (Fin n₂) ℝ) (D : Matrix (Fin n₂) (Fin p₂) ℝ) :
    (A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D) :=
  Matrix.mul_kronecker_mul A B C D

/-- Transpose symmetry of the Kronecker product: `(A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ`. -/
theorem kron_transpose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (Matrix.kroneckerMap_transpose (· * ·) A B).symm

/-- Orthogonality of the Kronecker product of orthogonal matrices:
if `U₁ᵀ * U₁ = 1` and `U₂ᵀ * U₂ = 1`, then `(U₁ ⊗ₖ U₂)ᵀ * (U₁ ⊗ₖ U₂) = 1`. -/
theorem kron_orthogonal {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    (U₁ ⊗ₖ U₂)ᵀ * (U₁ ⊗ₖ U₂) = 1 := by
  rw [kron_transpose, ← kron_mul_kron, hU₁, hU₂]
  exact Matrix.kroneckerMap_one_one (· * ·) zero_mul mul_zero (mul_one 1)

theorem kron_orthogonal_mul_transpose {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    (U₁ ⊗ₖ U₂) * (U₁ ⊗ₖ U₂)ᵀ = 1 :=
  mul_eq_one_comm.mp (kron_orthogonal U₁ U₂ hU₁ hU₂)

theorem kron_orthogonal_abs_det {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) :
    |(U₁ ⊗ₖ U₂).det| = 1 := by
  have hsq : ((U₁ ⊗ₖ U₂).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det (kron_orthogonal U₁ U₂ hU₁ hU₂)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]

/-- **Kronecker 2D GP Spectral Diagonalization:**
If `K₁ = U₁ * diagonal lam₁ * U₁ᵀ` and `K₂ = U₂ * diagonal lam₂ * U₂ᵀ` with orthogonal `U₁, U₂`,
then `K₁ ⊗ₖ K₂ + σ² • 1 = (U₁ ⊗ₖ U₂) * diagonal (fun p => lam₁ p.1 * lam₂ p.2 + σ²) * (U₁ ⊗ₖ U₂)ᵀ`. -/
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
  have hK : K₁ ⊗ₖ K₂ =
      (U₁ ⊗ₖ U₂) * diagonal (fun p : Fin n₁ × Fin n₂ => lam₁ p.1 * lam₂ p.2) * (U₁ ⊗ₖ U₂)ᵀ := by
    rw [hK₁, hK₂, kron_mul_kron, kron_mul_kron, kron_transpose,
      Matrix.kroneckerMap_diagonal_diagonal (· * ·) zero_mul mul_zero]
  have hI : σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) =
      (U₁ ⊗ₖ U₂) * diagonal (fun _ : Fin n₁ × Fin n₂ => σ ^ 2) * (U₁ ⊗ₖ U₂)ᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin n₁ × Fin n₂ => σ ^ 2) =
        σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) := by
      ext a b
      by_cases h : a = b <;> simp [Matrix.diagonal, h]
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      kron_orthogonal_mul_transpose U₁ U₂ hU₁ hU₂]
  have hdiag_add :
      Matrix.diagonal (fun p : Fin n₁ × Fin n₂ => lam₁ p.1 * lam₂ p.2) +
          Matrix.diagonal (fun _ : Fin n₁ × Fin n₂ => σ ^ 2) =
        Matrix.diagonal (fun p : Fin n₁ × Fin n₂ => lam₁ p.1 * lam₂ p.2 + σ ^ 2) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.diagonal, h]
  rw [hK, hI, ← Matrix.add_mul, ← Matrix.mul_add, hdiag_add]

/-- **Strict Positive Definiteness of `K₁ ⊗ₖ K₂ + σ² • 1`:**
Whenever `lam₁ ≥ 0`, `lam₂ ≥ 0`, and `0 < σ`, the Kronecker GP covariance `K₁ ⊗ₖ K₂ + σ² • 1`
is strictly positive definite. -/
theorem kron_add_noise_posDef {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ) :
    (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).PosDef := by
  rw [kron_diag_add_noise K₁ U₁ lam₁ K₂ U₂ lam₂ hU₁ hU₂ hK₁ hK₂ σ]
  set U := U₁ ⊗ₖ U₂
  set d : Fin n₁ × Fin n₂ → ℝ := fun p => lam₁ p.1 * lam₂ p.2 + σ ^ 2
  have hd_pos : ∀ p, 0 < d p := fun p => by
    have hmul : 0 ≤ lam₁ p.1 * lam₂ p.2 := mul_nonneg (hlam₁ p.1) (hlam₂ p.2)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  have hU_orth : U * Uᵀ = 1 := kron_orthogonal_mul_transpose U₁ U₂ hU₁ hU₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (U * diagonal d * Uᵀ)ᴴ = U * diagonal d * Uᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · intro x hx
    set z := Uᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hx
      calc
        x = (1 : Matrix _ _ ℝ) *ᵥ x := (one_mulVec x).symm
        _ = (U * Uᵀ) *ᵥ x := by rw [hU_orth]
        _ = U *ᵥ z := by rw [mulVec_mulVec]
        _ = U *ᵥ 0 := by rw [hz0]
        _ = 0 := mulVec_zero U
    have hquad : star x ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ x = ∑ p : Fin n₁ × Fin n₂, d p * (z p) ^ 2 := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec]
      change z ⬝ᵥ (diagonal d *ᵥ z) = _
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hquad]
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, z p₀ ≠ 0 := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hd_pos p).le (sq_nonneg _))
      ⟨p₀, Finset.mem_univ p₀, mul_pos (hd_pos p₀) (sq_pos_of_ne_zero hp₀)⟩

/-- **Exact Inverse of `K₁ ⊗ₖ K₂ + σ² • 1`:**
Under orthogonal eigendecompositions with `lam₁ ≥ 0`, `lam₂ ≥ 0`, and `0 < σ`,
`(K₁ ⊗ₖ K₂ + σ² • 1)⁻¹ = (U₁ ⊗ₖ U₂) * diagonal (fun p => (lam₁ p.1 * lam₂ p.2 + σ²)⁻¹) * (U₁ ⊗ₖ U₂)ᵀ`. -/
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
  rw [kron_diag_add_noise K₁ U₁ lam₁ K₂ U₂ lam₂ hU₁ hU₂ hK₁ hK₂ σ]
  set U := U₁ ⊗ₖ U₂
  set d : Fin n₁ × Fin n₂ → ℝ := fun p => lam₁ p.1 * lam₂ p.2 + σ ^ 2
  have hd_ne : ∀ p, d p ≠ 0 := fun p => by
    have hmul : 0 ≤ lam₁ p.1 * lam₂ p.2 := mul_nonneg (hlam₁ p.1) (hlam₂ p.2)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  apply Matrix.inv_eq_right_inv
  calc
    (U * diagonal d * Uᵀ) * (U * diagonal (fun p => (d p)⁻¹) * Uᵀ)
        = U * diagonal d * (Uᵀ * U) * diagonal (fun p => (d p)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal d * diagonal (fun p => (d p)⁻¹)) * Uᵀ := by
          rw [kron_orthogonal U₁ U₂ hU₁ hU₂, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun p => d p * (d p)⁻¹) = fun _ => (1 : ℝ) := by
            funext p; exact mul_inv_cancel₀ (hd_ne p)
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by
          rw [Matrix.mul_one, kron_orthogonal_mul_transpose U₁ U₂ hU₁ hU₂]

/-- **Exact Determinant of `K₁ ⊗ₖ K₂ + σ² • 1`:** -/
theorem kron_add_noise_det {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (σ : ℝ) :
    (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).det =
      ∏ i : Fin n₁, ∏ j : Fin n₂, (lam₁ i * lam₂ j + σ ^ 2) := by
  rw [kron_diag_add_noise K₁ U₁ lam₁ K₂ U₂ lam₂ hU₁ hU₂ hK₁ hK₂ σ,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hU_sq : ((U₁ ⊗ₖ U₂).det) ^ 2 = 1 := by
    have h := congrArg Matrix.det (kron_orthogonal U₁ U₂ hU₁ hU₂)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  calc
    (U₁ ⊗ₖ U₂).det * (∏ p : Fin n₁ × Fin n₂, (lam₁ p.1 * lam₂ p.2 + σ ^ 2)) * (U₁ ⊗ₖ U₂).det
        = ((U₁ ⊗ₖ U₂).det) ^ 2 * ∏ p : Fin n₁ × Fin n₂, (lam₁ p.1 * lam₂ p.2 + σ ^ 2) := by ring
    _ = ∏ p : Fin n₁ × Fin n₂, (lam₁ p.1 * lam₂ p.2 + σ ^ 2) := by rw [hU_sq, one_mul]
    _ = ∏ i : Fin n₁, ∏ j : Fin n₂, (lam₁ i * lam₂ j + σ ^ 2) := Fintype.prod_prod_type _

/-- **Exact Log-Determinant of `K₁ ⊗ₖ K₂ + σ² • 1`:**
`log det (K₁ ⊗ₖ K₂ + σ² • 1) = ∑ i, ∑ j, log (lam₁ i * lam₂ j + σ²)`. -/
theorem kron_add_noise_logDet {n₁ n₂ : ℕ}
    (K₁ U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (lam₁ : Fin n₁ → ℝ)
    (K₂ U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (lam₂ : Fin n₂ → ℝ)
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hK₁ : K₁ = U₁ * diagonal lam₁ * U₁ᵀ)
    (hK₂ : K₂ = U₂ * diagonal lam₂ * U₂ᵀ)
    (hlam₁ : ∀ i, 0 ≤ lam₁ i) (hlam₂ : ∀ j, 0 ≤ lam₂ j) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (K₁ ⊗ₖ K₂ + σ ^ 2 • (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)).det =
      ∑ i : Fin n₁, ∑ j : Fin n₂, Real.log (lam₁ i * lam₂ j + σ ^ 2) := by
  have hd_pos : ∀ i j, 0 < lam₁ i * lam₂ j + σ ^ 2 := fun i j => by
    have hmul : 0 ≤ lam₁ i * lam₂ j := mul_nonneg (hlam₁ i) (hlam₂ j)
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    linarith
  rw [kron_add_noise_det K₁ U₁ lam₁ K₂ U₂ lam₂ hU₁ hU₂ hK₁ hK₂ σ,
    Real.log_prod fun i _ => (Finset.prod_pos fun j _ => hd_pos i j).ne']
  refine Finset.sum_congr rfl fun i _ => Real.log_prod fun j _ => (hd_pos i j).ne'

/-- **Exact Spectral Quadratic Form Identity for `K₁ ⊗ₖ K₂ + σ² • 1`:**
`yᵀ (K₁ ⊗ₖ K₂ + σ² • 1)⁻¹ y = ∑ i, ∑ j, (((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j))^2 / (lam₁ i * lam₂ j + σ²)`. -/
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
  rw [kron_add_noise_inv K₁ U₁ lam₁ K₂ U₂ lam₂ hU₁ hU₂ hK₁ hK₂ hlam₁ hlam₂ hσ]
  set U := U₁ ⊗ₖ U₂
  set dInv : Fin n₁ × Fin n₂ → ℝ := fun p => (lam₁ p.1 * lam₂ p.2 + σ ^ 2)⁻¹
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_prod_type, dInv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Matrix-Sandwich Contraction (`O(n₁ n₂ (n₁ + n₂))` Roth identity):**
Reshaping `y : Fin n₁ × Fin n₂ → ℝ` as the matrix `Y a b = y (a, b)`,
`((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j) = (U₁ᵀ * Y * U₂) i j`. -/
theorem kron_mulVec_eq_matrix_sandwich {n₁ n₂ : ℕ}
    (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (y : Fin n₁ × Fin n₂ → ℝ) (i : Fin n₁) (j : Fin n₂) :
    ((U₁ ⊗ₖ U₂)ᵀ *ᵥ y) (i, j) =
      (U₁ᵀ * Matrix.of (fun a b => y (a, b)) * U₂) i j := by
  rw [kron_transpose]
  change ∑ p : Fin n₁ × Fin n₂, (U₁ᵀ i p.1 * U₂ᵀ j p.2) * y p =
    ∑ b : Fin n₂, (∑ a : Fin n₁, U₁ᵀ i a * y (a, b)) * U₂ b j
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.transpose_apply]
  ring

/-! ## Section 2: Dense GP Kernel PSD Extensions -/

/-! ### Internal PSD & Gaussian Scale-Mixture Integral Helpers -/

private lemma outer_psd_v010 {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.of fun i j => v i * v j).PosSemidef := by
  simpa [vecMulVec] using posSemidef_vecMulVec_self_star v

private lemma exp_psd_v010 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) :
    (Matrix.of fun i j => Real.exp (A i j)).PosSemidef := by
  have hp (k : ℕ) : (Matrix.of fun i j => A i j ^ k).PosSemidef := by
    induction k with
    | zero => simpa using outer_psd_v010 (fun _ : Fin n => 1)
    | succ k ih =>
      simp only [pow_succ]
      exact ih.hadamard h
  let term (k : ℕ) := (k.factorial : ℝ)⁻¹ • (Matrix.of fun i j => A i j ^ k)
  have hs : HasSum term (Matrix.of fun i j => Real.exp (A i j)) := by
    refine Matrix.hasSum_iff.mpr fun i j => ?_
    simpa [term, Real.exp_eq_exp_ℝ, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (A i j)
  exact PosSemidef.of_hasSum hs fun k => (hp k).smul (by positivity)

/-! ### 2.1 Periodic Kernel -/

/-- 1D Periodic covariance kernel `k_per(x, y) = exp(-2 * sin²(π * (x - y) / p) / ℓ²)`. -/
def periodicKernel {n : ℕ} (x : Fin n → ℝ) (p ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-2 * (Real.sin (Real.pi * (x i - x j) / p)) ^ 2 / ℓ ^ 2)

/-- Periodic GP prior covariance `α² • periodicKernel x p ℓ + jitter • 1`. -/
def periodicPrior {n : ℕ} (x : Fin n → ℝ) (α p ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • periodicKernel x p ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Periodic Kernel Positive-Semidefiniteness:**
Using `2 sin²(θ) = 1 - cos(2θ)` and `cos(a - b) = cos a cos b + sin a sin b`, the periodic
kernel matrix equals `exp(-1 / ℓ²) • exp((c cᵀ + s sᵀ) / ℓ²)` and is `PosSemidef` for
all `p, ℓ : ℝ` (note: at `p = 0` or `ℓ = 0`, Lean's totalized division collapses the kernel
to the all-ones matrix, which remains `PosSemidef`; ordinary periodic GP covariance semantics
require `p ≠ 0` and `ℓ > 0`). -/
theorem periodicKernel_posSemidef {n : ℕ} (x : Fin n → ℝ) (p ℓ : ℝ) :
    (periodicKernel x p ℓ).PosSemidef := by
  let c : Fin n → ℝ := fun i => Real.cos (2 * Real.pi * x i / p)
  let s : Fin n → ℝ := fun i => Real.sin (2 * Real.pi * x i / p)
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c i * c j + s i * s j
  have hG : G.PosSemidef := (outer_psd_v010 c).add (outer_psd_v010 s)
  have hGs : ((ℓ ^ 2)⁻¹ • G).PosSemidef := hG.smul (inv_nonneg.mpr (sq_nonneg ℓ))
  have hexp : (Matrix.of fun i j => Real.exp (((ℓ ^ 2)⁻¹ • G) i j)).PosSemidef :=
    exp_psd_v010 hGs
  have hscaled : (Real.exp (-(1 : ℝ) / ℓ ^ 2) •
      Matrix.of fun i j => Real.exp (((ℓ ^ 2)⁻¹ • G) i j)).PosSemidef :=
    hexp.smul (Real.exp_pos _).le
  convert hscaled using 1
  ext i j
  simp only [periodicKernel, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Real.exp_add, G, c, s]
  congr 1
  have hangle : 2 * Real.pi * x i / p - 2 * Real.pi * x j / p =
      2 * (Real.pi * (x i - x j) / p) := by ring
  have hcos : Real.cos (2 * Real.pi * x i / p) * Real.cos (2 * Real.pi * x j / p) +
      Real.sin (2 * Real.pi * x i / p) * Real.sin (2 * Real.pi * x j / p) =
      1 - 2 * (Real.sin (Real.pi * (x i - x j) / p)) ^ 2 := by
    rw [← Real.cos_sub, hangle, Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * (x i - x j) / p)
    linarith
  rw [hcos]
  ring

theorem periodicPrior_posDef {n : ℕ} (x : Fin n → ℝ) (α p ℓ : ℝ) {jitter : ℝ} (hj : 0 < jitter) :
    (periodicPrior x α p ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((periodicKernel_posSemidef x p ℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

/-! ### 2.2 Gaussian Scale-Mixture Integral Identities for Matérn-1/2, Matérn-3/2, Matérn-5/2 -/

private lemma pow_le_const_mul_exp_half_sq (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (1 + (2 ^ k : ℝ) * (k.factorial : ℝ)) * Real.exp (u ^ 2 / 2) := by
  have hpow_le : u ^ k ≤ 1 + u ^ (2 * k) := by
    by_cases h1 : u ≤ 1
    · have : u ^ k ≤ 1 := pow_le_one₀ hu h1
      have : 0 ≤ u ^ (2 * k) := pow_nonneg hu _
      linarith
    · push Not at h1
      have : u ^ k ≤ u ^ (2 * k) := pow_le_pow_right₀ h1.le (by omega)
      linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (u ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hexp_term : (u ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (u ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (u ^ 2 / 2) (by positivity) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2k : u ^ (2 * k) ≤ ((2 ^ k : ℝ) * (k.factorial : ℝ)) * Real.exp (u ^ 2 / 2) := by
    have hmul : (u ^ 2 / 2) ^ k ≤ Real.exp (u ^ 2 / 2) * (k.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp_term
    have heq : (u ^ 2 / 2) ^ k = u ^ (2 * k) / (2 ^ k : ℝ) := by
      rw [div_pow, ← pow_mul]
    rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ))] at hmul
    linarith
  calc
    u ^ k ≤ 1 + u ^ (2 * k) := hpow_le
    _ ≤ 1 * Real.exp (u ^ 2 / 2) + ((2 ^ k : ℝ) * (k.factorial : ℝ)) * Real.exp (u ^ 2 / 2) := by
      linarith
    _ = (1 + (2 ^ k : ℝ) * (k.factorial : ℝ)) * Real.exp (u ^ 2 / 2) := by ring

private lemma integrableOn_pow_mul_exp_neg_sq_Ioi (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u ^ 2)) (Ioi (0 : ℝ)) volume := by
  let C : ℝ := 1 + (2 ^ k : ℝ) * (k.factorial : ℝ)
  have hdom : IntegrableOn (fun u : ℝ => C * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) (Ioi (0 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).integrableOn
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hbd := pow_le_const_mul_exp_half_sq k hu_pos.le
    calc
      u ^ k * Real.exp (-u ^ 2)
          ≤ (C * Real.exp (u ^ 2 / 2)) * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
      _ = C * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_scaleMix_Ioi (k : ℕ) (a : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))) (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_pow_mul_exp_neg_sq_Ioi k).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu_pos : 0 < u := hu
    have hden : 4 * u ^ 2 ≠ 0 := by positivity
    exact ((continuousAt_id.pow k).mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.pow 2).neg.sub
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hden)))).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : -u ^ 2 - a ^ 2 / (4 * u ^ 2) ≤ -u ^ 2 := by
      have : 0 ≤ a ^ 2 / (4 * u ^ 2) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (pow_nonneg hu_pos.le k)

private lemma scaleMix_inv_subst_aux {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0 : ℝ), (a / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
        ∫ w in Ioi (0 : ℝ), Real.exp (-w ^ 2 - a ^ 2 / (4 * w ^ 2))) ∧
      IntegrableOn (fun u : ℝ => (a / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
        (Ioi (0 : ℝ)) volume := by
  let h : ℝ → ℝ := fun w => a / (2 * w)
  have hh_img : h '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, h]
    constructor
    · rintro ⟨w, hw, rfl⟩; positivity
    · intro hu
      refine ⟨a / (2 * u), by positivity, ?_⟩
      field_simp [ha.ne', hu.ne']
  have hh_inj : InjOn h (Ioi (0 : ℝ)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : 0 < w₁ := hw₁
    have hw₂' : 0 < w₂ := hw₂
    have h2 : a * (2 * w₂) = a * (2 * w₁) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp heq
    nlinarith
  have hh_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt h (-a / (2 * w ^ 2)) (Ioi (0 : ℝ)) w := by
    intro w hw
    have hw0 : w ≠ 0 := ne_of_gt hw
    have hd : HasDerivAt (fun x : ℝ => (a / 2) * x⁻¹) (-(a / 2) * (w ^ 2)⁻¹) w := by
      simpa [mul_neg, neg_mul] using (hasDerivAt_inv hw0).const_mul (a / 2)
    have hfeq : h = fun x : ℝ => (a / 2) * x⁻¹ := by funext x; simp [h, div_eq_mul_inv]; ring
    rw [hfeq]
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    field_simp [hw0]
  have hpt : ∀ w ∈ Ioi (0 : ℝ),
      |-a / (2 * w ^ 2)| • Real.exp (-h w ^ 2 - a ^ 2 / (4 * h w ^ 2)) =
        (a / (2 * w ^ 2)) * Real.exp (-w ^ 2 - a ^ 2 / (4 * w ^ 2)) := by
    intro w hw
    have hw0 : w ≠ 0 := ne_of_gt hw
    have habs : |-a / (2 * w ^ 2)| = a / (2 * w ^ 2) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    rw [smul_eq_mul, habs]
    congr 2
    dsimp only [h]
    field_simp [ha.ne', hw0]
    ring
  have hint0 : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
      (Ioi (0 : ℝ)) volume := by simpa using integrableOn_scaleMix_Ioi 0 a
  constructor
  · have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hh_deriv hh_inj
      (fun u => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
    rw [hh_img] at hchg
    rw [hchg]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => (hpt w hw).symm
  · have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hh_deriv
      hh_inj (fun u => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
    rw [hh_img] at hiff
    exact (hiff.mp hint0).congr_fun (fun w hw => hpt w hw) measurableSet_Ioi

/-- **Cauchy–Schlömilch Gaussian Scale-Mixture Identity (`k = 0`, Matérn-1/2 / OU):**
For every `a ≥ 0`, `∫ u in Ioi 0, exp(-u² - a² / (4 u²)) = (√π / 2) * exp(-a)`. -/
theorem gaussianScaleMix0 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (Real.sqrt Real.pi / 2) * Real.exp (-a) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, neg_zero, Real.exp_zero, mul_one]
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [one_mul, div_one] using h
  · let f : ℝ → ℝ := fun u => u - a / (2 * u)
    have hf_img : f '' Ioi (0 : ℝ) = univ := by
      ext v
      simp only [mem_image, mem_Ioi, mem_univ, iff_true, f]
      let u := (v + Real.sqrt (v ^ 2 + 2 * a)) / 2
      have hsq_pos : 0 < v ^ 2 + 2 * a := by nlinarith
      have hsqrt_gt : |v| < Real.sqrt (v ^ 2 + 2 * a) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
      have hu_pos : 0 < u := by
        have hv : -Real.sqrt (v ^ 2 + 2 * a) < v := by
          have := neg_abs_le v; linarith
        dsimp only [u]; linarith
      refine ⟨u, hu_pos, ?_⟩
      have hsq : (Real.sqrt (v ^ 2 + 2 * a)) ^ 2 = v ^ 2 + 2 * a :=
        Real.sq_sqrt hsq_pos.le
      dsimp only [u]
      have hden : v + Real.sqrt (v ^ 2 + 2 * a) ≠ 0 := by
        have := neg_abs_le v; linarith
      field_simp [hden]
      nlinarith [hsq]
    have hf_inj : InjOn f (Ioi (0 : ℝ)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : 0 < u₁ := hu₁
      have hu₂' : 0 < u₂ := hu₂
      have h1 : u₁ - a / (2 * u₁) = u₂ - a / (2 * u₂) := heq
      have h2 : (u₁ - u₂) * (1 + a / (2 * u₁ * u₂)) = 0 := by
        have hdiff : u₁ - u₂ + (a / (2 * u₂) - a / (2 * u₁)) = 0 := by linarith
        have hfrac : a / (2 * u₂) - a / (2 * u₁) = (u₁ - u₂) * (a / (2 * u₁ * u₂)) := by
          field_simp [hu₁'.ne', hu₂'.ne']
        linarith
      have hpos : 0 < 1 + a / (2 * u₁ * u₂) := by positivity
      rcases mul_eq_zero.mp h2 with hsub | h0
      · linarith
      · exact absurd h0 hpos.ne'
    have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (1 + a / (2 * u ^ 2)) (Ioi (0 : ℝ)) u := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hd1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
      have hd2 : HasDerivAt (fun x : ℝ => (a / 2) * x⁻¹) (-(a / 2) * (u ^ 2)⁻¹) u := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_inv hu0).const_mul (a / 2)
      have hfeq : f = fun x : ℝ => x - (a / 2) * x⁻¹ := by
        funext x; simp [f, div_eq_mul_inv, mul_comm, mul_left_comm]
      rw [hfeq]
      refine ((hd1.sub hd2).congr_deriv ?_).hasDerivWithinAt
      field_simp [hu0]
      ring
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
      (fun v => Real.exp (-v ^ 2))
    rw [hf_img, Measure.restrict_univ] at hchg
    have hgauss : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
      simpa [one_mul, div_one] using integral_gaussian (1 : ℝ)
    rw [hgauss] at hchg
    have hmul_exp :
        Real.sqrt Real.pi * Real.exp (-a) =
          ∫ u in Ioi (0 : ℝ),
            (Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) +
              (a / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))) := by
      rw [hchg, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : u ≠ 0 := ne_of_gt hu
      have habs : |1 + a / (2 * u ^ 2)| = 1 + a / (2 * u ^ 2) := abs_of_pos (by positivity)
      rw [smul_eq_mul, habs, mul_assoc, ← Real.exp_add]
      have hexp : -(f u) ^ 2 + -a = -u ^ 2 - a ^ 2 / (4 * u ^ 2) := by
        dsimp only [f]
        field_simp [hu0]
        ring
      rw [hexp]
      ring
    have hint1 : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
        (Ioi (0 : ℝ)) volume := by
      simpa using integrableOn_scaleMix_Ioi 0 a
    obtain ⟨hsubst, hint2⟩ := scaleMix_inv_subst_aux ha_pos
    rw [integral_add hint1 hint2, hsubst] at hmul_exp
    linarith

private lemma tendsto_pow_mul_scaleMix_atTop (k : ℕ) (a : ℝ) :
    Tendsto (fun u : ℝ => u ^ k * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  have hsq : Tendsto (fun u : ℝ => u ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hcomp : Tendsto (fun u : ℝ => (u ^ 2) ^ k * Real.exp (-u ^ 2)) atTop (𝓝 0) := h1.comp hsq
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu_pos : 0 < u := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : u ^ k ≤ (u ^ 2) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hu (by omega)
  have hexp : Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) ≤ Real.exp (-u ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ a ^ 2 / (4 * u ^ 2) := by positivity
    linarith
  exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (sq_nonneg u) k)

private lemma continuousWithinAt_pow_mul_scaleMix_zero {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    ContinuousWithinAt
      (fun u : ℝ => if u = 0 then 0 else u ^ k * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)))
      (Ici (0 : ℝ)) 0 := by
  have hk_ne : k ≠ 0 := by omega
  rw [ContinuousWithinAt, ite_eq_left rfl]
  have h0 : Tendsto (fun u : ℝ => u ^ k) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ k) (𝓝 (0 : ℝ)) (𝓝 (0 ^ k)) :=
      (continuous_pow k).continuousAt.tendsto
    rw [zero_pow hk_ne] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_nn : 0 ≤ u := hu
  by_cases h0u : u = 0
  · subst h0u; simp [zero_pow hk_ne]
  · rw [ite_eq_right h0u, Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ u ^ 2 := sq_nonneg u
      have h2 : 0 ≤ a ^ 2 / (4 * u ^ 2) := by positivity
      linarith
    calc
      u ^ k * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) ≤ u ^ k * 1 :=
        mul_le_mul_of_nonneg_left hexp (pow_nonneg hu_nn k)
      _ = u ^ k := mul_one _

private lemma hasDerivAt_scaleMix_arg {a u : ℝ} (hu0 : u ≠ 0) :
    HasDerivAt (fun x : ℝ => -x ^ 2 - a ^ 2 / (4 * x ^ 2))
      (-2 * u + a ^ 2 / (2 * u ^ 3)) u := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-2 * u) u := by
    have hp := (hasDerivAt_pow 2 u).fun_neg
    refine hp.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ => (a ^ 2 / 4) * (x ^ 2)⁻¹)
      (-(a ^ 2 / 4) * (2 * u / (u ^ 2) ^ 2)) u := by
    have hinv := (hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0)
    refine (hinv.const_mul (a ^ 2 / 4)).congr_deriv ?_
    field_simp [hu0]; ring
  have heq : (fun x : ℝ => -x ^ 2 - a ^ 2 / (4 * x ^ 2)) =
      fun x : ℝ => -x ^ 2 - (a ^ 2 / 4) * (x ^ 2)⁻¹ := by
    funext x; ring
  rw [heq]
  refine (h1.sub h2).congr_deriv ?_
  field_simp [hu0]; ring

/-- **Gaussian Scale-Mixture Identity (`k = 1`, Matérn-3/2):**
For every `a ≥ 0`, `∫ u in Ioi 0, u² * exp(-u² - a² / (4 u²)) = (√π / 4) * (1 + a) * exp(-a)`. -/
theorem gaussianScaleMix1 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (Real.sqrt Real.pi / 4) * (1 + a) * Real.exp (-a) := by
  let F : ℝ → ℝ := fun u => if u = 0 then 0 else u * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let g0 : ℝ → ℝ := fun u => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let g2 : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let gm2 : ℝ → ℝ := fun u => (a ^ 2 / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let f' : ℝ → ℝ := fun u => (g0 u - 2 * g2 u) + gm2 u
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 := by
    simpa [F, pow_one] using continuousWithinAt_pow_mul_scaleMix_zero (k := 1) le_rfl a
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hloc : F =ᶠ[𝓝 u] fun x => x * Real.exp (-x ^ 2 - a ^ 2 / (4 * x ^ 2)) := by
      filter_upwards [eventually_ne_nhds hu0] with x hx
      simp [F, hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
    have hprod := (hasDerivAt_id u).mul ((hasDerivAt_scaleMix_arg (a := a) hu0).exp)
    refine hprod.congr_deriv ?_
    dsimp only [f', g0, g2, gm2]
    simp only [id_eq]
    field_simp [hu0]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_scaleMix_atTop 1 a
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [F, hu.ne', pow_one]
  have hint0 : IntegrableOn g0 (Ioi (0 : ℝ)) volume := by simpa [g0] using integrableOn_scaleMix_Ioi 0 a
  have hint2 : IntegrableOn g2 (Ioi (0 : ℝ)) volume := integrableOn_scaleMix_Ioi 2 a
  have hint_neg2 : IntegrableOn gm2 (Ioi (0 : ℝ)) volume := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have : gm2 = fun _ => 0 := by funext u; simp [gm2]
      rw [this]; exact integrableOn_zero
    · have heq : gm2 = fun u => a * ((a / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))) := by
        funext u; dsimp only [gm2]; ring
      rw [heq]
      exact (scaleMix_inv_subst_aux ha_pos).2.const_mul a
  have hf'_int : IntegrableOn f' (Ioi (0 : ℝ)) volume :=
    (hint0.sub (hint2.const_mul 2)).add hint_neg2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'_int htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ u in Ioi (0 : ℝ), f' u =
      ((∫ u in Ioi (0 : ℝ), g0 u) - 2 * (∫ u in Ioi (0 : ℝ), g2 u)) +
        ∫ u in Ioi (0 : ℝ), gm2 u := by
    have h2 : IntegrableOn (fun u => 2 * g2 u) (Ioi (0 : ℝ)) volume := hint2.const_mul 2
    have hsub : IntegrableOn (fun u => g0 u - 2 * g2 u) (Ioi (0 : ℝ)) volume := hint0.sub h2
    change ∫ u in Ioi (0 : ℝ), ((g0 u - 2 * g2 u) + gm2 u) = _
    rw [integral_add hsub hint_neg2, integral_sub hint0 h2, integral_const_mul]
  rw [hsplit] at hftc
  have hinv_val : ∫ u in Ioi (0 : ℝ), gm2 u = a * ∫ u in Ioi (0 : ℝ), g0 u := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [gm2]
    · have heq : gm2 = fun u => a * ((a / (2 * u ^ 2)) * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))) := by
        funext u; dsimp only [gm2]; ring
      rw [heq, integral_const_mul, (scaleMix_inv_subst_aux ha_pos).1]
  rw [hinv_val, gaussianScaleMix0 ha] at hftc
  change ∫ u in Ioi (0 : ℝ), g2 u = _
  linarith

/-- **Gaussian Scale-Mixture Identity (`k = 2`, Matérn-5/2):**
For every `a ≥ 0`,
`∫ u in Ioi 0, u⁴ * exp(-u² - a² / (4 u²)) = (3 * √π / 8) * (1 + a + a² / 3) * exp(-a)`. -/
theorem gaussianScaleMix2 {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2)) =
      (3 * Real.sqrt Real.pi / 8) * (1 + a + a ^ 2 / 3) * Real.exp (-a) := by
  let F : ℝ → ℝ := fun u => if u = 0 then 0 else u ^ 3 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let g0 : ℝ → ℝ := fun u => Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let g2 : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let g4 : ℝ → ℝ := fun u => u ^ 4 * Real.exp (-u ^ 2 - a ^ 2 / (4 * u ^ 2))
  let f' : ℝ → ℝ := fun u => (3 * g2 u - 2 * g4 u) + (a ^ 2 / 2) * g0 u
  have hcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    continuousWithinAt_pow_mul_scaleMix_zero (k := 3) (by omega) a
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hloc : F =ᶠ[𝓝 u] fun x => x ^ 3 * Real.exp (-x ^ 2 - a ^ 2 / (4 * x ^ 2)) := by
      filter_upwards [eventually_ne_nhds hu0] with x hx
      simp [F, hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
    have hprod := (hasDerivAt_pow 3 u).mul ((hasDerivAt_scaleMix_arg (a := a) hu0).exp)
    refine hprod.congr_deriv ?_
    dsimp only [f', g0, g2, g4]
    field_simp [hu0]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_scaleMix_atTop 3 a
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [F, hu.ne']
  have hint0 : IntegrableOn g0 (Ioi (0 : ℝ)) volume := by simpa [g0] using integrableOn_scaleMix_Ioi 0 a
  have hint2 : IntegrableOn g2 (Ioi (0 : ℝ)) volume := integrableOn_scaleMix_Ioi 2 a
  have hint4 : IntegrableOn g4 (Ioi (0 : ℝ)) volume := integrableOn_scaleMix_Ioi 4 a
  have hf'_int : IntegrableOn f' (Ioi (0 : ℝ)) volume :=
    ((hint2.const_mul 3).sub (hint4.const_mul 2)).add (hint0.const_mul (a ^ 2 / 2))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'_int htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ u in Ioi (0 : ℝ), f' u =
      (3 * (∫ u in Ioi (0 : ℝ), g2 u) - 2 * (∫ u in Ioi (0 : ℝ), g4 u)) +
        (a ^ 2 / 2) * (∫ u in Ioi (0 : ℝ), g0 u) := by
    have h3 : IntegrableOn (fun u => 3 * g2 u) (Ioi (0 : ℝ)) volume := hint2.const_mul 3
    have h2 : IntegrableOn (fun u => 2 * g4 u) (Ioi (0 : ℝ)) volume := hint4.const_mul 2
    have hsub : IntegrableOn (fun u => 3 * g2 u - 2 * g4 u) (Ioi (0 : ℝ)) volume := h3.sub h2
    have ha0 : IntegrableOn (fun u => (a ^ 2 / 2) * g0 u) (Ioi (0 : ℝ)) volume :=
      hint0.const_mul (a ^ 2 / 2)
    change ∫ u in Ioi (0 : ℝ), ((3 * g2 u - 2 * g4 u) + (a ^ 2 / 2) * g0 u) = _
    rw [integral_add hsub ha0, integral_sub h3 h2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit, gaussianScaleMix1 ha, gaussianScaleMix0 ha] at hftc
  change ∫ u in Ioi (0 : ℝ), g4 u = _
  linarith

private lemma integrableOn_finset_sum_Ioi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun u => ∑ i ∈ s, f i u) (Ioi (0 : ℝ)) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : IntegrableOn (f a) (Ioi (0 : ℝ)) volume := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, IntegrableOn (f i) (Ioi (0 : ℝ)) volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hfa.add (ih hft)

private lemma setIntegral_finset_sum_Ioi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ)) volume) :
    ∫ u in Ioi (0 : ℝ), (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Ioi (0 : ℝ), f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : IntegrableOn (f a) (Ioi (0 : ℝ)) volume := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, IntegrableOn (f i) (Ioi (0 : ℝ)) volume :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntegrableOn (fun u => ∑ i ∈ t, f i u) (Ioi (0 : ℝ)) volume :=
      integrableOn_finset_sum_Ioi t f hft
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hsum_int, ih hft]

/-- Generic Gaussian scale-mixture PSD lemma: if
`K i j = c * ∫ u in Ioi 0, u^k * exp(-u² - (s * √(distSq (X i) (X j)))² / (4 u²))`
with `0 ≤ c` and `0 < s`, then `K.PosSemidef` (via `DenseGp.rbf_posSemidef` at every scale `u > 0`). -/
private lemma scaleMix_kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (k : ℕ) {c s : ℝ} (hc : 0 ≤ c)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ i j, K i j =
      c * ∫ u in Ioi (0 : ℝ),
        u ^ k * Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2))) :
    K.PosSemidef := by
  have hdist_symm : ∀ i j, DenseGp.distSq (X i) (X j) = DenseGp.distSq (X j) (X i) := fun i j => by
    unfold DenseGp.distSq
    have hsub : X i - X j = -(X j - X i) := by ext m; simp
    rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hK, hdist_symm j i]
  · intro v
    simp only [star_trivial]
    have hquad :
        v ⬝ᵥ K *ᵥ v =
          c * ∫ u in Ioi (0 : ℝ),
            u ^ k * Real.exp (-u ^ 2) *
              (v ⬝ᵥ DenseGp.rbf X (Real.sqrt 2 * u / s) *ᵥ v) := by
      have hterm_int : ∀ i j : Fin n,
          IntegrableOn
            (fun u : ℝ => v i * v j *
              (u ^ k * Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2))))
            (Ioi (0 : ℝ)) volume := fun i j =>
        (integrableOn_scaleMix_Ioi k (s * Real.sqrt (DenseGp.distSq (X i) (X j)))).const_mul _
      have hLHS :
          v ⬝ᵥ K *ᵥ v =
            c * ∑ i : Fin n, ∑ j : Fin n,
              ∫ u in Ioi (0 : ℝ),
                v i * v j *
                  (u ^ k * Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2))) := by
        simp only [dotProduct, Matrix.mulVec, hK, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        ring
      rw [hLHS]
      congr 1
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n,
            ∫ u in Ioi (0 : ℝ),
              v i * v j *
                (u ^ k * Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2)))) =
          ∫ u in Ioi (0 : ℝ),
            ∑ j : Fin n,
              v i * v j *
                (u ^ k * Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2))) :=
        fun i => (setIntegral_finset_sum_Ioi Finset.univ _ (fun j _ => hterm_int i j)).symm
      simp_rw [hinner]
      rw [← setIntegral_finset_sum_Ioi Finset.univ _
        (fun i _ => integrableOn_finset_sum_Ioi Finset.univ _ (fun j _ => hterm_int i j))]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hrbf_eq : ∀ i j : Fin n,
          Real.exp (-u ^ 2 - (s * Real.sqrt (DenseGp.distSq (X i) (X j))) ^ 2 / (4 * u ^ 2)) =
            Real.exp (-u ^ 2) * DenseGp.rbf X (Real.sqrt 2 * u / s) i j := fun i j => by
        have hdist_nn : 0 ≤ DenseGp.distSq (X i) (X j) := by
          unfold DenseGp.distSq dotProduct
          exact Finset.sum_nonneg fun m _ => mul_self_nonneg _
        unfold DenseGp.rbf
        rw [Matrix.of_apply, ← Real.exp_add]
        congr 1
        rw [mul_pow, Real.sq_sqrt hdist_nn, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [hu0]
        ring
      simp_rw [hrbf_eq]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    refine mul_nonneg hc (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
    have hrbf_psd := DenseGp.rbf_posSemidef X (Real.sqrt 2 * u / s)
    have hq_nn : 0 ≤ v ⬝ᵥ DenseGp.rbf X (Real.sqrt 2 * u / s) *ᵥ v := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hrbf_psd).2 v
    exact mul_nonneg (mul_nonneg (pow_nonneg hu.le k) (Real.exp_pos _).le) hq_nn

/-! ### 2.3 Matérn-1/2 (Ornstein–Uhlenbeck / Exponential) Kernel -/

/-- General `d`-dimensional Matérn-1/2 (Ornstein–Uhlenbeck / Exponential) kernel:
`k_{1/2}(x, y) = exp(-‖x - y‖₂ / ℓ)`. -/
def matern12Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ)

def matern12Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern12Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- 1D Ornstein–Uhlenbeck / Matérn-1/2 kernel `k_OU(x, y) = exp(-|x - y| / ℓ)`. -/
def ouKernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-|x i - x j| / ℓ)

def ouPrior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • ouKernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Matérn-1/2 (OU) Kernel Positive-Semidefiniteness in Arbitrary Dimension `d` (`0 < ℓ`):** -/
theorem matern12Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern12Kernel X ℓ).PosSemidef := by
  refine scaleMix_kernel_posSemidef X 0 (c := 2 / Real.sqrt Real.pi) (s := 1 / ℓ)
    (by positivity) (matern12Kernel X ℓ) ?_
  intro i j
  have ha : 0 ≤ (1 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j)) := by positivity
  have hmix := gaussianScaleMix0 ha
  simp only [pow_zero, one_mul, hmix]
  unfold matern12Kernel
  rw [Matrix.of_apply]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : -((1 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j))) =
      -Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ := by ring
  rw [harg]
  field_simp [hsqrt_pi]

theorem matern12Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern12Prior X α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((matern12Kernel_posSemidef X hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

theorem ouKernel1D_eq_matern12 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    ouKernel1D x ℓ = matern12Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  ext i j
  simp only [ouKernel1D, matern12Kernel, Matrix.of_apply, DenseGp.distSq, dotProduct,
    Fin.sum_univ_one, Pi.sub_apply, ← sq, Real.sqrt_sq_eq_abs]

theorem ouKernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (ouKernel1D x ℓ).PosSemidef := by
  rw [ouKernel1D_eq_matern12]
  exact matern12Kernel_posSemidef _ hℓ

theorem ouPrior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (ouPrior1D x α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((ouKernel1D_posSemidef x hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

/-! ### 2.4 Matérn-3/2 Kernel -/

/-- General `d`-dimensional Matérn-3/2 kernel:
`k_{3/2}(x, y) = (1 + √3 ‖x - y‖₂ / ℓ) * exp(-√3 ‖x - y‖₂ / ℓ)`. -/
def matern32Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 3 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ
    (1 + a) * Real.exp (-a)

def matern32Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern32Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- 1D Matérn-3/2 kernel `k_{3/2}(x, y) = (1 + √3 |x - y| / ℓ) * exp(-√3 |x - y| / ℓ)`. -/
def matern32Kernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 3 * |x i - x j| / ℓ
    (1 + a) * Real.exp (-a)

def matern32Prior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern32Kernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Matérn-3/2 Kernel Positive-Semidefiniteness in Arbitrary Dimension `d` (`0 < ℓ`):** -/
theorem matern32Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern32Kernel X ℓ).PosSemidef := by
  refine scaleMix_kernel_posSemidef X 2 (c := 4 / Real.sqrt Real.pi) (s := Real.sqrt 3 / ℓ)
    (by positivity) (matern32Kernel X ℓ) ?_
  intro i j
  have ha : 0 ≤ (Real.sqrt 3 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j)) := by positivity
  rw [gaussianScaleMix1 ha]
  unfold matern32Kernel
  rw [Matrix.of_apply]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : (Real.sqrt 3 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j)) =
      Real.sqrt 3 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ := by ring
  rw [harg]
  field_simp [hsqrt_pi]

theorem matern32Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern32Prior X α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((matern32Kernel_posSemidef X hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

theorem matern32Kernel1D_eq_matern32 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    matern32Kernel1D x ℓ = matern32Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  ext i j
  simp only [matern32Kernel1D, matern32Kernel, Matrix.of_apply, DenseGp.distSq, dotProduct,
    Fin.sum_univ_one, Pi.sub_apply, ← sq, Real.sqrt_sq_eq_abs]

theorem matern32Kernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern32Kernel1D x ℓ).PosSemidef := by
  rw [matern32Kernel1D_eq_matern32]
  exact matern32Kernel_posSemidef _ hℓ

theorem matern32Prior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern32Prior1D x α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((matern32Kernel1D_posSemidef x hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

/-! ### 2.5 Matérn-5/2 Kernel -/

/-- General `d`-dimensional Matérn-5/2 kernel:
`k_{5/2}(x, y) = (1 + √5 ‖x - y‖₂ / ℓ + 5 ‖x - y‖₂² / (3 ℓ²)) * exp(-√5 ‖x - y‖₂ / ℓ)`. -/
def matern52Kernel {n d : ℕ} (X : Fin n → Fin d → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 5 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ
    (1 + a + a ^ 2 / 3) * Real.exp (-a)

def matern52Prior {n d : ℕ} (X : Fin n → Fin d → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern52Kernel X ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- 1D Matérn-5/2 kernel:
`k_{5/2}(x, y) = (1 + √5 |x - y| / ℓ + 5 (x - y)² / (3 ℓ²)) * exp(-√5 |x - y| / ℓ)`. -/
def matern52Kernel1D {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := Real.sqrt 5 * |x i - x j| / ℓ
    (1 + a + a ^ 2 / 3) * Real.exp (-a)

def matern52Prior1D {n : ℕ} (x : Fin n → ℝ) (α ℓ jitter : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α ^ 2 • matern52Kernel1D x ℓ + jitter • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- **Matérn-5/2 Kernel Positive-Semidefiniteness in Arbitrary Dimension `d` (`0 < ℓ`):** -/
theorem matern52Kernel_posSemidef {n d : ℕ} (X : Fin n → Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern52Kernel X ℓ).PosSemidef := by
  refine scaleMix_kernel_posSemidef X 4 (c := 8 / (3 * Real.sqrt Real.pi)) (s := Real.sqrt 5 / ℓ)
    (by positivity) (matern52Kernel X ℓ) ?_
  intro i j
  have ha : 0 ≤ (Real.sqrt 5 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j)) := by positivity
  rw [gaussianScaleMix2 ha]
  unfold matern52Kernel
  rw [Matrix.of_apply]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : (Real.sqrt 5 / ℓ) * Real.sqrt (DenseGp.distSq (X i) (X j)) =
      Real.sqrt 5 * Real.sqrt (DenseGp.distSq (X i) (X j)) / ℓ := by ring
  rw [harg]
  field_simp [hsqrt_pi]

theorem matern52Prior_posDef {n d : ℕ} (X : Fin n → Fin d → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern52Prior X α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((matern52Kernel_posSemidef X hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

theorem matern52Kernel1D_eq_matern52 {n : ℕ} (x : Fin n → ℝ) (ℓ : ℝ) :
    matern52Kernel1D x ℓ = matern52Kernel (fun i (_ : Fin 1) => x i) ℓ := by
  ext i j
  simp only [matern52Kernel1D, matern52Kernel, Matrix.of_apply, DenseGp.distSq, dotProduct,
    Fin.sum_univ_one, Pi.sub_apply, ← sq, Real.sqrt_sq_eq_abs]

theorem matern52Kernel1D_posSemidef {n : ℕ} (x : Fin n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (matern52Kernel1D x ℓ).PosSemidef := by
  rw [matern52Kernel1D_eq_matern52]
  exact matern52Kernel_posSemidef _ hℓ

theorem matern52Prior1D_posDef {n : ℕ} (x : Fin n → ℝ) (α : ℝ)
    {ℓ jitter : ℝ} (hℓ : 0 < ℓ) (hj : 0 < jitter) :
    (matern52Prior1D x α ℓ jitter).PosDef :=
  PosDef.posSemidef_add ((matern52Kernel1D_posSemidef x hℓ).smul (sq_nonneg α))
    (PosDef.one.smul hj)

end NumenomicsPPL
