import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fused Orthogonal-Basis Pullback & Cholesky-Gram Orthonormalization Equivalence

Formalizes the algebraic and analytic identities underlying the Win #3 Cascade v0.8
optimizations in `subspace_funnel.rs`, `cond_gaussian.rs`, and `cgtt.rs`:

1. **Fused basis forward/pullback identity** (`fusedBasis_forward_eq`,
   `fusedBasis_affine_forward_eq`, `fusedBasis_vjp_eq`, `fusedBasis_vjp_fderiv`,
   `fusedBasis_gram_eq`, `fusedBasis_gram_det_eq`, `fusedBasis_orthonormal`,
   `fusedBasis_orthonormal_det`):
   Precomputing `W = U * V` and `Wᵀ` preserves exact forward evaluation `W w = U (V w)`,
   exact reverse-mode VJP `Wᵀ g = Vᵀ (Uᵀ g)`, and exact Jacobian determinant
   (`det(Wᵀ W) = (det V)²` whenever `Uᵀ U = I`, and `det(Wᵀ W) = 1` when `Vᵀ V = I` as well).
2. **Cholesky-Gram orthonormalization equivalence** (`cholGram_gram_isUnit`,
   `cholGram_gram_inv_eq`, `cholGram_orthonormal`, `cholGram_reconstruct`,
   `cholGram_range_eq`, `cholGram_projector_eq`, `cholGram_projector_idempotent`,
   `cholGram_projector_symm`, `cholGram_equiv_qr_projector`):
   For `X ∈ ℝ^{n×k}` with Gram factorization `Xᵀ X = Rᵀ R` (`R` invertible),
   `Q = X R⁻¹` has exact orthonormal columns `Qᵀ Q = I`, reconstructs `Q R = X`, spans the
   exact same column space as `X`, and has the exact same orthogonal projector
   `Q Qᵀ = X (Xᵀ X)⁻¹ Xᵀ` as any QR or Gram-Schmidt orthonormalization of `X`.
3. **Slice-scalar exponential algebraic identities** (`inv_sqrt_p_eq_inv`,
   `inv_p_eq_inv_sqrt_p_sq`, `exp_s_over_p_eq_mul`):
   Justifies computing `inv_sqrt_p = exp(-log_p / 2)`, `sqrt_p = inv_sqrt_p⁻¹`,
   `inv_p = inv_sqrt_p²`, and `exp(s - log_p) = exp(s) * inv_p` without redundant `exp` calls.
-/

noncomputable section

open Real Matrix
open scoped BigOperators

namespace Cascade.Transforms.FusedBasisPullback

/-! ## Section 1: Fused Orthogonal-Basis Forward, VJP, and Jacobian Determinant -/

/-- Forward evaluation through the fused matrix `W = U * V` equals sequential application
`U (V w)`. -/
theorem fusedBasis_forward_eq {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) :
    (U * V) *ᵥ w = U *ᵥ (V *ᵥ w) := by
  rw [Matrix.mulVec_mulVec]

/-- Affine forward evaluation `x₀ + t • a + (U * V) w` equals `x₀ + t • a + U (V w)`. -/
theorem fusedBasis_affine_forward_eq {d m : ℕ}
    (x₀ a : Fin d → ℝ) (t : ℝ)
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) :
    x₀ + t • a + (U * V) *ᵥ w = x₀ + t • a + U *ᵥ (V *ᵥ w) := by
  rw [fusedBasis_forward_eq]

/-- Reverse-mode VJP through the fused transpose `Wᵀ = (U * V)ᵀ` equals sequential VJP
`Vᵀ (Uᵀ g)`. -/
theorem fusedBasis_vjp_eq {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (g : Fin d → ℝ) :
    (U * V)ᵀ *ᵥ g = Vᵀ *ᵥ (Uᵀ *ᵥ g) := by
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Exact inner-product adjoint identity `⟨(U * V) w, g⟩ = ⟨w, (U * V)ᵀ g⟩ = ⟨w, Vᵀ (Uᵀ g)⟩`. -/
theorem fusedBasis_vjp_dot_eq {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) (g : Fin d → ℝ) :
    dotProduct ((U * V) *ᵥ w) g = dotProduct w (Vᵀ *ᵥ (Uᵀ *ᵥ g)) := by
  calc
    dotProduct ((U * V) *ᵥ w) g
      = dotProduct g ((U * V) *ᵥ w) := dotProduct_comm _ _
    _ = dotProduct (g ᵥ* (U * V)) w := by rw [Matrix.dotProduct_mulVec]
    _ = dotProduct ((U * V)ᵀ *ᵥ g) w := by rw [Matrix.mulVec_transpose]
    _ = dotProduct w ((U * V)ᵀ *ᵥ g) := dotProduct_comm _ _
    _ = dotProduct w (Vᵀ *ᵥ (Uᵀ *ᵥ g)) := by rw [fusedBasis_vjp_eq]

/-- Fréchet derivative equivalence: the affine maps `w ↦ x₀ + (U * V) w` and
`w ↦ x₀ + U (V w)` have the exact same Fréchet derivative `(Matrix.mulVecLin (U * V))`. -/
theorem fusedBasis_hasFDerivAt {d m : ℕ}
    (x₀ : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) :
    HasFDerivAt (fun z => x₀ + U *ᵥ (V *ᵥ z))
      (Matrix.mulVecLin (U * V)).toContinuousLinearMap w := by
  have hfun : (fun z => x₀ + U *ᵥ (V *ᵥ z)) =
      fun z => x₀ + (Matrix.mulVecLin (U * V)).toContinuousLinearMap z := by
    funext z
    simp [Matrix.mulVec_mulVec]
  rw [hfun]
  exact ((Matrix.mulVecLin (U * V)).toContinuousLinearMap.hasFDerivAt).const_add x₀

/-- Gram matrix of `W = U * V` when `U` has orthonormal columns (`Uᵀ * U = 1`):
`Wᵀ * W = Vᵀ * V`. -/
theorem fusedBasis_gram_eq {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) :
    (U * V)ᵀ * (U * V) = Vᵀ * V := by
  calc
    (U * V)ᵀ * (U * V) = (Vᵀ * Uᵀ) * (U * V) := by rw [Matrix.transpose_mul]
    _ = Vᵀ * ((Uᵀ * U) * V) := by simp [Matrix.mul_assoc]
    _ = Vᵀ * V := by rw [hUtU, Matrix.one_mul]

/-- Determinant of the induced metric `Wᵀ * W` for `W = U * V` with `Uᵀ * U = 1`:
`det(Wᵀ W) = (det V)²` (preserving the exact volume factor `|det V|` in `CondGaussianTransport`). -/
theorem fusedBasis_gram_det_eq {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) :
    ((U * V)ᵀ * (U * V)).det = V.det ^ 2 := by
  rw [fusedBasis_gram_eq U V hUtU, Matrix.det_mul, Matrix.det_transpose, sq]

/-- When both `U` has orthonormal columns (`Uᵀ * U = 1`) and `V` is orthogonal (`Vᵀ * V = 1`),
the fused basis `W = U * V` has orthonormal columns (`Wᵀ * W = 1`). -/
theorem fusedBasis_orthonormal {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) :
    (U * V)ᵀ * (U * V) = 1 := by
  rw [fusedBasis_gram_eq U V hUtU, hVtV]

/-- When `Uᵀ * U = 1` and `Vᵀ * V = 1`, `det(Wᵀ W) = 1` (preserving exact Jacobian determinant
in `MultiDriverCgtt` for `F = W_b Q`). -/
theorem fusedBasis_orthonormal_det {d m : ℕ}
    (U : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) (hVtV : Vᵀ * V = 1) :
    ((U * V)ᵀ * (U * V)).det = 1 := by
  rw [fusedBasis_orthonormal U V hUtU hVtV, Matrix.det_one]

/-! ## Section 2: Cholesky-Gram Orthonormalization Equivalence -/

/-- If `Xᵀ * X = Rᵀ * R` with `R` invertible (`IsUnit R.det`), then the Gram matrix
`Xᵀ * X` is invertible. -/
theorem cholGram_gram_isUnit {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = Rᵀ * R) (hR : IsUnit R.det) :
    IsUnit (Xᵀ * X).det := by
  rw [hGram, Matrix.det_mul, Matrix.det_transpose]
  exact hR.mul hR

/-- The inverse of `Xᵀ * X = Rᵀ * R` equals `R⁻¹ * (Rᵀ)⁻¹`. -/
theorem cholGram_gram_inv_eq {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = Rᵀ * R) (hR : IsUnit R.det) :
    (Xᵀ * X)⁻¹ = R⁻¹ * Rᵀ⁻¹ := by
  have hRt : IsUnit Rᵀ.det := by simpa [Matrix.det_transpose] using hR
  have hG : IsUnit (Xᵀ * X).det := cholGram_gram_isUnit X R hGram hR
  have hmul : (Xᵀ * X) * (R⁻¹ * Rᵀ⁻¹) = 1 := by
    calc
      (Xᵀ * X) * (R⁻¹ * Rᵀ⁻¹) = (Rᵀ * R) * (R⁻¹ * Rᵀ⁻¹) := by rw [hGram]
      _ = Rᵀ * ((R * R⁻¹) * Rᵀ⁻¹) := by simp [Matrix.mul_assoc]
      _ = Rᵀ * Rᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv R hR, Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv Rᵀ hRt
  calc
    (Xᵀ * X)⁻¹ = (Xᵀ * X)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (Xᵀ * X)⁻¹ * ((Xᵀ * X) * (R⁻¹ * Rᵀ⁻¹)) := by rw [hmul]
    _ = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (R⁻¹ * Rᵀ⁻¹) := by simp only [Matrix.mul_assoc]
    _ = R⁻¹ * Rᵀ⁻¹ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul]

/-- Cholesky-Gram factor `Q = X * R⁻¹` has exact orthonormal columns (`Qᵀ * Q = 1`). -/
theorem cholGram_orthonormal {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = Rᵀ * R) (hR : IsUnit R.det) :
    (X * R⁻¹)ᵀ * (X * R⁻¹) = 1 := by
  have hRt : IsUnit Rᵀ.det := by simpa [Matrix.det_transpose] using hR
  calc
    (X * R⁻¹)ᵀ * (X * R⁻¹) = ((R⁻¹)ᵀ * Xᵀ) * (X * R⁻¹) := by rw [Matrix.transpose_mul]
    _ = Rᵀ⁻¹ * ((Xᵀ * X) * R⁻¹) := by rw [Matrix.transpose_nonsing_inv]; simp [Matrix.mul_assoc]
    _ = Rᵀ⁻¹ * ((Rᵀ * R) * R⁻¹) := by rw [hGram]
    _ = (Rᵀ⁻¹ * Rᵀ) * (R * R⁻¹) := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul Rᵀ hRt, Matrix.mul_nonsing_inv R hR, Matrix.one_mul]

/-- Cholesky-Gram reconstructs `X` identically: `(X * R⁻¹) * R = X`. -/
theorem cholGram_reconstruct {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsUnit R.det) :
    (X * R⁻¹) * R = X := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR, Matrix.mul_one]

/-- `Q = X * R⁻¹` spans the exact same column space as `X`. -/
theorem cholGram_range_eq {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsUnit R.det) :
    LinearMap.range (Matrix.mulVecLin (X * R⁻¹)) = LinearMap.range (Matrix.mulVecLin X) := by
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨R⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, rfl⟩
    refine ⟨R *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec, cholGram_reconstruct X R hR]

/-- Exact orthogonal projector equality: `Q Qᵀ = X (Xᵀ X)⁻¹ Xᵀ`. -/
theorem cholGram_projector_eq {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = Rᵀ * R) (hR : IsUnit R.det) :
    (X * R⁻¹) * (X * R⁻¹)ᵀ = X * (Xᵀ * X)⁻¹ * Xᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, cholGram_gram_inv_eq X R hGram hR]
  simp [Matrix.mul_assoc]

/-- The Cholesky-Gram projector `Q Qᵀ` is symmetric. -/
theorem cholGram_projector_symm {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    ((X * R⁻¹) * (X * R⁻¹)ᵀ)ᵀ = (X * R⁻¹) * (X * R⁻¹)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The Cholesky-Gram projector `Q Qᵀ` is idempotent (`(Q Qᵀ)² = Q Qᵀ`). -/
theorem cholGram_projector_idempotent {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = Rᵀ * R) (hR : IsUnit R.det) :
    ((X * R⁻¹) * (X * R⁻¹)ᵀ) * ((X * R⁻¹) * (X * R⁻¹)ᵀ) = (X * R⁻¹) * (X * R⁻¹)ᵀ := by
  set Q := X * R⁻¹
  have hQtQ : Qᵀ * Q = 1 := cholGram_orthonormal X R hGram hR
  calc
    (Q * Qᵀ) * (Q * Qᵀ) = Q * ((Qᵀ * Q) * Qᵀ) := by simp [Matrix.mul_assoc]
    _ = Q * Qᵀ := by rw [hQtQ, Matrix.one_mul]

/-- Equivalence with QR / Gram-Schmidt: any orthonormal factorization `X = Q₂ * R₂`
(`Q₂ᵀ * Q₂ = 1`, `IsUnit R₂.det`) defines the exact same orthogonal projector `Q₂ Q₂ᵀ` as
Cholesky-Gram `Q₁ = X * R₁⁻¹`. -/
theorem cholGram_equiv_qr_projector {n k : ℕ}
    (X Q₂ : Matrix (Fin n) (Fin k) ℝ) (R₁ R₂ : Matrix (Fin k) (Fin k) ℝ)
    (hGram : Xᵀ * X = R₁ᵀ * R₁) (hR₁ : IsUnit R₁.det)
    (hQR : X = Q₂ * R₂) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hR₂ : IsUnit R₂.det) :
    (X * R₁⁻¹) * (X * R₁⁻¹)ᵀ = Q₂ * Q₂ᵀ := by
  have hGram₂ : Xᵀ * X = R₂ᵀ * R₂ := by
    calc
      Xᵀ * X = (Q₂ * R₂)ᵀ * (Q₂ * R₂) := by rw [hQR]
      _ = R₂ᵀ * ((Q₂ᵀ * Q₂) * R₂) := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = R₂ᵀ * R₂ := by rw [hQ₂, Matrix.one_mul]
  have hQ₂_eq : X * R₂⁻¹ = Q₂ := by
    rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R₂ hR₂, Matrix.mul_one]
  rw [cholGram_projector_eq X R₁ hGram hR₁,
    ← cholGram_projector_eq X R₂ hGram₂ hR₂, hQ₂_eq]

/-! ## Section 3: Slice-Scalar Exponential Identities (`CondGaussianTransport`) -/

/-- `exp(log_p / 2) = (exp(-log_p / 2))⁻¹`. -/
theorem sqrt_p_eq_inv_sqrt_p_inv (log_p : ℝ) :
    Real.exp (0.5 * log_p) = (Real.exp (-0.5 * log_p))⁻¹ := by
  rw [← Real.exp_neg]
  congr 1
  ring

/-- `exp(-log_p) = (exp(-log_p / 2))²`. -/
theorem inv_p_eq_inv_sqrt_p_sq (log_p : ℝ) :
    Real.exp (-log_p) = Real.exp (-0.5 * log_p) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- `exp(s - log_p) = exp(s) * exp(-log_p)`. -/
theorem exp_s_over_p_eq_mul (s log_p : ℝ) :
    Real.exp (s - log_p) = Real.exp s * Real.exp (-log_p) := by
  rw [← Real.exp_add, sub_eq_add_neg]

end Cascade.Transforms.FusedBasisPullback
