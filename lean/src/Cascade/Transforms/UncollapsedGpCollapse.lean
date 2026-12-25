import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Uncollapsed-GP Marginal Collapse & Certified Back-Sampling

Formal verification for Cascade v0.8 Win #48 (`UncollapsedGpCollapse`):

For a non-centered ("uncollapsed") Gaussian process latent block
- Prior: `z ~ N(0, I_N)`
- Latent GP: `f = A z` with `A = α L_R`, `L_R L_Rᵀ = R`, `K = A Aᵀ = α² R`
- Gaussian likelihood: `y | z, u ~ N(μ(u) + A(u) z, σ(u)² I_N)`, residual `r = y - μ(u)`

we prove:
1. **Factor invariance**: `(α L_R)(α L_R)ᵀ = α² R = K` for any Cholesky / square-root factor `L_R`.
2. **Unconditional SPD stability**:
   - Marginal covariance `C = A Aᵀ + σ² I` is symmetric positive definite (`C ≻ 0`).
   - Conditional precision `P = I + σ⁻² Aᵀ A` satisfies `P ⪰ I` (`vᵀ P v ≥ ‖v‖²`), hence is
     unconditionally symmetric positive definite regardless of `K`'s condition number or small `σ`.
3. **Sylvester determinant & Woodbury identities**:
   - `det(C) = σ^{2N} det(P)` and `log det(C) = 2 N log σ + log det(P)`.
   - `P⁻¹ (σ⁻² Aᵀ) = Aᵀ C⁻¹` (exact conditional mean equivalence `m_z = P⁻¹ (σ⁻² Aᵀ r) = Aᵀ C⁻¹ r`).
   - `P⁻¹ = I - Aᵀ C⁻¹ A` (exact conditional covariance equivalence).
   - `σ⁻² ‖r‖² - bᵀ P⁻¹ b = rᵀ C⁻¹ r` for `b = σ⁻² Aᵀ r`.
4. **Exact joint-to-marginal density factorization**:
   - Full Normal likelihood form: `log p(u, z) = log p_marg(u) + log N(z | m_z(u), P(u)⁻¹)`.
   - Quadratic-only (`dot_self`) form: `log p_other(u) + log N(z | 0, I) - ½ σ⁻² ‖r - A z‖² =
     (log p_other(u) + N log σ - ½ log det C - ½ rᵀ C⁻¹ r) + log N(z | m_z(u), P(u)⁻¹)`.
   - Mode-point identity: at `z = m_z`, `log N(m_z | m_z, P⁻¹) = -N · ½ log(2π) + ½ log det C - N log σ`.
5. **Exact Cholesky back-sampling transport**:
   - For `P = L_P L_Pᵀ` with positive-diagonal lower-triangular `L_P`, the map
     `ε ↦ L_P⁻ᵀ (L_P⁻¹ b + ε)` sends `ε ~ N(0, I)` to `z ~ N(m_z, P⁻¹)` with exact unit-mass
     conditional density `exp(condLogDensity P m_z z)`.
6. **Runtime probe-certification soundness**:
   - If `log p(u, z) - (log p_marg(u) + log p_cond(u, z)) = c` (constant independent of `(u, z)`)
     and `∫ z, exp(log p_cond(u, z)) = 1` for every `u`, then integrating out `z` yields
     `∫ z, exp(log p(u, z)) = exp(c) * exp(log p_marg(u))`, and the normalized joint density
     factors identically as the product of the normalized marginal and conditional densities.
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace Cascade.Transforms.UncollapsedGpCollapse

/-- Constant `(1/2) log (2π)`. -/
def halfLn2Pi : ℝ := (1 / 2 : ℝ) * Real.log (2 * Real.pi)

/-- Marginal covariance `C = A Aᵀ + σ² I`. -/
def marginalCov {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  A * Aᵀ + (σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Conditional precision `P = I + σ⁻² Aᵀ A` of `z | y, u`. -/
def condPrec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) + (σ ^ 2)⁻¹ • (Aᵀ * A)

/-- Conditional information vector `b = σ⁻² Aᵀ r`. -/
def condInfo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (r : Fin N → ℝ) :
    Fin N → ℝ :=
  (σ ^ 2)⁻¹ • (Aᵀ *ᵥ r)

/-- Conditional mean `m_z = P⁻¹ b = P⁻¹ (σ⁻² Aᵀ r)`. -/
def condMean {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (r : Fin N → ℝ) :
    Fin N → ℝ :=
  (condPrec A σ)⁻¹ *ᵥ condInfo A σ r

/-- Uncollapsed joint log-density with full Gaussian likelihood `N(r | A z, σ² I)` and
standard normal prior `z ~ N(0, I)`. -/
def jointLogDensity {N : ℕ} (lpCore : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ)
    (r z : Fin N → ℝ) : ℝ :=
  lpCore - (N : ℝ) * halfLn2Pi - (1 / 2 : ℝ) * (z ⬝ᵥ z)
    - (N : ℝ) * (Real.log σ + halfLn2Pi)
    - (1 / 2 : ℝ) * (σ ^ 2)⁻¹ * ((r - A *ᵥ z) ⬝ᵥ (r - A *ᵥ z))

/-- Uncollapsed joint log-density when `- N * (log σ + halfLn2Pi)` is retained inside `lpOther`. -/
def jointQuadOnlyLogDensity {N : ℕ} (lpOther : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ)
    (r z : Fin N → ℝ) : ℝ :=
  lpOther - (N : ℝ) * halfLn2Pi - (1 / 2 : ℝ) * (z ⬝ᵥ z)
    - (1 / 2 : ℝ) * (σ ^ 2)⁻¹ * ((r - A *ᵥ z) ⬝ᵥ (r - A *ᵥ z))

/-- Exact marginal log-density `log p_core(u) + log N(r | 0, C)`. -/
def marginalLogDensity {N : ℕ} (lpCore : ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N → ℝ) : ℝ :=
  lpCore - (N : ℝ) * halfLn2Pi - (1 / 2 : ℝ) * Real.log C.det
    - (1 / 2 : ℝ) * (r ⬝ᵥ (C⁻¹ *ᵥ r))

/-- Exact marginal log-density for the quadratic-only (`dot_self`) form where `lpOther`
already carries `- N * (log σ + halfLn2Pi)`. -/
def marginalQuadOnlyLogDensity {N : ℕ} (lpOther : ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (r : Fin N → ℝ) : ℝ :=
  lpOther + (N : ℝ) * Real.log σ - (1 / 2 : ℝ) * Real.log C.det
    - (1 / 2 : ℝ) * (r ⬝ᵥ (C⁻¹ *ᵥ r))

/-- Exact conditional Gaussian log-density `log N(z | m, P⁻¹)`. -/
def condLogDensity {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (m z : Fin N → ℝ) : ℝ :=
  -(N : ℝ) * halfLn2Pi + (1 / 2 : ℝ) * Real.log P.det
    - (1 / 2 : ℝ) * ((z - m) ⬝ᵥ (P *ᵥ (z - m)))

/-! ## 1. Cholesky-Factor Invariance -/

/-- For any factor `L_R` satisfying `L_R L_Rᵀ = R` and `A = α L_R`, the induced kernel
`A Aᵀ` equals `α² R`, independent of the choice of square-root factor `L_R`. -/
theorem cholesky_factor_cov_invariant {N : ℕ} (α : ℝ)
    (R L_R : Matrix (Fin N) (Fin N) ℝ) (hL : L_R * L_Rᵀ = R) :
    (α • L_R) * (α • L_R)ᵀ = (α ^ 2) • R := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hL, sq]

/-! ## 2. Unconditional SPD Properties (`C ≻ 0` and `P ⪰ I ≻ 0`) -/

private lemma gram_quad_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    0 ≤ v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private lemma dot_self_pos {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ v i * v i :=
    fun i _ => mul_self_nonneg _
  have hlt : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
  exact Finset.sum_pos' hnonneg ⟨i₀, Finset.mem_univ i₀, hlt⟩

/-- `C = A Aᵀ + σ² I` is symmetric. -/
theorem marginalCov_symm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    (marginalCov A σ)ᵀ = marginalCov A σ := by
  simp [marginalCov]

/-- `P = I + σ⁻² Aᵀ A` is symmetric. -/
theorem condPrec_symm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    (condPrec A σ)ᵀ = condPrec A σ := by
  simp [condPrec]

/-- `C = A Aᵀ + σ² I` is strictly positive definite for every `σ > 0` and every matrix `A`. -/
theorem marginalCov_posDef {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ) :
    (marginalCov A σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa [IsHermitian] using marginalCov_symm A σ
  · intro v hv
    have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
    have h1 : 0 ≤ v ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by
      have h := gram_quad_nonneg Aᵀ v
      simpa [transpose_transpose] using h
    have h2 : 0 < σ ^ 2 * (v ⬝ᵥ v) := mul_pos hσ2 (dot_self_pos hv)
    have hexp : star v ⬝ᵥ (marginalCov A σ *ᵥ v) =
        v ⬝ᵥ ((A * Aᵀ) *ᵥ v) + σ ^ 2 * (v ⬝ᵥ v) := by
      simp [marginalCov, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul]
    rw [hexp]
    linarith

/-- Key stability lower bound: `vᵀ P v ≥ ‖v‖²` for `P = I + σ⁻² Aᵀ A`, i.e. `P ⪰ I`. -/
theorem condPrec_ge_id {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (condPrec A σ *ᵥ v) := by
  have hnonneg : 0 ≤ (σ ^ 2)⁻¹ * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v)) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) (gram_quad_nonneg A v)
  have hexp : v ⬝ᵥ (condPrec A σ *ᵥ v) =
      v ⬝ᵥ v + (σ ^ 2)⁻¹ * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v)) := by
    simp [condPrec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hexp]
  linarith

/-- `P = I + σ⁻² Aᵀ A` is unconditionally symmetric positive definite (`P ≻ 0`). -/
theorem condPrec_posDef {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    (condPrec A σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa [IsHermitian] using condPrec_symm A σ
  · intro v hv
    have hge := condPrec_ge_id A σ v
    have hpos := dot_self_pos hv
    simpa using lt_of_lt_of_le hpos hge

/-- Strict positivity of `det(C)` for `σ > 0`. -/
theorem marginalCov_det_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ) :
    0 < (marginalCov A σ).det :=
  (marginalCov_posDef A σ hσ).det_pos

/-- Strict positivity of `det(P)` unconditionally. -/
theorem condPrec_det_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) :
    0 < (condPrec A σ).det :=
  (condPrec_posDef A σ).det_pos

/-! ## 3. Sylvester Determinant & Woodbury Identities -/

/-- Sylvester's determinant identity: `det(A Aᵀ + σ² I) = σ^{2N} det(I + σ⁻² Aᵀ A)`. -/
theorem sylvester_det_marginal_cond {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) :
    (marginalCov A σ).det = (σ ^ 2) ^ N * (condPrec A σ).det := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hfac : marginalCov A σ =
      ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) *
        ((1 : Matrix (Fin N) (Fin N) ℝ) + ((σ ^ 2)⁻¹ • A) * Aᵀ) := by
    simp only [marginalCov, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      smul_smul, inv_mul_cancel₀ hσ2, one_smul, add_comm]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
  have hdiag : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).det = (σ ^ 2) ^ N := by
    simp
  have hcomm : (1 : Matrix (Fin N) (Fin N) ℝ) + Aᵀ * ((σ ^ 2)⁻¹ • A) = condPrec A σ := by
    simp [condPrec]
  rw [hdiag, hcomm]

/-- Log-determinant form of Sylvester's identity:
`log det(C) = 2 N log σ + log det(P)`. -/
theorem sylvester_log_det {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ) :
    Real.log (marginalCov A σ).det =
      2 * (N : ℝ) * Real.log σ + Real.log (condPrec A σ).det := by
  have hdet := sylvester_det_marginal_cond A σ hσ.ne'
  have hσ2_pos : 0 < (σ ^ 2) ^ N := pow_pos (pow_pos hσ 2) N
  have hP_pos : 0 < (condPrec A σ).det := condPrec_det_pos A σ
  rw [hdet, Real.log_mul hσ2_pos.ne' hP_pos.ne', Real.log_pow, Real.log_pow]
  ring

/-- Core push-through identity: `P * (σ⁻² Aᵀ) = (σ⁻² Aᵀ) * (σ⁻² C)`, equivalently
`(σ⁻² Aᵀ) * C = P * Aᵀ`. -/
theorem push_through_identity {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) :
    condPrec A σ * Aᵀ = (σ ^ 2)⁻¹ • (Aᵀ * marginalCov A σ) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [condPrec, marginalCov, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, inv_mul_cancel₀ hσ2,
    one_smul, Matrix.mul_assoc, add_comm]

/-- Woodbury mean matrix identity: `P⁻¹ (σ⁻² Aᵀ) = Aᵀ C⁻¹`. -/
theorem woodbury_mean_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ) = Aᵀ * (marginalCov A σ)⁻¹ := by
  have hP_unit : IsUnit (condPrec A σ).det :=
    isUnit_iff_ne_zero.mpr (condPrec_det_pos A σ).ne'
  have hC_unit : IsUnit (marginalCov A σ).det :=
    isUnit_iff_ne_zero.mpr (marginalCov_det_pos A σ hσ).ne'
  have hpt := push_through_identity A σ hσ.ne'
  calc
    (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ)
        = (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ) * (marginalCov A σ * (marginalCov A σ)⁻¹) := by
          rw [mul_nonsing_inv _ hC_unit, Matrix.mul_one]
    _ = (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • (Aᵀ * marginalCov A σ)) * (marginalCov A σ)⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    _ = (condPrec A σ)⁻¹ * (condPrec A σ * Aᵀ) * (marginalCov A σ)⁻¹ := by
          rw [← hpt]
    _ = ((condPrec A σ)⁻¹ * condPrec A σ) * Aᵀ * (marginalCov A σ)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Aᵀ * (marginalCov A σ)⁻¹ := by
          rw [nonsing_inv_mul _ hP_unit, Matrix.one_mul]

/-- Woodbury conditional mean vector identity: `m_z = P⁻¹ (σ⁻² Aᵀ r) = Aᵀ C⁻¹ r`. -/
theorem woodbury_cond_mean {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (r : Fin N → ℝ) :
    condMean A σ r = Aᵀ *ᵥ ((marginalCov A σ)⁻¹ *ᵥ r) := by
  unfold condMean condInfo
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    woodbury_mean_matrix A σ hσ, ← Matrix.mulVec_mulVec]

/-- Woodbury marginal inverse identity: `C⁻¹ = σ⁻² I - σ⁻⁴ A P⁻¹ Aᵀ`. -/
theorem woodbury_marginal_inv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    (marginalCov A σ)⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)
        - (σ ^ 2)⁻¹ • (A * ((condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ))) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hC_unit : IsUnit (marginalCov A σ).det :=
    isUnit_iff_ne_zero.mpr (marginalCov_det_pos A σ hσ).ne'
  have hmean := woodbury_mean_matrix A σ hσ
  have hstep : (1 : Matrix (Fin N) (Fin N) ℝ) =
      (A * Aᵀ) * (marginalCov A σ)⁻¹ + (σ ^ 2) • (marginalCov A σ)⁻¹ := by
    calc
      (1 : Matrix (Fin N) (Fin N) ℝ) = marginalCov A σ * (marginalCov A σ)⁻¹ :=
        (mul_nonsing_inv _ hC_unit).symm
      _ = (A * Aᵀ) * (marginalCov A σ)⁻¹ + (σ ^ 2) • (marginalCov A σ)⁻¹ := by
        simp [marginalCov, add_mul]
  have hscale := congrArg ((σ ^ 2)⁻¹ • ·) hstep
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hσ2, one_smul] at hscale
  have hrearr : (marginalCov A σ)⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)
        - (σ ^ 2)⁻¹ • ((A * Aᵀ) * (marginalCov A σ)⁻¹) := by
    exact eq_sub_of_add_eq' hscale.symm
  rw [hrearr, Matrix.mul_assoc A Aᵀ, ← hmean]

/-- Woodbury conditional covariance identity: `P⁻¹ = I - Aᵀ C⁻¹ A`. -/
theorem woodbury_cond_cov {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) :
    (condPrec A σ)⁻¹ =
      (1 : Matrix (Fin N) (Fin N) ℝ) - Aᵀ * (marginalCov A σ)⁻¹ * A := by
  have hP_unit : IsUnit (condPrec A σ).det :=
    isUnit_iff_ne_zero.mpr (condPrec_det_pos A σ).ne'
  have hmean := woodbury_mean_matrix A σ hσ
  have hstep : (1 : Matrix (Fin N) (Fin N) ℝ) =
      (condPrec A σ)⁻¹ + (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • (Aᵀ * A)) := by
    calc
      (1 : Matrix (Fin N) (Fin N) ℝ) = (condPrec A σ)⁻¹ * condPrec A σ :=
        (nonsing_inv_mul _ hP_unit).symm
      _ = (condPrec A σ)⁻¹ + (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • (Aᵀ * A)) := by
        simp [condPrec, mul_add]
  have hterm : (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • (Aᵀ * A)) =
      Aᵀ * (marginalCov A σ)⁻¹ * A := by
    calc
      (condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • (Aᵀ * A))
          = ((condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ)) * A := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = Aᵀ * (marginalCov A σ)⁻¹ * A := by
            rw [hmean]
  rw [hterm] at hstep
  exact eq_sub_of_add_eq hstep.symm

/-- Woodbury quadratic form identity: `σ⁻² ‖r‖² - bᵀ P⁻¹ b = rᵀ C⁻¹ r`. -/
theorem woodbury_quad_identity {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (r : Fin N → ℝ) :
    (σ ^ 2)⁻¹ * (r ⬝ᵥ r) - condInfo A σ r ⬝ᵥ ((condPrec A σ)⁻¹ *ᵥ condInfo A σ r) =
      r ⬝ᵥ ((marginalCov A σ)⁻¹ *ᵥ r) := by
  rw [woodbury_marginal_inv A σ hσ, sub_mulVec, dotProduct_sub]
  congr 1
  · simp [smul_mulVec, one_mulVec, dotProduct_smul]
  · unfold condInfo
    calc
      ((σ ^ 2)⁻¹ • (Aᵀ *ᵥ r)) ⬝ᵥ ((condPrec A σ)⁻¹ *ᵥ ((σ ^ 2)⁻¹ • (Aᵀ *ᵥ r)))
          = (σ ^ 2)⁻¹ * ((Aᵀ *ᵥ r) ⬝ᵥ (((condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ)) *ᵥ r)) := by
            rw [smul_dotProduct, smul_eq_mul, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      _ = (σ ^ 2)⁻¹ * (r ⬝ᵥ (A *ᵥ (((condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ)) *ᵥ r))) := by
            rw [dotProduct_comm (Aᵀ *ᵥ r), dotProduct_mulVec, ← mulVec_transpose,
              transpose_transpose, dotProduct_comm]
      _ = r ⬝ᵥ (((σ ^ 2)⁻¹ • (A * ((condPrec A σ)⁻¹ * ((σ ^ 2)⁻¹ • Aᵀ)))) *ᵥ r) := by
            rw [Matrix.mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ## 4. Exact Joint-to-Marginal Gaussian Factorization -/

private lemma symm_quad_sub {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : Mᵀ = M)
    (u v : Fin N → ℝ) :
    (u - v) ⬝ᵥ (M *ᵥ (u - v)) =
      u ⬝ᵥ (M *ᵥ u) - 2 * (v ⬝ᵥ (M *ᵥ u)) + v ⬝ᵥ (M *ᵥ v) := by
  have hcomm : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm]
  ring

/-- **Main Factorization Theorem (Full Normal Likelihood):**
For every `z : Fin N → ℝ` and `σ > 0`, the uncollapsed joint log-density factors identically as
`log p(u, z) = log p_marg(u) + log N(z | m_z(u), P(u)⁻¹)`. -/
theorem uncollapsed_gp_joint_factorization {N : ℕ} (lpCore : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (r z : Fin N → ℝ) :
    jointLogDensity lpCore A σ r z =
      marginalLogDensity lpCore (marginalCov A σ) r
        + condLogDensity (condPrec A σ) (condMean A σ r) z := by
  set P := condPrec A σ
  set C := marginalCov A σ
  set b := condInfo A σ r
  set m := condMean A σ r
  have hP_symm : Pᵀ = P := condPrec_symm A σ
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr (condPrec_det_pos A σ).ne'
  have hPm : P *ᵥ m = b := by
    change P *ᵥ (P⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec, mul_nonsing_inv P hP_unit, one_mulVec]
  have hPz : z ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ z + (σ ^ 2)⁻¹ * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
    have hAtA : z ⬝ᵥ ((Aᵀ * A) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp only [P, condPrec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hAtA]
  have hres : (r - A *ᵥ z) ⬝ᵥ (r - A *ᵥ z) =
      r ⬝ᵥ r - 2 * (r ⬝ᵥ (A *ᵥ z)) + (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (A *ᵥ z) r]
    ring
  have hcross : m ⬝ᵥ (P *ᵥ z) = (σ ^ 2)⁻¹ * (r ⬝ᵥ (A *ᵥ z)) := by
    have hsym : m ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ m) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP_symm, dotProduct_comm]
    rw [hsym, hPm]
    change z ⬝ᵥ ((σ ^ 2)⁻¹ • (Aᵀ *ᵥ r)) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose]
  have hmPm : m ⬝ᵥ (P *ᵥ m) = b ⬝ᵥ (P⁻¹ *ᵥ b) := by
    rw [hPm, dotProduct_comm]
    rfl
  have hquad_cond : (z - m) ⬝ᵥ (P *ᵥ (z - m)) =
      z ⬝ᵥ z + (σ ^ 2)⁻¹ * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z))
        - 2 * ((σ ^ 2)⁻¹ * (r ⬝ᵥ (A *ᵥ z))) + b ⬝ᵥ (P⁻¹ *ᵥ b) := by
    rw [symm_quad_sub hP_symm z m, hPz, hcross, hmPm]
  have hwood := woodbury_quad_identity A σ hσ r
  have hsylv := sylvester_log_det A σ hσ
  unfold jointLogDensity marginalLogDensity condLogDensity
  rw [hres, hquad_cond, ← hwood, hsylv]
  ring

/-- **Main Factorization Theorem (Quadratic-Only `dot_self` Form):**
When `- N * (log σ + halfLn2Pi)` stays inside `lpOther` (as in `gp_funnel27`), marginalizing
out `z ~ N(0, I)` against `-½ σ⁻² ‖r - A z‖²` yields `lpOther + N log σ - ½ log det C - ½ rᵀ C⁻¹ r`. -/
theorem uncollapsed_gp_quad_only_factorization {N : ℕ} (lpOther : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (r z : Fin N → ℝ) :
    jointQuadOnlyLogDensity lpOther A σ r z =
      marginalQuadOnlyLogDensity lpOther (marginalCov A σ) σ r
        + condLogDensity (condPrec A σ) (condMean A σ r) z := by
  have hfull := uncollapsed_gp_joint_factorization
    (lpOther + (N : ℝ) * (Real.log σ + halfLn2Pi)) A σ hσ r z
  unfold jointLogDensity marginalLogDensity at hfull
  unfold jointQuadOnlyLogDensity marginalQuadOnlyLogDensity
  linarith

/-- Mode-point conditional log-density identity: at `z = m_z`, the quadratic term vanishes
and `condLogDensity P m_z m_z = -N · ½ log(2π) + ½ log det C - N log σ`. -/
theorem condLogDensity_at_mode {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (r : Fin N → ℝ) :
    condLogDensity (condPrec A σ) (condMean A σ r) (condMean A σ r) =
      -(N : ℝ) * halfLn2Pi + (1 / 2 : ℝ) * Real.log (marginalCov A σ).det
        - (N : ℝ) * Real.log σ := by
  unfold condLogDensity
  rw [sub_self, mulVec_zero, dotProduct_zero, sylvester_log_det A σ hσ]
  ring

/-! ## 5. Exact Cholesky Back-Sampling Transport -/

/-- Exact Cholesky back-sampling map `ε ↦ L_P⁻ᵀ (L_P⁻¹ b + ε)` transforms `ε ~ N(0, I)` into
`z ~ N(m_z, P⁻¹)` with exact quadratic match `(z - m_z)ᵀ P (z - m_z) = εᵀ ε`. -/
theorem back_sample_quadratic_exact {N : ℕ}
    (P L_P : Matrix (Fin N) (Fin N) ℝ) (b ε : Fin N → ℝ)
    (hL_tri : ∀ i j, i < j → L_P i j = 0)
    (hL_pos : ∀ i, 0 < L_P i i)
    (hP : P = L_P * L_Pᵀ) :
    let z := (L_Pᵀ)⁻¹ *ᵥ (L_P⁻¹ *ᵥ b + ε)
    let m := P⁻¹ *ᵥ b
    z - m = (L_Pᵀ)⁻¹ *ᵥ ε ∧ (z - m) ⬝ᵥ (P *ᵥ (z - m)) = ε ⬝ᵥ ε := by
  have hdetL : L_P.det = ∏ i, L_P i i := Matrix.det_of_isLowerTriangular L_P hL_tri
  have hL_unit : IsUnit L_P.det :=
    isUnit_iff_ne_zero.mpr (hdetL ▸ (Finset.prod_pos fun i _ => hL_pos i).ne')
  have hLt_unit : IsUnit L_Pᵀ.det := by
    rwa [Matrix.det_transpose]
  have hPinv : P⁻¹ = (L_Pᵀ)⁻¹ * L_P⁻¹ := by
    have hmul : (L_P * L_Pᵀ) * ((L_Pᵀ)⁻¹ * L_P⁻¹) = 1 := by
      calc
        (L_P * L_Pᵀ) * ((L_Pᵀ)⁻¹ * L_P⁻¹)
            = L_P * (L_Pᵀ * (L_Pᵀ)⁻¹) * L_P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L_P * L_P⁻¹ := by rw [mul_nonsing_inv _ hLt_unit, Matrix.mul_one]
        _ = 1 := mul_nonsing_inv _ hL_unit
    rw [hP]
    exact Matrix.inv_eq_right_inv hmul
  intro z m
  have hdiff : z - m = (L_Pᵀ)⁻¹ *ᵥ ε := by
    dsimp only [z, m]
    rw [mulVec_add, hPinv, ← mulVec_mulVec, add_sub_cancel_left]
  refine ⟨hdiff, ?_⟩
  rw [hdiff, hP, ← mulVec_mulVec]
  have hcancel : L_Pᵀ *ᵥ ((L_Pᵀ)⁻¹ *ᵥ ε) = ε := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hLt_unit, one_mulVec]
  rw [hcancel, dotProduct_mulVec, ← mulVec_transpose, hcancel]

/-- Normalization of the conditional Gaussian density `∫ z, exp(condLogDensity P m z) = 1`
whenever `P = L_P L_Pᵀ` with positive-diagonal lower-triangular `L_P`. -/
theorem condLogDensity_normalized {N : ℕ}
    (P L_P : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hL_tri : ∀ i j, i < j → L_P i j = 0)
    (hL_pos : ∀ i, 0 < L_P i i)
    (hP : P = L_P * L_Pᵀ) :
    ∫ z : Fin N → ℝ, Real.exp (condLogDensity P m z) = 1 := by
  have hdetL : L_P.det = ∏ i, L_P i i := Matrix.det_of_isLowerTriangular L_P hL_tri
  have hdetL_pos : 0 < L_P.det := hdetL ▸ Finset.prod_pos fun i _ => hL_pos i
  have hdetLt : L_Pᵀ.det = L_P.det := Matrix.det_transpose L_P
  have hdetLt_pos : 0 < L_Pᵀ.det := hdetLt ▸ hdetL_pos
  have hdetP : P.det = L_P.det ^ 2 := by
    rw [hP, Matrix.det_mul, Matrix.det_transpose, sq]
  have hlogP : (1 / 2 : ℝ) * Real.log P.det = Real.log L_Pᵀ.det := by
    rw [hdetP, Real.log_pow, hdetLt]
    ring
  -- Shift by `m` so the integral is centered at `0`.
  have hshift :
      (∫ z : Fin N → ℝ, Real.exp (condLogDensity P m z)) =
        ∫ w : Fin N → ℝ,
          Real.exp (-(N : ℝ) * halfLn2Pi + Real.log L_Pᵀ.det
            - (1 / 2 : ℝ) * ((L_Pᵀ *ᵥ w) ⬝ᵥ (L_Pᵀ *ᵥ w))) := by
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Fin N → ℝ)))
      (fun w : Fin N → ℝ => Real.exp (condLogDensity P 0 w)) m
    have hpoint : ∀ z : Fin N → ℝ, condLogDensity P m z = condLogDensity P 0 (z - m) := by
      intro z
      simp [condLogDensity]
    simp_rw [hpoint, h1]
    congr 1
    funext w
    unfold condLogDensity
    rw [sub_zero, hlogP, hP, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hshift]
  let f : (Fin N → ℝ) → ℝ := fun u =>
    Real.exp (-(N : ℝ) * halfLn2Pi + Real.log L_Pᵀ.det - (1 / 2 : ℝ) * (u ⬝ᵥ u))
  have hmf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hlin : Measurable (L_Pᵀ.mulVecLin : (Fin N → ℝ) → Fin N → ℝ) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  change ∫ w : Fin N → ℝ, f (L_Pᵀ.mulVecLin w) = 1
  rw [← integral_map hlin.aemeasurable hmf.measurable.aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdetLt_pos.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hdetLt_pos), smul_eq_mul]
  have hfactor : ∀ u : Fin N → ℝ,
      f u = (L_Pᵀ.det * Real.exp (-(N : ℝ) * halfLn2Pi)) *
        ∏ i : Fin N, Real.exp (-(1 / 2 : ℝ) * (u i) ^ 2) := by
    intro u
    dsimp only [f]
    rw [← Real.exp_sum, ← Real.exp_log hdetLt_pos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [dotProduct, pow_two, Finset.mul_sum, Real.log_exp]
    have hsum : -(∑ x : Fin N, (1 / 2 : ℝ) * (u x * u x)) =
        ∑ x : Fin N, -(1 / 2 : ℝ) * (u x * u x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  simp_rw [hfactor]
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun (_ : Fin N) (t : ℝ) => Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
  have h1d : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.exp halfLn2Pi := by
    have hneg : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := rfl
    rw [integral_gaussian (1 / 2 : ℝ)]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hscale : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hscale, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi, halfLn2Pi]
    ring_nf
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
  calc
    L_Pᵀ.det⁻¹ * (L_Pᵀ.det * Real.exp (-(N : ℝ) * halfLn2Pi) * Real.exp ((N : ℝ) * halfLn2Pi))
        = (L_Pᵀ.det⁻¹ * L_Pᵀ.det) * Real.exp (-(N : ℝ) * halfLn2Pi + (N : ℝ) * halfLn2Pi) := by
          rw [Real.exp_add]
          ring
    _ = 1 := by
          rw [inv_mul_cancel₀ hdetLt_pos.ne', show -(N : ℝ) * halfLn2Pi + (N : ℝ) * halfLn2Pi = 0 by ring,
            Real.exp_zero, mul_one]

/-! ## 6. Runtime Probe-Certification Soundness -/

/-- **Probe-Certification Soundness Theorem:**
If an uncollapsed log-density `logP u z` agrees with `logPMarg u + logCond u z` up to a
single global constant `c` independent of `(u, z)`, and `exp(logCond u ·)` integrates to `1`
for every `u`, then:
1. Integrating `exp(logP u z)` over `z` equals `exp(c) * exp(logPMarg u)`.
2. For any normalizing constant `Z_marg > 0` of `exp(logPMarg u)`, the joint normalizer is
   `Z_joint = exp(c) * Z_marg`, and the normalized joint density factors identically as
   `(exp(logPMarg u) / Z_marg) * exp(logCond u z)`. -/
theorem probe_cert_exact_joint_posterior {U : Type*} {N : ℕ}
    (logP : U → (Fin N → ℝ) → ℝ)
    (logPMarg : U → ℝ)
    (logCond : U → (Fin N → ℝ) → ℝ)
    (c : ℝ)
    (hcert : ∀ u z, logP u z - (logPMarg u + logCond u z) = c)
    (hnorm : ∀ u, ∫ z : Fin N → ℝ, Real.exp (logCond u z) = 1) :
    (∀ u, ∫ z : Fin N → ℝ, Real.exp (logP u z) = Real.exp c * Real.exp (logPMarg u)) ∧
      (∀ (Z_marg : ℝ), 0 < Z_marg → ∀ u z,
        Real.exp (logP u z) / (Real.exp c * Z_marg) =
          (Real.exp (logPMarg u) / Z_marg) * Real.exp (logCond u z)) := by
  have hfact : ∀ u z,
      Real.exp (logP u z) = Real.exp c * Real.exp (logPMarg u) * Real.exp (logCond u z) := by
    intro u z
    have h := hcert u z
    have hlog : logP u z = c + logPMarg u + logCond u z := by linarith
    rw [hlog, Real.exp_add, Real.exp_add]
  refine ⟨?_, ?_⟩
  · intro u
    simp_rw [hfact u]
    rw [integral_const_mul, hnorm u, mul_one]
  · intro Z_marg hZ u z
    rw [hfact u z]
    have hc : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    have hZ' : Z_marg ≠ 0 := hZ.ne'
    field_simp

end Cascade.Transforms.UncollapsedGpCollapse
