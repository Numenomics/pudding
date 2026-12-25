import Cascade.Transforms.SchurCollapseV06
import Cascade.Transforms.SchurHoisting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Woodbury Expression Collapse & Batched TRSM Marginal Gradients

Formal foundations for recognizing hand-written `dot_self` Gaussian quadratic
expressions as certified `WoodburyLinearBlock` instances (`N < P <= 256`) and
evaluating their exact marginal log-density, gradients, and Matheron conditional
lifts via a single batched lower-triangular solve (`V = L_M⁻¹ X`, `Y = L_M⁻¹`):

1. **Quadratic `dot_self` equivalence** — exact identity between hand-written
   `-0.5 * dot_self(y - (alpha + X * beta)) * exp(-2 * log_sigma) - N * (log_sigma + ½ log 2π)`
   and `∑_i normal_lpdf(y_i | alpha + (X β)_i, exp(log_sigma))`, plus the diagonal
   Gaussian prior `-0.5 * dot_self(beta ./ exp(log_s)) - sum(log_s) - P * ½ log 2π`
   and general shifted/divided forms.
2. **Matrix determinant lemma, Cholesky log-det, Woodbury inverse & mode** —
   `det(D⁻¹ + Xᵀ Σ⁻¹ X) · det(D) · det(Σ) = det(Σ + X D Xᵀ)` with
   `log det P = 2 ∑_i log (L_M)_{ii} - ∑_i log σ_i² - ∑_j log d_j`,
   `P⁻¹ = D - D Xᵀ M⁻¹ X D`, and mode `w* = D g₀ - D Xᵀ M⁻¹ (X D g₀)`.
3. **Batched TRSM `V = L_M⁻¹ X` and `Y = L_M⁻¹` trace & derivative identities** —
   `‖V_{:,j}‖² = x_jᵀ M⁻¹ x_j`, `‖Y_{:,i}‖² = (M⁻¹)_{ii}`,
   `tr(M⁻¹ X (∂D) Xᵀ) = ∑_j ‖V_{:,j}‖² ∂d_j`,
   `tr(M⁻¹ ∂Σ) = ∑_i ‖Y_{:,i}‖² ∂σ_i²`, and exact rank-1 `HasDerivAt` formulas
   for `∂(log det P)/∂d_j = ‖V_{:,j}‖² - d_j⁻¹` and
   `∂(log det P)/∂σ_i² = ‖Y_{:,i}‖² - (σ_i²)⁻¹`.
4. **Matheron conditional Gaussian lift & exact joint posterior preservation** —
   `Cov(ε_w - D Xᵀ M⁻¹ (X ε_w + ε_y)) = D - D Xᵀ M⁻¹ X D = P⁻¹` and exact
   marginal × conditional = joint factorization.
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace Cascade.Transforms.WoodburyExpressionCollapse

open CascadeVNext (halfLn2Pi normalLpdf)

/-! ## 1. Quadratic `dot_self` Equivalence -/

/-- Squared Euclidean norm `dot_self(v) = ∑_i v_i^2`. -/
def dotSelf {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

/-- Hand-written linear-Gaussian likelihood in `dot_self` log-scale form:
`-0.5 * dot_self(y - (alpha + X * beta)) * exp(-2 * log_sigma) - N * (log_sigma + ½ log 2π)`. -/
def dotSelfLinearLik {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (alpha logSigma : ℝ) (beta : Fin p → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dotSelf (fun i => y i - (alpha + (X *ᵥ beta) i)) *
      Real.exp (-2 * logSigma) -
    (n : ℝ) * (logSigma + halfLn2Pi)

/-- Hand-written diagonal Gaussian prior in `dot_self` log-scale form:
`-0.5 * dot_self(beta ./ exp(log_s)) - sum(log_s) - P * ½ log 2π`. -/
def dotSelfDiagPrior {p : ℕ} (logS beta : Fin p → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dotSelf (fun j => beta j / Real.exp (logS j)) -
    (∑ j, logS j) - (p : ℝ) * halfLn2Pi

/-- Exact equivalence of the hand-written `dot_self` linear-Gaussian likelihood with
the sum of elementwise `normalLpdf` log-densities. -/
theorem dotSelf_linear_likelihood_eq_sum_normalLpdf {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (alpha logSigma : ℝ) (beta : Fin p → ℝ) :
    dotSelfLinearLik X y alpha logSigma beta =
      ∑ i : Fin n, normalLpdf (y i) (alpha + (X *ᵥ beta) i) (Real.exp logSigma) := by
  unfold dotSelfLinearLik dotSelf normalLpdf
  have hexp_pos : 0 < Real.exp logSigma := Real.exp_pos logSigma
  have hexp_sq : Real.exp (-2 * logSigma) = ((Real.exp logSigma) ^ 2)⁻¹ := by
    rw [show (-2 * logSigma : ℝ) = -(logSigma + logSigma) by ring,
      Real.exp_neg, Real.exp_add, sq]
  rw [hexp_sq, Finset.mul_sum, Finset.sum_mul]
  have hconst : (n : ℝ) * (logSigma + halfLn2Pi) =
      ∑ _i : Fin n, (logSigma + halfLn2Pi) := by
    simp [nsmul_eq_mul]
    ring
  rw [hconst, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_exp, div_pow, div_eq_mul_inv]
  ring

/-- Equivalent `/ sigma` residual form of the `dot_self` linear-Gaussian likelihood for
any positive scale `sigma > 0`. -/
theorem dotSelf_linear_likelihood_div_sigma_eq {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (alpha sigma : ℝ) (hsigma : 0 < sigma) (beta : Fin p → ℝ) :
    -(1 / 2 : ℝ) * dotSelf (fun i => (y i - (alpha + (X *ᵥ beta) i)) / sigma) -
        (n : ℝ) * (Real.log sigma + halfLn2Pi) =
      ∑ i : Fin n, normalLpdf (y i) (alpha + (X *ᵥ beta) i) sigma := by
  unfold dotSelf normalLpdf
  have hconst : (n : ℝ) * (Real.log sigma + halfLn2Pi) =
      ∑ _i : Fin n, (Real.log sigma + halfLn2Pi) := by
    simp [nsmul_eq_mul]
    ring
  rw [Finset.mul_sum, hconst, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have _ := hsigma
  ring

/-- Sign invariance of `dot_self`: `dot_self(X β + α - y) = dot_self(y - (α + X β))`. -/
theorem dotSelf_residual_sign_invariant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (alpha : ℝ) (beta : Fin p → ℝ) :
    dotSelf (fun i => (alpha + (X *ᵥ beta) i) - y i) =
      dotSelf (fun i => y i - (alpha + (X *ᵥ beta) i)) := by
  unfold dotSelf
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact equivalence of the hand-written `dot_self` diagonal Gaussian prior with
the sum of zero-mean `normalLpdf` log-densities. -/
theorem dotSelf_diag_prior_eq_sum_normalLpdf {p : ℕ} (logS beta : Fin p → ℝ) :
    dotSelfDiagPrior logS beta =
      ∑ j : Fin p, normalLpdf (beta j) 0 (Real.exp (logS j)) := by
  unfold dotSelfDiagPrior dotSelf normalLpdf
  have hconst : (p : ℝ) * halfLn2Pi = ∑ _j : Fin p, halfLn2Pi := by
    simp [nsmul_eq_mul]
  rw [Finset.mul_sum, hconst, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.log_exp, sub_zero]
  ring

/-- Shifted diagonal Gaussian prior `dot_self((beta - mu) ./ exp(log_s))` equivalence. -/
theorem dotSelf_diag_prior_shifted_eq_sum_normalLpdf {p : ℕ}
    (mu logS beta : Fin p → ℝ) :
    -(1 / 2 : ℝ) * dotSelf (fun j => (beta j - mu j) / Real.exp (logS j)) -
        (∑ j, logS j) - (p : ℝ) * halfLn2Pi =
      ∑ j : Fin p, normalLpdf (beta j) (mu j) (Real.exp (logS j)) := by
  unfold dotSelf normalLpdf
  have hconst : (p : ℝ) * halfLn2Pi = ∑ _j : Fin p, halfLn2Pi := by
    simp [nsmul_eq_mul]
  rw [Finset.mul_sum, hconst, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.log_exp]
  ring

/-- Exact quadratic expansion in `beta` of a heteroscedastic `dot_self` likelihood plus
diagonal `dot_self` prior, showing precision `P = D⁻¹ + Xᵀ Σ⁻¹ X`. -/
theorem woodbury_joint_quadratic_expansion {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (r0 : Fin n → ℝ) (mu : Fin p → ℝ)
    (d : Fin p → ℝ) (σ2 : Fin n → ℝ) (beta : Fin p → ℝ) :
    let Dinv : Matrix (Fin p) (Fin p) ℝ := diagonal (fun j => (d j)⁻¹)
    let Sinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => (σ2 i)⁻¹)
    let P : Matrix (Fin p) (Fin p) ℝ := Dinv + Xᵀ * Sinv * X
    let g0 : Fin p → ℝ := Dinv *ᵥ mu + Xᵀ *ᵥ (Sinv *ᵥ r0)
    let c0 : ℝ :=
      -(1 / 2 : ℝ) * (∑ j, (d j)⁻¹ * (mu j) ^ 2) -
        (1 / 2 : ℝ) * (∑ i, (σ2 i)⁻¹ * (r0 i) ^ 2);
    (-(1 / 2 : ℝ) * (∑ j, (d j)⁻¹ * (beta j - mu j) ^ 2) -
      (1 / 2 : ℝ) * (∑ i, (σ2 i)⁻¹ * (r0 i - (X *ᵥ beta) i) ^ 2)) =
      c0 + dotProduct g0 beta - (1 / 2 : ℝ) * dotProduct beta (P *ᵥ beta) := by
  intro Dinv Sinv P g0 c0
  have hDquad : dotProduct beta (Dinv *ᵥ beta) = ∑ j, (d j)⁻¹ * (beta j) ^ 2 := by
    simp only [Dinv, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hXquad : dotProduct beta ((Xᵀ * Sinv * X) *ᵥ beta) =
      ∑ i, (σ2 i)⁻¹ * ((X *ᵥ beta) i) ^ 2 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, ← mulVec_mulVec]
    simp only [Sinv, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hDlin : dotProduct (Dinv *ᵥ mu) beta = ∑ j, (d j)⁻¹ * mu j * beta j := by
    simp only [Dinv, dotProduct, mulVec_diagonal]
  have hXlin : dotProduct (Xᵀ *ᵥ (Sinv *ᵥ r0)) beta =
      ∑ i, (σ2 i)⁻¹ * r0 i * (X *ᵥ beta) i := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp only [Sinv, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hPquad : dotProduct beta (P *ᵥ beta) =
      (∑ j, (d j)⁻¹ * (beta j) ^ 2) + (∑ i, (σ2 i)⁻¹ * ((X *ᵥ beta) i) ^ 2) := by
    dsimp only [P]
    rw [add_mulVec, dotProduct_add, hDquad, hXquad]
  have hg0 : dotProduct g0 beta =
      (∑ j, (d j)⁻¹ * mu j * beta j) + (∑ i, (σ2 i)⁻¹ * r0 i * (X *ᵥ beta) i) := by
    dsimp only [g0]
    rw [add_dotProduct, hDlin, hXlin]
  rw [hPquad, hg0]
  dsimp only [c0]
  have h1 : -(1 / 2 : ℝ) * (∑ j, (d j)⁻¹ * (beta j - mu j) ^ 2) =
      -(1 / 2 : ℝ) * (∑ j, (d j)⁻¹ * (mu j) ^ 2) +
        (∑ j, (d j)⁻¹ * mu j * beta j) -
        (1 / 2 : ℝ) * (∑ j, (d j)⁻¹ * (beta j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : -(1 / 2 : ℝ) * (∑ i, (σ2 i)⁻¹ * (r0 i - (X *ᵥ beta) i) ^ 2) =
      -(1 / 2 : ℝ) * (∑ i, (σ2 i)⁻¹ * (r0 i) ^ 2) +
        (∑ i, (σ2 i)⁻¹ * r0 i * (X *ᵥ beta) i) -
        (1 / 2 : ℝ) * (∑ i, (σ2 i)⁻¹ * ((X *ᵥ beta) i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-! ## 2. Matrix Determinant Lemma, Cholesky Log-Det, Woodbury Inverse & Mode -/

private lemma diag_inv_mul_diag {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, v i ≠ 0) :
    diagonal (fun i => (v i)⁻¹) * diagonal v = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hv i]
  · simp [h]

private lemma diag_mul_diag_inv {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, v i ≠ 0) :
    diagonal v * diagonal (fun i => (v i)⁻¹) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hv i]
  · simp [h]

private lemma diag_inv_eq {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) :=
  Matrix.inv_eq_right_inv (diag_mul_diag_inv v hv)

private lemma diag_det_isUnit {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, v i ≠ 0) :
    IsUnit (diagonal v).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hv i)

/-- Matrix determinant lemma for the Woodbury regression precision
`P = D⁻¹ + Xᵀ Σ⁻¹ X` and capacitance matrix `M = Σ + X D Xᵀ`:
`det(P) · det(D) · det(Σ) = det(M)`. -/
theorem woodbury_det_lemma {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (hd : ∀ j, d j ≠ 0) (hs : ∀ i, σ2 i ≠ 0) :
    let D := diagonal d
    let Dinv := diagonal (fun j => (d j)⁻¹)
    let S := diagonal σ2
    let Sinv := diagonal (fun i => (σ2 i)⁻¹)
    let P := Dinv + Xᵀ * Sinv * X
    let M := S + X * D * Xᵀ
    P.det * D.det * S.det = M.det := by
  intro D Dinv S Sinv P M
  have hDD : Dinv * D = 1 := diag_inv_mul_diag d hd
  have hSS : S * Sinv = 1 := diag_mul_diag_inv σ2 hs
  have hDinv_unit : IsUnit Dinv.det := diag_det_isUnit _ fun j => inv_ne_zero (hd j)
  have hDinv_inv : Dinv⁻¹ = D := Matrix.inv_eq_right_inv hDD
  have hwd := CascadeVNext.SchurHoisting.woodbury_det n p X S Sinv Dinv hSS hDinv_unit
  rw [hDinv_inv] at hwd
  -- hwd : M.det * Dinv.det = S.det * P.det
  have hdet_prod : Dinv.det * D.det = 1 := by
    rw [← Matrix.det_mul, hDD, Matrix.det_one]
  calc
    P.det * D.det * S.det = (S.det * P.det) * D.det := by ring
    _ = (M.det * Dinv.det) * D.det := by rw [← hwd]
    _ = M.det * (Dinv.det * D.det) := by ring
    _ = M.det := by rw [hdet_prod, mul_one]

/-- Exact log-determinant formula from the Cholesky factor `M = L * Lᵀ` with
positive diagonal: `log det(P) = 2 ∑_i log L_{ii} - ∑_i log σ_i² - ∑_j log d_j`. -/
theorem woodbury_log_det_cholesky {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ j, 0 < d j) (hs : ∀ i, 0 < σ2 i)
    (hL_tri : ∀ i j, i < j → L i j = 0) (hL_pos : ∀ i, 0 < L i i)
    (hM : diagonal σ2 + X * diagonal d * Xᵀ = L * Lᵀ) :
    let P := diagonal (fun j => (d j)⁻¹) + Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X
    0 < P.det ∧
      Real.log P.det =
        2 * (∑ i, Real.log (L i i)) - (∑ i, Real.log (σ2 i)) - (∑ j, Real.log (d j)) := by
  intro P
  set D := diagonal d
  set S := diagonal σ2
  set M := S + X * D * Xᵀ
  have hD_pos : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun j _ => hd j
  have hS_pos : 0 < S.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hs i
  have hM_chol := Cascade.Transforms.SchurCollapseV06.cholesky_det_sq M L hL_tri hL_pos hM
  have hM_pos : 0 < M.det := hM_chol.2
  have hdet := woodbury_det_lemma X d σ2 (fun j => (hd j).ne') (fun i => (hs i).ne')
  change P.det * D.det * S.det = M.det at hdet
  have hP_pos : 0 < P.det := by
    by_contra hle
    push Not at hle
    have hprod : P.det * D.det * S.det ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hD_pos.le) hS_pos.le
    linarith
  refine ⟨hP_pos, ?_⟩
  have hlogM := Cascade.Transforms.SchurCollapseV06.cholesky_log_det M L hL_tri hL_pos hM
  have hlogD : Real.log D.det = ∑ j, Real.log (d j) := by
    rw [Matrix.det_diagonal, Real.log_prod fun j _ => (hd j).ne']
  have hlogS : Real.log S.det = ∑ i, Real.log (σ2 i) := by
    rw [Matrix.det_diagonal, Real.log_prod fun i _ => (hs i).ne']
  have hlog_prod : Real.log M.det = Real.log P.det + Real.log D.det + Real.log S.det := by
    rw [← hdet, Real.log_mul (mul_pos hP_pos hD_pos).ne' hS_pos.ne',
      Real.log_mul hP_pos.ne' hD_pos.ne']
  linarith

/-- Woodbury precision inverse identity:
`(D⁻¹ + Xᵀ Σ⁻¹ X)⁻¹ = D - D Xᵀ M⁻¹ X D` where `M = Σ + X D Xᵀ`. -/
theorem woodbury_precision_inverse {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (hd : ∀ j, d j ≠ 0) (hs : ∀ i, σ2 i ≠ 0)
    (hM_unit : IsUnit (diagonal σ2 + X * diagonal d * Xᵀ).det) :
    let D := diagonal d
    let Dinv := diagonal (fun j => (d j)⁻¹)
    let S := diagonal σ2
    let Sinv := diagonal (fun i => (σ2 i)⁻¹)
    let P := Dinv + Xᵀ * Sinv * X
    let M := S + X * D * Xᵀ
    P * (D - D * Xᵀ * M⁻¹ * X * D) = 1 ∧ P⁻¹ = D - D * Xᵀ * M⁻¹ * X * D := by
  intro D Dinv S Sinv P M
  have hDD : Dinv * D = 1 := diag_inv_mul_diag d hd
  have hSS : Sinv * S = 1 := diag_inv_mul_diag σ2 hs
  have hmul : P * (D - D * Xᵀ * M⁻¹ * X * D) = 1 := by
    have hstep1 : P * (D * Xᵀ) = Xᵀ * (Sinv * M) := by
      dsimp only [P, M]
      rw [Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dinv D, hDD, Matrix.one_mul, hSS, Matrix.mul_add, Matrix.mul_one]
    calc
      P * (D - D * Xᵀ * M⁻¹ * X * D)
          = P * D - (P * (D * Xᵀ)) * (M⁻¹ * X * D) := by
            rw [Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
      _ = P * D - (Xᵀ * (Sinv * M)) * (M⁻¹ * X * D) := by rw [hstep1]
      _ = P * D - Xᵀ * Sinv * (M * M⁻¹) * X * D := by
            simp only [Matrix.mul_assoc]
      _ = P * D - Xᵀ * Sinv * X * D := by
            rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
      _ = Dinv * D := by
            dsimp only [P]
            rw [Matrix.add_mul, add_sub_cancel_right]
      _ = 1 := hDD
  exact ⟨hmul, Matrix.inv_eq_right_inv hmul⟩

/-- The Woodbury conditional mode `w* = D g₀ - D Xᵀ M⁻¹ (X D g₀)` solves the
exact normal equation `P w* = g₀`. -/
theorem woodbury_mode_solves_normal_eq {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (g0 : Fin p → ℝ)
    (hd : ∀ j, d j ≠ 0) (hs : ∀ i, σ2 i ≠ 0)
    (hM_unit : IsUnit (diagonal σ2 + X * diagonal d * Xᵀ).det) :
    let D := diagonal d
    let P := diagonal (fun j => (d j)⁻¹) + Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X
    let M := diagonal σ2 + X * D * Xᵀ
    let wStar := D *ᵥ g0 - D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (X *ᵥ (D *ᵥ g0))))
    P *ᵥ wStar = g0 := by
  intro D P M wStar
  have hinv := (woodbury_precision_inverse X d σ2 hd hs hM_unit).1
  have hw : wStar = (D - D * Xᵀ * M⁻¹ * X * D) *ᵥ g0 := by
    dsimp only [wStar]
    rw [Matrix.sub_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Cancellation-free range-space Woodbury mode identity:
if `G = X D Xᵀ`, `G *ᵥ q = X *ᵥ (D *ᵥ g₀)`, and `g_perp = g₀ - Xᵀ *ᵥ q`, then
`D *ᵥ g_perp + D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (S *ᵥ q)))` equals the exact Woodbury mode
`w* = D *ᵥ g₀ - D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (X *ᵥ (D *ᵥ g₀))))` (eliminating `O(1/σ²)`
subtraction cancellation when `Σ ≪ X D Xᵀ`). -/
theorem woodbury_mode_cancellation_free {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (g0 : Fin p → ℝ) (q : Fin n → ℝ)
    (hM_unit : IsUnit (diagonal σ2 + X * diagonal d * Xᵀ).det)
    (hq : (X * diagonal d * Xᵀ) *ᵥ q = X *ᵥ (diagonal d *ᵥ g0)) :
    let D := diagonal d
    let S := diagonal σ2
    let M := S + X * D * Xᵀ
    let gPerp := g0 - Xᵀ *ᵥ q
    D *ᵥ gPerp + D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (S *ᵥ q))) =
      D *ᵥ g0 - D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (X *ᵥ (D *ᵥ g0)))) := by
  intro D S M gPerp
  have hGq : M⁻¹ *ᵥ (X *ᵥ (D *ᵥ g0)) = q - M⁻¹ *ᵥ (S *ᵥ q) := by
    have hMsplit : (X * D * Xᵀ) *ᵥ q = M *ᵥ q - S *ᵥ q := by
      dsimp only [M]
      rw [Matrix.add_mulVec]
      abel
    rw [← hq, hMsplit, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  dsimp only [gPerp]
  rw [hGq, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

/-! ## 3. Batched TRSM `V = L_M⁻¹ X` and `Y = L_M⁻¹` Trace & Gradient Identities -/

private lemma chol_inv_factor {n : ℕ}
    (M L : Matrix (Fin n) (Fin n) ℝ)
    (hM : M = L * Lᵀ) (hL_unit : IsUnit L.det) :
    M⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  have hLt_unit : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hL_unit
  have hmul : M * ((L⁻¹)ᵀ * L⁻¹) = 1 := by
    rw [hM, Matrix.transpose_nonsing_inv]
    calc
      (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = L * L⁻¹ := by rw [Matrix.mul_nonsing_inv Lᵀ hLt_unit, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hL_unit
  exact Matrix.inv_eq_right_inv hmul

/-- Single batched TRSM column norm identity: if `M = L Lᵀ` and `L V = X`, then
`‖V_{:,j}‖² = x_jᵀ M⁻¹ x_j` for every column `j`. -/
theorem trsm_col_norm_sq_eq_quad {n p : ℕ}
    (M L : Matrix (Fin n) (Fin n) ℝ) (X V : Matrix (Fin n) (Fin p) ℝ)
    (hM : M = L * Lᵀ) (hL_unit : IsUnit L.det) (hV : L * V = X) (j : Fin p) :
    (∑ i : Fin n, (V i j) ^ 2) =
      dotProduct (fun i => X i j) (M⁻¹ *ᵥ (fun i => X i j)) := by
  have hV_eq : V = L⁻¹ * X := by
    calc
      V = (L⁻¹ * L) * V := by rw [Matrix.nonsing_inv_mul L hL_unit, Matrix.one_mul]
      _ = L⁻¹ * (L * V) := by rw [Matrix.mul_assoc]
      _ = L⁻¹ * X := by rw [hV]
  have hcol : (fun i => V i j) = L⁻¹ *ᵥ (fun i => X i j) := by
    funext i
    rw [hV_eq, Matrix.mul_apply]
    rfl
  rw [chol_inv_factor M L hM hL_unit, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    ← hcol]
  simp only [dotProduct, sq]

/-- Inverse Cholesky column norm identity: if `M = L Lᵀ` and `L Y = 1`, then
`(M⁻¹)_{ii} = ∑_k Y_{k,i}²` (eliminating `O(N³)` `Yᵀ Y` multiplication). -/
theorem trsm_inv_col_norm_sq_eq_diag {n : ℕ}
    (M L Y : Matrix (Fin n) (Fin n) ℝ)
    (hM : M = L * Lᵀ) (hL_unit : IsUnit L.det) (hY : L * Y = 1) (i : Fin n) :
    (∑ k : Fin n, (Y k i) ^ 2) = M⁻¹ i i := by
  have hY_eq : Y = L⁻¹ := Matrix.inv_eq_right_inv hY |>.symm
  rw [chol_inv_factor M L hM hL_unit, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply, hY_eq, sq]

/-- Trace identity for prior-variance gradients using the batched TRSM `V = L_M⁻¹ X`:
`tr(M⁻¹ X diag(δd) Xᵀ) = ∑_j ‖V_{:,j}‖² δd_j`. -/
theorem trsm_trace_dD {n p : ℕ}
    (M L : Matrix (Fin n) (Fin n) ℝ) (X V : Matrix (Fin n) (Fin p) ℝ)
    (δd : Fin p → ℝ)
    (hM : M = L * Lᵀ) (hL_unit : IsUnit L.det) (hV : L * V = X) :
    Matrix.trace (M⁻¹ * (X * diagonal δd * Xᵀ)) =
      ∑ j : Fin p, (∑ i : Fin n, (V i j) ^ 2) * δd j := by
  have hV_eq : V = L⁻¹ * X := by
    calc
      V = (L⁻¹ * L) * V := by rw [Matrix.nonsing_inv_mul L hL_unit, Matrix.one_mul]
      _ = L⁻¹ * (L * V) := by rw [Matrix.mul_assoc]
      _ = L⁻¹ * X := by rw [hV]
  have hMinv : M⁻¹ = (L⁻¹)ᵀ * L⁻¹ := chol_inv_factor M L hM hL_unit
  calc
    Matrix.trace (M⁻¹ * (X * diagonal δd * Xᵀ))
        = Matrix.trace ((L⁻¹)ᵀ * (L⁻¹ * X * diagonal δd * Xᵀ)) := by
          rw [hMinv]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((L⁻¹ * X * diagonal δd * Xᵀ) * (L⁻¹)ᵀ) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (V * diagonal δd * Vᵀ) := by
          rw [hV_eq, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (diagonal δd * (Vᵀ * V)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm V, ← Matrix.mul_assoc]
    _ = ∑ j : Fin p, δd j * (Vᵀ * V) j j := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
    _ = ∑ j : Fin p, (∑ i : Fin n, (V i j) ^ 2) * δd j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_comm, Matrix.mul_apply]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.transpose_apply, sq]

/-- Trace identity for observation-variance gradients using `Y = L_M⁻¹`:
`tr(M⁻¹ diag(δσ)) = ∑_i ‖Y_{:,i}‖² δσ_i`. -/
theorem trsm_trace_dSigma {n : ℕ}
    (M L Y : Matrix (Fin n) (Fin n) ℝ) (δs : Fin n → ℝ)
    (hM : M = L * Lᵀ) (hL_unit : IsUnit L.det) (hY : L * Y = 1) :
    Matrix.trace (M⁻¹ * diagonal δs) =
      ∑ i : Fin n, (∑ k : Fin n, (Y k i) ^ 2) * δs i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [trsm_inv_col_norm_sq_eq_diag M L Y hM hL_unit hY i]
  · intro b _ hb; simp [hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Rank-1 matrix determinant lemma: `det(M + t · v vᵀ) = det(M) · (1 + t · vᵀ M⁻¹ v)`. -/
theorem rank_one_det_lemma {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ)
    (hM_unit : IsUnit M.det) :
    (M + t • Matrix.vecMulVec v v).det = M.det * (1 + t * dotProduct v (M⁻¹ *ᵥ v)) := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => t * (M⁻¹ *ᵥ v) i
  let W : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => v j
  have hfact : M + t • Matrix.vecMulVec v v = M * (1 + U * W) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    have hMU : (M * U) i 0 = t * v i := by
      change (∑ k, M i k * (t * (M⁻¹ *ᵥ v) k)) = t * v i
      have h1 : (∑ k, M i k * (t * (M⁻¹ *ᵥ v) k)) = t * (M *ᵥ (M⁻¹ *ᵥ v)) i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    rw [← Matrix.mul_assoc]
    change (t • Matrix.vecMulVec v v) i j = ((M * U) * W) i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, hMU]
    simp only [W, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have h1x1 : (1 + W * U).det = 1 + t * dotProduct v (M⁻¹ *ᵥ v) := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, W, U,
      Matrix.of_apply, dotProduct, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfact, Matrix.det_mul, Matrix.det_one_add_mul_comm, h1x1]

/-- Exact derivative `∂(log det P)/∂d_j = ‖V_{:,j}‖² - d_j⁻¹` used in
`WoodburyCollapsedTarget::eval_marginal`. -/
theorem hasDerivAt_woodbury_log_det_d {n p : ℕ}
    (M L : Matrix (Fin n) (Fin n) ℝ) (X V : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin p → ℝ) (j : Fin p)
    (hM : M = L * Lᵀ) (hL_tri : ∀ i k, i < k → L i k = 0)
    (hL_pos : ∀ i, 0 < L i i) (hV : L * V = X) (hdj : 0 < d j) :
    let xj : Fin n → ℝ := fun i => X i j
    let f : ℝ → ℝ := fun t =>
      Real.log ((M + t • Matrix.vecMulVec xj xj).det) - Real.log (d j + t)
    HasDerivAt f ((∑ i : Fin n, (V i j) ^ 2) - (d j)⁻¹) 0 := by
  intro xj f
  have hL_det_pos : 0 < L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_pos fun i _ => hL_pos i
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det_pos.ne'
  have hM_pos : 0 < M.det := (Cascade.Transforms.SchurCollapseV06.cholesky_det_sq M L hL_tri hL_pos hM).2
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pos.ne'
  set q : ℝ := dotProduct xj (M⁻¹ *ᵥ xj)
  have hq_eq : ∑ i : Fin n, (V i j) ^ 2 = q :=
    trsm_col_norm_sq_eq_quad M L X V hM hL_unit hV j
  have hfeq : f = fun t => Real.log (M.det * (1 + t * q)) - Real.log (d j + t) := by
    funext t
    dsimp only [f, q]
    rw [rank_one_det_lemma M xj t hM_unit]
  rw [hfeq, hq_eq]
  have h1 : HasDerivAt (fun t : ℝ => M.det * (1 + t * q)) (M.det * q) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * q) q 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const q |>.const_add 1
    simpa using hlin.const_mul M.det
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (M.det * (1 + t * q))) q 0 := by
    have hne : M.det * (1 + (0 : ℝ) * q) ≠ 0 := by
      simp [hM_pos.ne']
    have hd1 := h1.log hne
    have hsimp : M.det * q / (M.det * (1 + (0 : ℝ) * q)) = q := by
      rw [zero_mul, add_zero, mul_one, mul_div_cancel_left₀ _ hM_pos.ne']
    rw [hsimp] at hd1
    exact hd1
  have h2 : HasDerivAt (fun t : ℝ => d j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (d j)
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (d j + t)) (d j)⁻¹ 0 := by
    have hne : d j + (0 : ℝ) ≠ 0 := by simp [hdj.ne']
    simpa [one_div] using h2.log hne
  exact hlog1.sub hlog2

/-- Exact derivative `∂(log det P)/∂σ_i² = ‖Y_{:,i}‖² - (σ_i²)⁻¹` used in
`WoodburyCollapsedTarget::eval_marginal`. -/
theorem hasDerivAt_woodbury_log_det_sigma {n : ℕ}
    (M L Y : Matrix (Fin n) (Fin n) ℝ) (σ2 : Fin n → ℝ) (i : Fin n)
    (hM : M = L * Lᵀ) (hL_tri : ∀ r c, r < c → L r c = 0)
    (hL_pos : ∀ r, 0 < L r r) (hY : L * Y = 1) (hsi : 0 < σ2 i) :
    let ei : Fin n → ℝ := Pi.single i 1
    let f : ℝ → ℝ := fun t =>
      Real.log ((M + t • Matrix.vecMulVec ei ei).det) - Real.log (σ2 i + t)
    HasDerivAt f ((∑ k : Fin n, (Y k i) ^ 2) - (σ2 i)⁻¹) 0 := by
  intro ei f
  have hL_det_pos : 0 < L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_pos fun r _ => hL_pos r
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det_pos.ne'
  have hM_pos : 0 < M.det := (Cascade.Transforms.SchurCollapseV06.cholesky_det_sq M L hL_tri hL_pos hM).2
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pos.ne'
  have hquad_eq : dotProduct ei (M⁻¹ *ᵥ ei) = M⁻¹ i i := by
    simp [ei, dotProduct, mulVec, Pi.single_apply]
  have hY_eq : ∑ k : Fin n, (Y k i) ^ 2 = M⁻¹ i i :=
    trsm_inv_col_norm_sq_eq_diag M L Y hM hL_unit hY i
  have hfeq : f = fun t => Real.log (M.det * (1 + t * M⁻¹ i i)) - Real.log (σ2 i + t) := by
    funext t
    dsimp only [f]
    rw [rank_one_det_lemma M ei t hM_unit, hquad_eq]
  rw [hfeq, hY_eq]
  have h1 : HasDerivAt (fun t : ℝ => M.det * (1 + t * M⁻¹ i i)) (M.det * M⁻¹ i i) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t * M⁻¹ i i) (M⁻¹ i i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (M⁻¹ i i) |>.const_add 1
    simpa using hlin.const_mul M.det
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (M.det * (1 + t * M⁻¹ i i))) (M⁻¹ i i) 0 := by
    have hne : M.det * (1 + (0 : ℝ) * M⁻¹ i i) ≠ 0 := by
      simp [hM_pos.ne']
    have hd1 := h1.log hne
    have hsimp : M.det * M⁻¹ i i / (M.det * (1 + (0 : ℝ) * M⁻¹ i i)) = M⁻¹ i i := by
      rw [zero_mul, add_zero, mul_one, mul_div_cancel_left₀ _ hM_pos.ne']
    rw [hsimp] at hd1
    exact hd1
  have h2 : HasDerivAt (fun t : ℝ => σ2 i + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (σ2 i)
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (σ2 i + t)) (σ2 i)⁻¹ 0 := by
    have hne : σ2 i + (0 : ℝ) ≠ 0 := by simp [hsi.ne']
    simpa [one_div] using h2.log hne
  exact hlog1.sub hlog2

/-! ## 4. Matheron Conditional Gaussian Lift & Exact Joint Posterior -/

/-- Matheron / Bhattacharya conditional lift covariance identity:
for independent `ε_w ~ N(0, D)` and `ε_y ~ N(0, Σ)`, the linear map
`w - w* = (I - D Xᵀ M⁻¹ X) ε_w - D Xᵀ M⁻¹ ε_y` has exact covariance
`D - D Xᵀ M⁻¹ X D = P⁻¹`. -/
theorem matheron_lift_covariance {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (hd : ∀ j, d j ≠ 0) (hs : ∀ i, σ2 i ≠ 0)
    (hM_unit : IsUnit (diagonal σ2 + X * diagonal d * Xᵀ).det) :
    let D := diagonal d
    let S := diagonal σ2
    let M := S + X * D * Xᵀ
    let P := diagonal (fun j => (d j)⁻¹) + Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X
    let Aw := (1 : Matrix (Fin p) (Fin p) ℝ) - D * Xᵀ * M⁻¹ * X
    let Ay := -(D * Xᵀ * M⁻¹)
    Aw * D * Awᵀ + Ay * S * Ayᵀ = P⁻¹ := by
  intro D S M P Aw Ay
  have hMsym : Mᵀ = M := by
    dsimp only [M, S, D]
    simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMsym]
  have hAwT : Awᵀ = 1 - Xᵀ * M⁻¹ * X * D := by
    dsimp only [Aw, D]
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hMinv_sym, Matrix.mul_assoc]
  have hAyT : Ayᵀ = -(M⁻¹ * X * D) := by
    dsimp only [Ay, D]
    simp [Matrix.transpose_mul, hMinv_sym, Matrix.mul_assoc]
  have hPinv : P⁻¹ = D - D * Xᵀ * M⁻¹ * X * D :=
    (woodbury_precision_inverse X d σ2 hd hs hM_unit).2
  rw [hPinv, hAwT, hAyT]
  dsimp only [Aw, Ay]
  have hcross :
      (D * Xᵀ * M⁻¹ * X) * D * (Xᵀ * M⁻¹ * X * D) +
        (D * Xᵀ * M⁻¹) * S * (M⁻¹ * X * D) =
      D * Xᵀ * M⁻¹ * X * D := by
    have hfactor :
        (D * Xᵀ * M⁻¹ * X) * D * (Xᵀ * M⁻¹ * X * D) +
          (D * Xᵀ * M⁻¹) * S * (M⁻¹ * X * D) =
        D * Xᵀ * M⁻¹ * (X * D * Xᵀ + S) * M⁻¹ * X * D := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hfactor, show X * D * Xᵀ + S = M by dsimp only [M]; abel,
      Matrix.mul_assoc (D * Xᵀ) M⁻¹ M, Matrix.nonsing_inv_mul M hM_unit, Matrix.mul_one]
  calc
    (1 - D * Xᵀ * M⁻¹ * X) * D * (1 - Xᵀ * M⁻¹ * X * D) +
        (-(D * Xᵀ * M⁻¹)) * S * (-(M⁻¹ * X * D))
        = (D - D * Xᵀ * M⁻¹ * X * D - D * Xᵀ * M⁻¹ * X * D +
            (D * Xᵀ * M⁻¹ * X) * D * (Xᵀ * M⁻¹ * X * D)) +
          (D * Xᵀ * M⁻¹) * S * (M⁻¹ * X * D) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
            abel
    _ = D - D * Xᵀ * M⁻¹ * X * D - D * Xᵀ * M⁻¹ * X * D +
          ((D * Xᵀ * M⁻¹ * X) * D * (Xᵀ * M⁻¹ * X * D) +
            (D * Xᵀ * M⁻¹) * S * (M⁻¹ * X * D)) := by abel
    _ = D - D * Xᵀ * M⁻¹ * X * D := by rw [hcross]; abel

/-- Exact joint posterior factorization and normalization for Woodbury collapse:
given `P = D⁻¹ + Xᵀ Σ⁻¹ X = L_P L_Pᵀ` and `M = Σ + X D Xᵀ = L_M L_Mᵀ`, the
Woodbury marginal log-density evaluated at the mode `w*` equals the exact
marginal integral `∫_w exp(q(w)) dw`, and multiplying by the normalized
conditional Gaussian `N(w*, P⁻¹)` recovers the exact joint density pointwise. -/
theorem woodbury_joint_posterior_exact {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) (σ2 : Fin n → ℝ)
    (c0 : ℝ) (g0 : Fin p → ℝ)
    (L_P : Matrix (Fin p) (Fin p) ℝ) (L_M : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ j, 0 < d j) (hs : ∀ i, 0 < σ2 i)
    (hLP_tri : ∀ i j, i < j → L_P i j = 0) (hLP_pos : ∀ i, 0 < L_P i i)
    (hLM_tri : ∀ i j, i < j → L_M i j = 0) (hLM_pos : ∀ i, 0 < L_M i i)
    (hP_chol : diagonal (fun j => (d j)⁻¹) + Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X = L_P * L_Pᵀ)
    (hM_chol : diagonal σ2 + X * diagonal d * Xᵀ = L_M * L_Mᵀ) :
    let D := diagonal d
    let P := diagonal (fun j => (d j)⁻¹) + Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X
    let M := diagonal σ2 + X * D * Xᵀ
    let wStar := D *ᵥ g0 - D *ᵥ (Xᵀ *ᵥ (M⁻¹ *ᵥ (X *ᵥ (D *ᵥ g0))))
    let q : CascadeVNext.Schur.Quadratic p := ⟨P, g0, c0⟩
    let logDetP := 2 * (∑ i, Real.log (L_M i i)) - (∑ i, Real.log (σ2 i)) - (∑ j, Real.log (d j))
    let lpMarg := q.eval wStar + (p : ℝ) * halfLn2Pi - (1 / 2 : ℝ) * logDetP
    (∫ w : Fin p → ℝ, Real.exp (q.eval w)) = Real.exp lpMarg ∧
      (∀ w : Fin p → ℝ,
        Real.exp lpMarg * Real.exp (CascadeVNext.Schur.condLogDensity L_P wStar w) =
          Real.exp (q.eval w)) ∧
      (∫ w : Fin p → ℝ, Real.exp (CascadeVNext.Schur.condLogDensity L_P wStar w)) = 1 := by
  intro D P M wStar q logDetP lpMarg
  have hM_pos : 0 < M.det :=
    (Cascade.Transforms.SchurCollapseV06.cholesky_det_sq M L_M hLM_tri hLM_pos hM_chol).2
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pos.ne'
  have hPw : P *ᵥ wStar = g0 :=
    woodbury_mode_solves_normal_eq X d σ2 g0 (fun j => (hd j).ne') (fun i => (hs i).ne') hM_unit
  let yv : Fin p → ℝ := L_Pᵀ *ᵥ wStar
  have hy : L_P *ᵥ yv = g0 := by
    dsimp only [yv]
    rw [Matrix.mulVec_mulVec, ← hP_chol, hPw]
  have hLP : CascadeVNext.Schur.IsCholesky L_P q.P := ⟨hLP_tri, hLP_pos, hP_chol⟩
  have hlogP_M : Real.log P.det = logDetP :=
    (woodbury_log_det_cholesky X d σ2 L_M hd hs hLM_tri hLM_pos hM_chol).2
  have hlogP_LP : Real.log P.det = 2 * ∑ j, Real.log (L_P j j) :=
    Cascade.Transforms.SchurCollapseV06.cholesky_log_det P L_P hLP_tri hLP_pos hP_chol
  have hlp_eq : lpMarg = CascadeVNext.Schur.marginalLogDensity q.c yv L_P := by
    dsimp only [lpMarg, CascadeVNext.Schur.marginalLogDensity, CascadeVNext.Schur.Quadratic.eval, q]
    have hquad_mode : dotProduct wStar (P *ᵥ wStar) = ∑ j, (yv j) ^ 2 := by
      dsimp only [P]
      rw [hP_chol, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [yv, dotProduct, sq]
    have hlin_mode : dotProduct g0 wStar = ∑ j, (yv j) ^ 2 := by
      rw [← hPw, dotProduct_comm, hquad_mode]
    rw [hlin_mode, hquad_mode, ← hlogP_M, hlogP_LP]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hlp_eq]
    exact CascadeVNext.SchurHoisting.gaussian_marginal p q L_P yv hLP hy
  · intro w
    rw [hlp_eq]
    have hc := CascadeVNext.SchurHoisting.gaussian_conditional_density p q L_P yv wStar hLP hy rfl w
    have hpos : 0 < Real.exp (CascadeVNext.Schur.marginalLogDensity q.c yv L_P) := Real.exp_pos _
    rw [← hc, mul_div_cancel₀ _ hpos.ne']
  · exact CascadeVNext.SchurHoisting.gaussian_conditional_normalized p L_P wStar hLP_tri hLP_pos

end Cascade.Transforms.WoodburyExpressionCollapse
