import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-0 Exact `GaussianMarginal` Pre-Hoisted Fast Paths

Formal algebraic and calculus foundations for the three exact pre-hoisted fast paths in
`numenomics-ir/src/planner/gaussian.rs` and Stage-0 exact Gaussian collapse in `v06`:

1. **Spectral 2-Group Fast Path** (`P = τ_y G + τ_w I`, `G = Q diag(λ) Qᵀ`, `Qᵀ Q = I`):
   - Orthogonal diagonalization `Qᵀ P Q = diag(τ_y λ_k + τ_w)`.
   - Exact determinant `det P = ∏_k (τ_y λ_k + τ_w)` and `log det P = ∑_k log(τ_y λ_k + τ_w)`.
   - Exact inverse `P⁻¹ = Q diag((τ_y λ_k + τ_w)⁻¹) Qᵀ` and quadratic form
     `bᵀ P⁻¹ b = ∑_k (Qᵀ b)_k² / (τ_y λ_k + τ_w)`.
   - Exact analytic partial derivatives of `½ bᵀ P⁻¹ b - ½ log det P` with respect to `τ_y`
     and `τ_w`, both for fixed `b` and for scaled linear term `b = τ_y b_0`.
   - Exact spectral back-sampling mean `P⁻¹ b` and covariance `P⁻¹` from `z ~ N(0, I)`.

2. **Block-Arrowhead Schur Complement** (`P = [[P_B, C], [Cᵀ, P_H]]`, `P_B = diag(P_1, ..., P_J)`):
   - Exact Schur complement `S = P_H - ∑_j C_jᵀ P_j⁻¹ C_j`.
   - Exact determinant `det P = (∏_j det P_j) * det S` and `log det P`.
   - Exact inverse block formula and quadratic form
     `bᵀ P⁻¹ b = ∑_j b_jᵀ P_j⁻¹ b_j + rᵀ S⁻¹ r` with `r = b_H - ∑_j C_jᵀ P_j⁻¹ b_j`.
   - Exact joint mean and covariance of hierarchical block back-sampling
     `w_H ~ N(S⁻¹ r, S⁻¹)`, `w_j | w_H ~ N(P_j⁻¹ (b_j - C_j w_H), P_j⁻¹)`.

3. **Pre-Hoisted Multi-Group Diagonal-Inverse Trace Identity** (`P = τ_y G_y + D_prior`):
   - `tr(P⁻¹ (τ_y G_y)) = d - tr(P⁻¹ D_prior)` and diagonal specialization
     `tr(P⁻¹ G_y) = (d - ∑_i (P⁻¹)_{ii} D_i) / τ_y`, requiring only `diag(P⁻¹)`.
   - General multi-group trace identity `tr(P⁻¹ G_0) = (d - ∑_g τ_g tr(P⁻¹ G_g)) / τ_0`.
   - Exact quadratic-form gradient `∂/∂τ_y [½ (τ_y b_0)ᵀ P⁻¹ (τ_y b_0)] = b_0ᵀ μ - ½ μᵀ G_y μ`
     where `P μ = τ_y b_0`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.Stage0GaussianFastPaths

/-! ## Shared linear-algebra helpers -/

private lemma symm_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  calc
    dotProduct u (A *ᵥ v) = dotProduct (u ᵥ* A) v := dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ *ᵥ u) v := by rw [← mulVec_transpose]
    _ = dotProduct (A *ᵥ u) v := by rw [hA]
    _ = dotProduct v (A *ᵥ u) := dotProduct_comm _ _

private lemma orthogonal_det_sq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) : Q.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hQ
  rw [det_mul, det_transpose, det_one] at h
  linarith [sq Q.det]

private lemma orthogonal_mul_transpose {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have hsq := orthogonal_det_sq hQ
    rw [h0] at hsq
    norm_num at hsq
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ
  rw [← hinv, Matrix.mul_nonsing_inv Q hdet]

private lemma diagonal_mul_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) : diagonal a * diagonal b = diagonal (fun i => a i * b i) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.mul_apply, diagonal, h]

private lemma dotProduct_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v w : ι → ℝ) : dotProduct u (diagonal w *ᵥ v) = ∑ i, u i * w i * v i := by
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t => ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t
      exact Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ## 1. Spectral 2-Group Fast Path (`P = τ_y G + τ_w I`) -/

/-- Precision matrix `P = τ_y G + τ_w I` of the 2-group spectral model. -/
def spectralPrecision {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (τy τw : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  τy • G + τw • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Spectral eigenvalues `d_k = τ_y λ_k + τ_w`. -/
def spectralDiag {d : ℕ} (lam : Fin d → ℝ) (τy τw : ℝ) (k : Fin d) : ℝ :=
  τy * lam k + τw

/-- Orthogonal diagonalization: when `G = Q diag(λ) Qᵀ` and `Qᵀ Q = I`,
`Qᵀ P Q = diag(τ_y λ_k + τ_w)`. -/
theorem spectral_conjugate_diag {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ)
    (hQ : Qᵀ * Q = 1) :
    Qᵀ * spectralPrecision (Q * diagonal lam * Qᵀ) τy τw * Q =
      diagonal (spectralDiag lam τy τw) := by
  unfold spectralPrecision spectralDiag
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
  have h1 : Qᵀ * (Q * diagonal lam * Qᵀ) * Q = diagonal lam := by
    calc
      Qᵀ * (Q * diagonal lam * Qᵀ) * Q
          = (Qᵀ * Q) * diagonal lam * (Qᵀ * Q) := by simp [Matrix.mul_assoc]
      _ = diagonal lam := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  rw [h1]
  ext i j
  by_cases h : i = j <;> simp [diagonal, h]

/-- Spectral factorization of `P` itself: `P = Q diag(τ_y λ_k + τ_w) Qᵀ`. -/
theorem spectral_precision_eq {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ)
    (hQ : Qᵀ * Q = 1) :
    spectralPrecision (Q * diagonal lam * Qᵀ) τy τw =
      Q * diagonal (spectralDiag lam τy τw) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := orthogonal_mul_transpose hQ
  have hconj := spectral_conjugate_diag Q lam τy τw hQ
  calc
    spectralPrecision (Q * diagonal lam * Qᵀ) τy τw
        = (Q * Qᵀ) * spectralPrecision (Q * diagonal lam * Qᵀ) τy τw * (Q * Qᵀ) := by
          rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * spectralPrecision (Q * diagonal lam * Qᵀ) τy τw * Q) * Qᵀ := by
          simp [Matrix.mul_assoc]
    _ = Q * diagonal (spectralDiag lam τy τw) * Qᵀ := by rw [hconj]

/-- Exact determinant `det P = ∏_k (τ_y λ_k + τ_w)`. -/
theorem spectral_det {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ)
    (hQ : Qᵀ * Q = 1) :
    (spectralPrecision (Q * diagonal lam * Qᵀ) τy τw).det =
      ∏ k, spectralDiag lam τy τw k := by
  rw [spectral_precision_eq Q lam τy τw hQ, det_mul, det_mul, det_transpose, det_diagonal]
  have hQdet : Q.det ^ 2 = 1 := orthogonal_det_sq hQ
  calc
    Q.det * (∏ k, spectralDiag lam τy τw k) * Q.det
        = Q.det ^ 2 * ∏ k, spectralDiag lam τy τw k := by ring
    _ = ∏ k, spectralDiag lam τy τw k := by rw [hQdet, one_mul]

/-- Exact log-determinant `log det P = ∑_k log(τ_y λ_k + τ_w)` when every eigenvalue
`d_k = τ_y λ_k + τ_w > 0`. -/
theorem spectral_log_det {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ)
    (hQ : Qᵀ * Q = 1) (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    Real.log (spectralPrecision (Q * diagonal lam * Qᵀ) τy τw).det =
      ∑ k, Real.log (spectralDiag lam τy τw k) := by
  rw [spectral_det Q lam τy τw hQ, Real.log_prod fun k _ => (hpos k).ne']

/-- Exact inverse `P⁻¹ = Q diag(d_k⁻¹) Qᵀ`. -/
theorem spectral_inv {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ)
    (hQ : Qᵀ * Q = 1) (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    (spectralPrecision (Q * diagonal lam * Qᵀ) τy τw)⁻¹ =
      Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ := by
  set P := spectralPrecision (Q * diagonal lam * Qᵀ) τy τw
  set Pinv := Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ
  have hmul : P * Pinv = 1 := by
    rw [show P = Q * diagonal (spectralDiag lam τy τw) * Qᵀ from
      spectral_precision_eq Q lam τy τw hQ]
    calc
      Q * diagonal (spectralDiag lam τy τw) * Qᵀ *
          (Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ)
          = Q * (diagonal (spectralDiag lam τy τw) * (Qᵀ * Q) *
              diagonal (fun k => (spectralDiag lam τy τw k)⁻¹)) * Qᵀ := by
            simp [Matrix.mul_assoc]
      _ = Q * (diagonal (spectralDiag lam τy τw) *
              diagonal (fun k => (spectralDiag lam τy τw k)⁻¹)) * Qᵀ := by
            rw [hQ, Matrix.mul_one]
      _ = Q * (1 : Matrix (Fin d) (Fin d) ℝ) * Qᵀ := by
            rw [diagonal_mul_diagonal_eq]
            have h1 : (fun k => spectralDiag lam τy τw k * (spectralDiag lam τy τw k)⁻¹) =
                fun _ => (1 : ℝ) := by
              funext k
              exact mul_inv_cancel₀ (hpos k).ne'
            rw [h1, diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, orthogonal_mul_transpose hQ]
  exact Matrix.inv_eq_right_inv hmul

/-- Exact quadratic form `bᵀ P⁻¹ b = ∑_k (Qᵀ b)_k² / (τ_y λ_k + τ_w)`. -/
theorem spectral_quad_form {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ) (b : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    dotProduct b ((spectralPrecision (Q * diagonal lam * Qᵀ) τy τw)⁻¹ *ᵥ b) =
      ∑ k, ((Qᵀ *ᵥ b) k) ^ 2 / spectralDiag lam τy τw k := by
  rw [spectral_inv Q lam τy τw hQ hpos]
  set bt := Qᵀ *ᵥ b
  calc
    dotProduct b ((Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ) *ᵥ b)
        = dotProduct b (Q *ᵥ (diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) *ᵥ bt)) := by
          simp [bt, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = dotProduct (Qᵀ *ᵥ b) (diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) *ᵥ bt) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ k, bt k * (spectralDiag lam τy τw k)⁻¹ * bt k :=
          dotProduct_diagonal_mulVec bt bt _
    _ = ∑ k, (bt k) ^ 2 / spectralDiag lam τy τw k := by
          apply Finset.sum_congr rfl
          intro k _
          ring

/-- Spectral half-quadratic-minus-half-log-det objective `½ bᵀ P⁻¹ b - ½ log det P`
evaluated in spectral coordinates `bt = Qᵀ b`. -/
def spectralObjective {d : ℕ} (lam bt : Fin d → ℝ) (τy τw : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k, (bt k) ^ 2 / spectralDiag lam τy τw k) -
    (1 / 2 : ℝ) * (∑ k, Real.log (spectralDiag lam τy τw k))

/-- Spectral objective for scaled linear term `b = τ_y b_0` (`b0t = Qᵀ b_0`). -/
def spectralScaledObjective {d : ℕ} (lam b0t : Fin d → ℝ) (τy τw : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ k, (τy * b0t k) ^ 2 / spectralDiag lam τy τw k) -
    (1 / 2 : ℝ) * (∑ k, Real.log (spectralDiag lam τy τw k))

/-- Exact partial derivative `∂/∂τ_y [½ bᵀ P⁻¹ b - ½ log det P]` for fixed `b`:
`-½ ∑_k λ_k (Qᵀ b)_k² / d_k² - ½ ∑_k λ_k / d_k`. -/
theorem spectral_deriv_tau_y {d : ℕ}
    (lam bt : Fin d → ℝ) (τy τw : ℝ)
    (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    HasDerivAt (fun t => spectralObjective lam bt t τw)
      (-(1 / 2 : ℝ) * (∑ k, lam k * (bt k) ^ 2 / (spectralDiag lam τy τw k) ^ 2) -
        (1 / 2 : ℝ) * (∑ k, lam k / spectralDiag lam τy τw k)) τy := by
  unfold spectralObjective
  have hterm_q : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => (bt k) ^ 2 / spectralDiag lam t τw k)
        (-(lam k * (bt k) ^ 2 / (spectralDiag lam τy τw k) ^ 2)) τy := by
    intro k _
    have hdk : HasDerivAt (fun t => spectralDiag lam t τw k) (lam k) τy := by
      unfold spectralDiag
      simpa using ((hasDerivAt_id τy).mul_const (lam k)).add_const τw
    have hinv := (hasDerivAt_const τy ((bt k) ^ 2)).div hdk (hpos k).ne'
    convert hinv using 1
    field_simp [(hpos k).ne']
    ring
  have hterm_l : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => Real.log (spectralDiag lam t τw k))
        (lam k / spectralDiag lam τy τw k) τy := by
    intro k _
    have hdk : HasDerivAt (fun t => spectralDiag lam t τw k) (lam k) τy := by
      unfold spectralDiag
      simpa using ((hasDerivAt_id τy).mul_const (lam k)).add_const τw
    exact hdk.log (hpos k).ne'
  have hq := (HasDerivAt.fun_sum hterm_q).const_mul (1 / 2 : ℝ)
  have hl := (HasDerivAt.fun_sum hterm_l).const_mul (1 / 2 : ℝ)
  have hsub := hq.sub hl
  convert hsub using 1
  rw [Finset.sum_neg_distrib]
  ring

/-- Exact partial derivative `∂/∂τ_y [½ (τ_y b_0)ᵀ P⁻¹ (τ_y b_0) - ½ log det P]` including
the linear-term contribution `b = τ_y b_0`:
`∑_k τ_y (Qᵀ b_0)_k² / d_k - ½ ∑_k λ_k (τ_y (Qᵀ b_0)_k)² / d_k² - ½ ∑_k λ_k / d_k`. -/
theorem spectral_scaled_deriv_tau_y {d : ℕ}
    (lam b0t : Fin d → ℝ) (τy τw : ℝ)
    (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    HasDerivAt (fun t => spectralScaledObjective lam b0t t τw)
      ((∑ k, τy * (b0t k) ^ 2 / spectralDiag lam τy τw k) -
        (1 / 2 : ℝ) * (∑ k, lam k * (τy * b0t k) ^ 2 / (spectralDiag lam τy τw k) ^ 2) -
        (1 / 2 : ℝ) * (∑ k, lam k / spectralDiag lam τy τw k)) τy := by
  unfold spectralScaledObjective
  have hterm_q : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => (t * b0t k) ^ 2 / spectralDiag lam t τw k)
        (2 * τy * (b0t k) ^ 2 / spectralDiag lam τy τw k -
          lam k * (τy * b0t k) ^ 2 / (spectralDiag lam τy τw k) ^ 2) τy := by
    intro k _
    have hnum : HasDerivAt (fun t => (t * b0t k) ^ 2) (2 * τy * (b0t k) ^ 2) τy := by
      have hlin : HasDerivAt (fun t => t * b0t k) (b0t k) τy := by
        simpa using (hasDerivAt_id τy).mul_const (b0t k)
      convert hlin.pow 2 using 1
      ring
    have hdk : HasDerivAt (fun t => spectralDiag lam t τw k) (lam k) τy := by
      unfold spectralDiag
      simpa using ((hasDerivAt_id τy).mul_const (lam k)).add_const τw
    convert hnum.div hdk (hpos k).ne' using 1
    field_simp [(hpos k).ne']
  have hterm_l : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => Real.log (spectralDiag lam t τw k))
        (lam k / spectralDiag lam τy τw k) τy := by
    intro k _
    have hdk : HasDerivAt (fun t => spectralDiag lam t τw k) (lam k) τy := by
      unfold spectralDiag
      simpa using ((hasDerivAt_id τy).mul_const (lam k)).add_const τw
    exact hdk.log (hpos k).ne'
  have hq := (HasDerivAt.fun_sum hterm_q).const_mul (1 / 2 : ℝ)
  have hl := (HasDerivAt.fun_sum hterm_l).const_mul (1 / 2 : ℝ)
  have hsub := hq.sub hl
  convert hsub using 1
  rw [Finset.sum_sub_distrib, mul_sub]
  have hhalf : (1 / 2 : ℝ) * ∑ k, 2 * τy * (b0t k) ^ 2 / spectralDiag lam τy τw k =
      ∑ k, τy * (b0t k) ^ 2 / spectralDiag lam τy τw k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  linarith

/-- Exact partial derivative `∂/∂τ_w [½ bᵀ P⁻¹ b - ½ log det P]`:
`-½ ∑_k (Qᵀ b)_k² / d_k² - ½ ∑_k 1 / d_k`. -/
theorem spectral_deriv_tau_w {d : ℕ}
    (lam bt : Fin d → ℝ) (τy τw : ℝ)
    (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    HasDerivAt (fun t => spectralObjective lam bt τy t)
      (-(1 / 2 : ℝ) * (∑ k, (bt k) ^ 2 / (spectralDiag lam τy τw k) ^ 2) -
        (1 / 2 : ℝ) * (∑ k, 1 / spectralDiag lam τy τw k)) τw := by
  unfold spectralObjective
  have hterm_q : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => (bt k) ^ 2 / spectralDiag lam τy t k)
        (-((bt k) ^ 2 / (spectralDiag lam τy τw k) ^ 2)) τw := by
    intro k _
    have hdk : HasDerivAt (fun t => spectralDiag lam τy t k) 1 τw := by
      unfold spectralDiag
      simpa using (hasDerivAt_id τw).const_add (τy * lam k)
    convert (hasDerivAt_const τw ((bt k) ^ 2)).div hdk (hpos k).ne' using 1
    field_simp [(hpos k).ne']
    ring
  have hterm_l : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t => Real.log (spectralDiag lam τy t k))
        (1 / spectralDiag lam τy τw k) τw := by
    intro k _
    have hdk : HasDerivAt (fun t => spectralDiag lam τy t k) 1 τw := by
      unfold spectralDiag
      simpa using (hasDerivAt_id τw).const_add (τy * lam k)
    exact hdk.log (hpos k).ne'
  have hq := (HasDerivAt.fun_sum hterm_q).const_mul (1 / 2 : ℝ)
  have hl := (HasDerivAt.fun_sum hterm_l).const_mul (1 / 2 : ℝ)
  have hsub := hq.sub hl
  convert hsub using 1
  rw [Finset.sum_neg_distrib]
  ring

/-- Spectral back-sampling affine transform `w(z) = Q diag(d_k^{-1/2}) z + Q diag(d_k^{-1}) Qᵀ b`:
its shift equals `P⁻¹ b` and its covariance factor `A = Q diag(d_k^{-1/2})` satisfies
`A Aᵀ = P⁻¹` (so `z ~ N(0, I)` yields `w ~ N(P⁻¹ b, P⁻¹)`). -/
theorem spectral_backsample_moments {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (τy τw : ℝ) (b : Fin d → ℝ)
    (hQ : Qᵀ * Q = 1) (hpos : ∀ k, 0 < spectralDiag lam τy τw k) :
    let P := spectralPrecision (Q * diagonal lam * Qᵀ) τy τw
    let A := Q * diagonal (fun k => (Real.sqrt (spectralDiag lam τy τw k))⁻¹)
    let μ := Q *ᵥ (diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) *ᵥ (Qᵀ *ᵥ b))
    μ = P⁻¹ *ᵥ b ∧ A * Aᵀ = P⁻¹ := by
  intro P A μ
  have hPinv : P⁻¹ = Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ :=
    spectral_inv Q lam τy τw hQ hpos
  refine ⟨?_, ?_⟩
  · simp [μ, hPinv, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  · rw [hPinv]
    calc
      A * Aᵀ = Q * (diagonal (fun k => (Real.sqrt (spectralDiag lam τy τw k))⁻¹) *
          diagonal (fun k => (Real.sqrt (spectralDiag lam τy τw k))⁻¹)) * Qᵀ := by
        dsimp only [A]
        rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
          ← Matrix.mul_assoc]
      _ = Q * diagonal (fun k => (spectralDiag lam τy τw k)⁻¹) * Qᵀ := by
        rw [diagonal_mul_diagonal_eq]
        have hsq : (fun k => (Real.sqrt (spectralDiag lam τy τw k))⁻¹ *
            (Real.sqrt (spectralDiag lam τy τw k))⁻¹) =
            fun k => (spectralDiag lam τy τw k)⁻¹ := by
          funext k
          rw [← mul_inv, Real.mul_self_sqrt (hpos k).le]
        rw [hsq]

/-! ## 2. Block-Arrowhead Schur Complement (`P = [[diag(P_j), C], [Cᵀ, P_H]]`) -/

/-- Block-diagonal matrix `P_B = diag(P_1, ..., P_J)` on `Fin J × Fin b`. -/
def blockDiagPrec {J b : ℕ} (P : Fin J → Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin J × Fin b) (Fin J × Fin b) ℝ :=
  Matrix.of fun ⟨j1, r⟩ ⟨j2, c⟩ => if j1 = j2 then P j1 r c else 0

/-- Block coupling matrix `C` stacking `C_j : Matrix (Fin b) (Fin H) ℝ` across `j : Fin J`. -/
def blockCoupling {J b H : ℕ} (C : Fin J → Matrix (Fin b) (Fin H) ℝ) :
    Matrix (Fin J × Fin b) (Fin H) ℝ :=
  Matrix.of fun ⟨j, r⟩ h => C j r h

/-- Full block-arrowhead precision matrix `P = [[P_B, C], [Cᵀ, P_H]]`. -/
def arrowheadPrec {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ) :
    Matrix ((Fin J × Fin b) ⊕ Fin H) ((Fin J × Fin b) ⊕ Fin H) ℝ :=
  Matrix.fromBlocks (blockDiagPrec P) (blockCoupling C) (blockCoupling C)ᵀ PH

/-- Hub Schur complement `S = P_H - ∑_j C_jᵀ P_j⁻¹ C_j`. -/
def arrowheadSchur {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  PH - ∑ j, (C j)ᵀ * (P j)⁻¹ * C j

/-- Reduced hub RHS `r = b_H - ∑_j C_jᵀ P_j⁻¹ b_j`. -/
def arrowheadReducedRhs {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (bB : Fin J → Fin b → ℝ)
    (bH : Fin H → ℝ) : Fin H → ℝ :=
  bH - ∑ j, (C j)ᵀ *ᵥ ((P j)⁻¹ *ᵥ bB j)

private lemma blockDiagPrec_transpose {J b : ℕ}
    (A : Fin J → Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagPrec A)ᵀ = blockDiagPrec (fun j => (A j)ᵀ) := by
  ext ⟨j1, r⟩ ⟨j2, c⟩
  by_cases h : j1 = j2
  · subst h; simp [blockDiagPrec]
  · simp [blockDiagPrec, h, Ne.symm h]

private lemma blockDiagPrec_mul {J b : ℕ}
    (A B : Fin J → Matrix (Fin b) (Fin b) ℝ) :
    blockDiagPrec A * blockDiagPrec B = blockDiagPrec (fun j => A j * B j) := by
  ext ⟨j1, r⟩ ⟨j2, c⟩
  simp only [Matrix.mul_apply, blockDiagPrec, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h12 : j1 = j2
  · subst h12
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j1]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ j1) h
  · simp only [h12, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    by_cases hk1 : j1 = k
    · subst hk1; simp [h12]
    · simp [hk1]

private lemma blockDiagPrec_one {J b : ℕ} :
    blockDiagPrec (fun _ : Fin J => (1 : Matrix (Fin b) (Fin b) ℝ)) = 1 := by
  ext ⟨j1, r⟩ ⟨j2, c⟩
  by_cases hj : j1 = j2 <;> by_cases hr : r = c <;>
    simp [blockDiagPrec, Matrix.one_apply, hj, hr]

private lemma blockDiagPrec_inv {J b : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (hP : ∀ j, IsUnit (P j).det) :
    (blockDiagPrec P)⁻¹ = blockDiagPrec (fun j => (P j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [blockDiagPrec_mul]
  have h1 : (fun j => P j * (P j)⁻¹) = fun _ => (1 : Matrix (Fin b) (Fin b) ℝ) := by
    funext j
    exact Matrix.mul_nonsing_inv (P j) (hP j)
  rw [h1, blockDiagPrec_one]

private lemma blockDiagPrec_det {J b : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ) :
    (blockDiagPrec P).det = ∏ j, (P j).det := by
  let e : Fin J × Fin b ≃ Fin b × Fin J := Equiv.prodComm (Fin J) (Fin b)
  have hsub : blockDiagPrec P = (Matrix.blockDiagonal P).submatrix e e := by
    ext ⟨j1, r⟩ ⟨j2, c⟩
    by_cases h : j1 = j2
    · subst h; simp [blockDiagPrec, Matrix.blockDiagonal, e]
    · simp [blockDiagPrec, Matrix.blockDiagonal, e, h]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

private lemma blockDiagPrec_det_isUnit {J b : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (hP : ∀ j, IsUnit (P j).det) :
    IsUnit (blockDiagPrec P).det := by
  rw [blockDiagPrec_det]
  exact isUnit_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun j _ => isUnit_iff_ne_zero.mp (hP j))

private lemma blockDiagPrec_mul_blockCoupling {J b H : ℕ}
    (A : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ) :
    blockDiagPrec A * blockCoupling C = blockCoupling (fun j => A j * C j) := by
  ext ⟨j, r⟩ h
  simp only [Matrix.mul_apply, blockDiagPrec, blockCoupling, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma blockCoupling_transpose_mul_blockCoupling {J b H : ℕ}
    (C D : Fin J → Matrix (Fin b) (Fin H) ℝ) :
    (blockCoupling C)ᵀ * blockCoupling D = ∑ j, (C j)ᵀ * D j := by
  ext h1 h2
  simp only [Matrix.mul_apply, blockCoupling, transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]

private lemma blockDiagPrec_mulVec {J b : ℕ}
    (A : Fin J → Matrix (Fin b) (Fin b) ℝ) (v : Fin J → Fin b → ℝ) :
    blockDiagPrec A *ᵥ Function.uncurry v = Function.uncurry (fun j => A j *ᵥ v j) := by
  ext ⟨j, r⟩
  simp only [mulVec, dotProduct, blockDiagPrec, Matrix.of_apply, Function.uncurry,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma blockCoupling_transpose_mulVec {J b H : ℕ}
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ) (v : Fin J → Fin b → ℝ) :
    (blockCoupling C)ᵀ *ᵥ Function.uncurry v = ∑ j, (C j)ᵀ *ᵥ v j := by
  ext h
  simp only [mulVec, dotProduct, blockCoupling, transpose_apply, Matrix.of_apply,
    Function.uncurry, Fintype.sum_prod_type, Finset.sum_apply]

private lemma arrowhead_schur_eq_matrix {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ)
    (hP : ∀ j, IsUnit (P j).det) :
    arrowheadSchur P C PH =
      PH - (blockCoupling C)ᵀ * (blockDiagPrec P)⁻¹ * blockCoupling C := by
  unfold arrowheadSchur
  rw [blockDiagPrec_inv P hP, Matrix.mul_assoc, blockDiagPrec_mul_blockCoupling,
    blockCoupling_transpose_mul_blockCoupling]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc]

/-- Exact block-arrowhead determinant:
`det P = (∏_j det P_j) * det(P_H - ∑_j C_jᵀ P_j⁻¹ C_j)`. -/
theorem arrowhead_det {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ)
    (hP : ∀ j, IsUnit (P j).det) :
    (arrowheadPrec P C PH).det = (∏ j, (P j).det) * (arrowheadSchur P C PH).det := by
  set PB := blockDiagPrec P
  set Cmat := blockCoupling C
  set S := arrowheadSchur P C PH
  have hPB_unit : IsUnit PB.det := blockDiagPrec_det_isUnit P hP
  have hPB_mul : PB⁻¹ * PB = 1 := Matrix.nonsing_inv_mul PB hPB_unit
  have hS_eq : S = PH - Cmatᵀ * PB⁻¹ * Cmat := arrowhead_schur_eq_matrix P C PH hP
  have hfactor : arrowheadPrec P C PH =
      Matrix.fromBlocks (1 : Matrix (Fin J × Fin b) (Fin J × Fin b) ℝ) 0 (Cmatᵀ * PB⁻¹)
        (1 : Matrix (Fin H) (Fin H) ℝ) *
      Matrix.fromBlocks PB Cmat (0 : Matrix (Fin H) (Fin J × Fin b) ℝ) S := by
    unfold arrowheadPrec
    rw [Matrix.fromBlocks_multiply]
    have h21 : Cmatᵀ * PB⁻¹ * PB + (1 : Matrix (Fin H) (Fin H) ℝ) *
        (0 : Matrix (Fin H) (Fin J × Fin b) ℝ) = Cmatᵀ := by
      rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, hPB_mul, Matrix.mul_one]
    have h22 : Cmatᵀ * PB⁻¹ * Cmat + (1 : Matrix (Fin H) (Fin H) ℝ) * S = PH := by
      rw [Matrix.one_mul, hS_eq]
      abel
    rw [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
      h21, h22]
  rw [hfactor, det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    det_one, det_one, mul_one, one_mul, blockDiagPrec_det]

/-- Exact block-arrowhead inverse for symmetric block-diagonal `P_jᵀ = P_j`:
`P⁻¹ = [[P_B⁻¹ + P_B⁻¹ C S⁻¹ Cᵀ P_B⁻¹, -P_B⁻¹ C S⁻¹], [-S⁻¹ Cᵀ P_B⁻¹, S⁻¹]]`. -/
theorem arrowhead_inv {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ)
    (hPsym : ∀ j, (P j)ᵀ = P j)
    (hP : ∀ j, IsUnit (P j).det)
    (hS : IsUnit (arrowheadSchur P C PH).det) :
    let PBinv := blockDiagPrec (fun j => (P j)⁻¹)
    let Cmat := blockCoupling C
    let Sinv := (arrowheadSchur P C PH)⁻¹
    let K := PBinv * Cmat
    (arrowheadPrec P C PH)⁻¹ =
      Matrix.fromBlocks (PBinv + K * Sinv * Kᵀ) (-(K * Sinv)) (-(Sinv * Kᵀ)) Sinv := by
  intro PBinv Cmat Sinv K
  have hPB_inv : (blockDiagPrec P)⁻¹ = PBinv := blockDiagPrec_inv P hP
  have hPB_sym : PBinvᵀ = PBinv := by
    dsimp only [PBinv]
    rw [blockDiagPrec_transpose]
    congr 1
    funext j
    rw [Matrix.transpose_nonsing_inv, hPsym j]
  have hKt : Kᵀ = Cmatᵀ * PBinv := by
    dsimp only [K]
    rw [Matrix.transpose_mul, hPB_sym]
  have hPB_mul : blockDiagPrec P * PBinv = 1 := by
    rw [← hPB_inv]
    exact Matrix.mul_nonsing_inv _ (blockDiagPrec_det_isUnit P hP)
  have hPB_K : blockDiagPrec P * K = Cmat := by
    simp only [K, ← Matrix.mul_assoc, hPB_mul, Matrix.one_mul]
  have hSchur_def : PH - Cmatᵀ * K = arrowheadSchur P C PH := by
    rw [arrowhead_schur_eq_matrix P C PH hP, hPB_inv, Matrix.mul_assoc]
  have hS_mul : arrowheadSchur P C PH * Sinv = 1 := Matrix.mul_nonsing_inv _ hS
  apply Matrix.inv_eq_right_inv
  unfold arrowheadPrec
  rw [Matrix.fromBlocks_multiply]
  have h11 : blockDiagPrec P * (PBinv + K * Sinv * Kᵀ) + Cmat * (-(Sinv * Kᵀ)) = 1 := by
    rw [Matrix.mul_add, hPB_mul, Matrix.mul_neg]
    have ht : blockDiagPrec P * (K * Sinv * Kᵀ) = Cmat * (Sinv * Kᵀ) := by
      calc
        blockDiagPrec P * (K * Sinv * Kᵀ)
            = (blockDiagPrec P * K) * (Sinv * Kᵀ) := by simp [Matrix.mul_assoc]
        _ = Cmat * (Sinv * Kᵀ) := by rw [hPB_K]
    rw [ht]
    abel
  have h12 : blockDiagPrec P * (-(K * Sinv)) + Cmat * Sinv = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hPB_K]
    abel
  have h21 : Cmatᵀ * (PBinv + K * Sinv * Kᵀ) + PH * (-(Sinv * Kᵀ)) = 0 := by
    calc
      Cmatᵀ * (PBinv + K * Sinv * Kᵀ) + PH * (-(Sinv * Kᵀ))
          = Cmatᵀ * PBinv - (PH - Cmatᵀ * K) * Sinv * Kᵀ := by
            rw [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
            abel
      _ = Kᵀ - (arrowheadSchur P C PH * Sinv) * Kᵀ := by
            rw [hKt, hSchur_def, Matrix.mul_assoc]
      _ = Kᵀ - Kᵀ := by rw [hS_mul, Matrix.one_mul]
      _ = 0 := sub_self _
  have h22 : Cmatᵀ * (-(K * Sinv)) + PH * Sinv = 1 := by
    calc
      Cmatᵀ * (-(K * Sinv)) + PH * Sinv
          = (PH - Cmatᵀ * K) * Sinv := by
            rw [Matrix.mul_neg, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
            abel
      _ = arrowheadSchur P C PH * Sinv := by rw [hSchur_def]
      _ = 1 := hS_mul
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Exact block-arrowhead quadratic form identity:
`bᵀ P⁻¹ b = ∑_j b_jᵀ P_j⁻¹ b_j + rᵀ S⁻¹ r` where `r = b_H - ∑_j C_jᵀ P_j⁻¹ b_j`. -/
theorem arrowhead_quad_form {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ)
    (bB : Fin J → Fin b → ℝ) (bH : Fin H → ℝ)
    (hPsym : ∀ j, (P j)ᵀ = P j)
    (hP : ∀ j, IsUnit (P j).det)
    (hS : IsUnit (arrowheadSchur P C PH).det) :
    let bVec := Sum.elim (Function.uncurry bB) bH
    let r := arrowheadReducedRhs P C bB bH
    dotProduct bVec ((arrowheadPrec P C PH)⁻¹ *ᵥ bVec) =
      (∑ j, dotProduct (bB j) ((P j)⁻¹ *ᵥ bB j)) +
        dotProduct r ((arrowheadSchur P C PH)⁻¹ *ᵥ r) := by
  intro bVec r
  set PBinv := blockDiagPrec (fun j => (P j)⁻¹)
  set Cmat := blockCoupling C
  set Sinv := (arrowheadSchur P C PH)⁻¹
  set K := PBinv * Cmat
  set bBf := Function.uncurry bB
  have hPB_sym : PBinvᵀ = PBinv := by
    dsimp only [PBinv]
    rw [blockDiagPrec_transpose]
    congr 1
    funext j
    rw [Matrix.transpose_nonsing_inv, hPsym j]
  have hKt : Kᵀ = Cmatᵀ * PBinv := by
    dsimp only [K]
    rw [Matrix.transpose_mul, hPB_sym]
  have hKtb : Kᵀ *ᵥ bBf = ∑ j, (C j)ᵀ *ᵥ ((P j)⁻¹ *ᵥ bB j) := by
    rw [hKt, ← Matrix.mulVec_mulVec, blockDiagPrec_mulVec, blockCoupling_transpose_mulVec]
  have hr : r = bH - Kᵀ *ᵥ bBf := by
    unfold r arrowheadReducedRhs
    rw [hKtb]
  have hPinv : (arrowheadPrec P C PH)⁻¹ =
      Matrix.fromBlocks (PBinv + K * Sinv * Kᵀ) (-(K * Sinv)) (-(Sinv * Kᵀ)) Sinv :=
    arrowhead_inv P C PH hPsym hP hS
  have hmv : (arrowheadPrec P C PH)⁻¹ *ᵥ bVec =
      Sum.elim (PBinv *ᵥ bBf - K *ᵥ (Sinv *ᵥ r)) (Sinv *ᵥ r) := by
    rw [hPinv]
    ext (⟨j, k⟩ | h)
    · simp only [bVec, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr]
      change ((PBinv + K * Sinv * Kᵀ) *ᵥ bBf + (-(K * Sinv)) *ᵥ bH) (j, k) =
        (PBinv *ᵥ bBf - K *ᵥ (Sinv *ᵥ r)) (j, k)
      rw [Matrix.add_mulVec, Matrix.neg_mulVec, hr, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · simp only [bVec, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
      change ((-(Sinv * Kᵀ)) *ᵥ bBf + Sinv *ᵥ bH) h = (Sinv *ᵥ r) h
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
  rw [hmv]
  have hdot : dotProduct bVec (Sum.elim (PBinv *ᵥ bBf - K *ᵥ (Sinv *ᵥ r)) (Sinv *ᵥ r)) =
      dotProduct bBf (PBinv *ᵥ bBf - K *ᵥ (Sinv *ᵥ r)) + dotProduct bH (Sinv *ᵥ r) := by
    simp [bVec, bBf, dotProduct, Fintype.sum_sum_type]
  rw [hdot, dotProduct_sub]
  have hcross : dotProduct bBf (K *ᵥ (Sinv *ᵥ r)) = dotProduct (Kᵀ *ᵥ bBf) (Sinv *ᵥ r) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hdiag : dotProduct bBf (PBinv *ᵥ bBf) = ∑ j, dotProduct (bB j) ((P j)⁻¹ *ᵥ bB j) := by
    rw [blockDiagPrec_mulVec]
    simp [bBf, dotProduct, Fintype.sum_prod_type]
  rw [hcross, hdiag]
  have hsub : dotProduct bH (Sinv *ᵥ r) - dotProduct (Kᵀ *ᵥ bBf) (Sinv *ᵥ r) =
      dotProduct r (Sinv *ᵥ r) := by
    rw [hr, sub_dotProduct]
  linarith

/-- Exact block-arrowhead back-sampling mean and covariance:
Given square-root covariance factors `LB_j LB_jᵀ = P_j⁻¹` and `LS LSᵀ = S⁻¹`, the
hierarchical sampler `w_H = S⁻¹ r + LS z_H`, `w_j = P_j⁻¹ (b_j - C_j w_H) + LB_j z_j`
has exact joint mean `P⁻¹ b` and exact joint covariance `A Aᵀ = P⁻¹`. -/
theorem arrowhead_backsample_moments {J b H : ℕ}
    (P : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (C : Fin J → Matrix (Fin b) (Fin H) ℝ)
    (PH : Matrix (Fin H) (Fin H) ℝ)
    (LB : Fin J → Matrix (Fin b) (Fin b) ℝ)
    (LS : Matrix (Fin H) (Fin H) ℝ)
    (bB : Fin J → Fin b → ℝ) (bH : Fin H → ℝ)
    (hPsym : ∀ j, (P j)ᵀ = P j)
    (hP : ∀ j, IsUnit (P j).det)
    (hS : IsUnit (arrowheadSchur P C PH).det)
    (hLB : ∀ j, LB j * (LB j)ᵀ = (P j)⁻¹)
    (hLS : LS * LSᵀ = (arrowheadSchur P C PH)⁻¹) :
    let PBinv := blockDiagPrec (fun j => (P j)⁻¹)
    let K := PBinv * blockCoupling C
    let r := arrowheadReducedRhs P C bB bH
    let μH := (arrowheadSchur P C PH)⁻¹ *ᵥ r
    let μ := Sum.elim (Function.uncurry fun j => (P j)⁻¹ *ᵥ (bB j - C j *ᵥ μH)) μH
    let A := Matrix.fromBlocks (blockDiagPrec LB) (-(K * LS)) 0 LS
    μ = (arrowheadPrec P C PH)⁻¹ *ᵥ Sum.elim (Function.uncurry bB) bH ∧
      A * Aᵀ = (arrowheadPrec P C PH)⁻¹ := by
  intro PBinv K r μH μ A
  set Cmat := blockCoupling C
  set Sinv := (arrowheadSchur P C PH)⁻¹
  set bBf := Function.uncurry bB
  have hPB_sym : PBinvᵀ = PBinv := by
    dsimp only [PBinv]
    rw [blockDiagPrec_transpose]
    congr 1
    funext j
    rw [Matrix.transpose_nonsing_inv, hPsym j]
  have hKt : Kᵀ = Cmatᵀ * PBinv := by
    dsimp only [K]
    rw [Matrix.transpose_mul, hPB_sym]
  have hPinv : (arrowheadPrec P C PH)⁻¹ =
      Matrix.fromBlocks (PBinv + K * Sinv * Kᵀ) (-(K * Sinv)) (-(Sinv * Kᵀ)) Sinv :=
    arrowhead_inv P C PH hPsym hP hS
  have hKtb : Kᵀ *ᵥ bBf = ∑ j, (C j)ᵀ *ᵥ ((P j)⁻¹ *ᵥ bB j) := by
    rw [hKt, ← Matrix.mulVec_mulVec, blockDiagPrec_mulVec, blockCoupling_transpose_mulVec]
  have hr : r = bH - Kᵀ *ᵥ bBf := by
    unfold r arrowheadReducedRhs
    rw [hKtb]
  refine ⟨?_, ?_⟩
  · rw [hPinv]
    ext (⟨j, k⟩ | h)
    · simp only [μ, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr]
      change Function.uncurry (fun j => (P j)⁻¹ *ᵥ (bB j - C j *ᵥ μH)) (j, k) =
        ((PBinv + K * Sinv * Kᵀ) *ᵥ bBf + (-(K * Sinv)) *ᵥ bH) (j, k)
      have hK_muH : K *ᵥ μH = Function.uncurry (fun j => (P j)⁻¹ *ᵥ (C j *ᵥ μH)) := by
        dsimp only [K, PBinv, Cmat]
        rw [blockDiagPrec_mul_blockCoupling]
        ext ⟨j1, r1⟩
        simp only [mulVec, dotProduct, blockCoupling, Matrix.of_apply, Function.uncurry,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      have htop : PBinv *ᵥ bBf - K *ᵥ μH =
          Function.uncurry (fun j => (P j)⁻¹ *ᵥ (bB j - C j *ᵥ μH)) := by
        rw [blockDiagPrec_mulVec, hK_muH]
        ext ⟨j1, r1⟩
        simp only [Pi.sub_apply, Function.uncurry, Matrix.mulVec_sub]
      rw [← htop, Matrix.add_mulVec, Matrix.neg_mulVec]
      change (PBinv *ᵥ bBf - K *ᵥ (Sinv *ᵥ r)) (j, k) = _
      rw [hr, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · simp only [μ, μH, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
        Sum.elim_comp_inr]
      change (Sinv *ᵥ r) h = ((-(Sinv * Kᵀ)) *ᵥ bBf + Sinv *ᵥ bH) h
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_sub]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
  · rw [hPinv]
    dsimp only [A]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    have hLB_mul : blockDiagPrec LB * (blockDiagPrec LB)ᵀ = PBinv := by
      rw [blockDiagPrec_transpose, blockDiagPrec_mul]
      dsimp only [PBinv]
      congr 1
      funext j
      exact hLB j
    have h11 : blockDiagPrec LB * (blockDiagPrec LB)ᵀ + (-(K * LS)) * (-(K * LS))ᵀ =
        PBinv + K * Sinv * Kᵀ := by
      rw [hLB_mul, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.transpose_mul]
      calc
        PBinv + K * LS * (LSᵀ * Kᵀ)
            = PBinv + K * (LS * LSᵀ) * Kᵀ := by simp [Matrix.mul_assoc]
        _ = PBinv + K * Sinv * Kᵀ := by rw [hLS]
    have h12 : blockDiagPrec LB * (0 : Matrix (Fin H) (Fin J × Fin b) ℝ)ᵀ + (-(K * LS)) * LSᵀ =
        -(K * Sinv) := by
      rw [Matrix.transpose_zero, Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_assoc, hLS]
    have h21 : (0 : Matrix (Fin H) (Fin J × Fin b) ℝ) * (blockDiagPrec LB)ᵀ +
        LS * (-(K * LS))ᵀ = -(Sinv * Kᵀ) := by
      rw [Matrix.zero_mul, zero_add, Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_mul,
        ← Matrix.mul_assoc, hLS]
    have h22 : (0 : Matrix (Fin H) (Fin J × Fin b) ℝ) *
        (0 : Matrix (Fin H) (Fin J × Fin b) ℝ)ᵀ + LS * LSᵀ = Sinv := by
      rw [Matrix.zero_mul, zero_add, hLS]
    rw [h11, h12, h21, h22]

/-! ## 3. Pre-Hoisted Multi-Group Diagonal-Inverse Trace Identity (`P = τ_y G_y + D_prior`) -/

/-- Matrix trace identity: for `P = τ_y G_y + D_prior` with `P` invertible and `τ_y ≠ 0`,
`tr(P⁻¹ G_y) = (d - tr(P⁻¹ D_prior)) / τ_y`. -/
theorem multigroup_trace_identity {d : ℕ}
    (Gy Dprior : Matrix (Fin d) (Fin d) ℝ) (τy : ℝ)
    (hτ : τy ≠ 0)
    (hP : IsUnit (τy • Gy + Dprior).det) :
    let P := τy • Gy + Dprior
    Matrix.trace (P⁻¹ * Gy) = ((d : ℝ) - Matrix.trace (P⁻¹ * Dprior)) / τy := by
  intro P
  have hmul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hexp : τy • (P⁻¹ * Gy) + P⁻¹ * Dprior = 1 := by
    calc
      τy • (P⁻¹ * Gy) + P⁻¹ * Dprior
          = P⁻¹ * (τy • Gy) + P⁻¹ * Dprior := by rw [Matrix.mul_smul]
      _ = P⁻¹ * (τy • Gy + Dprior) := by rw [← Matrix.mul_add]
      _ = 1 := hmul
  have htr := congrArg Matrix.trace hexp
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  simp only [smul_eq_mul] at htr
  field_simp [hτ]
  linarith

/-- Diagonal-prior specialization (`D_prior = diag(D)`):
`tr(P⁻¹ G_y) = (d - ∑_i (P⁻¹)_{ii} D_i) / τ_y`, requiring only `diag(P⁻¹)`. -/
theorem multigroup_diag_trace_identity {d : ℕ}
    (Gy : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ) (τy : ℝ)
    (hτ : τy ≠ 0)
    (hP : IsUnit (τy • Gy + diagonal D).det) :
    let P := τy • Gy + diagonal D
    Matrix.trace (P⁻¹ * Gy) = ((d : ℝ) - ∑ i, P⁻¹ i i * D i) / τy := by
  intro P
  have hbase : Matrix.trace (P⁻¹ * Gy) = ((d : ℝ) - Matrix.trace (P⁻¹ * diagonal D)) / τy :=
    multigroup_trace_identity Gy (diagonal D) τy hτ hP
  rw [hbase]
  congr 2
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

/-- General multi-group trace identity for `P = τ_0 G_0 + ∑_g τ_g G_g`:
`tr(P⁻¹ G_0) = (d - ∑_g τ_g tr(P⁻¹ G_g)) / τ_0`. -/
theorem multigroup_general_trace_identity {d K : ℕ}
    (G0 : Matrix (Fin d) (Fin d) ℝ)
    (G : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (τ0 : ℝ) (τ : Fin K → ℝ)
    (hτ : τ0 ≠ 0)
    (hP : IsUnit (τ0 • G0 + ∑ g, τ g • G g).det) :
    let P := τ0 • G0 + ∑ g, τ g • G g
    Matrix.trace (P⁻¹ * G0) =
      ((d : ℝ) - ∑ g, τ g * Matrix.trace (P⁻¹ * G g)) / τ0 := by
  intro P
  have hbase : Matrix.trace (P⁻¹ * G0) =
      ((d : ℝ) - Matrix.trace (P⁻¹ * ∑ g, τ g • G g)) / τ0 :=
    multigroup_trace_identity G0 (∑ g, τ g • G g) τ0 hτ hP
  rw [hbase]
  congr 2
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma differentiableAt_det_affine {d : ℕ}
    (Gy Dprior : Matrix (Fin d) (Fin d) ℝ) (τy : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => (t • Gy + Dprior).det) τy := by
  have hentry : ∀ i j : Fin d, DifferentiableAt ℝ (fun t : ℝ => (t • Gy + Dprior) i j) τy := by
    intro i j
    change DifferentiableAt ℝ (fun t : ℝ => t * Gy i j + Dprior i j) τy
    exact (differentiableAt_id.mul_const (Gy i j)).add_const (Dprior i j)
  have hdet_eq : (fun t : ℝ => (t • Gy + Dprior).det) =
      fun t => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (t • Gy + Dprior) (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact differentiableAt_finset_prod Finset.univ (fun i t => (t • Gy + Dprior) (σ i) i) τy
    fun i _ => hentry (σ i) i

private lemma differentiableAt_adjugate_affine {d : ℕ}
    (Gy Dprior : Matrix (Fin d) (Fin d) ℝ) (τy : ℝ) (i j : Fin d) :
    DifferentiableAt ℝ (fun t : ℝ => (t • Gy + Dprior).adjugate i j) τy := by
  have hsub : ∀ r c : Fin d, DifferentiableAt ℝ (fun t : ℝ =>
      ((t • Gy + Dprior).updateRow j (Pi.single i 1)) r c) τy := by
    intro r c
    by_cases hr : r = j
    · subst hr
      simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]
      change DifferentiableAt ℝ (fun t : ℝ => t * Gy r c + Dprior r c) τy
      exact (differentiableAt_id.mul_const (Gy r c)).add_const (Dprior r c)
  have hadj_eq : (fun t : ℝ => (t • Gy + Dprior).adjugate i j) =
      fun t => ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin d, ((t • Gy + Dprior).updateRow j (Pi.single i 1)) (σ r) r := by
    funext t
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hadj_eq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact differentiableAt_finset_prod Finset.univ
    (fun r t => ((t • Gy + Dprior).updateRow j (Pi.single i 1)) (σ r) r) τy
    fun r _ => hsub (σ r) r

/-- Exact quadratic-form gradient for `P(τ_y) = τ_y G_y + D_prior`, `b(τ_y) = τ_y b_0`:
`∂/∂τ_y [½ b(τ_y)ᵀ P(τ_y)⁻¹ b(τ_y)] = b_0ᵀ μ - ½ μᵀ G_y μ` where `μ = P(τ_y)⁻¹ b(τ_y)`. -/
theorem multigroup_quad_deriv_tau_y {d : ℕ}
    (Gy Dprior : Matrix (Fin d) (Fin d) ℝ) (b0 : Fin d → ℝ) (τy : ℝ)
    (hGsym : Gyᵀ = Gy) (hDsym : Dpriorᵀ = Dprior)
    (hP : IsUnit (τy • Gy + Dprior).det) :
    let P (t : ℝ) := t • Gy + Dprior
    let μ := (P τy)⁻¹ *ᵥ (τy • b0)
    HasDerivAt (fun t => (1 / 2 : ℝ) * dotProduct (t • b0) ((P t)⁻¹ *ᵥ (t • b0)))
      (dotProduct b0 μ - (1 / 2 : ℝ) * dotProduct μ (Gy *ᵥ μ)) τy := by
  intro P μ
  have hdet_ne : (P τy).det ≠ 0 := isUnit_iff_ne_zero.mp hP
  have hdet_diff : DifferentiableAt ℝ (fun t => (P t).det) τy :=
    differentiableAt_det_affine Gy Dprior τy
  have hinv_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun t => (P t)⁻¹ i j) τy := by
    intro i j
    have heq : (fun t => (P t)⁻¹ i j) = fun t => ((P t).det)⁻¹ * (P t).adjugate i j := by
      funext t
      simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact (hdet_diff.inv hdet_ne).mul (differentiableAt_adjugate_affine Gy Dprior τy i j)
  let μf (t : ℝ) : Fin d → ℝ := (P t)⁻¹ *ᵥ (t • b0)
  have hμ_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun t => μf t i) τy := by
    intro i
    change DifferentiableAt ℝ (fun t => ∑ j : Fin d, (P t)⁻¹ i j * (t * b0 j)) τy
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (hinv_diff i j).mul (differentiableAt_id.mul_const (b0 j))
  let μ' : Fin d → ℝ := fun i => deriv (fun t => μf t i) τy
  have hμ_deriv : ∀ i : Fin d, HasDerivAt (fun t => μf t i) (μ' i) τy :=
    fun i => (hμ_diff i).hasDerivAt
  -- On a neighborhood of τy, det (P t) ≠ 0, so P t *ᵥ μf t = t • b0.
  have hdet_nhds : ∀ᶠ t in nhds τy, (P t).det ≠ 0 :=
    hdet_diff.continuousAt.eventually_ne hdet_ne
  have hlin_eq : ∀ i : Fin d,
      (fun t => (P t *ᵥ μf t) i) =ᶠ[nhds τy] (fun t => t * b0 i) := by
    intro i
    filter_upwards [hdet_nhds] with t ht
    have hunit : IsUnit (P t).det := isUnit_iff_ne_zero.mpr ht
    have hsol : P t *ᵥ μf t = t • b0 := by
      dsimp only [μf]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (P t) hunit, Matrix.one_mulVec]
    exact congrFun hsol i
  -- Differentiate (P t *ᵥ μf t) i = t * b0 i at τy.
  have hPμ' : P τy *ᵥ μ' = b0 - Gy *ᵥ μ := by
    ext i
    have hlhs : HasDerivAt (fun t => (P t *ᵥ μf t) i)
        ((Gy *ᵥ μ) i + (P τy *ᵥ μ') i) τy := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          HasDerivAt (fun t => (P t) i j * μf t j)
            (Gy i j * μ j + (P τy) i j * μ' j) τy := by
        intro j _
        have hPij : HasDerivAt (fun t => (P t) i j) (Gy i j) τy := by
          change HasDerivAt (fun t => t * Gy i j + Dprior i j) (Gy i j) τy
          simpa using ((hasDerivAt_id τy).mul_const (Gy i j)).add_const (Dprior i j)
        exact hPij.mul (hμ_deriv j)
      simpa [mulVec, dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum hterm
    have hrhs : HasDerivAt (fun t => t * b0 i) (b0 i) τy := by
      simpa using (hasDerivAt_id τy).mul_const (b0 i)
    have heq_deriv := (hlhs.congr_of_eventuallyEq (hlin_eq i).symm).unique hrhs
    simp only [Pi.sub_apply]
    linarith
  -- Differentiate ½ (t • b0) · μf t directly.
  have hq : HasDerivAt (fun t => (1 / 2 : ℝ) * dotProduct (t • b0) (μf t))
      ((1 / 2 : ℝ) * (dotProduct b0 μ + dotProduct (τy • b0) μ')) τy := by
    have hsum : HasDerivAt (fun t => ∑ i : Fin d, (t * b0 i) * μf t i)
        (∑ i : Fin d, (b0 i * μ i + (τy * b0 i) * μ' i)) τy := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hbi : HasDerivAt (fun t => t * b0 i) (b0 i) τy := by
        simpa using (hasDerivAt_id τy).mul_const (b0 i)
      exact hbi.mul (hμ_deriv i)
    simpa [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib] using
      hsum.const_mul (1 / 2 : ℝ)
  have hPsym : (P τy)ᵀ = P τy := by
    dsimp only [P]
    rw [transpose_add, transpose_smul, hGsym, hDsym]
  have hPμ : P τy *ᵥ μ = τy • b0 := by
    dsimp only [μ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (P τy) hP, Matrix.one_mulVec]
  have hcross : dotProduct (τy • b0) μ' = dotProduct b0 μ - dotProduct μ (Gy *ᵥ μ) := by
    calc
      dotProduct (τy • b0) μ' = dotProduct (P τy *ᵥ μ) μ' := by rw [hPμ]
      _ = dotProduct μ' (P τy *ᵥ μ) := dotProduct_comm _ _
      _ = dotProduct μ (P τy *ᵥ μ') := symm_dotProduct_mulVec_comm hPsym μ' μ
      _ = dotProduct μ (b0 - Gy *ᵥ μ) := by rw [hPμ']
      _ = dotProduct μ b0 - dotProduct μ (Gy *ᵥ μ) := dotProduct_sub _ _ _
      _ = dotProduct b0 μ - dotProduct μ (Gy *ᵥ μ) := by rw [dotProduct_comm]
  convert hq using 1
  rw [hcross]
  ring

end Cascade.Transforms.Stage0GaussianFastPaths
