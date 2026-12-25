import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# IR Reverse-Mode Adjoints and GP Conditional Posterior Identities

Formal verification of the algebraic and differential identities underlying
10WH Win #4 in `numenomics-ir`:

1. **GP conditional posterior identities** (`gp_cond_mean_eq`, `gp_cond_mean_with_prior_eq`,
   `gp_cond_cov_eq`, `gp_cond_cov_chol_eq`, `gp_cond_cov_chol_symm`, `gp_cond_cov_psd`):
   For `C = K + σ² I` invertible,
   `K C⁻¹ y = y - σ² C⁻¹ y`, `K - K C⁻¹ K = σ² I - σ⁴ C⁻¹`, and when `C = L Lᵀ`,
   `K - K C⁻¹ K = K - (L⁻¹ K)ᵀ (L⁻¹ K)` is symmetric and positive semidefinite whenever `K` is.
2. **Multinomial-logit and categorical-logit softmax gradient identities**
   (`softmax_shift_invariant`, `hasDerivAt_multinomialLogit_coord`,
   `hasDerivAt_categoricalLogit_coord`):
   `∂/∂ηᵢ (∑ cₖ ηₖ - (∑ cₖ) log ∑ exp(ηⱼ)) = cᵢ - (∑ cₖ) softmax(η)ᵢ`.
3. **Hoisted quadratic form and precision-MVN gradient identities**
   (`hasDerivAt_hoistedQuad_coord`, `hasDerivAt_hoistedQuad_dir`,
   `hasDerivAt_mvnPrec_x_coord`, `hasDerivAt_mvnPrec_mu_coord`,
   `hasDerivAt_mvnPrec_scale`):
   `∇ₓ (-½ xᵀ G x + gᵀ x) = g - G x` for symmetric `G`, and
   `∇ₓ (½ r log s - ½ s (x - μ)ᵀ Q (x - μ)) = -s Q (x - μ)` for symmetric `Q`.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.IrAdjointsAndGp

/-! ## 1. GP Conditional Posterior Identities -/

section GpConditional

variable {n : ℕ}

/-- Posterior mean identity with zero prior mean:
for `C = K + σ² I` with `C * Cinv = 1`, `K C⁻¹ y = y - σ² C⁻¹ y`. -/
theorem gp_cond_mean_eq (K C Cinv : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (y : Fin n → ℝ)
    (hC : C = K + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hinv : C * Cinv = 1) :
    K *ᵥ (Cinv *ᵥ y) = y - σ ^ 2 • (Cinv *ᵥ y) := by
  have hKC : K * Cinv = 1 - σ ^ 2 • Cinv := by
    have hK : K = C - σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hC, add_sub_cancel_right]
    rw [hK, sub_mul, hinv, smul_mul, one_mul]
  rw [Matrix.mulVec_mulVec, hKC, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Posterior mean identity with arbitrary prior mean `m`:
`m + K C⁻¹ (y - m) = y - σ² C⁻¹ (y - m)`. -/
theorem gp_cond_mean_with_prior_eq (K C Cinv : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (m y : Fin n → ℝ)
    (hC : C = K + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hinv : C * Cinv = 1) :
    m + K *ᵥ (Cinv *ᵥ (y - m)) = y - σ ^ 2 • (Cinv *ᵥ (y - m)) := by
  rw [gp_cond_mean_eq K C Cinv σ (y - m) hC hinv]
  ext i
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  ring

/-- Posterior covariance identity:
for `C = K + σ² I` with two-sided inverse `Cinv`,
`K - K C⁻¹ K = σ² I - σ⁴ C⁻¹`. -/
theorem gp_cond_cov_eq (K C Cinv : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hC : C = K + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hR : C * Cinv = 1) (hL : Cinv * C = 1) :
    K - K * Cinv * K = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - σ ^ 4 • Cinv := by
  have hK : K = C - σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hC, add_sub_cancel_right]
  have hKC : K * Cinv = 1 - σ ^ 2 • Cinv := by
    rw [hK, sub_mul, hR, smul_mul, one_mul]
  have hCK : Cinv * K = 1 - σ ^ 2 • Cinv := by
    rw [hK, mul_sub, hL, mul_smul_comm, mul_one]
  calc
    K - K * Cinv * K
        = K - (1 - σ ^ 2 • Cinv) * K := by rw [hKC]
    _ = K - (K - σ ^ 2 • (Cinv * K)) := by rw [sub_mul, one_mul, smul_mul]
    _ = σ ^ 2 • (Cinv * K) := by abel
    _ = σ ^ 2 • (1 - σ ^ 2 • Cinv) := by rw [hCK]
    _ = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - (σ ^ 2 * σ ^ 2) • Cinv := by
        rw [smul_sub, smul_smul]
    _ = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - σ ^ 4 • Cinv := by
        congr 2; ring

/-- Symmetric Cholesky TRSM + SYRK factorization identity:
when `C⁻¹ = (L⁻¹)ᵀ L⁻¹`, `Kᵀ = K`, and `V = L⁻¹ K`,
`K - K C⁻¹ K = K - Vᵀ V`. -/
theorem gp_cond_cov_chol_eq (K Cinv Linv : Matrix (Fin n) (Fin n) ℝ)
    (hKsymm : Kᵀ = K)
    (hCinv : Cinv = Linvᵀ * Linv) :
    K - K * Cinv * K = K - (Linv * K)ᵀ * (Linv * K) := by
  rw [hCinv, Matrix.transpose_mul, hKsymm]
  simp only [Matrix.mul_assoc]

/-- The Cholesky TRSM + SYRK conditional covariance `K - Vᵀ V` is symmetric whenever `K` is. -/
theorem gp_cond_cov_chol_symm (K V : Matrix (Fin n) (Fin n) ℝ) (hKsymm : Kᵀ = K) :
    (K - Vᵀ * V)ᵀ = K - Vᵀ * V := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hKsymm]

/-- Positive semidefiniteness of the GP conditional covariance `K - K C⁻¹ K`:
for symmetric PSD `K` and `C = K + σ² I` with symmetric two-sided inverse `Cinv`,
`xᵀ (K - K C⁻¹ K) x = σ⁴ (C⁻¹ x)ᵀ K (C⁻¹ x) + σ² ‖C⁻¹ K x‖² ≥ 0`. -/
theorem gp_cond_cov_psd (K C Cinv : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (hC : C = K + σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hKsymm : Kᵀ = K)
    (hR : C * Cinv = 1) (hL : Cinv * C = 1) (hCinvSymm : Cinvᵀ = Cinv)
    (hKpsd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (K *ᵥ v))
    (x : Fin n → ℝ) :
    0 ≤ dotProduct x ((K - K * Cinv * K) *ᵥ x) := by
  have hK : K = C - σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hC, add_sub_cancel_right]
  have hKC : K * Cinv = 1 - σ ^ 2 • Cinv := by
    rw [hK, sub_mul, hR, smul_mul, one_mul]
  have hCK : Cinv * K = 1 - σ ^ 2 • Cinv := by
    rw [hK, mul_sub, hL, mul_smul_comm, mul_one]
  have hcomm : K * Cinv = Cinv * K := by rw [hKC, hCK]
  have hdecomp : K - K * Cinv * K =
      σ ^ 4 • (Cinv * K * Cinv) + σ ^ 2 • ((Cinv * K)ᵀ * (Cinv * K)) := by
    have hT : (Cinv * K)ᵀ = K * Cinv := by
      rw [Matrix.transpose_mul, hKsymm, hCinvSymm]
    have hlhs : K - K * Cinv * K = σ ^ 2 • (Cinv * K) := by
      rw [hKC, sub_mul, one_mul, smul_mul]
      abel
    have hrhs : σ ^ 4 • (Cinv * K * Cinv) + σ ^ 2 • ((Cinv * K)ᵀ * (Cinv * K)) =
        σ ^ 2 • (Cinv * K) := by
      rw [hT, hcomm]
      have h1 : σ ^ 4 • (Cinv * K * Cinv) + σ ^ 2 • (Cinv * K * (Cinv * K)) =
          σ ^ 2 • (Cinv * K * (Cinv * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + K))) := by
        rw [mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, smul_add, smul_smul,
            Matrix.mul_assoc]
        congr 2
        ring
      rw [h1, add_comm (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) K, ← hC, hL, mul_one]
    rw [hlhs, hrhs]
  rw [hdecomp, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul]
  have hterm1 : 0 ≤ σ ^ 4 • dotProduct x ((Cinv * K * Cinv) *ᵥ x) := by
    rw [smul_eq_mul]
    have hquad : dotProduct x ((Cinv * K * Cinv) *ᵥ x) =
        dotProduct (Cinv *ᵥ x) (K *ᵥ (Cinv *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hCinvSymm, Matrix.mulVec_mulVec]
    rw [hquad]
    exact mul_nonneg (by positivity) (hKpsd (Cinv *ᵥ x))
  have hterm2 : 0 ≤ σ ^ 2 • dotProduct x (((Cinv * K)ᵀ * (Cinv * K)) *ᵥ x) := by
    rw [smul_eq_mul]
    have hnorm : dotProduct x (((Cinv * K)ᵀ * (Cinv * K)) *ᵥ x) =
        dotProduct ((Cinv * K) *ᵥ x) ((Cinv * K) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hnorm]
    exact mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact add_nonneg hterm1 hterm2

end GpConditional

/-! ## 2. Multinomial-Logit & Categorical-Logit Softmax Gradient Identities -/

section MultinomialLogit

variable {k : ℕ}

/-- Softmax probability vector `exp(ηᵢ) / ∑ⱼ exp(ηⱼ)`. -/
def softmax (η : Fin k → ℝ) (i : Fin k) : ℝ :=
  Real.exp (η i) / ∑ j : Fin k, Real.exp (η j)

/-- Unnormalized multinomial-logit log-likelihood (omitting the constant log-multinomial
coefficient `log(N! / ∏ cⱼ!)`): `∑ cⱼ ηⱼ - (∑ cⱼ) log(∑ exp(ηⱼ))`. -/
def multinomialLogit (c η : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, c j * η j) - (∑ j : Fin k, c j) * Real.log (∑ j : Fin k, Real.exp (η j))

/-- Categorical-logit log-likelihood `η_{k₀} - log(∑ exp(ηⱼ))`. -/
def categoricalLogit (k0 : Fin k) (η : Fin k → ℝ) : ℝ :=
  η k0 - Real.log (∑ j : Fin k, Real.exp (η j))

/-- Shift invariance of `softmax`: subtracting a constant `m` from every logit leaves
`softmax` unchanged (justifying the max-shift stabilization `exp(ηᵢ - logsumexp(η))`). -/
theorem softmax_shift_invariant (η : Fin k → ℝ) (m : ℝ) (i : Fin k) :
    softmax (fun j => η j - m) i = softmax η i := by
  unfold softmax
  have hpos : Real.exp (-m) ≠ 0 := (Real.exp_pos (-m)).ne'
  have hsum : (∑ j : Fin k, Real.exp (η j - m)) = Real.exp (-m) * ∑ j : Fin k, Real.exp (η j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  dsimp only
  rw [hsum, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (η i)),
      mul_div_mul_left _ _ hpos]

private theorem sum_update_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ → ℝ) (η : α → ℝ) (i : α) (t : ℝ) :
    (∑ j : α, f j (Function.update η i t j)) =
      f i t + ∑ j ∈ Finset.univ.erase i, f j (η j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Partial derivative of the multinomial-logit log-likelihood with respect to `ηᵢ`:
`∂/∂ηᵢ (∑ cⱼ ηⱼ - (∑ cⱼ) log ∑ exp(ηⱼ)) = cᵢ - (∑ cⱼ) softmax(η)ᵢ`. -/
theorem hasDerivAt_multinomialLogit_coord [NeZero k] (c η : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (fun t => multinomialLogit c (Function.update η i t))
      (c i - (∑ j : Fin k, c j) * softmax η i) (η i) := by
  let S : ℝ := ∑ j : Fin k, Real.exp (η j)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j _ => Real.exp_pos (η j)) Finset.univ_nonempty
  have hlin : HasDerivAt (fun t => ∑ j : Fin k, c j * Function.update η i t j) (c i) (η i) := by
    have hfun : (fun t => ∑ j : Fin k, c j * Function.update η i t j) =
        (fun t => c i * t + ∑ j ∈ Finset.univ.erase i, c j * η j) := by
      funext t
      exact sum_update_eq (fun j x => c j * x) η i t
    rw [hfun]
    simpa using ((hasDerivAt_id (η i)).const_mul (c i)).add_const
      (∑ j ∈ Finset.univ.erase i, c j * η j)
  have hexpsum : HasDerivAt (fun t => ∑ j : Fin k, Real.exp (Function.update η i t j))
      (Real.exp (η i)) (η i) := by
    have hfun : (fun t => ∑ j : Fin k, Real.exp (Function.update η i t j)) =
        (fun t => Real.exp t + ∑ j ∈ Finset.univ.erase i, Real.exp (η j)) := by
      funext t
      exact sum_update_eq (fun _ x => Real.exp x) η i t
    rw [hfun]
    simpa using (Real.hasDerivAt_exp (η i)).add_const
      (∑ j ∈ Finset.univ.erase i, Real.exp (η j))
  have hlse : HasDerivAt
      (fun t => Real.log (∑ j : Fin k, Real.exp (Function.update η i t j)))
      (softmax η i) (η i) := by
    have hsum_at : (∑ j : Fin k, Real.exp (Function.update η i (η i) j)) = S := by
      simp [S]
    have hne : (∑ j : Fin k, Real.exp (Function.update η i (η i) j)) ≠ 0 := by
      rw [hsum_at]
      exact hS_pos.ne'
    simpa [softmax, S, hsum_at] using hexpsum.log hne
  exact hlin.sub (hlse.const_mul (∑ j : Fin k, c j))

/-- Partial derivative of the categorical-logit log-likelihood with respect to `ηᵢ`:
`∂/∂ηᵢ (η_{k₀} - log ∑ exp(ηⱼ)) = 1_{i = k₀} - softmax(η)ᵢ`. -/
theorem hasDerivAt_categoricalLogit_coord [NeZero k] (k0 : Fin k) (η : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (fun t => categoricalLogit k0 (Function.update η i t))
      ((if i = k0 then (1 : ℝ) else 0) - softmax η i) (η i) := by
  let c : Fin k → ℝ := fun j => if j = k0 then 1 else 0
  have hc_sum : (∑ j : Fin k, c j) = 1 := by
    simp [c]
  have hfun : (fun t => categoricalLogit k0 (Function.update η i t)) =
      (fun t => multinomialLogit c (Function.update η i t)) := by
    funext t
    simp [categoricalLogit, multinomialLogit, c, hc_sum]
  rw [hfun]
  simpa [c, hc_sum] using hasDerivAt_multinomialLogit_coord c η i

end MultinomialLogit

/-! ## 3. Hoisted Quadratic Form & Precision-MVN Gradient Identities -/

section QuadraticAndMvn

variable {p d : ℕ}

/-- Hoisted linear-Gaussian quadratic objective `-½ xᵀ G x + gᵀ x`. -/
def hoistedQuad (G : Matrix (Fin p) (Fin p) ℝ) (g x : Fin p → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * dotProduct x (G *ᵥ x) + dotProduct g x

/-- Partial derivative of `hoistedQuad G g` along coordinate `i` for symmetric `G`:
`∂/∂xᵢ (-½ xᵀ G x + gᵀ x) = gᵢ - (G x)ᵢ`. -/
theorem hasDerivAt_hoistedQuad_coord (G : Matrix (Fin p) (Fin p) ℝ) (hG : Gᵀ = G)
    (g x : Fin p → ℝ) (i : Fin p) :
    HasDerivAt (fun t => hoistedQuad G g (Function.update x i t))
      (g i - (G *ᵥ x) i) (x i) := by
  -- Express `hoistedQuad G g (update x i t)` as a quadratic polynomial in `t`.
  let s_off : ℝ := ∑ j ∈ Finset.univ.erase i, G i j * x j
  let c0 : ℝ := ∑ j ∈ Finset.univ.erase i, x j * ∑ k ∈ Finset.univ.erase i, G j k * x k
  let lin0 : ℝ := ∑ j ∈ Finset.univ.erase i, g j * x j
  have hquad_poly : ∀ t : ℝ,
      dotProduct (Function.update x i t) (G *ᵥ Function.update x i t) =
        G i i * t ^ 2 + 2 * s_off * t + c0 := by
    intro t
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrow_i : (∑ k : Fin p, G i k * Function.update x i t k) = G i i * t + s_off := by
      exact sum_update_eq (fun k y => G i k * y) x i t
    have hrows :
        (∑ j ∈ Finset.univ.erase i,
          Function.update x i t j * ∑ k : Fin p, G j k * Function.update x i t k) =
          s_off * t + c0 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          Function.update x i t j * ∑ k : Fin p, G j k * Function.update x i t k =
            (G i j * x j) * t + x j * ∑ k ∈ Finset.univ.erase i, G j k * x k := by
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [sum_update_eq (fun k y => G j k * y) x i t]
        have hsym : G j i = G i j := by
          have := congrFun (congrFun hG i) j
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrow_i, hrows]
    ring
  have hlin_poly : ∀ t : ℝ,
      dotProduct g (Function.update x i t) = g i * t + lin0 := by
    intro t
    exact sum_update_eq (fun j y => g j * y) x i t
  have hfun : (fun t => hoistedQuad G g (Function.update x i t)) =
      (fun t => -(1 / 2 : ℝ) * (G i i * t ^ 2 + 2 * s_off * t + c0) + (g i * t + lin0)) := by
    funext t
    simp only [hoistedQuad, hquad_poly, hlin_poly]
  rw [hfun]
  have hgx : (G *ᵥ x) i = G i i * x i + s_off := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hd : HasDerivAt
      (fun t => -(1 / 2 : ℝ) * (G i i * t ^ 2 + 2 * s_off * t + c0) + (g i * t + lin0))
      (-(1 / 2 : ℝ) * (G i i * (2 * x i) + 2 * s_off) + g i) (x i) := by
    have h1 : HasDerivAt (fun t => G i i * t ^ 2) (G i i * (2 * x i)) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i)).const_mul (G i i)
    have h2 : HasDerivAt (fun t => 2 * s_off * t) (2 * s_off) (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul (2 * s_off)
    have h3 : HasDerivAt (fun t => G i i * t ^ 2 + 2 * s_off * t + c0)
        (G i i * (2 * x i) + 2 * s_off) (x i) := (h1.add h2).add_const c0
    have h4 : HasDerivAt (fun t => g i * t + lin0) (g i) (x i) := by
      simpa using ((hasDerivAt_id (x i)).const_mul (g i)).add_const lin0
    exact (h3.const_mul (-(1 / 2 : ℝ))).add h4
  convert hd using 1
  rw [hgx]
  ring

/-- Directional derivative of `hoistedQuad G g` along any direction `v` for symmetric `G`:
`d/dt|_{t=0} (-½ (x + t v)ᵀ G (x + t v) + gᵀ (x + t v)) = (g - G x)ᵀ v`. -/
theorem hasDerivAt_hoistedQuad_dir (G : Matrix (Fin p) (Fin p) ℝ) (hG : Gᵀ = G)
    (g x v : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => hoistedQuad G g (x + t • v)) (dotProduct (g - G *ᵥ x) v) (0 : ℝ) := by
  have hsym : dotProduct x (G *ᵥ v) = dotProduct (G *ᵥ x) v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG]
  have hpoly : (fun t : ℝ => hoistedQuad G g (x + t • v)) =
      (fun t => hoistedQuad G g x + t * dotProduct (g - G *ᵥ x) v -
        (1 / 2 : ℝ) * dotProduct v (G *ᵥ v) * t ^ 2) := by
    funext t
    simp only [hoistedQuad, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      sub_dotProduct, smul_eq_mul]
    rw [hsym, dotProduct_comm v (G *ᵥ x)]
    ring
  rw [hpoly]
  have h1 : HasDerivAt
      (fun t : ℝ => hoistedQuad G g x + t * dotProduct (g - G *ᵥ x) v)
      (dotProduct (g - G *ᵥ x) v) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dotProduct (g - G *ᵥ x) v)).const_add
      (hoistedQuad G g x)
  have h2 : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * dotProduct v (G *ᵥ v) * t ^ 2) (0 : ℝ) (0 : ℝ) := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * dotProduct v (G *ᵥ v))
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  exact h3

/-- Precision-form MVN log-density (up to the additive constant `½ log pdet(Q₀) - ½ r log 2π`):
`½ r log s - ½ s (x - μ)ᵀ Q (x - μ)` (covers both full-rank `r = d` and intrinsic rank-`r`
positive semidefinite `Q`). -/
def mvnPrecLogLik (Q : Matrix (Fin d) (Fin d) ℝ) (r s : ℝ) (μ x : Fin d → ℝ) : ℝ :=
  (r / 2) * Real.log s - (1 / 2 : ℝ) * s * dotProduct (x - μ) (Q *ᵥ (x - μ))

/-- Partial derivative of `mvnPrecLogLik` with respect to `xᵢ` for symmetric `Q`:
`∂/∂xᵢ (-½ s (x - μ)ᵀ Q (x - μ)) = -s (Q (x - μ))ᵢ`. -/
theorem hasDerivAt_mvnPrec_x_coord (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ = Q)
    (r s : ℝ) (μ x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t => mvnPrecLogLik Q r s μ (Function.update x i t))
      (-(s * (Q *ᵥ (x - μ)) i)) (x i) := by
  have hshift : ∀ t : ℝ, Function.update x i t - μ = Function.update (x - μ) i (t - μ i) := by
    intro t
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hbase : HasDerivAt
      (fun u => hoistedQuad (s • Q) 0 (Function.update (x - μ) i u))
      (0 - ((s • Q) *ᵥ (x - μ)) i) ((x - μ) i) :=
    hasDerivAt_hoistedQuad_coord (s • Q) (by rw [Matrix.transpose_smul, hQ]) 0 (x - μ) i
  have hcomp : HasDerivAt
      (fun t => hoistedQuad (s • Q) 0 (Function.update (x - μ) i (t - μ i)))
      (0 - ((s • Q) *ᵥ (x - μ)) i) (x i) := by
    simpa [Function.comp_def, Pi.sub_apply] using
      hbase.comp (x i) ((hasDerivAt_id (x i)).sub_const (μ i))
  have hfun : (fun t => mvnPrecLogLik Q r s μ (Function.update x i t)) =
      (fun t => (r / 2) * Real.log s +
        hoistedQuad (s • Q) 0 (Function.update (x - μ) i (t - μ i))) := by
    funext t
    simp only [mvnPrecLogLik, hoistedQuad, hshift, Matrix.smul_mulVec, dotProduct_smul,
      zero_dotProduct, add_zero, smul_eq_mul]
    ring
  rw [hfun]
  convert hcomp.const_add ((r / 2) * Real.log s) using 1
  simp [Matrix.smul_mulVec]

/-- Partial derivative of `mvnPrecLogLik` with respect to `μᵢ` for symmetric `Q`:
`∂/∂μᵢ (-½ s (x - μ)ᵀ Q (x - μ)) = s (Q (x - μ))ᵢ`. -/
theorem hasDerivAt_mvnPrec_mu_coord (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ = Q)
    (r s : ℝ) (μ x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t => mvnPrecLogLik Q r s (Function.update μ i t) x)
      (s * (Q *ᵥ (x - μ)) i) (μ i) := by
  have hshift : ∀ t : ℝ, x - Function.update μ i t = Function.update (x - μ) i (x i - t) := by
    intro t
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hbase : HasDerivAt
      (fun u => hoistedQuad (s • Q) 0 (Function.update (x - μ) i u))
      (0 - ((s • Q) *ᵥ (x - μ)) i) ((x - μ) i) :=
    hasDerivAt_hoistedQuad_coord (s • Q) (by rw [Matrix.transpose_smul, hQ]) 0 (x - μ) i
  have hsub : HasDerivAt (fun t : ℝ => x i - t) (-1) (μ i) := by
    simpa using (hasDerivAt_id (μ i)).const_sub (x i)
  have hcomp : HasDerivAt
      (fun t => hoistedQuad (s • Q) 0 (Function.update (x - μ) i (x i - t)))
      ((0 - ((s • Q) *ᵥ (x - μ)) i) * (-1)) (μ i) := by
    simpa [Function.comp_def, Pi.sub_apply] using hbase.comp (μ i) hsub
  have hfun : (fun t => mvnPrecLogLik Q r s (Function.update μ i t) x) =
      (fun t => (r / 2) * Real.log s +
        hoistedQuad (s • Q) 0 (Function.update (x - μ) i (x i - t))) := by
    funext t
    simp only [mvnPrecLogLik, hoistedQuad, hshift, Matrix.smul_mulVec, dotProduct_smul,
      zero_dotProduct, add_zero, smul_eq_mul]
    ring
  rw [hfun]
  convert hcomp.const_add ((r / 2) * Real.log s) using 1
  simp [Matrix.smul_mulVec]

/-- Partial derivative of `mvnPrecLogLik` with respect to positive precision scale `s > 0`:
`∂/∂s (½ r log s - ½ s (x - μ)ᵀ Q (x - μ)) = r / (2 s) - ½ (x - μ)ᵀ Q (x - μ)`. -/
theorem hasDerivAt_mvnPrec_scale (Q : Matrix (Fin d) (Fin d) ℝ)
    (r s : ℝ) (hs : 0 < s) (μ x : Fin d → ℝ) :
    HasDerivAt (fun t => mvnPrecLogLik Q r t μ x)
      (r / (2 * s) - (1 / 2 : ℝ) * dotProduct (x - μ) (Q *ᵥ (x - μ))) s := by
  let q : ℝ := dotProduct (x - μ) (Q *ᵥ (x - μ))
  have h1 : HasDerivAt (fun t => (r / 2) * Real.log t) ((r / 2) * s⁻¹) s :=
    (Real.hasDerivAt_log hs.ne').const_mul (r / 2)
  have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * t * q) ((1 / 2 : ℝ) * q) s := by
    have : (fun t => (1 / 2 : ℝ) * t * q) = (fun t => ((1 / 2 : ℝ) * q) * t) := by
      funext t; ring
    rw [this]
    simpa using (hasDerivAt_id s).const_mul ((1 / 2 : ℝ) * q)
  have hsub : HasDerivAt (fun t => (r / 2) * Real.log t - (1 / 2 : ℝ) * t * q)
      ((r / 2) * s⁻¹ - (1 / 2 : ℝ) * q) s := h1.sub h2
  have hval : (r / 2) * s⁻¹ - (1 / 2 : ℝ) * q =
      r / (2 * s) - (1 / 2 : ℝ) * dotProduct (x - μ) (Q *ᵥ (x - μ)) := by
    dsimp only [q]
    ring
  rw [← hval]
  exact hsub

end QuadraticAndMvn

end Cascade.Transforms.IrAdjointsAndGp
