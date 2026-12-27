import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Algebraic & Analytic Identities for Fast `CascadeFlow`, `CascadeMdn`, and `CascadeDeepSetSbi`

This module formalizes the four exact algebraic/analytic identities underlying the Win #35
acceleration of `crates/numenomics-algo/src/cascade_sbi.rs`:

1. **Row-Major / Column-Major Matmul Duality (`LinearLayer` & `apply_rot_batch`)**:
   - `(W * Xᵀ)ᵀ = X * Wᵀ` and `(X * Wᵀ)ᵀ = W * Xᵀ` (forward GEMM & batched rotation).
   - `(Wᵀ * dYᵀ)ᵀ = dY * W` and `(Xᵀ * dY)ᵀ = dYᵀ * X` (backward input & weight GEMMs).
2. **RQS `O(1)` Softmax Pullback & Active-Bin Locality (`RqsCoordCache`)**:
   - For piecewise-constant upstream gradient `bar_p[j] = c_xk` (`j < k`), `c_wk` (`j = k`), `0` (`j > k`),
     `∑_{j < K} p[j] * bar_p[j] = (∑_{j < k} p[j]) * c_xk + p[k] * c_wk`.
   - Softmax VJP rows sum to zero when `∑ p[j] = 1`.
   - Spline output and log-derivative inside active bin `k` depend only on the two adjacent knot
     derivatives `(d_k, d_{k+1})`, so lazy 2-knot `softplus` unpacking is algebraically identical to
     unpacking all `K + 1` knots.
3. **SiLU Cached-Sigmoid Derivative Identity**:
   - For `s = σ(z) = 1 / (1 + exp(-z))` and `silu(z) = z * s`,
     `silu'(z) = s * (1 + z * (1 - s))`.
4. **MDN Affine Precision Fusion (`CompiledMdnHead`)**:
   - `L_k ((θ - μ_θ) ⊘ σ_θ - μ_k) = (L_k diag(σ_θ⁻¹)) θ - L_k (μ_θ ⊘ σ_θ + μ_k)`,
     both per-vector and in batched matrix form preserving exact Mahalanobis quadratic forms.
-/

noncomputable section

open Matrix Finset
open scoped BigOperators

namespace Cascade.Transforms.CascadeSbiFastIdentities

/-! ## 1. Row-Major / Column-Major Matmul Duality -/

/-- Forward duality: `(W * Xᵀ)ᵀ = X * Wᵀ`.
Interpreting row-major `X[B, I]` as column-major `Xᵀ[I, B]` and row-major `W[O, I]` as
column-major `Wᵀ[I, O]`, computing column-major `Yᵀ = (Wᵀ)ᵀ * Xᵀ = W * Xᵀ` yields row-major
`Y = X * Wᵀ` with zero copies. -/
theorem matmul_forward_duality {b m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (X : Matrix (Fin b) (Fin k) ℝ) :
    (W * Xᵀ)ᵀ = X * Wᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Reverse orientation of forward duality: `(X * Wᵀ)ᵀ = W * Xᵀ`. -/
theorem matmul_forward_duality_symm {b m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (X : Matrix (Fin b) (Fin k) ℝ) :
    (X * Wᵀ)ᵀ = W * Xᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Backward input-gradient duality: `(Wᵀ * dYᵀ)ᵀ = dY * W`.
Computes row-major `dX = dY * W` directly in column-major layout as `dXᵀ = Wᵀ * dYᵀ`. -/
theorem matmul_backward_dx_duality {b m k : ℕ}
    (W : Matrix (Fin m) (Fin k) ℝ) (dY : Matrix (Fin b) (Fin m) ℝ) :
    (Wᵀ * dYᵀ)ᵀ = dY * W := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Backward weight-gradient duality: `(Xᵀ * dY)ᵀ = dYᵀ * X`.
Computes row-major `dW = dYᵀ * X` directly in column-major layout as `dWᵀ = Xᵀ * (dYᵀ)ᵀ`. -/
theorem matmul_backward_dw_duality {b m k : ℕ}
    (X : Matrix (Fin b) (Fin k) ℝ) (dY : Matrix (Fin b) (Fin m) ℝ) :
    (Xᵀ * dY)ᵀ = dYᵀ * X := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Batched rotation duality: row `r` of `U * Qᵀ` equals `Q *ᵥ (row r of U)`,
and row `r` of `U * Q` equals `Qᵀ *ᵥ (row r of U)`. -/
theorem batched_rot_row_eq {b d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin b) (Fin d) ℝ) (r : Fin b) :
    (U * Qᵀ) r = Q *ᵥ (U r) ∧ (U * Q) r = Qᵀ *ᵥ (U r) := by
  constructor <;> funext i <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-! ## 2. RQS `O(1)` Softmax Pullback & Active-Bin Locality -/

/-- Piecewise-constant upstream width/height probability gradient for active bin `k`:
`c_xk` for bins strictly before `k`, `c_wk` for bin `k`, and `0` for bins strictly after `k`. -/
def rqsUpstreamGrad {K : ℕ} (k : Fin K) (c_xk c_wk : ℝ) (j : Fin K) : ℝ :=
  if j.val < k.val then c_xk else if j = k then c_wk else 0

/-- Cumulative probability strictly before active bin `k`: `∑_{j < k} p[j]`. -/
def rqsCumProb {K : ℕ} (p : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < k.val), p j

/-- `O(1)` RQS softmax pullback dot-product identity:
`∑_{j < K} p[j] * bar_p[j] = (∑_{j < k} p[j]) * c_xk + p[k] * c_wk`. -/
theorem rqs_softmax_pullback_dot {K : ℕ} (k : Fin K) (p : Fin K → ℝ) (c_xk c_wk : ℝ) :
    (∑ j : Fin K, p j * rqsUpstreamGrad k c_xk c_wk j) =
      rqsCumProb p k * c_xk + p k * c_wk := by
  have hsplit :
      (∑ j : Fin K, p j * rqsUpstreamGrad k c_xk c_wk j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < k.val), p j * c_xk) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬(j.val < k.val)),
        p j * (if j = k then c_wk else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin K => j.val < k.val)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2
      simp [rqsUpstreamGrad, hlt]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hnlt : ¬(j.val < k.val) := (Finset.mem_filter.mp hj).2
      simp [rqsUpstreamGrad, hnlt]
  rw [hsplit]
  have hleft :
      (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < k.val), p j * c_xk) =
      rqsCumProb p k * c_xk := by
    rw [rqsCumProb, Finset.sum_mul]
  have hright :
      (∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬(j.val < k.val)),
        p j * (if j = k then c_wk else 0)) = p k * c_wk := by
    have hmem : k ∈ Finset.univ.filter (fun j : Fin K => ¬(j.val < k.val)) := by
      simp
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd hmem hk
  rw [hleft, hright]

/-- Softmax pullback preserves zero sum (`∑_j d_raw[j] = 0`) whenever `∑_j p[j] = 1`. -/
theorem rqs_softmax_pullback_sum_zero {K : ℕ} (k : Fin K) (p : Fin K → ℝ)
    (hp : ∑ j : Fin K, p j = 1) (c_xk c_wk : ℝ) :
    (∑ j : Fin K,
      p j * (rqsUpstreamGrad k c_xk c_wk j - (rqsCumProb p k * c_xk + p k * c_wk))) = 0 := by
  have hdot := rqs_softmax_pullback_dot k p c_xk c_wk
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, hdot, sub_self]

/-- Normalized rational-quadratic spline output inside a single bin given local parameters
`(y_k, h, s, d0, d1, xi)`. -/
def rqsBinForward (y_k h s d0 d1 xi : ℝ) : ℝ :=
  let xi_om := xi * (1 - xi)
  let num := s * xi * xi + d0 * xi_om
  let den := s + (d1 + d0 - 2 * s) * xi_om
  y_k + h * (num / den)

/-- Normalized rational-quadratic spline log-derivative inside a single bin given local parameters
`(s, d0, d1, xi)`. -/
def rqsBinLogDeriv (s d0 d1 xi : ℝ) : ℝ :=
  let one_m_xi := 1 - xi
  let xi_om := xi * one_m_xi
  let den := s + (d1 + d0 - 2 * s) * xi_om
  let deriv_num := d1 * xi * xi + 2 * s * xi_om + d0 * one_m_xi * one_m_xi
  2 * Real.log s + Real.log deriv_num - 2 * Real.log den

/-- Full-knot evaluation inside bin `k : Fin K` taking the entire derivative table
`derivs : Fin (K + 1) → ℝ`. -/
def rqsEvalWithAllDerivs {K : ℕ} (k : Fin K) (y_k h s xi : ℝ)
    (derivs : Fin (K + 1) → ℝ) : ℝ × ℝ :=
  (rqsBinForward y_k h s (derivs k.castSucc) (derivs k.succ) xi,
   rqsBinLogDeriv s (derivs k.castSucc) (derivs k.succ) xi)

/-- Active-bin locality: spline output and log-derivative inside bin `k` depend solely on the two
adjacent knot derivatives `(d_k, d_{k+1})`. Consequently, computing `softplus` lazily for knots
`k` and `k + 1` only is algebraically identical to unpacking all `K + 1` knot derivatives. -/
theorem rqs_active_bin_locality {K : ℕ} (k : Fin K) (y_k h s xi : ℝ)
    (d d' : Fin (K + 1) → ℝ)
    (h0 : d k.castSucc = d' k.castSucc) (h1 : d k.succ = d' k.succ) :
    rqsEvalWithAllDerivs k y_k h s xi d = rqsEvalWithAllDerivs k y_k h s xi d' := by
  simp [rqsEvalWithAllDerivs, h0, h1]

/-! ## 3. SiLU Cached-Sigmoid Derivative Identity -/

/-- Logistic sigmoid `σ(z) = 1 / (1 + exp(-z))`. -/
def sigmoid (z : ℝ) : ℝ :=
  1 / (1 + Real.exp (-z))

/-- SiLU / Swish activation `silu(z) = z * σ(z)`. -/
def silu (z : ℝ) : ℝ :=
  z * sigmoid z

theorem one_add_exp_neg_pos (z : ℝ) : 0 < 1 + Real.exp (-z) := by
  linarith [Real.exp_pos (-z)]

theorem sigmoid_pos (z : ℝ) : 0 < sigmoid z :=
  div_pos one_pos (one_add_exp_neg_pos z)

theorem sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  rw [sigmoid, div_lt_one (one_add_exp_neg_pos z)]
  linarith [Real.exp_pos (-z)]

theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = Real.exp (-z) / (1 + Real.exp (-z)) := by
  have hne : (1 + Real.exp (-z)) ≠ 0 := (one_add_exp_neg_pos z).ne'
  rw [sigmoid]
  field_simp [hne]
  ring

theorem hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  have hne : (1 + Real.exp (-z)) ≠ 0 := (one_add_exp_neg_pos z).ne'
  have hden : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
      h1.exp
    simpa [mul_neg, mul_one] using h2.const_add 1
  have hinv : HasDerivAt (fun t => (1 + Real.exp (-t))⁻¹)
      (-(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2) z := hden.inv hne
  have hfun : (fun t => (1 + Real.exp (-t))⁻¹) = sigmoid := by
    funext t
    simp [sigmoid]
  rw [hfun] at hinv
  have hval : -(-Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2 = sigmoid z * (1 - sigmoid z) := by
    rw [one_sub_sigmoid, sigmoid]
    field_simp [hne]
  rwa [hval] at hinv

/-- Cached-sigmoid SiLU derivative identity:
`silu'(z) = s * (1 + z * (1 - s))` where `s = σ(z)`.
Caching `s = σ(z)` during the forward pass allows exact backward differentiation with zero
`exp()` evaluations. -/
theorem hasDerivAt_silu (z : ℝ) :
    HasDerivAt silu (sigmoid z * (1 + z * (1 - sigmoid z))) z := by
  have hmul : HasDerivAt silu
      (1 * sigmoid z + z * (sigmoid z * (1 - sigmoid z))) z :=
    (hasDerivAt_id z).mul (hasDerivAt_sigmoid z)
  have hval : 1 * sigmoid z + z * (sigmoid z * (1 - sigmoid z)) =
      sigmoid z * (1 + z * (1 - sigmoid z)) := by ring
  rwa [hval] at hmul

theorem deriv_silu (z : ℝ) :
    deriv silu z = sigmoid z * (1 + z * (1 - sigmoid z)) :=
  (hasDerivAt_silu z).deriv

/-! ## 4. MDN Affine Precision Fusion (`CompiledMdnHead`) -/

/-- Fused precision matrix `A_k = L_k * diag(σ_θ⁻¹)` mapping raw `θ` directly to whitened space. -/
def mdnFusedMat {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (sd_th : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  L * Matrix.diagonal (fun j => (sd_th j)⁻¹)

/-- Fused whitened offset `b_k = L_k * (μ_θ ⊘ σ_θ + μ_k)`. -/
def mdnFusedBias {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (mu_th sd_th mu_k : Fin d → ℝ) : Fin d → ℝ :=
  L *ᵥ (fun j => mu_th j / sd_th j + mu_k j)

/-- Per-vector MDN affine precision fusion:
`L_k ((θ - μ_θ) ⊘ σ_θ - μ_k) = (L_k diag(σ_θ⁻¹)) θ - L_k (μ_θ ⊘ σ_θ + μ_k)`. -/
theorem mdn_affine_precision_fusion {d : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ)
    (mu_th sd_th mu_k theta : Fin d → ℝ) :
    L *ᵥ (fun j => (theta j - mu_th j) / sd_th j - mu_k j) =
      mdnFusedMat L sd_th *ᵥ theta - mdnFusedBias L mu_th sd_th mu_k := by
  rw [mdnFusedMat, mdnFusedBias, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal fun j => (sd_th j)⁻¹) *ᵥ theta =
      fun j => (sd_th j)⁻¹ * theta j := by
    funext j
    exact Matrix.mulVec_diagonal _ _ j
  rw [hdiag]
  funext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Batched MDN affine precision fusion: for a batch `Θ[n, d]`, row `r` of `Θ * A_kᵀ` minus `b_k`
equals `L_k ((Θ_r - μ_θ) ⊘ σ_θ - μ_k)` and preserves the exact Mahalanobis quadratic form
`‖z_r‖₂²`. -/
theorem mdn_affine_precision_fusion_batch {n d : ℕ}
    (L : Matrix (Fin d) (Fin d) ℝ)
    (mu_th sd_th mu_k : Fin d → ℝ)
    (Theta : Matrix (Fin n) (Fin d) ℝ) (r : Fin n) :
    let A := mdnFusedMat L sd_th
    let b := mdnFusedBias L mu_th sd_th mu_k
    let z_orig := L *ᵥ (fun j => (Theta r j - mu_th j) / sd_th j - mu_k j)
    let z_fused := (Theta * Aᵀ) r - b
    z_fused = z_orig ∧ (∑ i : Fin d, (z_fused i) ^ 2) = (∑ i : Fin d, (z_orig i) ^ 2) := by
  dsimp only
  have hrow : (Theta * (mdnFusedMat L sd_th)ᵀ) r = mdnFusedMat L sd_th *ᵥ (Theta r) :=
    (batched_rot_row_eq (mdnFusedMat L sd_th) Theta r).1
  have hz : (Theta * (mdnFusedMat L sd_th)ᵀ) r - mdnFusedBias L mu_th sd_th mu_k =
      L *ᵥ (fun j => (Theta r j - mu_th j) / sd_th j - mu_k j) := by
    rw [hrow, mdn_affine_precision_fusion]
  exact ⟨hz, by rw [hz]⟩

end Cascade.Transforms.CascadeSbiFastIdentities
