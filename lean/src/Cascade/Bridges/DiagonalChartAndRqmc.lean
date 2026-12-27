import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Chart Equivalence, Zero-Weight Responsibility Pruning, & RQMC Replicate Invariance

Formalizes the three mathematical equivalences and perturbation bounds backing the
Cascade v0.8 `MultiChartBridge` and `IntegralEstimate` runtime optimizations:

1. **Diagonal Chart & Cholesky Equivalence** (`diagonal_chart_equivalence`,
   `diagonal_cholesky_sqrt`):
   For positive coordinate scales `s : Fin d → ℝ`, the dense lower-triangular factor
   `L = Matrix.diagonal s` satisfies:
   - `L⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹)`;
   - `Real.log L.det = ∑ i, Real.log (s i)`;
   - forward map `(μ + L *ᵥ z) i = μ i + s i * z i`;
   - transpose Jacobian action `(Lᵀ *ᵥ g) i = s i * g i` and inverse transpose
     `((Lᵀ)⁻¹ *ᵥ v) i = v i / s i`;
   - whitened residual `(L⁻¹ *ᵥ (x - μ)) i = (x i - μ i) / s i`;
   - quadratic form `dotProduct (L⁻¹ *ᵥ (x - μ)) (L⁻¹ *ᵥ (x - μ)) = ∑ i, ((x i - μ i) / s i) ^ 2`.
   Moreover, for positive diagonal variances `v`, `L = Matrix.diagonal (Real.sqrt ∘ v)` is the
   exact Cholesky factor (`L * Lᵀ = Matrix.diagonal v`).

2. **Zero-Weight Responsibility Pruning Bound** (`responsibility_pruning_norm_bound`,
   `responsibility_pruning_log_threshold_bound`, `responsibility_pruning_exact_of_zero`):
   For a mixture score `∑ k, r k • g k` with nonnegative weights `r k = w k / ∑ j, w j`,
   skipping components `k ∉ S` with `r k ≤ ε` perturbs the score in any real normed space by
   at most `ε * ∑ k ∈ Sᶜ, ‖g k‖`, and equals `0` identically when every skipped weight is `0`.
   In log space, `l k - lq ≤ Real.log ε` implies `r k = Real.exp (l k - lq) ≤ ε`.

3. **Replicate-Order Invariance of Digital-Shift RQMC Estimators**
   (`pooledMean_perm_invariant`, `sampleVar_perm_invariant`,
   `pooledLogEvidence_perm_invariant`, `relVar_perm_invariant`):
   The pooled mean, empirical sample variance, log-space pooled evidence `logsumexp - log R`,
   and delta-method relative variance of `R` independent RQMC replicates are strictly invariant
   under every permutation `σ : Equiv.Perm (Fin R)`.
-/

noncomputable section

open scoped BigOperators Matrix

namespace Cascade.Bridges.DiagonalChartAndRqmc

/-! ## Section 1: Diagonal Chart & Diagonal Cholesky Equivalence -/

section DiagonalChart

variable {d : ℕ}

/-- Determinant of a positive diagonal matrix is strictly positive. -/
theorem diagonal_det_pos {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    0 < (Matrix.diagonal s).det := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hs i

/-- Exact inverse of a positive diagonal matrix: `(diag s)⁻¹ = diag (s⁻¹)`. -/
theorem diagonal_inv_eq {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) := by
  have hmul : Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [mul_inv_cancel₀ (hs i).ne']
    · simp [h]
  exact Matrix.inv_eq_right_inv hmul

/-- Log-determinant of a positive diagonal matrix is the sum of coordinate log-scales. -/
theorem diagonal_log_det_eq {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    Real.log (Matrix.diagonal s).det = ∑ i : Fin d, Real.log (s i) := by
  rw [Matrix.det_diagonal, Real.log_prod]
  intro i _
  exact (hs i).ne'

/-- Forward affine chart map for a diagonal scale factor. -/
theorem diagonal_forward_eq (μ s z : Fin d → ℝ) :
    μ + Matrix.diagonal s *ᵥ z = fun i => μ i + s i * z i := by
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Transpose action of a diagonal scale factor. -/
theorem diagonal_transpose_mulVec_eq (s g : Fin d → ℝ) :
    (Matrix.diagonal s)ᵀ *ᵥ g = fun i => s i * g i := by
  ext i
  simp [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]

/-- Inverse transpose action `L⁻ᵀ v` of a positive diagonal scale factor. -/
theorem diagonal_inv_transpose_mulVec_eq {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) (v : Fin d → ℝ) :
    ((Matrix.diagonal s)ᵀ)⁻¹ *ᵥ v = fun i => v i / s i := by
  rw [Matrix.diagonal_transpose, diagonal_inv_eq hs]
  ext i
  simp [Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- Whitened residual `L⁻¹ (x - μ)` for a positive diagonal scale factor. -/
theorem diagonal_whitened_eq {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) (μ x : Fin d → ℝ) :
    (Matrix.diagonal s)⁻¹ *ᵥ (x - μ) = fun i => (x i - μ i) / s i := by
  rw [diagonal_inv_eq hs]
  ext i
  simp [Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- Squared Mahalanobis norm `‖L⁻¹ (x - μ)‖²` for a positive diagonal scale factor. -/
theorem diagonal_quadForm_eq {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) (μ x : Fin d → ℝ) :
    dotProduct ((Matrix.diagonal s)⁻¹ *ᵥ (x - μ)) ((Matrix.diagonal s)⁻¹ *ᵥ (x - μ)) =
      ∑ i : Fin d, ((x i - μ i) / s i) ^ 2 := by
  rw [diagonal_whitened_eq hs]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Complete diagonal chart equivalence bundling inverse, log-determinant, forward map,
transpose actions, whitened residual, and quadratic form. -/
theorem diagonal_chart_equivalence {s : Fin d → ℝ} (hs : ∀ i, 0 < s i)
    (μ x z g v : Fin d → ℝ) :
    (Matrix.diagonal s)⁻¹ = Matrix.diagonal (fun i => (s i)⁻¹) ∧
    Real.log (Matrix.diagonal s).det = ∑ i : Fin d, Real.log (s i) ∧
    (μ + Matrix.diagonal s *ᵥ z = fun i => μ i + s i * z i) ∧
    ((Matrix.diagonal s)ᵀ *ᵥ g = fun i => s i * g i) ∧
    (((Matrix.diagonal s)ᵀ)⁻¹ *ᵥ v = fun i => v i / s i) ∧
    ((Matrix.diagonal s)⁻¹ *ᵥ (x - μ) = fun i => (x i - μ i) / s i) ∧
    dotProduct ((Matrix.diagonal s)⁻¹ *ᵥ (x - μ)) ((Matrix.diagonal s)⁻¹ *ᵥ (x - μ)) =
      ∑ i : Fin d, ((x i - μ i) / s i) ^ 2 :=
  ⟨diagonal_inv_eq hs,
   diagonal_log_det_eq hs,
   diagonal_forward_eq μ s z,
   diagonal_transpose_mulVec_eq s g,
   diagonal_inv_transpose_mulVec_eq hs v,
   diagonal_whitened_eq hs μ x,
   diagonal_quadForm_eq hs μ x⟩

/-- Exact `O(D)` Cholesky factorization of a positive diagonal covariance matrix via `Real.sqrt`:
`L * Lᵀ = diag v` for `L = diag (√v)`. -/
theorem diagonal_cholesky_sqrt {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    Matrix.diagonal (fun i => Real.sqrt (v i)) *
      (Matrix.diagonal (fun i => Real.sqrt (v i)))ᵀ = Matrix.diagonal v := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (hv i).le

end DiagonalChart

/-! ## Section 2: Zero-Weight Responsibility Pruning Bound -/

section ResponsibilityPruning

variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized mixture responsibilities `r_k = w_k / ∑_j w_j`. -/
def responsibility (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  w k / ∑ j : Fin K, w j

/-- Full mixture score `∑_k r_k g_k`. -/
def fullScore (r : Fin K → ℝ) (g : Fin K → E) : E :=
  ∑ k : Fin K, r k • g k

/-- Pruned mixture score over a kept subset `S ⊆ Fin K`. -/
def prunedScore (S : Finset (Fin K)) (r : Fin K → ℝ) (g : Fin K → E) : E :=
  ∑ k ∈ S, r k • g k

/-- Responsibilities are nonnegative whenever weights are nonnegative and sum positively. -/
theorem responsibility_nonneg {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hW : 0 < ∑ j : Fin K, w j) (k : Fin K) :
    0 ≤ responsibility w k :=
  div_nonneg (hw k) hW.le

/-- Exact score discrepancy equals the sum of skipped components `k ∈ Sᶜ`. -/
theorem score_sub_prunedScore (S : Finset (Fin K)) (r : Fin K → ℝ) (g : Fin K → E) :
    fullScore r g - prunedScore S r g = ∑ k ∈ Sᶜ, r k • g k := by
  unfold fullScore prunedScore
  rw [← Finset.sum_add_sum_compl S (fun k => r k • g k)]
  abel

/-- Norm perturbation bound: skipping components `k ∈ Sᶜ` with `0 ≤ r k ≤ ε` perturbs the
mixture score by at most `ε * ∑_{k ∈ Sᶜ} ‖g k‖`. -/
theorem responsibility_pruning_norm_bound (S : Finset (Fin K)) {r : Fin K → ℝ}
    (hr_nonneg : ∀ k, 0 ≤ r k) {ε : ℝ} (hprune : ∀ k ∈ Sᶜ, r k ≤ ε) (g : Fin K → E) :
    ‖fullScore r g - prunedScore S r g‖ ≤ ε * ∑ k ∈ Sᶜ, ‖g k‖ := by
  rw [score_sub_prunedScore]
  calc
    ‖∑ k ∈ Sᶜ, r k • g k‖
      ≤ ∑ k ∈ Sᶜ, ‖r k • g k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Sᶜ, r k * ‖g k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hr_nonneg k)]
    _ ≤ ∑ k ∈ Sᶜ, ε * ‖g k‖ := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hprune k hk) (norm_nonneg _)
    _ = ε * ∑ k ∈ Sᶜ, ‖g k‖ := by
          rw [Finset.mul_sum]

/-- Exact zero-error pruning: if every skipped component has zero responsibility, the pruned
score equals the full score identically. -/
theorem responsibility_pruning_exact_of_zero (S : Finset (Fin K)) {r : Fin K → ℝ}
    (hzero : ∀ k ∈ Sᶜ, r k = 0) (g : Fin K → E) :
    prunedScore S r g = fullScore r g := by
  have hdiff : fullScore r g - prunedScore S r g = 0 := by
    rw [score_sub_prunedScore]
    exact Finset.sum_eq_zero fun k hk => by rw [hzero k hk, zero_smul]
  exact (sub_eq_zero.mp hdiff).symm

/-- Log-space responsibility identity: `exp(l_k - logsumexp l) = exp(l_k) / ∑_j exp(l_j)`. -/
theorem exp_sub_logSumExp_eq_responsibility (hK : 0 < K) (l : Fin K → ℝ) (k : Fin K) :
    Real.exp (l k - Real.log (∑ j : Fin K, Real.exp (l j))) =
      responsibility (fun j => Real.exp (l j)) k := by
  have hsum_pos : 0 < ∑ j : Fin K, Real.exp (l j) := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Finset.sum_pos (fun j _ => Real.exp_pos (l j)) Finset.univ_nonempty
  unfold responsibility
  rw [Real.exp_sub, Real.exp_log hsum_pos]

/-- Log-space pruning bound: skipping components with `l_k - lq ≤ log ε` (where
`lq = log ∑_j exp(l_j)` and `ε > 0`) perturbs the mixture score by at most
`ε * ∑_{k ∈ Sᶜ} ‖g_k‖`. -/
theorem responsibility_pruning_log_threshold_bound (hK : 0 < K) (S : Finset (Fin K))
    (l : Fin K → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hprune : ∀ k ∈ Sᶜ, l k - Real.log (∑ j : Fin K, Real.exp (l j)) ≤ Real.log ε)
    (g : Fin K → E) :
    ‖fullScore (responsibility (fun j => Real.exp (l j))) g -
      prunedScore S (responsibility (fun j => Real.exp (l j))) g‖ ≤
      ε * ∑ k ∈ Sᶜ, ‖g k‖ := by
  have hsum_pos : 0 < ∑ j : Fin K, Real.exp (l j) := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Finset.sum_pos (fun j _ => Real.exp_pos (l j)) Finset.univ_nonempty
  refine responsibility_pruning_norm_bound S
    (fun k => responsibility_nonneg (fun j => (Real.exp_pos (l j)).le) hsum_pos k) ?_ g
  intro k hk
  rw [← exp_sub_logSumExp_eq_responsibility hK l k]
  calc
    Real.exp (l k - Real.log (∑ j : Fin K, Real.exp (l j)))
      ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (hprune k hk)
    _ = ε := Real.exp_log hε

end ResponsibilityPruning

/-! ## Section 3: Replicate-Order Invariance of Digital-Shift RQMC Estimates -/

section RqmcReplicateInvariance

variable {R : ℕ}

/-- Pooled mean across `R` independent RQMC replicates: `(1/R) ∑_r Î_r`. -/
def pooledMean (est : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R, est r) / (R : ℝ)

/-- Empirical sample variance across `R` independent RQMC replicates:
`(1/(R - 1)) ∑_r (Î_r - Î̄)²`. -/
def sampleVar (est : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R, (est r - pooledMean est) ^ 2) / ((R : ℝ) - 1)

/-- Log-space pooled evidence across `R` replicates: `log(∑_r exp(logZ_r)) - log R`. -/
def pooledLogEvidence (logZ : Fin R → ℝ) : ℝ :=
  Real.log (∑ r : Fin R, Real.exp (logZ r)) - Real.log (R : ℝ)

/-- Delta-method relative variance of `logZ` across `R` replicates:
`(1/(R - 1)) ∑_r (exp(logZ_r - logZ_hat) - 1)²`. -/
def relVar (logZ : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R, (Real.exp (logZ r - pooledLogEvidence logZ) - 1) ^ 2) / ((R : ℝ) - 1)

/-- The pooled RQMC mean is invariant under any permutation (parallel scheduling) of replicates. -/
theorem pooledMean_perm_invariant (est : Fin R → ℝ) (σ : Equiv.Perm (Fin R)) :
    pooledMean (est ∘ σ) = pooledMean est := by
  unfold pooledMean
  congr 1
  exact Equiv.sum_comp σ est

/-- The empirical replicate sample variance is invariant under any permutation of replicates. -/
theorem sampleVar_perm_invariant (est : Fin R → ℝ) (σ : Equiv.Perm (Fin R)) :
    sampleVar (est ∘ σ) = sampleVar est := by
  unfold sampleVar
  rw [pooledMean_perm_invariant est σ]
  congr 1
  exact Equiv.sum_comp σ (fun r => (est r - pooledMean est) ^ 2)

/-- The log-space pooled evidence is invariant under any permutation of replicates. -/
theorem pooledLogEvidence_perm_invariant (logZ : Fin R → ℝ) (σ : Equiv.Perm (Fin R)) :
    pooledLogEvidence (logZ ∘ σ) = pooledLogEvidence logZ := by
  unfold pooledLogEvidence
  congr 2
  exact Equiv.sum_comp σ (fun r => Real.exp (logZ r))

/-- The delta-method relative variance of `logZ` is invariant under any permutation of replicates. -/
theorem relVar_perm_invariant (logZ : Fin R → ℝ) (σ : Equiv.Perm (Fin R)) :
    relVar (logZ ∘ σ) = relVar logZ := by
  unfold relVar
  rw [pooledLogEvidence_perm_invariant logZ σ]
  congr 1
  exact Equiv.sum_comp σ (fun r => (Real.exp (logZ r - pooledLogEvidence logZ) - 1) ^ 2)

end RqmcReplicateInvariance

end Cascade.Bridges.DiagonalChartAndRqmc
