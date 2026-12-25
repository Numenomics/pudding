import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Algebraic Identities for BLAS-3 TCE (`stein_zv`, `metric_adapt`) and `StateGraph::mbar`

Formalizes the three exact algebraic identities underlying the 10WH Win #9 BLAS-3 and
`O(K^3)` reformulations in `numenomics-vnext`:

1. **Additive K-Fold Cross-Validation Gram Subtraction (`stein_zv`)**:
   For any finite sample partitioned into disjoint folds `foldOf : ι → Fin K`, the
   leave-fold-`j`-out Gram matrix, RHS, centered RHS, and column sum-of-squares equal
   the total minus fold `j` (`G_tot - G_j`, `R_tot - R_j`, `diag(G_tot - G_j)`),
   certifying exact equivalence and zero validation-fold leakage in column RMS scaling.
2. **MBAR Factored `O(K^3)` Asymptotic Covariance (`state_graph::mbar`)**:
   Given the eigendecomposition `M^+ = U diag(lam^+) U^T`, the naive `O(K^4)` sum
   `(V Σ M^+ Σ V^T)_{ij}` equals `(A diag(lam^+) A^T)_{ij}` with `A = V Σ U`, is
   symmetric, and is positive semidefinite whenever `lam^+ ≥ 0`. Gauge-fixing onto
   state `0` preserves all pairwise difference variances for symmetric `Θ`.
3. **Orthonormal Basis Eigenvalue Preservation for Whitened Metric (`metric_adapt`)**:
   For orthonormal `U` (`U^T U = I`) and positive definite `Sw, Gw`, every column
   `u_m` satisfies `u_m^T Sw u_m > 0` and `u_m^T Gw u_m > 0`, giving strictly positive
   geometric-mean eigenvalues `lam_m = √((u_m^T Sw u_m) / (u_m^T Gw u_m)) > 0`,
   log-space equality `exp((log v - log g) / 2) = √(v / g)`, and SPD preservation of
   the low-rank whitened metric `I + ∑_m (lam_m - 1) u_m u_m^T`.
-/

noncomputable section

open Real Matrix Finset
open scoped BigOperators

namespace Cascade.Bridges.TceMbarIdentities

/-- Adjointness of `mulVec` and `transpose.mulVec` under `dotProduct`. -/
private lemma dotProduct_mulVec_eq_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    dotProduct x (A.mulVec y) = dotProduct (Aᵀ.mulVec x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  trans ∑ i : Fin m, ∑ j : Fin n, x i * A i j * y j
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ## 1. Additive K-Fold Cross-Validation Gram Subtraction Identity -/

section KFoldGram

variable {ι : Type*} [Fintype ι]
variable {K p q : ℕ}

/-- Total weighted Gram matrix across all samples. -/
def totalGram (w : ι → ℝ) (φ : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => ∑ i : ι, w i * φ i a * φ i b

/-- Per-fold weighted Gram matrix for fold `f`. -/
def foldGram (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (f : Fin K) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => ∑ i ∈ Finset.univ.filter (fun i => foldOf i = f), w i * φ i a * φ i b

/-- Leave-fold-`j`-out training Gram matrix. -/
def trainGram (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (j : Fin K) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b => ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a * φ i b

/-- Total weighted cross-covariance RHS across all samples. -/
def totalRhs (w : ι → ℝ) (φ : ι → Fin p → ℝ) (y : ι → Fin q → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a t => ∑ i : ι, w i * φ i a * y i t

/-- Per-fold weighted cross-covariance RHS for fold `f`. -/
def foldRhs (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (y : ι → Fin q → ℝ) (f : Fin K) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a t => ∑ i ∈ Finset.univ.filter (fun i => foldOf i = f), w i * φ i a * y i t

/-- Leave-fold-`j`-out training RHS. -/
def trainRhs (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (y : ι → Fin q → ℝ)
    (j : Fin K) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun a t => ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a * y i t

/-- Leave-fold-`j`-out training weighted sum of squares for basis column `a`. -/
def trainColSq (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (j : Fin K) (a : Fin p) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * (φ i a) ^ 2

/-- Per-fold weighted sum of basis column `a`. -/
def foldPhiSum (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (f : Fin K) (a : Fin p) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => foldOf i = f), w i * φ i a

/-- Total weighted sum of basis column `a`. -/
def totalPhiSum (w : ι → ℝ) (φ : ι → Fin p → ℝ) (a : Fin p) : ℝ :=
  ∑ i : ι, w i * φ i a

/-- Helper: summing a function over all folds equals summing over `univ`. -/
private lemma sum_folds_eq_total (foldOf : ι → Fin K) (g : ι → ℝ) :
    ∑ f : Fin K, ∑ i ∈ Finset.univ.filter (fun i => foldOf i = f), g i = ∑ i : ι, g i := by
  simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := foldOf) (fun _ _ => Finset.mem_univ _) g)

/-- Helper: summing over `{i | foldOf i ≠ j}` equals total minus `{i | foldOf i = j}`. -/
private lemma sum_ne_fold_eq_sub (foldOf : ι → Fin K) (g : ι → ℝ) (j : Fin K) :
    ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), g i =
      (∑ i : ι, g i) - ∑ i ∈ Finset.univ.filter (fun i => foldOf i = j), g i := by
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => foldOf i = j) g
  linarith

/-- Total Gram matrix decomposes as the exact sum of per-fold Gram matrices. -/
theorem kfold_totalGram_eq_sum (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) :
    ∑ f : Fin K, foldGram foldOf w φ f = totalGram w φ := by
  ext a b
  simp only [Matrix.sum_apply, foldGram, totalGram, Matrix.of_apply]
  exact sum_folds_eq_total foldOf (fun i => w i * φ i a * φ i b)

/-- Total RHS decomposes as the exact sum of per-fold RHS matrices. -/
theorem kfold_totalRhs_eq_sum (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ)
    (y : ι → Fin q → ℝ) :
    ∑ f : Fin K, foldRhs foldOf w φ y f = totalRhs w φ y := by
  ext a t
  simp only [Matrix.sum_apply, foldRhs, totalRhs, Matrix.of_apply]
  exact sum_folds_eq_total foldOf (fun i => w i * φ i a * y i t)

/-- Leave-fold-`j`-out training Gram equals `G_tot - G_j`. -/
theorem kfold_gram_sub_eq (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (j : Fin K) :
    trainGram foldOf w φ j = totalGram w φ - foldGram foldOf w φ j := by
  ext a b
  simp only [trainGram, totalGram, foldGram, Matrix.sub_apply, Matrix.of_apply]
  exact sum_ne_fold_eq_sub foldOf (fun i => w i * φ i a * φ i b) j

/-- Leave-fold-`j`-out training RHS equals `R_tot - R_j`. -/
theorem kfold_rhs_sub_eq (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ)
    (y : ι → Fin q → ℝ) (j : Fin K) :
    trainRhs foldOf w φ y j = totalRhs w φ y - foldRhs foldOf w φ y j := by
  ext a t
  simp only [trainRhs, totalRhs, foldRhs, Matrix.sub_apply, Matrix.of_apply]
  exact sum_ne_fold_eq_sub foldOf (fun i => w i * φ i a * y i t) j

/-- Leave-fold-`j`-out training column weighted sum of squares equals `(G_tot - G_j)_{aa}`,
certifying zero validation-fold leakage in training-fold RMS scaling. -/
theorem kfold_colSq_eq_diag_sub (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ)
    (j : Fin K) (a : Fin p) :
    trainColSq foldOf w φ j a = (totalGram w φ - foldGram foldOf w φ j) a a := by
  rw [← kfold_gram_sub_eq]
  simp only [trainColSq, trainGram, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Centered and RMS-scaled leave-fold-`j`-out RHS equals the exact algebraic combination of
`R_tot - R_j` and `phiSum_tot - phiSum_j`. -/
theorem kfold_centered_rhs_sub_eq (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ)
    (y : ι → Fin q → ℝ) (j : Fin K) (d_a μ : ℝ) (a : Fin p) (t : Fin q) :
    ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j),
        w i * (d_a * φ i a) * (y i t - μ) =
      d_a * ((totalRhs w φ y - foldRhs foldOf w φ y j) a t -
        μ * (totalPhiSum w φ a - foldPhiSum foldOf w φ j a)) := by
  have h1 :
      ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j),
          w i * (d_a * φ i a) * (y i t - μ) =
        d_a * (∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a * y i t -
          μ * ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a) := by
    rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1]
  have hr : ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a * y i t =
      (totalRhs w φ y - foldRhs foldOf w φ y j) a t := by
    have := congrArg (fun M => M a t) (kfold_rhs_sub_eq foldOf w φ y j)
    simpa [trainRhs] using this
  have hp : ∑ i ∈ Finset.univ.filter (fun i => foldOf i ≠ j), w i * φ i a =
      totalPhiSum w φ a - foldPhiSum foldOf w φ j a := by
    simpa [totalPhiSum, foldPhiSum] using sum_ne_fold_eq_sub foldOf (fun i => w i * φ i a) j
  rw [hr, hp]

/-- Training Gram matrix `G_tot - G_j` is symmetric. -/
theorem kfold_gram_sub_isSymm (foldOf : ι → Fin K) (w : ι → ℝ) (φ : ι → Fin p → ℝ) (j : Fin K) :
    (totalGram w φ - foldGram foldOf w φ j).IsSymm := by
  rw [← kfold_gram_sub_eq]
  ext a b
  simp only [Matrix.transpose_apply, trainGram, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Training Gram matrix `G_tot - G_j` is positive semidefinite for nonnegative weights. -/
theorem kfold_gram_sub_psd (foldOf : ι → Fin K) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (φ : ι → Fin p → ℝ) (j : Fin K) (x : Fin p → ℝ) :
    0 ≤ dotProduct x ((totalGram w φ - foldGram foldOf w φ j).mulVec x) := by
  rw [← kfold_gram_sub_eq]
  let S := Finset.univ.filter (fun i => foldOf i ≠ j)
  have h : dotProduct x ((trainGram foldOf w φ j).mulVec x) =
      ∑ i ∈ S, w i * (∑ a : Fin p, x a * φ i a) ^ 2 := by
    calc dotProduct x ((trainGram foldOf w φ j).mulVec x)
        = ∑ a : Fin p, ∑ b : Fin p, ∑ i ∈ S, w i * (x a * φ i a) * (x b * φ i b) := by
          simp only [dotProduct, Matrix.mulVec, trainGram, Matrix.of_apply, S]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ a : Fin p, ∑ i ∈ S, ∑ b : Fin p, w i * (x a * φ i a) * (x b * φ i b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ a : Fin p, ∑ b : Fin p, w i * (x a * φ i a) * (x b * φ i b) :=
          Finset.sum_comm
      _ = ∑ i ∈ S, w i * (∑ a : Fin p, x a * φ i a) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

end KFoldGram

/-! ## 2. MBAR Factored `O(K^3)` Asymptotic Covariance Identity -/

section MbarCov

variable {K : ℕ}

/-- Naive `O(K^4)` double-sum asymptotic covariance `(V Σ M^+ Σ V^T)_{ij}`. -/
def mbarCovNaive (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (Mp : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) : ℝ :=
  ∑ a : Fin K, ∑ b : Fin K, V i a * σ a * Mp a b * σ b * V j b

/-- Factored `O(K^3)` matrix `A = V Σ U`. -/
def mbarCovFactor (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  V * Matrix.diagonal σ * U

/-- Factored `O(K^3)` asymptotic covariance `(A diag(lamP) A^T)_{ij}`. -/
def mbarCovFactored (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) (lamP : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  mbarCovFactor V σ U * Matrix.diagonal lamP * (mbarCovFactor V σ U)ᵀ

/-- Matrix-level factorization identity:
`V Σ (U diag(lamP) U^T) Σ V^T = (V Σ U) diag(lamP) (V Σ U)^T`. -/
theorem mbar_cov_matrix_identity (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) (lamP : Fin K → ℝ) :
    V * Matrix.diagonal σ * (U * Matrix.diagonal lamP * Uᵀ) * Matrix.diagonal σ * Vᵀ =
      mbarCovFactored V σ U lamP := by
  unfold mbarCovFactored mbarCovFactor
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Entrywise identity: the `O(K^4)` naive double sum equals the `O(K^3)` factored form
when `M^+ = U diag(lamP) U^T`. -/
theorem mbar_cov_naive_eq_factored (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) (lamP : Fin K → ℝ) (i j : Fin K) :
    mbarCovNaive V σ (U * Matrix.diagonal lamP * Uᵀ) i j =
      mbarCovFactored V σ U lamP i j := by
  have hL : ∀ Mp : Matrix (Fin K) (Fin K) ℝ,
      mbarCovNaive V σ Mp i j =
        (V * Matrix.diagonal σ * Mp * Matrix.diagonal σ * Vᵀ) i j := by
    intro Mp
    unfold mbarCovNaive
    simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hL, mbar_cov_matrix_identity]

/-- The factored MBAR covariance matrix is symmetric. -/
theorem mbar_cov_factored_isSymm (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) (lamP : Fin K → ℝ) :
    (mbarCovFactored V σ U lamP).IsSymm := by
  unfold mbarCovFactored
  rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- The factored MBAR covariance matrix is positive semidefinite whenever `lamP ≥ 0`. -/
theorem mbar_cov_factored_psd (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) {lamP : Fin K → ℝ} (hlam : ∀ r, 0 ≤ lamP r) (x : Fin K → ℝ) :
    0 ≤ dotProduct x ((mbarCovFactored V σ U lamP).mulVec x) := by
  let A := mbarCovFactor V σ U
  have h : dotProduct x ((mbarCovFactored V σ U lamP).mulVec x) =
      ∑ r : Fin K, lamP r * (Aᵀ.mulVec x r) ^ 2 := by
    change dotProduct x ((A * Matrix.diagonal lamP * Aᵀ).mulVec x) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
      ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [h]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hlam r) (sq_nonneg _)

/-- Gauge-fixing `D_{ij} = Θ_{ij} - Θ_{i0} - Θ_{0j} + Θ_{00}` preserves all pairwise
difference variances `D_{ii} + D_{jj} - 2 D_{ij} = Θ_{ii} + Θ_{jj} - 2 Θ_{ij}` for
any symmetric `Θ`. -/
theorem mbar_gauge_fix_preserves_var_diff {Θ : Matrix (Fin K) (Fin K) ℝ} (hΘ : Θ.IsSymm)
    (g0 i j : Fin K) :
    let D : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun r c => Θ r c - Θ r g0 - Θ g0 c + Θ g0 g0
    D i i + D j j - 2 * D i j = Θ i i + Θ j j - 2 * Θ i j := by
  have hi : Θ g0 i = Θ i g0 := congrArg (fun M => M i g0) hΘ
  have hj : Θ g0 j = Θ j g0 := congrArg (fun M => M j g0) hΘ
  dsimp only [Matrix.of_apply]
  linarith

end MbarCov

/-! ## 3. Orthonormal Basis Eigenvalue Preservation for Whitened Metric -/

section WhitenedMetric

variable {d r : ℕ}

/-- Every column `u_m` of an orthonormal matrix `U` (`U^T U = I`) has unit norm and is nonzero. -/
theorem orthonormal_col_ne_zero {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (m : Fin r) :
    (fun i => U i m) ≠ 0 := by
  intro h0
  have h1 : (Uᵀ * U) m m = 1 := by simp [hU]
  have hdot : (Uᵀ * U) m m = ∑ i : Fin d, U i m * U i m := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hz : ∑ i : Fin d, U i m * U i m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : U i m = 0 := congrFun h0 i
    simp [hi]
  linarith

/-- Directional Rayleigh quotient `u_m^T A u_m` is strictly positive for SPD `A` and
any column `u_m` of an orthonormal matrix `U`. -/
theorem orthonormal_quadForm_pos {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (m : Fin r) :
    0 < dotProduct (fun i => U i m) (A.mulVec (fun i => U i m)) := by
  have hne := orthonormal_col_ne_zero hU m
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (x := fun i => U i m) hne
  simpa [star_trivial] using hpos

/-- Geometric-mean eigenvalue `√((u_m^T Sw u_m) / (u_m^T Gw u_m))` is strictly positive
for orthonormal `U` and SPD whitened draw/gradient covariances `Sw, Gw`. -/
theorem whitened_geom_mean_eigval_pos {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {Sw Gw : Matrix (Fin d) (Fin d) ℝ} (hS : Sw.PosDef) (hG : Gw.PosDef) (m : Fin r) :
    0 < Real.sqrt (dotProduct (fun i => U i m) (Sw.mulVec (fun i => U i m)) /
      dotProduct (fun i => U i m) (Gw.mulVec (fun i => U i m))) := by
  have hv := orthonormal_quadForm_pos hU hS m
  have hg := orthonormal_quadForm_pos hU hG m
  exact Real.sqrt_pos.mpr (div_pos hv hg)

/-- Log-space geometric-mean ratio `exp(0.5 * (log v - log g))` equals `√(v / g)` for `v, g > 0`. -/
theorem log_space_geom_mean_eq_sqrt {v g : ℝ} (hv : 0 < v) (hg : 0 < g) :
    Real.exp (0.5 * (Real.log v - Real.log g)) = Real.sqrt (v / g) := by
  have hdiv : 0 < v / g := div_pos hv hg
  rw [← Real.log_div hv.ne' hg.ne', Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv]
  congr 1
  ring

/-- Low-rank whitened inverse mass `I + U diag(lam - 1) U^T` is positive definite whenever
`U^T U = I` and `lam_m > 0` for all `m`. -/
theorem low_rank_whitened_metric_posDef {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    {lam : Fin r → ℝ} (hlam : ∀ m, 0 < lam m) :
    (1 + U * Matrix.diagonal (fun m => lam m - 1) * Uᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (1 + U * Matrix.diagonal (fun m => lam m - 1) * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine ⟨hsymm, fun x hx => ?_⟩
  let y : Fin r → ℝ := Uᵀ.mulVec x
  have hproj : 0 ≤ dotProduct x x - dotProduct y y := by
    have hdiff : dotProduct (x - U.mulVec y) (x - U.mulVec y) = dotProduct x x - dotProduct y y := by
      have hUy : dotProduct (U.mulVec y) (U.mulVec y) = dotProduct y y := by
        rw [dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      have hxUy : dotProduct x (U.mulVec y) = dotProduct y y := by
        rw [dotProduct_mulVec_eq_transpose]
      have hUyx : dotProduct (U.mulVec y) x = dotProduct y y := by
        rw [dotProduct_comm, hxUy]
      simp only [sub_dotProduct, dotProduct_sub, hUy, hxUy, hUyx]
      ring
    rw [← hdiff]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hquad : dotProduct x ((1 + U * Matrix.diagonal (fun m => lam m - 1) * Uᵀ).mulVec x) =
      (dotProduct x x - dotProduct y y) + ∑ m : Fin r, lam m * (y m) ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, ← Matrix.mulVec_mulVec]
    change dotProduct x x + dotProduct y ((Matrix.diagonal (fun m => lam m - 1)).mulVec y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsub : ∑ m : Fin r, y m * ((lam m - 1) * y m) =
        (∑ m : Fin r, lam m * (y m) ^ 2) - ∑ m : Fin r, y m * y m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    linarith
  have hxx : 0 < dotProduct x x := by
    have hne : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i0, hi0⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
      ⟨i0, Finset.mem_univ i0, mul_self_pos.mpr hi0⟩
  have hsum_pos : 0 < (dotProduct x x - dotProduct y y) + ∑ m : Fin r, lam m * (y m) ^ 2 := by
    by_cases hy : y = 0
    · have hyy : dotProduct y y = 0 := by simp [hy]
      have hlam0 : ∑ m : Fin r, lam m * (y m) ^ 2 = 0 := by simp [hy]
      linarith
    · have hne : ∃ m, y m ≠ 0 := by
        by_contra h
        push Not at h
        exact hy (funext h)
      obtain ⟨m0, hm0⟩ := hne
      have hterm : 0 < ∑ m : Fin r, lam m * (y m) ^ 2 :=
        Finset.sum_pos' (fun m _ => mul_nonneg (hlam m).le (sq_nonneg _))
          ⟨m0, Finset.mem_univ m0, mul_pos (hlam m0) (sq_pos_of_ne_zero hm0)⟩
      linarith
  simpa [star_trivial, hquad] using hsum_pos

end WhitenedMetric

end Cascade.Bridges.TceMbarIdentities
