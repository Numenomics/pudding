import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import NumenomicsPPL.BijectorStability
import NumenomicsPPL.DependentBijector

/-!
# `NumenomicsPPL.BijectorsV010` — Tier 1 v0.10.0 Bijector Soundness (`T1.5`)

Formalizes exact bijectivity, Jacobian structure, determinant, and log-Jacobian identities for
the v0.10.0 `BijectorKind` family:

## Section 1 — `PositiveOrdered` (`positive_ordered[K]`)
* `posOrderedFwd`, `posOrderedInv` — cumulative exponential map `x_k = ∑_{j ≤ k} exp(z_j)` and
  its exact inverse on the strictly increasing positive cone `{x | (∀ k, 0 < x k) ∧ StrictMono x}`.
* `posOrderedFwd_zero`, `posOrderedFwd_step`, `posOrderedFwd_pos`, `posOrderedFwd_strictMono`,
  `posOrderedInv_posOrderedFwd`, `posOrderedFwd_posOrderedInv`.
* `posOrderedJac`, `posOrderedFwd_hasFDerivAt`, `posOrderedJac_lower`, `posOrderedJac_diag`,
  `posOrderedJac_det`, `posOrderedJac_det_pos`, `posOrderedJac_log_abs_det`.

## Section 2 — `ZeroSum` (`sum_to_zero_vector` & Plated `zero_sum(K+1)[G]`)
* `helmertMatrix` — exact `(K + 1) × K` orthonormal Helmert matrix with column entries
  `1 / √((j+1)(j+2))` (`i ≤ j`), `-(j+1) / √((j+1)(j+2))` (`i = j + 1`), and `0` (`i > j + 1`).
* `helmertMatrix_col_sum_zero`, `helmertMatrix_mulVec_sum_zero`, `helmertMatrix_orthonormal`,
  `helmertMatrix_isometry`, `helmertMatrix_left_inv`, `helmertMatrix_right_inv` (exact
  surjectivity onto `{x | ∑ i, x i = 0}`), and `helmertMatrix_log_jac`.
* Plated `G`-group extension: `platedZeroSumFwd`, `platedZeroSumFwd_sum_zero`,
  `platedZeroSumFwd_isometry`, `platedZeroSumFwd_left_inv`, `platedZeroSumFwd_right_inv`,
  `platedHelmertMatrix`, `platedHelmertMatrix_orthonormal`, `platedHelmertMatrix_log_jac`.

## Section 3 — `SpdChol` (`cholesky_factor_cov`) & Full `Spd` (`Σ = L Lᵀ`, Bartlett Jacobian)
* Rectangular (`M × N`) and square (`D × D`) lower-triangular Cholesky parameterizations
  `cholFactorFwd`, `cholFactorInv` with `L_{ii} = exp(z_{ii}) > 0`, `L_{ij} = z_{ij}` (`i > j`),
  and `L_{ij} = 0` (`i < j`).
* `cholFactorFwd_det`, `cholFactorFwd_det_pos`, `cholFactorFwd_mul_transpose_posDef`,
  `cholPackFwd_hasFDerivAt`, `cholPackJac_det_rect`, `cholPackJac_log_abs_det_rect`,
  `cholPackJac_log_abs_det`.
* Exact Bartlett Jacobian for `L ↦ L Lᵀ` in lexicographic lower-triangular coordinates
  `LexLowerIdx D`: `spdFromCholMap_hasFDerivAt`, `spdFromCholJac_lower`,
  `spdFromCholJac_diag`, `spdFromCholJac_det`, `spdFromCholJac_det_pos`,
  `spdFromCholJac_log_abs_det`, and full composition `z ↦ L(z) L(z)ᵀ`:
  `spdBijectorMap_hasFDerivAt`, `spdBijectorJac_det`, `spdBijectorJac_log_abs_det`.

## Section 4 — `UnitVector` (`S^{K-1}` Radial-Projection Embedding)
* `euclidNormSq`, `euclidNorm`, `unitVecProj`, `unitVecRadialPotential`, `stdGaussMeasure`.
* `unitVecProj_norm_sq_eq_one`, `unitVecProj_smul_pos`, `orthogonal_mulVec_norm_sq`,
  `unitVecProj_orthogonal_equivariant`, `unitVecRadialPotential_orthogonal_invariant`,
  `stdGaussDensity_orthogonal_invariant`, `unitVecTargetDensity_orthogonal_invariant`.
* Measure-level `O(K)`-invariance: `orthogonal_det_abs_eq_one`,
  `orthogonal_mulVec_measurePreserving`, `stdGaussMeasure_orthogonal_invariant`,
  `unitVecProj_pushforward_orthogonal_invariant` (exact `O(K)`-invariance of the pushforward
  measure `(stdGaussMeasure K).map unitVecProj`, without claiming spherical Haar uniqueness).
* Differentiability on `ℝ^K \ {0}`: `unitVecProj_differentiableAt`.

## Section 5 — Vector-Valued Bounds (`LowerExp`, `UpperNegExp`, `IntervalLogit`)
* `logSigmoid`, `logSigmoid_eq_log_sigmoid`, `log_sigmoid_mul_one_sub_eq_logSigmoid`
  (exact algebraic log-sigmoid identities; floating-point runtimes evaluate branch-wise via
  `-log1p(exp(-|z|))` / `z - log1p(exp(z))` to prevent `exp` overflow for large negative `z`).
* `vecLowerExp`, `vecUpperNegExp`, `vecIntervalLogit` with exact inverses, Fréchet derivatives,
  diagonal Jacobian determinants, and exact `log |det|` formulas (with `∀ i, L i < U i` for
  `vecIntervalLogit`).
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: `PositiveOrdered` (`positive_ordered[K]`) -/

/-- Cumulative exponential forward map for `positive_ordered[K]`:
`x_k = ∑_{j ≤ k} exp(z_j)`. -/
def posOrderedFwd {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  fun k => ∑ j : Fin K with j ≤ k, Real.exp (z j)

/-- Exact inverse of `posOrderedFwd` on the strictly increasing positive cone:
`z_0 = log x_0`, `z_k = log (x_k - x_{k-1})` for `k > 0`. -/
def posOrderedInv {K : ℕ} (x : Fin K → ℝ) : Fin K → ℝ :=
  fun k =>
    if h : k.val = 0 then Real.log (x k)
    else Real.log (x k - x ⟨k.val - 1, by omega⟩)

/-- Lower-triangular Jacobian matrix of `posOrderedFwd` at `z`:
`J_{i,j} = exp(z_j)` for `j ≤ i` and `0` for `i < j`. -/
def posOrderedJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => if j ≤ i then Real.exp (z j) else 0

theorem posOrderedFwd_zero {m : ℕ} (z : Fin (m + 1) → ℝ) :
    posOrderedFwd z 0 = Real.exp (z 0) := by
  unfold posOrderedFwd
  have hfilter : (Finset.univ.filter fun j : Fin (m + 1) => j ≤ (0 : Fin (m + 1))) = {0} := by
    ext j
    simp
  rw [hfilter, Finset.sum_singleton]

theorem posOrderedFwd_step {m : ℕ} (z : Fin (m + 1) → ℝ) (k : Fin m) :
    posOrderedFwd z k.succ = posOrderedFwd z k.castSucc + Real.exp (z k.succ) := by
  unfold posOrderedFwd
  have hfilter :
      (Finset.univ.filter fun j : Fin (m + 1) => j ≤ k.succ) =
        insert k.succ (Finset.univ.filter fun j : Fin (m + 1) => j ≤ k.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : k.succ ∉ Finset.univ.filter (fun j : Fin (m + 1) => j ≤ k.castSucc) := by
    simp [Fin.le_def]
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

theorem posOrderedFwd_pos {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    0 < posOrderedFwd z k := by
  unfold posOrderedFwd
  refine Finset.sum_pos ?_ ⟨k, by simp⟩
  intro j _
  exact Real.exp_pos (z j)

theorem posOrderedFwd_strictMono {K : ℕ} (z : Fin K → ℝ) :
    StrictMono (posOrderedFwd z) := by
  intro a b hab
  unfold posOrderedFwd
  have hsub :
      (Finset.univ.filter fun j : Fin K => j ≤ a) ⊂
        (Finset.univ.filter fun j : Fin K => j ≤ b) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨b, by simp, by simp [not_le.mpr hab]⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hj (le_of_lt hab)
  exact Finset.sum_lt_sum_of_subset (le_of_lt hsub)
    (by simp : b ∈ Finset.univ.filter fun j : Fin K => j ≤ b)
    (by simp [not_le.mpr hab])
    (Real.exp_pos (z b))
    (fun j _ _ => (Real.exp_pos (z j)).le)

theorem posOrderedInv_posOrderedFwd {K : ℕ} (z : Fin K → ℝ) :
    posOrderedInv (posOrderedFwd z) = z := by
  funext k
  unfold posOrderedInv
  split_ifs with h0
  · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
    have hfilter : (Finset.univ.filter fun j : Fin K => j ≤ k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff, h0]
      omega
    rw [posOrderedFwd, hfilter, Finset.sum_singleton, Real.log_exp]
  · let prev : Fin K := ⟨k.val - 1, by omega⟩
    have hfilter :
        (Finset.univ.filter fun j : Fin K => j ≤ k) =
          insert k (Finset.univ.filter fun j : Fin K => j ≤ prev) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, prev]
      omega
    have hnotmem : k ∉ Finset.univ.filter (fun j : Fin K => j ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, prev]
      omega
    change Real.log (posOrderedFwd z k - posOrderedFwd z prev) = z k
    unfold posOrderedFwd
    rw [hfilter, Finset.sum_insert hnotmem, add_sub_cancel_right, Real.log_exp]

theorem posOrderedFwd_posOrderedInv {K : ℕ} (x : Fin K → ℝ)
    (hpos : ∀ k, 0 < x k) (hmono : StrictMono x) :
    posOrderedFwd (posOrderedInv x) = x := by
  funext k
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    unfold posOrderedFwd
    have hfilter : (Finset.univ.filter fun j : Fin K => j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [hfilter, Finset.sum_singleton]
    simp only [posOrderedInv, ↓reduceDIte]
    exact Real.exp_log (hpos ⟨0, hm⟩)
  | succ m ih =>
    have hm' : m < K := by omega
    let prev : Fin K := ⟨m, hm'⟩
    let cur : Fin K := ⟨m + 1, hm⟩
    have hfilter :
        (Finset.univ.filter fun j : Fin K => j ≤ cur) =
          insert cur (Finset.univ.filter fun j : Fin K => j ≤ prev) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, cur, prev]
      omega
    have hnotmem : cur ∉ Finset.univ.filter (fun j : Fin K => j ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, cur, prev]
      omega
    change (∑ j : Fin K with j ≤ cur, Real.exp (posOrderedInv x j)) = x cur
    rw [hfilter, Finset.sum_insert hnotmem]
    have hih : (∑ j : Fin K with j ≤ prev, Real.exp (posOrderedInv x j)) = x prev := ih hm'
    rw [hih]
    have hlt : x prev < x cur := hmono (by simp [Fin.lt_def, prev, cur])
    have hstep : Real.exp (posOrderedInv x cur) = x cur - x prev := by
      unfold posOrderedInv
      have hne : cur.val ≠ 0 := by simp [cur]
      simp only [hne, ↓reduceDIte]
      have heq : (⟨cur.val - 1, by omega⟩ : Fin K) = prev := by
        ext; simp [cur, prev]
      rw [heq]
      exact Real.exp_log (sub_pos.mpr hlt)
    rw [hstep]
    ring

theorem posOrderedFwd_hasFDerivAt {K : ℕ} (z : Fin K → ℝ) :
    HasFDerivAt posOrderedFwd (Matrix.toLin' (posOrderedJac z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt posOrderedFwd
      (ContinuousLinearMap.pi fun i : Fin K =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≤ i),
          Real.exp (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j) z := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    change HasFDerivAt
      (fun u : Fin K → ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin K => j ≤ i), Real.exp (u j))
      _ z
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hproj : HasFDerivAt (fun u : Fin K → ℝ => u j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j).hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) z (Real.hasDerivAt_exp (z j)) hproj
  refine hpi.congr_fderiv ?_
  ext v i
  simp [posOrderedJac, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem posOrderedJac_lower {K : ℕ} (z : Fin K → ℝ) :
    ∀ i j : Fin K, i < j → posOrderedJac z i j = 0 := by
  intro i j hij
  simp [posOrderedJac, not_le.mpr hij]

theorem posOrderedJac_diag {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    posOrderedJac z k k = Real.exp (z k) := by
  simp [posOrderedJac]

theorem posOrderedJac_det {K : ℕ} (z : Fin K → ℝ) :
    (posOrderedJac z).det = ∏ k : Fin K, Real.exp (z k) := by
  rw [lower_triangular_det_eq_prod _ (posOrderedJac_lower z)]
  refine Finset.prod_congr rfl fun k _ => posOrderedJac_diag z k

theorem posOrderedJac_det_pos {K : ℕ} (z : Fin K → ℝ) :
    0 < (posOrderedJac z).det := by
  rw [posOrderedJac_det]
  exact Finset.prod_pos fun k _ => Real.exp_pos (z k)

theorem posOrderedJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(posOrderedJac z).det| = ∑ k : Fin K, z k := by
  rw [lower_triangular_log_abs_det _ (posOrderedJac_lower z)
    (fun k => by rw [posOrderedJac_diag]; exact Real.exp_pos (z k))]
  refine Finset.sum_congr rfl fun k _ => by rw [posOrderedJac_diag, Real.log_exp]

/-! ## Section 2: `ZeroSum` (`sum_to_zero_vector` & Plated `zero_sum(K+1)[G]`) -/

/-- Exact orthonormal Helmert matrix `H : (K + 1) × K`:
for column `j : Fin K`, `pos_j = 1 / √((j+1)(j+2))`, `neg_j = -(j+1) * pos_j`,
with `H_{i,j} = pos_j` for `i ≤ j`, `neg_j` for `i = j + 1`, and `0` for `i > j + 1`. -/
def helmertMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin K) ℝ :=
  Matrix.of fun i j =>
    let pos := 1 / Real.sqrt (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))
    let neg := -((j.val : ℝ) + 1) * pos
    if i.val ≤ j.val then pos
    else if i.val = j.val + 1 then neg
    else 0

/-- `helmertMatrix K` coincides entrywise with `BijectorStability.helmert (K + 1)`. -/
theorem helmertMatrix_eq_helmert (K : ℕ) :
    helmertMatrix K = helmert (K + 1) := by
  ext i j
  simp only [helmertMatrix, helmert, Matrix.of_apply]
  split_ifs <;> ring

theorem helmertMatrix_col_sum_zero (K : ℕ) (j : Fin K) :
    ∑ i : Fin (K + 1), helmertMatrix K i j = 0 := by
  have h := zero_sum_helmert_sum_zero (K + 1) (Pi.single j (1 : ℝ))
  simpa only [zeroSumForward, ← helmertMatrix_eq_helmert, mulVec_single_one, Matrix.col_apply] using h

theorem helmertMatrix_mulVec_sum_zero (K : ℕ) (u : Fin K → ℝ) :
    ∑ i : Fin (K + 1), (helmertMatrix K *ᵥ u) i = 0 := by
  rw [helmertMatrix_eq_helmert]
  exact zero_sum_helmert_sum_zero (K + 1) u

theorem helmertMatrix_orthonormal (K : ℕ) :
    (helmertMatrix K)ᵀ * helmertMatrix K = 1 := by
  rw [helmertMatrix_eq_helmert]
  exact zero_sum_helmert_orthonormal (K + 1)

theorem helmertMatrix_isometry (K : ℕ) (u : Fin K → ℝ) :
    ∑ i : Fin (K + 1), ((helmertMatrix K *ᵥ u) i) ^ 2 = ∑ j : Fin K, (u j) ^ 2 := by
  rw [helmertMatrix_eq_helmert]
  exact zero_sum_helmert_isometry (K + 1) u

theorem helmertMatrix_left_inv (K : ℕ) (u : Fin K → ℝ) :
    (helmertMatrix K)ᵀ *ᵥ (helmertMatrix K *ᵥ u) = u := by
  rw [helmertMatrix_eq_helmert]
  exact zero_sum_helmert_inverse (K + 1) u

/-- Full `(K + 1) × (K + 1)` orthogonal Helmert completion: appends the constant unit column
`v_i = 1 / √(K + 1)` to `helmertMatrix K`. -/
private def fullHelmertMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j =>
    if hj : j.val < K then
      helmertMatrix K i ⟨j.val, hj⟩
    else
      1 / Real.sqrt ((K : ℝ) + 1)

private theorem fullHelmertMatrix_transpose_mul_self (K : ℕ) :
    (fullHelmertMatrix K)ᵀ * fullHelmertMatrix K = 1 := by
  have hH := helmertMatrix_orthonormal K
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, fullHelmertMatrix, Matrix.of_apply]
  by_cases ha : a.val < K <;> by_cases hb : b.val < K
  · simp only [ha, hb, ↓reduceDIte]
    have hEntry := congrFun (congrFun hH ⟨a.val, ha⟩) ⟨b.val, hb⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
    have heq : (⟨a.val, ha⟩ : Fin K) = ⟨b.val, hb⟩ ↔ a = b := by
      simp [Fin.ext_iff]
    simp only [Matrix.transpose_apply, heq] at hEntry
    exact hEntry
  · simp only [ha, hb, ↓reduceDIte]
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    simp only [hne, ↓reduceIte, ← Finset.sum_mul, helmertMatrix_col_sum_zero, zero_mul]
  · simp only [ha, hb, ↓reduceDIte]
    have hne : a ≠ b := fun h => ha (h ▸ hb)
    simp only [hne, ↓reduceIte, ← Finset.mul_sum, helmertMatrix_col_sum_zero, mul_zero]
  · simp only [ha, hb, ↓reduceDIte]
    have heq : a = b := by
      ext
      omega
    simp only [heq, ↓reduceIte]
    have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    push_cast
    field_simp [hpos.ne']

/-- Exact surjectivity of `helmertMatrix K` onto the zero-sum hyperplane `{x | ∑ i, x i = 0}`:
`H *ᵥ (Hᵀ *ᵥ x) = x` whenever `∑ i, x i = 0`. -/
theorem helmertMatrix_right_inv (K : ℕ) (x : Fin (K + 1) → ℝ)
    (hsum : ∑ i : Fin (K + 1), x i = 0) :
    helmertMatrix K *ᵥ ((helmertMatrix K)ᵀ *ᵥ x) = x := by
  have hmul : fullHelmertMatrix K * (fullHelmertMatrix K)ᵀ = 1 :=
    mul_eq_one_comm.mp (fullHelmertMatrix_transpose_mul_self K)
  have hx : (fullHelmertMatrix K * (fullHelmertMatrix K)ᵀ) *ᵥ x = x := by
    rw [hmul, one_mulVec]
  funext i
  have hxi := congrFun hx i
  rw [← hxi, ← mulVec_mulVec]
  change (∑ j : Fin K, helmertMatrix K i j * ((helmertMatrix K)ᵀ *ᵥ x) j) =
    ∑ j : Fin (K + 1), fullHelmertMatrix K i j * ((fullHelmertMatrix K)ᵀ *ᵥ x) j
  rw [Fin.sum_univ_castSucc]
  have hlast : ((fullHelmertMatrix K)ᵀ *ᵥ x) (Fin.last K) = 0 := by
    change ∑ r : Fin (K + 1), fullHelmertMatrix K r (Fin.last K) * x r = 0
    have hnot : ¬ (Fin.last K).val < K := by simp
    simp only [fullHelmertMatrix, Matrix.of_apply, hnot, ↓reduceDIte, ← Finset.mul_sum, hsum,
      mul_zero]
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j.castSucc).val < K := j.isLt
  have h1 : fullHelmertMatrix K i j.castSucc = helmertMatrix K i j := by
    simp only [fullHelmertMatrix, Matrix.of_apply, hj, ↓reduceDIte]
    rfl
  have h2 : ((fullHelmertMatrix K)ᵀ *ᵥ x) j.castSucc = ((helmertMatrix K)ᵀ *ᵥ x) j := by
    change ∑ r : Fin (K + 1), fullHelmertMatrix K r j.castSucc * x r =
      ∑ r : Fin (K + 1), helmertMatrix K r j * x r
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [fullHelmertMatrix, Matrix.of_apply, hj, ↓reduceDIte]
    rfl
  rw [h1, h2]

theorem helmertMatrix_log_jac (K : ℕ) :
    Real.log (Real.sqrt ((helmertMatrix K)ᵀ * helmertMatrix K).det) = 0 := by
  rw [helmertMatrix_orthonormal, det_one, Real.sqrt_one, Real.log_one]

/-- Plated `G`-group zero-sum forward map (`zero_sum(K+1)[G]`): applies `helmertMatrix K`
independently to each group `g : Fin G`. -/
def platedZeroSumFwd (G K : ℕ) (u : Fin G → Fin K → ℝ) : Fin G → Fin (K + 1) → ℝ :=
  fun g => helmertMatrix K *ᵥ u g

theorem platedZeroSumFwd_sum_zero (G K : ℕ) (u : Fin G → Fin K → ℝ) (g : Fin G) :
    ∑ i : Fin (K + 1), platedZeroSumFwd G K u g i = 0 :=
  helmertMatrix_mulVec_sum_zero K (u g)

theorem platedZeroSumFwd_isometry (G K : ℕ) (u : Fin G → Fin K → ℝ) :
    ∑ g : Fin G, ∑ i : Fin (K + 1), (platedZeroSumFwd G K u g i) ^ 2 =
      ∑ g : Fin G, ∑ j : Fin K, (u g j) ^ 2 := by
  refine Finset.sum_congr rfl fun g _ => helmertMatrix_isometry K (u g)

theorem platedZeroSumFwd_left_inv (G K : ℕ) (u : Fin G → Fin K → ℝ) :
    (fun g => (helmertMatrix K)ᵀ *ᵥ platedZeroSumFwd G K u g) = u := by
  funext g
  exact helmertMatrix_left_inv K (u g)

theorem platedZeroSumFwd_right_inv (G K : ℕ) (x : Fin G → Fin (K + 1) → ℝ)
    (hsum : ∀ g : Fin G, ∑ i : Fin (K + 1), x g i = 0) :
    platedZeroSumFwd G K (fun g => (helmertMatrix K)ᵀ *ᵥ x g) = x := by
  funext g
  exact helmertMatrix_right_inv K (x g) (hsum g)

/-- Block-diagonal Helmert matrix on `G` plated groups of size `K + 1`. -/
def platedHelmertMatrix (G K : ℕ) : Matrix (Fin G × Fin (K + 1)) (Fin G × Fin K) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then helmertMatrix K p.2 q.2 else 0

theorem platedHelmertMatrix_orthonormal (G K : ℕ) :
    (platedHelmertMatrix G K)ᵀ * platedHelmertMatrix G K = 1 := by
  have hH := helmertMatrix_orthonormal K
  ext ⟨g₁, j₁⟩ ⟨g₂, j₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Matrix.transpose_apply, platedHelmertMatrix, Matrix.of_apply]
  by_cases hg : g₁ = g₂
  · subst hg
    have hsplit :
        (∑ g : Fin G, ∑ i : Fin (K + 1),
          (if g = g₁ then helmertMatrix K i j₁ else 0) *
            (if g = g₁ then helmertMatrix K i j₂ else 0)) =
        ∑ i : Fin (K + 1), helmertMatrix K i j₁ * helmertMatrix K i j₂ := by
      rw [Finset.sum_eq_single g₁]
      · simp
      · intro g _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ g₁) h
    rw [hsplit]
    have hEntry := congrFun (congrFun hH j₁) j₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
    simpa only [Matrix.transpose_apply, Prod.mk.injEq, true_and] using hEntry
  · have hzero :
        (∑ g : Fin G, ∑ i : Fin (K + 1),
          (if g = g₁ then helmertMatrix K i j₁ else 0) *
            (if g = g₂ then helmertMatrix K i j₂ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : g = g₁
      · subst h1; simp [hg]
      · simp [h1]
    rw [hzero]
    simp [hg]

theorem platedHelmertMatrix_log_jac (G K : ℕ) :
    Real.log (Real.sqrt ((platedHelmertMatrix G K)ᵀ * platedHelmertMatrix G K).det) = 0 := by
  rw [platedHelmertMatrix_orthonormal, det_one, Real.sqrt_one, Real.log_one]

/-! ## Section 3: `SpdChol` (`cholesky_factor_cov`) & Full `Spd` (`Σ = L Lᵀ`, Bartlett Jacobian) -/

/-- Packed lower-triangular index set for `M × N` matrices: pairs `(i, j)` with `j.val ≤ i.val`. -/
abbrev LowerIdx (M N : ℕ) := { p : Fin M × Fin N // p.2.val ≤ p.1.val }

/-- Lower-triangular Cholesky factor parameterization `z ↦ L`:
`L_{ii} = exp(z_{ii})`, `L_{ij} = z_{ij}` (`j < i`), and `L_{ij} = 0` (`i < j`). -/
def cholFactorFwd {M N : ℕ} (z : LowerIdx M N → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if h : j.val ≤ i.val then
      if i.val = j.val then Real.exp (z ⟨(i, j), h⟩)
      else z ⟨(i, j), h⟩
    else 0

/-- Exact inverse of `cholFactorFwd` on lower-triangular positive-diagonal matrices. -/
def cholFactorInv {M N : ℕ} (L : Matrix (Fin M) (Fin N) ℝ) : LowerIdx M N → ℝ :=
  fun p =>
    if p.1.1.val = p.1.2.val then Real.log (L p.1.1 p.1.2)
    else L p.1.1 p.1.2

theorem cholFactorFwd_lower {M N : ℕ} (z : LowerIdx M N → ℝ) (i : Fin M) (j : Fin N)
    (hij : i.val < j.val) :
    cholFactorFwd z i j = 0 := by
  simp [cholFactorFwd, not_le.mpr hij]

theorem cholFactorFwd_diag_pos {M N : ℕ} (z : LowerIdx M N → ℝ) (i : Fin M) (j : Fin N)
    (hij : i.val = j.val) :
    0 < cholFactorFwd z i j := by
  simp [cholFactorFwd, hij, Real.exp_pos]

theorem cholFactorInv_fwd {M N : ℕ} (z : LowerIdx M N → ℝ) :
    cholFactorInv (cholFactorFwd z) = z := by
  funext ⟨⟨i, j⟩, hle⟩
  unfold cholFactorInv cholFactorFwd
  simp only [Matrix.of_apply, hle, ↓reduceDIte]
  split_ifs with h
  · exact Real.log_exp _
  · rfl

theorem cholFactorFwd_inv {M N : ℕ} (L : Matrix (Fin M) (Fin N) ℝ)
    (hlow : ∀ i : Fin M, ∀ j : Fin N, i.val < j.val → L i j = 0)
    (hdiag : ∀ i : Fin M, ∀ j : Fin N, i.val = j.val → 0 < L i j) :
    cholFactorFwd (cholFactorInv L) = L := by
  ext i j
  unfold cholFactorFwd cholFactorInv
  simp only [Matrix.of_apply]
  split_ifs with hle heq
  · exact Real.exp_log (hdiag i j heq)
  · rfl
  · exact (hlow i j (not_le.mp hle)).symm

/-- Exact determinant of a square `D × D` parameterized Cholesky factor:
`det L = ∏ i, exp(z_{ii})`. -/
theorem cholFactorFwd_det {D : ℕ} (z : LowerIdx D D → ℝ) :
    (cholFactorFwd z).det = ∏ i : Fin D, Real.exp (z ⟨(i, i), le_rfl⟩) := by
  rw [lower_triangular_det_eq_prod _ (fun i j hij => cholFactorFwd_lower z i j hij)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [cholFactorFwd]

theorem cholFactorFwd_det_pos {D : ℕ} (z : LowerIdx D D → ℝ) :
    0 < (cholFactorFwd z).det := by
  rw [cholFactorFwd_det]
  exact Finset.prod_pos fun i _ => Real.exp_pos _

/-- For every unconstrained `z`, `L(z) * L(z)ᵀ` is symmetric positive definite (`Matrix.PosDef`). -/
theorem cholFactorFwd_mul_transpose_posDef {D : ℕ} (z : LowerIdx D D → ℝ) :
    (cholFactorFwd z * (cholFactorFwd z)ᵀ).PosDef := by
  let L := cholFactorFwd z
  have hdet : IsUnit L.det := isUnit_iff_ne_zero.mpr (cholFactorFwd_det_pos z).ne'
  have hdetT : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hdet
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · intro x hx
    have hLx_ne : Lᵀ *ᵥ x ≠ 0 := by
      intro hzero
      have := congrArg (fun v => (Lᵀ)⁻¹ *ᵥ v) hzero
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, one_mulVec, mulVec_zero] at this
      exact hx this
    have hquad : star x ⬝ᵥ (L * Lᵀ) *ᵥ x = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [hquad]
    have hsum : (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) = ∑ i : Fin D, ((Lᵀ *ᵥ x) i) ^ 2 := by
      simp [dotProduct, sq]
    rw [hsum]
    have hex : ∃ i : Fin D, (Lᵀ *ᵥ x) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hLx_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- Packed unconstrained-to-Cholesky map `z ↦ pack(L(z))` on `LowerIdx M N → ℝ`. -/
def cholPackFwd {M N : ℕ} (z : LowerIdx M N → ℝ) : LowerIdx M N → ℝ :=
  fun p => if p.1.1.val = p.1.2.val then Real.exp (z p) else z p

/-- Diagonal Jacobian matrix of `cholPackFwd z` on `LowerIdx M N`. -/
def cholPackJac {M N : ℕ} (z : LowerIdx M N → ℝ) : Matrix (LowerIdx M N) (LowerIdx M N) ℝ :=
  Matrix.diagonal fun p => if p.1.1.val = p.1.2.val then Real.exp (z p) else 1

theorem cholPackFwd_hasFDerivAt {M N : ℕ} (z : LowerIdx M N → ℝ) :
    HasFDerivAt (cholPackFwd (M := M) (N := N))
      (Matrix.toLin' (cholPackJac z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt (cholPackFwd (M := M) (N := N))
      (ContinuousLinearMap.pi fun p : LowerIdx M N =>
        (if p.1.1.val = p.1.2.val then Real.exp (z p) else 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LowerIdx M N => ℝ) p) z := by
    refine hasFDerivAt_pi.mpr fun p => ?_
    have hproj : HasFDerivAt (fun u : LowerIdx M N → ℝ => u p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LowerIdx M N => ℝ) p) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LowerIdx M N => ℝ) p).hasFDerivAt
    by_cases h : p.1.1.val = p.1.2.val
    · simp only [cholPackFwd, h, ↓reduceIte]
      exact HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) z (Real.hasDerivAt_exp (z p)) hproj
    · simp only [cholPackFwd, h, ↓reduceIte, one_smul]
      exact hproj
  refine hpi.congr_fderiv ?_
  ext v p
  simp [cholPackJac, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem cholPackJac_det_rect {M N : ℕ} (hMN : N ≤ M) (z : LowerIdx M N → ℝ) :
    (cholPackJac z).det =
      ∏ i : Fin N, Real.exp (z ⟨(⟨i.val, by omega⟩, i), le_rfl⟩) := by
  rw [cholPackJac, Matrix.det_diagonal]
  have hfilter :
      (∏ p : LowerIdx M N, if p.1.1.val = p.1.2.val then Real.exp (z p) else 1) =
        ∏ p ∈ Finset.univ.filter (fun p : LowerIdx M N => p.1.1.val = p.1.2.val),
          Real.exp (z p) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [hfilter]
  refine Finset.prod_bij (fun p _ => p.1.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    apply Subtype.ext
    apply Prod.ext
    · ext; omega
    · exact hEq
  · intro i _
    refine ⟨⟨(⟨i.val, by omega⟩, i), le_rfl⟩, ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · ext; exact hp
    · rfl

theorem cholPackJac_log_abs_det_rect {M N : ℕ} (hMN : N ≤ M) (z : LowerIdx M N → ℝ) :
    Real.log |(cholPackJac z).det| =
      ∑ i : Fin N, z ⟨(⟨i.val, by omega⟩, i), le_rfl⟩ := by
  rw [cholPackJac_det_rect hMN]
  have hpos : 0 < ∏ i : Fin N, Real.exp (z ⟨(⟨i.val, by omega⟩, i), le_rfl⟩) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  rw [abs_of_pos hpos, Real.log_prod fun i _ => (Real.exp_pos _).ne']
  refine Finset.sum_congr rfl fun i _ => Real.log_exp _

theorem cholPackJac_log_abs_det {D : ℕ} (z : LowerIdx D D → ℝ) :
    Real.log |(cholPackJac z).det| = ∑ i : Fin D, z ⟨(i, i), le_rfl⟩ :=
  cholPackJac_log_abs_det_rect le_rfl z

/-! ### Exact Bartlett Jacobian for Square `D × D` SPD (`L ↦ L Lᵀ` and `z ↦ L(z) L(z)ᵀ`) -/

/-- Lexicographically ordered packed lower-triangular indices `(i, j)` with `j ≤ i`. -/
abbrev LexLowerIdx (D : ℕ) := { p : Fin D ×ₗ Fin D // (ofLex p).2 ≤ (ofLex p).1 }

/-- Unpack a packed vector `l : LexLowerIdx D → ℝ` into a lower-triangular `D × D` matrix. -/
def unpackLowerSq {D : ℕ} (l : LexLowerIdx D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => if h : j ≤ i then l ⟨toLex (i, j), h⟩ else 0

/-- Pack the lower triangle (`j ≤ i`) of a `D × D` matrix into `LexLowerIdx D → ℝ`. -/
def packLowerSq {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : LexLowerIdx D → ℝ :=
  fun p => M (ofLex p.1).1 (ofLex p.1).2

/-- The square SPD covariance map `L ↦ L Lᵀ` in packed lower-triangular coordinates. -/
def spdFromCholMap {D : ℕ} (l : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  packLowerSq (unpackLowerSq l * (unpackLowerSq l)ᵀ)

/-- Linearized differential `dL ↦ pack(dL * Lᵀ + L * dLᵀ)` of `spdFromCholMap` at `l`. -/
def spdFromCholFDerivLin {D : ℕ} (l : LexLowerIdx D → ℝ) :
    (LexLowerIdx D → ℝ) →ₗ[ℝ] (LexLowerIdx D → ℝ) where
  toFun dl := packLowerSq (unpackLowerSq dl * (unpackLowerSq l)ᵀ +
    unpackLowerSq l * (unpackLowerSq dl)ᵀ)
  map_add' d₁ d₂ := by
    have hunpack : unpackLowerSq (d₁ + d₂) = unpackLowerSq d₁ + unpackLowerSq d₂ := by
      ext i j; unfold unpackLowerSq; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
      split_ifs <;> simp
    ext p
    simp only [packLowerSq, hunpack, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' c dl := by
    have hunpack : unpackLowerSq (c • dl) = c • unpackLowerSq dl := by
      ext i j; unfold unpackLowerSq; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      split_ifs <;> simp
    ext p
    simp only [packLowerSq, hunpack, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Explicit Jacobian matrix `J_{p,q} = (dΣ(e_q))_p` of `spdFromCholMap` at `l` in
lexicographic lower-triangular coordinates. -/
def spdFromCholJac {D : ℕ} (l : LexLowerIdx D → ℝ) :
    Matrix (LexLowerIdx D) (LexLowerIdx D) ℝ :=
  Matrix.of fun p q => spdFromCholFDerivLin l (Pi.single q (1 : ℝ)) p

/-- Exact Fréchet derivative of `spdFromCholMap : L ↦ L Lᵀ` at `l`. -/
theorem spdFromCholMap_hasFDerivAt {D : ℕ} (l : LexLowerIdx D → ℝ) :
    HasFDerivAt (spdFromCholMap (D := D))
      (Matrix.toLin' (spdFromCholJac l)).toContinuousLinearMap l := by
  have hpi : HasFDerivAt (spdFromCholMap (D := D))
      (ContinuousLinearMap.pi fun p : LexLowerIdx D =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) p).comp
          (spdFromCholFDerivLin l).toContinuousLinearMap) l := by
    refine hasFDerivAt_pi.mpr fun p => ?_
    let i := (ofLex p.1).1
    let j := (ofLex p.1).2
    have hcoord :
        (fun u : LexLowerIdx D → ℝ => spdFromCholMap u p) =
          fun u => ∑ k : Fin D,
            (if hk : k ≤ i then u ⟨toLex (i, k), hk⟩ else 0) *
              (if hk' : k ≤ j then u ⟨toLex (j, k), hk'⟩ else 0) := by
      funext u
      simp [spdFromCholMap, packLowerSq, unpackLowerSq, Matrix.mul_apply, i, j]
    rw [hcoord]
    have hterm : ∀ k : Fin D,
        HasFDerivAt
          (fun u : LexLowerIdx D → ℝ =>
            (if hk : k ≤ i then u ⟨toLex (i, k), hk⟩ else 0) *
              (if hk' : k ≤ j then u ⟨toLex (j, k), hk'⟩ else 0))
          ((if hk' : k ≤ j then l ⟨toLex (j, k), hk'⟩ else 0) •
              (if hk : k ≤ i then
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) ⟨toLex (i, k), hk⟩
              else 0) +
            (if hk : k ≤ i then l ⟨toLex (i, k), hk⟩ else 0) •
              (if hk' : k ≤ j then
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) ⟨toLex (j, k), hk'⟩
              else 0))
          l := by
      intro k
      have h1 : HasFDerivAt
          (fun u : LexLowerIdx D → ℝ => if hk : k ≤ i then u ⟨toLex (i, k), hk⟩ else 0)
          (if hk : k ≤ i then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) ⟨toLex (i, k), hk⟩
          else 0) l := by
        by_cases hk : k ≤ i
        · simp only [hk, ↓reduceDIte]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) _).hasFDerivAt
        · simp only [hk, ↓reduceDIte]; exact hasFDerivAt_const 0 l
      have h2 : HasFDerivAt
          (fun u : LexLowerIdx D → ℝ => if hk' : k ≤ j then u ⟨toLex (j, k), hk'⟩ else 0)
          (if hk' : k ≤ j then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) ⟨toLex (j, k), hk'⟩
          else 0) l := by
        by_cases hk' : k ≤ j
        · simp only [hk', ↓reduceDIte]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) _).hasFDerivAt
        · simp only [hk', ↓reduceDIte]; exact hasFDerivAt_const 0 l
      have hmul := h1.mul h2
      refine hmul.congr_fderiv ?_
      ext dl
      simp
      ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    refine hsum.congr_fderiv ?_
    ext dl
    simp [spdFromCholFDerivLin, packLowerSq, unpackLowerSq, Matrix.mul_apply,
      ← Finset.sum_add_distrib, i, j]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mul_comm]
  refine hpi.congr_fderiv ?_
  ext dl p
  have hlin : (Matrix.toLin' (spdFromCholJac l)) dl = spdFromCholFDerivLin l dl := by
    have hbasis : dl = ∑ q : LexLowerIdx D, dl q • Pi.single q (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hbasis, map_sum]
    ext r
    simp [spdFromCholJac, Matrix.mulVec, dotProduct, mul_comm]
  exact (congrFun hlin p).symm

private theorem spdFromCholJac_apply_formula {D : ℕ} (l : LexLowerIdx D → ℝ)
    (p q : LexLowerIdx D) :
    spdFromCholJac l p q =
      (∑ k : Fin D,
        (if hk : k ≤ (ofLex p.1).1 then
            (if (⟨toLex ((ofLex p.1).1, k), hk⟩ : LexLowerIdx D) = q then (1 : ℝ) else 0)
          else 0) *
        (if hk' : k ≤ (ofLex p.1).2 then l ⟨toLex ((ofLex p.1).2, k), hk'⟩ else 0)) +
      (∑ k : Fin D,
        (if hk : k ≤ (ofLex p.1).1 then l ⟨toLex ((ofLex p.1).1, k), hk⟩ else 0) *
        (if hk' : k ≤ (ofLex p.1).2 then
            (if (⟨toLex ((ofLex p.1).2, k), hk'⟩ : LexLowerIdx D) = q then (1 : ℝ) else 0)
          else 0)) := by
  simp only [spdFromCholJac, Matrix.of_apply, spdFromCholFDerivLin, LinearMap.coe_mk,
    AddHom.coe_mk, packLowerSq, unpackLowerSq, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Pi.single_apply]

/-- **Bartlett lower-triangularity:** in lexicographic lower-triangular order,
`spdFromCholJac l p q = 0` whenever `p < q`. -/
theorem spdFromCholJac_lower {D : ℕ} (l : LexLowerIdx D → ℝ) :
    ∀ p q : LexLowerIdx D, p < q → spdFromCholJac l p q = 0 := by
  intro p q hpq
  rw [spdFromCholJac_apply_formula]
  have hpq' : (ofLex p.1).1 < (ofLex q.1).1 ∨
      ((ofLex p.1).1 = (ofLex q.1).1 ∧ (ofLex p.1).2 < (ofLex q.1).2) :=
    Prod.Lex.lt_iff.mp hpq
  have hp_le : (ofLex p.1).2 ≤ (ofLex p.1).1 := p.2
  have h1 : ∀ k : Fin D,
      (if hk : k ≤ (ofLex p.1).1 then
          (if (⟨toLex ((ofLex p.1).1, k), hk⟩ : LexLowerIdx D) = q then (1 : ℝ) else 0)
        else 0) *
      (if hk' : k ≤ (ofLex p.1).2 then l ⟨toLex ((ofLex p.1).2, k), hk'⟩ else 0) = 0 := by
    intro k
    by_cases hk' : k ≤ (ofLex p.1).2
    · by_cases hk : k ≤ (ofLex p.1).1
      · have hne : (⟨toLex ((ofLex p.1).1, k), hk⟩ : LexLowerIdx D) ≠ q := by
          intro heq
          have h1e := congrArg (fun x : LexLowerIdx D => (ofLex x.1).1) heq
          have h2e := congrArg (fun x : LexLowerIdx D => (ofLex x.1).2) heq
          simp only [ofLex_toLex] at h1e h2e
          rcases hpq' with hlt | ⟨_, hlt⟩
          · exact ne_of_lt hlt h1e
          · exact not_le_of_gt hlt (h2e ▸ hk')
        simp [hk, hk', hne]
      · simp [hk]
    · simp [hk']
  have h2 : ∀ k : Fin D,
      (if hk : k ≤ (ofLex p.1).1 then l ⟨toLex ((ofLex p.1).1, k), hk⟩ else 0) *
      (if hk' : k ≤ (ofLex p.1).2 then
          (if (⟨toLex ((ofLex p.1).2, k), hk'⟩ : LexLowerIdx D) = q then (1 : ℝ) else 0)
        else 0) = 0 := by
    intro k
    by_cases hk' : k ≤ (ofLex p.1).2
    · have hne : (⟨toLex ((ofLex p.1).2, k), hk'⟩ : LexLowerIdx D) ≠ q := by
        intro heq
        have h1e := congrArg (fun x : LexLowerIdx D => (ofLex x.1).1) heq
        have h2e := congrArg (fun x : LexLowerIdx D => (ofLex x.1).2) heq
        simp only [ofLex_toLex] at h1e h2e
        rcases hpq' with hlt | ⟨_, hlt⟩
        · exact not_le_of_gt (lt_of_le_of_lt hp_le hlt) (le_of_eq h1e.symm)
        · exact not_le_of_gt hlt (h2e ▸ hk')
      simp [hk', hne]
    · simp [hk']
  rw [Finset.sum_eq_zero (fun k _ => h1 k), Finset.sum_eq_zero (fun k _ => h2 k), add_zero]

/-- **Bartlett diagonal entries:** at `(i, i)` the diagonal entry of `D(L ↦ L Lᵀ)` is `2 * L_{ii}`,
and at strictly sub-diagonal `(i, j)` (`j < i`) it is `L_{jj}`. -/
theorem spdFromCholJac_diag {D : ℕ} (l : LexLowerIdx D → ℝ) (p : LexLowerIdx D) :
    spdFromCholJac l p p =
      if (ofLex p.1).1 = (ofLex p.1).2 then 2 * l p
      else l ⟨toLex ((ofLex p.1).2, (ofLex p.1).2), le_rfl⟩ := by
  rw [spdFromCholJac_apply_formula]
  let i := (ofLex p.1).1
  let j := (ofLex p.1).2
  have hji : j ≤ i := p.2
  have hsum1 :
      (∑ k : Fin D,
        (if hk : k ≤ i then
            (if (⟨toLex (i, k), hk⟩ : LexLowerIdx D) = p then (1 : ℝ) else 0)
          else 0) *
        (if hk' : k ≤ j then l ⟨toLex (j, k), hk'⟩ else 0)) =
      l ⟨toLex (j, j), le_rfl⟩ := by
    rw [Finset.sum_eq_single j]
    · have hp_eq : (⟨toLex (i, j), hji⟩ : LexLowerIdx D) = p := by
        apply Subtype.ext
        exact Prod.ext rfl rfl
      simp [hji, hp_eq]
    · intro k _ hkj
      by_cases hk : k ≤ i
      · have hne : (⟨toLex (i, k), hk⟩ : LexLowerIdx D) ≠ p := fun h =>
          hkj (congrArg (fun x : LexLowerIdx D => (ofLex x.1).2) h)
        simp [hk, hne]
      · simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsum2 :
      (∑ k : Fin D,
        (if hk : k ≤ i then l ⟨toLex (i, k), hk⟩ else 0) *
        (if hk' : k ≤ j then
            (if (⟨toLex (j, k), hk'⟩ : LexLowerIdx D) = p then (1 : ℝ) else 0)
          else 0)) =
      if i = j then l p else 0 := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · have hp_eq : (⟨toLex (j, j), le_rfl⟩ : LexLowerIdx D) = p := by
          apply Subtype.ext
          exact Prod.ext hij.symm rfl
        simp [hp_eq]
      · intro k _ hkj
        by_cases hk' : k ≤ j
        · have hne : (⟨toLex (j, k), hk'⟩ : LexLowerIdx D) ≠ p := fun h =>
            hkj (congrArg (fun x : LexLowerIdx D => (ofLex x.1).2) h)
          simp [hk', hne]
        · simp [hk']
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk' : k ≤ j
      · have hne : (⟨toLex (j, k), hk'⟩ : LexLowerIdx D) ≠ p := fun h =>
          hij (congrArg (fun x : LexLowerIdx D => (ofLex x.1).1) h).symm
        simp [hk', hne]
      · simp [hk']
  change _ + _ = if i = j then 2 * l p else l ⟨toLex (j, j), le_rfl⟩
  rw [hsum1, hsum2]
  split_ifs with hij
  · have hp_eq : (⟨toLex (j, j), le_rfl⟩ : LexLowerIdx D) = p := by
      apply Subtype.ext
      exact Prod.ext hij.symm rfl
    rw [hp_eq]
    ring
  · rw [add_zero]

/-- **Exact Bartlett Determinant for `L ↦ L Lᵀ`:**
`det D(L ↦ L Lᵀ) = 2^D * ∏_{i : Fin D} (L_{i,i}) ^ (D - i.val)`. -/
theorem spdFromCholJac_det {D : ℕ} (l : LexLowerIdx D → ℝ) :
    (spdFromCholJac l).det =
      (2 : ℝ) ^ D * ∏ i : Fin D, (l ⟨toLex (i, i), le_rfl⟩) ^ (D - i.val) := by
  have hup : (spdFromCholJac l)ᵀ.BlockTriangular id := by
    intro p q hpq
    exact spdFromCholJac_lower l q p hpq
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  have hdiag :
      (∏ p : LexLowerIdx D, (spdFromCholJac l)ᵀ p p) =
        ∏ p : LexLowerIdx D,
          (if (ofLex p.1).1 = (ofLex p.1).2 then (2 : ℝ) else 1) *
            l ⟨toLex ((ofLex p.1).2, (ofLex p.1).2), le_rfl⟩ := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Matrix.transpose_apply, spdFromCholJac_diag]
    split_ifs with h
    · have hp_eq : (⟨toLex ((ofLex p.1).2, (ofLex p.1).2), le_rfl⟩ : LexLowerIdx D) = p := by
        apply Subtype.ext
        exact Prod.ext h.symm rfl
      rw [hp_eq]
    · rw [one_mul]
  rw [hdiag, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard :
        (Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).1 = (ofLex p.1).2)).card = D := by
      have hbij :
          (Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).1 = (ofLex p.1).2)).card =
            (Finset.univ : Finset (Fin D)).card := by
        refine Finset.card_bij (fun p _ => (ofLex p.1).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          apply Subtype.ext
          exact Prod.ext (hp₁.trans (heq.trans hp₂.symm)) heq
        · intro i _
          exact ⟨⟨toLex (i, i), le_rfl⟩, by simp, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
  · rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun p : LexLowerIdx D => (ofLex p.1).2)
      (t := (Finset.univ : Finset (Fin D)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconst :
        (∏ p ∈ Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).2 = j),
          l ⟨toLex ((ofLex p.1).2, (ofLex p.1).2), le_rfl⟩) =
        ∏ _p ∈ Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).2 = j),
          l ⟨toLex (j, j), le_rfl⟩ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
    rw [hconst, Finset.prod_const]
    have hcard :
        (Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).2 = j)).card = D - j.val := by
      have hbij :
          (Finset.univ.filter (fun p : LexLowerIdx D => (ofLex p.1).2 = j)).card =
            (Finset.Ici j : Finset (Fin D)).card := by
        refine Finset.card_bij (fun p _ => (ofLex p.1).1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_Ici]
          exact hp ▸ p.2
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          apply Subtype.ext
          exact Prod.ext heq (hp₁.trans hp₂.symm)
        · intro i hi
          simp only [Finset.mem_Ici] at hi
          exact ⟨⟨toLex (i, j), hi⟩, by simp, rfl⟩
      rw [hbij, Fin.card_Ici]
    rw [hcard]

theorem spdFromCholJac_det_pos {D : ℕ} (l : LexLowerIdx D → ℝ)
    (hdiag : ∀ i : Fin D, 0 < l ⟨toLex (i, i), le_rfl⟩) :
    0 < (spdFromCholJac l).det := by
  rw [spdFromCholJac_det]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2 : 0 < ∏ i : Fin D, (l ⟨toLex (i, i), le_rfl⟩) ^ (D - i.val) :=
    Finset.prod_pos fun i _ => pow_pos (hdiag i) _
  exact mul_pos h1 h2

/-- **Exact Bartlett Log-Jacobian for `L ↦ L Lᵀ`:**
for strictly positive diagonal `0 < L_{i,i}`,
`log |det D(L ↦ L Lᵀ)| = D * log 2 + ∑_{i : Fin D} (D - i.val) * log (L_{i,i})`. -/
theorem spdFromCholJac_log_abs_det {D : ℕ} (l : LexLowerIdx D → ℝ)
    (hdiag : ∀ i : Fin D, 0 < l ⟨toLex (i, i), le_rfl⟩) :
    Real.log |(spdFromCholJac l).det| =
      (D : ℝ) * Real.log 2 +
        ∑ i : Fin D, ((D - i.val : ℕ) : ℝ) * Real.log (l ⟨toLex (i, i), le_rfl⟩) := by
  rw [abs_of_pos (spdFromCholJac_det_pos l hdiag), spdFromCholJac_det]
  have h1 : (2 : ℝ) ^ D ≠ 0 := by positivity
  have h2 : (∏ i : Fin D, (l ⟨toLex (i, i), le_rfl⟩) ^ (D - i.val)) ≠ 0 :=
    (Finset.prod_pos fun i _ => pow_pos (hdiag i) _).ne'
  rw [Real.log_mul h1 h2, Real.log_pow,
    Real.log_prod fun i _ => (pow_pos (hdiag i) _).ne']
  congr 1
  refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _

/-- Packed unconstrained-to-Cholesky map in `LexLowerIdx D` coordinates. -/
def cholLexFwd {D : ℕ} (z : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  fun p => if (ofLex p.1).1 = (ofLex p.1).2 then Real.exp (z p) else z p

/-- Diagonal Jacobian matrix of `cholLexFwd z` in `LexLowerIdx D` coordinates. -/
def cholLexJac {D : ℕ} (z : LexLowerIdx D → ℝ) : Matrix (LexLowerIdx D) (LexLowerIdx D) ℝ :=
  Matrix.diagonal fun p => if (ofLex p.1).1 = (ofLex p.1).2 then Real.exp (z p) else 1

/-- Composite SPD bijector `z ↦ pack(L(z) L(z)ᵀ)` in `LexLowerIdx D` coordinates. -/
def spdBijectorMap {D : ℕ} (z : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  spdFromCholMap (cholLexFwd z)

theorem cholLexFwd_hasFDerivAt {D : ℕ} (z : LexLowerIdx D → ℝ) :
    HasFDerivAt (cholLexFwd (D := D))
      (Matrix.toLin' (cholLexJac z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt (cholLexFwd (D := D))
      (ContinuousLinearMap.pi fun p : LexLowerIdx D =>
        (if (ofLex p.1).1 = (ofLex p.1).2 then Real.exp (z p) else 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) p) z := by
    refine hasFDerivAt_pi.mpr fun p => ?_
    have hproj : HasFDerivAt (fun u : LexLowerIdx D → ℝ => u p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) p) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LexLowerIdx D => ℝ) p).hasFDerivAt
    by_cases h : (ofLex p.1).1 = (ofLex p.1).2
    · simp only [cholLexFwd, h, ↓reduceIte]
      exact HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) z (Real.hasDerivAt_exp (z p)) hproj
    · simp only [cholLexFwd, h, ↓reduceIte, one_smul]
      exact hproj
  refine hpi.congr_fderiv ?_
  ext v p
  simp [cholLexJac, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- Exact Fréchet derivative of the composite SPD bijector `z ↦ L(z) L(z)ᵀ`. -/
theorem spdBijectorMap_hasFDerivAt {D : ℕ} (z : LexLowerIdx D → ℝ) :
    HasFDerivAt (spdBijectorMap (D := D))
      (Matrix.toLin' (spdFromCholJac (cholLexFwd z) * cholLexJac z)).toContinuousLinearMap z := by
  have hcomp := (spdFromCholMap_hasFDerivAt (cholLexFwd z)).comp z (cholLexFwd_hasFDerivAt z)
  refine hcomp.congr_fderiv ?_
  ext v p
  simp [mulVec_mulVec]

theorem cholLexJac_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    (cholLexJac z).det = ∏ i : Fin D, Real.exp (z ⟨toLex (i, i), le_rfl⟩) := by
  rw [cholLexJac, Matrix.det_diagonal]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun p _ => (ofLex p.1).2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    apply Subtype.ext
    exact Prod.ext (hp₁.trans (heq.trans hp₂.symm)) heq
  · intro i _
    exact ⟨⟨toLex (i, i), le_rfl⟩, by simp, rfl⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    congr 2
    apply Subtype.ext
    exact Prod.ext hp rfl

/-- Exact determinant of the composite SPD bijector `z ↦ L(z) L(z)ᵀ`:
`det D(z ↦ L(z) L(z)ᵀ) = 2^D * ∏_{i : Fin D} exp((D - i.val + 1) * z_{i,i})`. -/
theorem spdBijectorJac_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    (spdFromCholJac (cholLexFwd z) * cholLexJac z).det =
      (2 : ℝ) ^ D *
        ∏ i : Fin D, Real.exp (((D - i.val + 1 : ℕ) : ℝ) * z ⟨toLex (i, i), le_rfl⟩) := by
  rw [Matrix.det_mul, spdFromCholJac_det, cholLexJac_det, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdiag : cholLexFwd z ⟨toLex (i, i), le_rfl⟩ = Real.exp (z ⟨toLex (i, i), le_rfl⟩) := by
    simp [cholLexFwd]
  rw [hdiag, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **Exact Composite SPD Log-Jacobian (matching `BijectorKind::Spd` 1-for-1):**
`log |det D(z ↦ L(z) L(z)ᵀ)| = D * log 2 + ∑_{i : Fin D} (D - i.val + 1) * z_{i,i}`. -/
theorem spdBijectorJac_log_abs_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    Real.log |(spdFromCholJac (cholLexFwd z) * cholLexJac z).det| =
      (D : ℝ) * Real.log 2 +
        ∑ i : Fin D, ((D - i.val + 1 : ℕ) : ℝ) * z ⟨toLex (i, i), le_rfl⟩ := by
  rw [spdBijectorJac_det]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have h2 :
      0 < ∏ i : Fin D, Real.exp (((D - i.val + 1 : ℕ) : ℝ) * z ⟨toLex (i, i), le_rfl⟩) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  rw [abs_of_pos (mul_pos h1 h2), Real.log_mul h1.ne' h2.ne', Real.log_pow,
    Real.log_prod fun i _ => (Real.exp_pos _).ne']
  congr 1
  refine Finset.sum_congr rfl fun i _ => Real.log_exp _

/-! ## Section 4: `UnitVector` (`S^{K-1}` via Radial-Projection Embedding) -/

/-- Squared Euclidean norm `∑ i, (z i)^2` on `Fin K → ℝ`. -/
def euclidNormSq {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (z i) ^ 2

/-- Euclidean norm `√(∑ i, (z i)^2)` on `Fin K → ℝ`. -/
def euclidNorm {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq z)

/-- Radial projection onto the unit sphere `S^{K-1}`: `z ↦ z / ‖z‖`. -/
def unitVecProj {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => z i / euclidNorm z

/-- Stan/Muller radial Gaussian log-potential `-(1/2) * ‖z‖^2`. -/
def unitVecRadialPotential {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * euclidNormSq z

theorem euclidNormSq_nonneg {K : ℕ} (z : Fin K → ℝ) :
    0 ≤ euclidNormSq z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (z i)

theorem euclidNormSq_pos_of_ne_zero {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    0 < euclidNormSq z := by
  have hex : ∃ i : Fin K, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => sq_nonneg (z i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

theorem euclidNorm_pos_of_ne_zero {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    0 < euclidNorm z :=
  Real.sqrt_pos.mpr (euclidNormSq_pos_of_ne_zero hz)

/-- Exact unit sphere membership: for any `z ≠ 0`, `∑ i, (unitVecProj z i)^2 = 1`. -/
theorem unitVecProj_norm_sq_eq_one {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    euclidNormSq (unitVecProj z) = 1 := by
  have hpos : 0 < euclidNormSq z := euclidNormSq_pos_of_ne_zero hz
  unfold euclidNormSq unitVecProj euclidNorm
  simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Positive radial scaling invariance: `unitVecProj (c • z) = unitVecProj z` for `0 < c`. -/
theorem unitVecProj_smul_pos {K : ℕ} {c : ℝ} (hc : 0 < c) (z : Fin K → ℝ) :
    unitVecProj (c • z) = unitVecProj z := by
  have hnorm : euclidNorm (c • z) = c * euclidNorm z := by
    unfold euclidNorm euclidNormSq
    have hsq : (∑ i : Fin K, ((c • z) i) ^ 2) = c ^ 2 * ∑ i : Fin K, (z i) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  funext i
  simp only [unitVecProj, Pi.smul_apply, smul_eq_mul, hnorm]
  exact mul_div_mul_left (z i) (euclidNorm z) hc.ne'

/-- Any orthogonal matrix `Q` (`Qᵀ * Q = 1`) preserves squared Euclidean norm. -/
theorem orthogonal_mulVec_norm_sq {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    euclidNormSq (Q *ᵥ z) = euclidNormSq z := by
  have hdot : (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← vecMul_transpose, Matrix.vecMul_vecMul, hQ, vecMul_one]
  simpa only [euclidNormSq, dotProduct, sq] using hdot

/-- Orthogonal equivariance of radial projection: `unitVecProj (Q *ᵥ z) = Q *ᵥ unitVecProj z`
for any orthogonal matrix `Q` (`Qᵀ * Q = 1`). -/
theorem unitVecProj_orthogonal_equivariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    unitVecProj (Q *ᵥ z) = Q *ᵥ unitVecProj z := by
  have hnorm : euclidNorm (Q *ᵥ z) = euclidNorm z := by
    unfold euclidNorm
    rw [orthogonal_mulVec_norm_sq hQ z]
  funext i
  simp only [unitVecProj, hnorm, Matrix.mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- Orthogonal invariance of the radial Gaussian potential `-(1/2) * ‖z‖^2`. -/
theorem unitVecRadialPotential_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    unitVecRadialPotential (Q *ᵥ z) = unitVecRadialPotential z := by
  unfold unitVecRadialPotential
  rw [orthogonal_mulVec_norm_sq hQ z]

/-- Orthogonal invariance of the standard Gaussian radial density `exp(-(1/2) * ‖z‖^2)`. -/
theorem stdGaussDensity_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * euclidNormSq (Q *ᵥ z)) =
      Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) := by
  rw [orthogonal_mulVec_norm_sq hQ z]

/-- Pointwise `O(K)`-invariance of the density `p(z / ‖z‖) * exp(-(1/2) * ‖z‖^2)` for any
orthogonal matrix `Q` (`Qᵀ * Q = 1`) and any `z ≠ 0`, whenever `p` is constant on the unit
sphere `S^{K-1}`. -/
theorem unitVecTargetDensity_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (p : (Fin K → ℝ) → ℝ)
    (hp_const : ∀ x y : Fin K → ℝ, euclidNormSq x = 1 → euclidNormSq y = 1 → p x = p y)
    {z : Fin K → ℝ} (hz : z ≠ 0) :
    p (unitVecProj (Q *ᵥ z)) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq (Q *ᵥ z)) =
      p (unitVecProj z) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) := by
  have hQz_ne : Q *ᵥ z ≠ 0 := by
    intro hzero
    have := congrArg (fun v => Qᵀ *ᵥ v) hzero
    rw [mulVec_mulVec, hQ, one_mulVec, mulVec_zero] at this
    exact hz this
  rw [stdGaussDensity_orthogonal_invariant hQ z,
    hp_const (unitVecProj (Q *ᵥ z)) (unitVecProj z)
      (unitVecProj_norm_sq_eq_one hQz_ne) (unitVecProj_norm_sq_eq_one hz)]

/-- Standard isotropic Gaussian measure `N(0, I_K)` on `Fin K → ℝ`. -/
def stdGaussMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  (volume : Measure (Fin K → ℝ)).withDensity fun z =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z))

/-- Any orthogonal matrix `Q` (`Qᵀ * Q = 1`) has `|det Q| = 1`. -/
theorem orthogonal_det_abs_eq_one {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  have hsq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    simpa [sq] using h
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

/-- Any orthogonal linear map `z ↦ Q *ᵥ z` (`Qᵀ * Q = 1`) preserves Lebesgue measure on
`Fin K → ℝ`. -/
theorem orthogonal_mulVec_measurePreserving {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun z : Fin K → ℝ => Q *ᵥ z)
      (volume : Measure (Fin K → ℝ)) (volume : Measure (Fin K → ℝ)) := by
  have hmeas : Measurable (fun z : Fin K → ℝ => Q *ᵥ z) := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable (fun z : Fin K → ℝ => ∑ j : Fin K, Q i j * z j)
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)
  have hdet : LinearMap.det Q.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    intro h0
    have h1 := orthogonal_det_abs_eq_one hQ
    simp [h0] at h1
  refine ⟨hmeas, ?_⟩
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin K → ℝ)) hdet
  rw [Matrix.det_mulVecLin, abs_inv, orthogonal_det_abs_eq_one hQ, inv_one,
    ENNReal.ofReal_one, one_smul] at h
  exact h

/-- Exact measure-level `O(K)`-invariance of the standard isotropic Gaussian measure
`stdGaussMeasure K`: pushing forward by any orthogonal `Q` (`Qᵀ * Q = 1`) leaves
`stdGaussMeasure K` invariant. -/
theorem stdGaussMeasure_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    (stdGaussMeasure K).map (fun z : Fin K → ℝ => Q *ᵥ z) = stdGaussMeasure K := by
  have hmp := orthogonal_mulVec_measurePreserving hQ
  let dens : (Fin K → ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z))
  have hdens_meas : Measurable dens := by
    have hsq_meas : Measurable (euclidNormSq (K := K)) :=
      Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hsq_meas)))
  ext A hA
  rw [Measure.map_apply hmp.measurable hA, stdGaussMeasure,
    withDensity_apply _ (hmp.measurable hA), withDensity_apply _ hA]
  change ∫⁻ z in (fun z => Q *ᵥ z) ⁻¹' A, dens z ∂volume = ∫⁻ w in A, dens w ∂volume
  conv_rhs => rw [← hmp.map_eq]
  rw [setLIntegral_map hA hdens_meas hmp.measurable]
  refine setLIntegral_congr_fun (hmp.measurable hA) fun z _ => ?_
  simp only [dens, orthogonal_mulVec_norm_sq hQ z]

private theorem measurable_unitVecProj {K : ℕ} :
    Measurable (unitVecProj (K := K)) := by
  have hnorm_meas : Measurable (euclidNorm (K := K)) := by
    unfold euclidNorm euclidNormSq
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2)
  refine measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div hnorm_meas

/-- **Exact Measure-Level `O(K)`-Invariance of the Spherical Pushforward:**
for any orthogonal matrix `Q` (`Qᵀ * Q = 1`), the pushforward measure
`(stdGaussMeasure K).map unitVecProj` is invariant under `x ↦ Q *ᵥ x`.
(This proves `O(K)`-invariance of the pushforward measure itself, without claiming
uniqueness of spherical Haar measure.) -/
theorem unitVecProj_pushforward_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    ((stdGaussMeasure K).map unitVecProj).map (fun x : Fin K → ℝ => Q *ᵥ x) =
      (stdGaussMeasure K).map unitVecProj := by
  have hQ_meas : Measurable (fun x : Fin K → ℝ => Q *ᵥ x) :=
    (orthogonal_mulVec_measurePreserving hQ).measurable
  rw [Measure.map_map hQ_meas measurable_unitVecProj]
  have hcomm : (fun x : Fin K → ℝ => Q *ᵥ x) ∘ (unitVecProj (K := K)) =
      unitVecProj ∘ fun z : Fin K → ℝ => Q *ᵥ z :=
    funext fun z => (unitVecProj_orthogonal_equivariant hQ z).symm
  rw [hcomm, ← Measure.map_map measurable_unitVecProj hQ_meas,
    stdGaussMeasure_orthogonal_invariant hQ]

/-- Differentiability (no pole singularities) of `unitVecProj` on `ℝ^K \ {0}`. -/
theorem unitVecProj_differentiableAt {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (unitVecProj (K := K)) z := by
  have hcoord : ∀ i : Fin K, DifferentiableAt ℝ (fun u : Fin K → ℝ => u i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).differentiableAt
  have hsq_diff : DifferentiableAt ℝ (euclidNormSq (K := K)) z := by
    unfold euclidNormSq
    exact DifferentiableAt.fun_sum fun i _ => (hcoord i).pow 2
  have hnorm_diff : DifferentiableAt ℝ (euclidNorm (K := K)) z := by
    unfold euclidNorm
    exact hsq_diff.sqrt (euclidNormSq_pos_of_ne_zero hz).ne'
  refine differentiableAt_pi.mpr fun i => ?_
  have hinv : DifferentiableAt ℝ (fun u : Fin K → ℝ => (euclidNorm u)⁻¹) z :=
    hnorm_diff.inv (euclidNorm_pos_of_ne_zero hz).ne'
  simpa [unitVecProj, div_eq_mul_inv] using (hcoord i).fun_mul hinv

/-! ## Section 5: Vector-Valued Bounds (`LowerExp`, `UpperNegExp`, `IntervalLogit`) -/

/-- Exact real-valued log-sigmoid `logSigmoid z = -log (1 + exp (-z))`.
In floating-point runtimes this algebraic identity is evaluated branch-wise (e.g., via
`-log1p(exp(-z))` for `z ≥ 0` and `z - log1p(exp(z))` for `z < 0`) to prevent `exp`
overflow for large negative `z`. -/
def logSigmoid (z : ℝ) : ℝ := -Real.log (1 + Real.exp (-z))

theorem logSigmoid_eq_log_sigmoid (z : ℝ) :
    logSigmoid z = Real.log (sigmoid z) := by
  rw [fp_log_sigmoid, log1pExp, log1p, logSigmoid]

/-- Exact equivalence between naive `log (sigmoid z * (1 - sigmoid z))` and
`logSigmoid z + logSigmoid (-z)`. -/
theorem log_sigmoid_mul_one_sub_eq_logSigmoid (z : ℝ) :
    Real.log (sigmoid z * (1 - sigmoid z)) = logSigmoid z + logSigmoid (-z) := by
  have hs : 0 < sigmoid z := sigmoid_pos z
  have h1s : 0 < 1 - sigmoid z := one_sub_sigmoid z ▸ sigmoid_pos (-z)
  rw [Real.log_mul hs.ne' h1s.ne', one_sub_sigmoid, ← logSigmoid_eq_log_sigmoid,
    ← logSigmoid_eq_log_sigmoid]

/-! ### 5A. `LowerExp` (`x_i = L_i + exp(z_i)`) -/

def vecLowerExp {K : ℕ} (L z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => L i + Real.exp (z i)

def vecLowerExpInv {K : ℕ} (L x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (x i - L i)

def vecLowerExpJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => Real.exp (z i)

theorem vecLowerExp_mem {K : ℕ} (L z : Fin K → ℝ) (i : Fin K) :
    L i < vecLowerExp L z i := by
  simp only [vecLowerExp]
  linarith [Real.exp_pos (z i)]

theorem vecLowerExp_left_inv {K : ℕ} (L z : Fin K → ℝ) :
    vecLowerExpInv L (vecLowerExp L z) = z := by
  funext i
  simp [vecLowerExpInv, vecLowerExp]

theorem vecLowerExp_right_inv {K : ℕ} (L x : Fin K → ℝ) (hx : ∀ i, L i < x i) :
    vecLowerExp L (vecLowerExpInv L x) = x := by
  funext i
  simp only [vecLowerExp, vecLowerExpInv, Real.exp_log (sub_pos.mpr (hx i))]
  ring

theorem vecLowerExp_hasFDerivAt {K : ℕ} (L z : Fin K → ℝ) :
    HasFDerivAt (vecLowerExp L) (Matrix.toLin' (vecLowerExpJac z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt (vecLowerExp L)
      (ContinuousLinearMap.pi fun i : Fin K =>
        Real.exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i) z := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hproj : HasFDerivAt (fun u : Fin K → ℝ => u i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).hasFDerivAt
    exact (HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) z (Real.hasDerivAt_exp (z i)) hproj).const_add (L i)
  convert hpi using 1
  ext v i
  simp [vecLowerExpJac, Matrix.mulVec_diagonal]

theorem vecLowerExpJac_det {K : ℕ} (z : Fin K → ℝ) :
    (vecLowerExpJac z).det = ∏ i : Fin K, Real.exp (z i) :=
  Matrix.det_diagonal

theorem vecLowerExpJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(vecLowerExpJac z).det| = ∑ i : Fin K, z i := by
  rw [vecLowerExpJac_det]
  have hpos : 0 < ∏ i : Fin K, Real.exp (z i) := Finset.prod_pos fun i _ => Real.exp_pos _
  rw [abs_of_pos hpos, Real.log_prod fun i _ => (Real.exp_pos _).ne']
  refine Finset.sum_congr rfl fun i _ => Real.log_exp _

/-! ### 5B. `UpperNegExp` (`x_i = U_i - exp(z_i)`) -/

def vecUpperNegExp {K : ℕ} (U z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => U i - Real.exp (z i)

def vecUpperNegExpInv {K : ℕ} (U x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (U i - x i)

def vecUpperNegExpJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => -Real.exp (z i)

theorem vecUpperNegExp_mem {K : ℕ} (U z : Fin K → ℝ) (i : Fin K) :
    vecUpperNegExp U z i < U i := by
  simp only [vecUpperNegExp]
  linarith [Real.exp_pos (z i)]

theorem vecUpperNegExp_left_inv {K : ℕ} (U z : Fin K → ℝ) :
    vecUpperNegExpInv U (vecUpperNegExp U z) = z := by
  funext i
  simp [vecUpperNegExpInv, vecUpperNegExp]

theorem vecUpperNegExp_right_inv {K : ℕ} (U x : Fin K → ℝ) (hx : ∀ i, x i < U i) :
    vecUpperNegExp U (vecUpperNegExpInv U x) = x := by
  funext i
  simp only [vecUpperNegExp, vecUpperNegExpInv, Real.exp_log (sub_pos.mpr (hx i))]
  ring

theorem vecUpperNegExp_hasFDerivAt {K : ℕ} (U z : Fin K → ℝ) :
    HasFDerivAt (vecUpperNegExp U) (Matrix.toLin' (vecUpperNegExpJac z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt (vecUpperNegExp U)
      (ContinuousLinearMap.pi fun i : Fin K =>
        -(Real.exp (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i)) z := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hproj : HasFDerivAt (fun u : Fin K → ℝ => u i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).hasFDerivAt
    exact (HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp) z (Real.hasDerivAt_exp (z i)) hproj).const_sub (U i)
  convert hpi using 1
  ext v i
  simp [vecUpperNegExpJac, Matrix.mulVec_diagonal]

theorem vecUpperNegExpJac_det {K : ℕ} (z : Fin K → ℝ) :
    (vecUpperNegExpJac z).det = (-1 : ℝ) ^ K * ∏ i : Fin K, Real.exp (z i) := by
  rw [vecUpperNegExpJac, Matrix.det_diagonal]
  have h : (∏ i : Fin K, -Real.exp (z i)) = ∏ i : Fin K, (-1 : ℝ) * Real.exp (z i) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem vecUpperNegExpJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(vecUpperNegExpJac z).det| = ∑ i : Fin K, z i := by
  rw [vecUpperNegExpJac_det, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpos : 0 < ∏ i : Fin K, Real.exp (z i) := Finset.prod_pos fun i _ => Real.exp_pos _
  rw [abs_of_pos hpos, Real.log_prod fun i _ => (Real.exp_pos _).ne']
  refine Finset.sum_congr rfl fun i _ => Real.log_exp _

/-! ### 5C. `IntervalLogit` (`x_i = L_i + (U_i - L_i) * sigmoid(z_i)`) -/

def vecIntervalLogit {K : ℕ} (L U z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => L i + (U i - L i) * sigmoid (z i)

def vecIntervalLogitInv {K : ℕ} (L U x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (x i - L i) - Real.log (U i - x i)

def vecIntervalLogitJac {K : ℕ} (L U z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i))

theorem vecIntervalLogit_mem {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) (i : Fin K) :
    L i < vecIntervalLogit L U z i ∧ vecIntervalLogit L U z i < U i :=
  interval_in_open (hLU i) (z i)

theorem vecIntervalLogit_left_inv {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) :
    vecIntervalLogitInv L U (vecIntervalLogit L U z) = z := by
  funext i
  exact interval_inverse_exact (hLU i) (z i)

theorem vecIntervalLogit_right_inv {K : ℕ} (L U x : Fin K → ℝ)
    (hx : ∀ i, L i < x i ∧ x i < U i) :
    vecIntervalLogit L U (vecIntervalLogitInv L U x) = x := by
  funext i
  have h1 : 0 < x i - L i := sub_pos.mpr (hx i).1
  have h2 : 0 < U i - x i := sub_pos.mpr (hx i).2
  have h3 : 0 < U i - L i := by linarith
  simp only [vecIntervalLogit, vecIntervalLogitInv, sigmoid]
  rw [neg_sub, Real.exp_sub, Real.exp_log h2, Real.exp_log h1]
  field_simp [h1.ne', h3.ne']
  ring

theorem vecIntervalLogit_hasFDerivAt {K : ℕ} (L U z : Fin K → ℝ) :
    HasFDerivAt (vecIntervalLogit L U)
      (Matrix.toLin' (vecIntervalLogitJac L U z)).toContinuousLinearMap z := by
  have hpi : HasFDerivAt (vecIntervalLogit L U)
      (ContinuousLinearMap.pi fun i : Fin K =>
        (U i - L i) •
          ((sigmoid (z i) * (1 - sigmoid (z i))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i)) z := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hproj : HasFDerivAt (fun u : Fin K → ℝ => u i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) i).hasFDerivAt
    have hsig := HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) z (hasDerivAt_sigmoid (z i)) hproj
    exact (hsig.const_mul (U i - L i)).const_add (L i)
  refine hpi.congr_fderiv ?_
  ext v i
  simp [vecIntervalLogitJac, Matrix.mulVec_diagonal]
  ring

theorem vecIntervalLogitJac_det {K : ℕ} (L U z : Fin K → ℝ) :
    (vecIntervalLogitJac L U z).det =
      ∏ i : Fin K, (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i)) :=
  Matrix.det_diagonal

theorem vecIntervalLogitJac_log_abs_det {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) :
    Real.log |(vecIntervalLogitJac L U z).det| =
      ∑ i : Fin K, (Real.log (U i - L i) + logSigmoid (z i) + logSigmoid (-z i)) := by
  have hterm_pos : ∀ i : Fin K, 0 < (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i)) := fun i => by
    have h1 : 0 < U i - L i := sub_pos.mpr (hLU i)
    have h2 : 0 < sigmoid (z i) := sigmoid_pos (z i)
    have h3 : 0 < 1 - sigmoid (z i) := one_sub_sigmoid (z i) ▸ sigmoid_pos (-z i)
    positivity
  rw [vecIntervalLogitJac_det]
  have hprod_pos : 0 < ∏ i : Fin K, (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i)) :=
    Finset.prod_pos fun i _ => hterm_pos i
  rw [abs_of_pos hprod_pos, Real.log_prod fun i _ => (hterm_pos i).ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Real.log_mul (sub_pos.mpr (hLU i)).ne'
      (mul_pos (sigmoid_pos (z i)) (one_sub_sigmoid (z i) ▸ sigmoid_pos (-z i))).ne',
    log_sigmoid_mul_one_sub_eq_logSigmoid]
  ring

end NumenomicsPPL
