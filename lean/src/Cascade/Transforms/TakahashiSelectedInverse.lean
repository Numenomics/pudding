import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Takahashi Selected Inverse, Support-Restricted Log-Det Trace, and Woodbury Diagonal Identities

Algebraic and calculus foundations for sparse AMD simplicial LLT with exact Takahashi selected
inverse in `SchurCollapsedTarget` and BLAS-3/TRSM diagonal trace in `WoodburyCollapsedTarget`:

1. **Lower-triangular inverse & Takahashi recursion**:
   For an invertible lower-triangular Cholesky factor `L` of `H = L * Lᵀ` and `Z = H⁻¹`:
   - `L⁻¹` is lower-triangular with `(L⁻¹) i i = (L i i)⁻¹` and `Lᵀ * Z = L⁻¹`.
   - Every entry `Z i j` satisfies
     `L i i * Z i j + ∑_{k > i} L k i * Z k j = L⁻¹ i j`.
   - For `i < j`, `Z i j = -(L i i)⁻¹ * ∑_{k > i, L k i ≠ 0} L k i * (if k ≤ j then Z k j else Z j k)`.
   - On the diagonal, `Z i i = (L i i)⁻¹ ^ 2 - (L i i)⁻¹ * ∑_{k > i, L k i ≠ 0} L k i * Z k i`.
2. **AMD permutation congruence**:
   For any coordinate permutation `σ`, permuting `H ↦ P H Pᵀ` preserves `det` and `log det`,
   and `(P H Pᵀ)⁻¹ i j = H⁻¹ (σ i) (σ j)`.
3. **Support-restricted trace & exact log-determinant gradient**:
   For symmetric `Z` and symmetric `dH` supported in `S`,
   `tr(Z * dH) = ∑_{(i, j) ∈ S} Z i j * dH i j`, and via Jacobi's formula,
   `d/dt [-(1 / 2) * log det H(t)] = -(1 / 2) * ∑_{(i, j) ∈ S} (H t₀)⁻¹ i j * H' i j` —
   proving that the marginal log-determinant gradient depends ONLY on the selected inverse
   entries on `supp(H)`.
4. **Woodbury diagonal and rank-1 trace identities**:
   For `M = L * Lᵀ` with invertible `L`,
   `(M⁻¹) i i = ∑_k (L⁻¹ k i) ^ 2` and `xᵀ M⁻¹ x = ∑_k (L⁻¹ *ᵥ x) k ^ 2`, eliminating
   unnecessary off-diagonal inversion work.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Transforms.TakahashiSelectedInverse

/-! ## 1. Lower-Triangular Inverse & Takahashi Recursion -/

/-- A lower-triangular matrix `L` with nonzero diagonal has nonzero determinant `∏ i, L i i`. -/
lemma isUnit_det_of_lowerTriangular {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0) :
    IsUnit L.det := by
  have hdet : L.det = ∏ i : Fin n, L i i := Matrix.det_of_isLowerTriangular L hL_tri
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hL_diag i)

/-- The inverse of a lower-triangular matrix with nonzero diagonal is lower-triangular. -/
theorem lowerTriangular_inv_zero_above {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0) :
    ∀ i j : Fin n, i < j → L⁻¹ i j = 0 := by
  have hunit : IsUnit L.det := isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hunit
  intro i j hij
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    have hentry : (L * L⁻¹) i j = 0 := by
      rw [hmul, Matrix.one_apply_ne (ne_of_lt hij)]
    rw [Matrix.mul_apply] at hentry
    have hsingle : ∑ k : Fin n, L i k * L⁻¹ k j = L i i * L⁻¹ i j := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hkj : k < j := lt_trans hlt hij
          have hkval : k.val < m := by
            rw [← hval]
            exact hlt
          rw [ih k.val hkval k hkj rfl, mul_zero]
        · rw [hL_tri i k hgt, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsingle] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (hL_diag i)

/-- The diagonal of `L⁻¹` for a lower-triangular invertible matrix `L` equals `(L i i)⁻¹`. -/
theorem lowerTriangular_inv_diag {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (i : Fin n) :
    L⁻¹ i i = (L i i)⁻¹ := by
  have hunit : IsUnit L.det := isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hunit
  have hentry : (L * L⁻¹) i i = 1 := by
    rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hentry
  have hsingle : ∑ k : Fin n, L i k * L⁻¹ k i = L i i * L⁻¹ i i := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [lowerTriangular_inv_zero_above L hL_tri hL_diag k i hlt, mul_zero]
      · rw [hL_tri i k hgt, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsingle] at hentry
  exact eq_inv_of_mul_eq_one_right hentry

/-- For `H = L * Lᵀ` with invertible `L`, `H` is invertible, `Z = H⁻¹` is symmetric,
and `Lᵀ * Z = L⁻¹`. -/
theorem cholesky_inv_symm_and_lt_mul {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) :
    let H := L * Lᵀ
    let Z := H⁻¹
    IsUnit H.det ∧ Zᵀ = Z ∧ Lᵀ * Z = L⁻¹ := by
  intro H Z
  have hH_det : H.det = L.det * L.det := by
    dsimp [H]
    rw [Matrix.det_mul, Matrix.det_transpose]
  have hH_unit : IsUnit H.det := by
    rw [hH_det]
    exact hL_unit.mul hL_unit
  have hH_symm : Hᵀ = H := by
    dsimp [H]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hZ_symm : Zᵀ = Z := by
    dsimp [Z]
    rw [Matrix.transpose_nonsing_inv, hH_symm]
  have hlt : Lᵀ * Z = L⁻¹ := by
    calc
      Lᵀ * Z = 1 * (Lᵀ * Z) := by rw [Matrix.one_mul]
      _ = (L⁻¹ * L) * (Lᵀ * Z) := by rw [Matrix.nonsing_inv_mul L hL_unit]
      _ = L⁻¹ * ((L * Lᵀ) * Z) := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (H * H⁻¹) := rfl
      _ = L⁻¹ * 1 := by rw [Matrix.mul_nonsing_inv H hH_unit]
      _ = L⁻¹ := by rw [Matrix.mul_one]
  exact ⟨hH_unit, hZ_symm, hlt⟩

/-- General Takahashi row equation: for lower-triangular invertible `L` and `Z = (L * Lᵀ)⁻¹`,
every entry `(i, j)` satisfies
`L i i * Z i j + ∑_{k > i} L k i * Z k j = L⁻¹ i j`. -/
theorem takahashi_row_equation {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (i j : Fin n) :
    let Z := (L * Lᵀ)⁻¹
    L i i * Z i j + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j =
      L⁻¹ i j := by
  intro Z
  have hL_unit : IsUnit L.det := isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hlt : Lᵀ * Z = L⁻¹ := (cholesky_inv_symm_and_lt_mul L hL_unit).2.2
  have hentry : (Lᵀ * Z) i j = L⁻¹ i j := congrFun (congrFun hlt i) j
  rw [Matrix.mul_apply] at hentry
  have hsplit :
      ∑ k : Fin n, Lᵀ i k * Z k j =
        L i i * Z i j + ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j := by
    have hzero_lt :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < i), L k i * Z k j = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hL_tri k i (Finset.mem_filter.mp hk).2, zero_mul]
    have hle_sum :
        ∑ k : Fin n, L k i * Z k j =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k), L k i * Z k j := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin n => i ≤ k)]
      have hnot :
          Finset.univ.filter (fun k : Fin n => ¬ i ≤ k) =
            Finset.univ.filter (fun k : Fin n => k < i) := by
        ext k; simp [not_le]
      rw [hnot, hzero_lt, add_zero]
    have hpart :
        Finset.univ.filter (fun k : Fin n => i ≤ k) =
          insert i (Finset.univ.filter (fun k : Fin n => i < k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
    have hi_not_mem : i ∉ Finset.univ.filter (fun k : Fin n => i < k) := by
      simp
    simp only [Matrix.transpose_apply]
    rw [hle_sum, hpart, Finset.sum_insert hi_not_mem]
  rw [← hsplit]
  exact hentry

/-- Takahashi off-diagonal recursion (`i < j`):
`Z i j = -(L i i)⁻¹ * ∑_{k > i} L k i * Z k j`. -/
theorem takahashi_offdiag {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    {i j : Fin n} (hij : i < j) :
    let Z := (L * Lᵀ)⁻¹
    Z i j =
      -(L i i)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j := by
  intro Z
  have hrow := takahashi_row_equation L hL_tri hL_diag i j
  have hzero : L⁻¹ i j = 0 := lowerTriangular_inv_zero_above L hL_tri hL_diag i j hij
  rw [hzero] at hrow
  have hdiag : L i i ≠ 0 := hL_diag i
  have hmul :
      L i i * Z i j =
        -(∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j) :=
    eq_neg_of_add_eq_zero_left hrow
  calc
    Z i j = (L i i)⁻¹ * (L i i * Z i j) := by rw [inv_mul_cancel_left₀ hdiag]
    _ = (L i i)⁻¹ * -(∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j) := by
      rw [hmul]
    _ = -(L i i)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * Z k j := by
      ring

/-- Takahashi off-diagonal recursion restricted to the sparse column support `{k > i | L k i ≠ 0}`
and accessing only upper-triangle entries via symmetry `Z k j = Z j k`. -/
theorem takahashi_offdiag_sparse_symm {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    {i j : Fin n} (hij : i < j) :
    let Z := (L * Lᵀ)⁻¹
    Z i j =
      -(L i i)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
          L k i * (if k ≤ j then Z k j else Z j k) := by
  intro Z
  have hL_unit : IsUnit L.det := isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hZ_symm : Zᵀ = Z := (cholesky_inv_symm_and_lt_mul L hL_unit).2.1
  dsimp only [Z]
  rw [takahashi_offdiag L hL_tri hL_diag hij]
  congr 1
  have hsymm_term :
      ∀ k : Fin n, L k i * (L * Lᵀ)⁻¹ k j =
        L k i * (if k ≤ j then (L * Lᵀ)⁻¹ k j else (L * Lᵀ)⁻¹ j k) := by
    intro k
    split_ifs
    · rfl
    · have hkj : (L * Lᵀ)⁻¹ j k = (L * Lᵀ)⁻¹ k j := by
        have := congrFun (congrFun hZ_symm k) j
        simpa [Z, Matrix.transpose_apply] using this
      rw [hkj]
  calc
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * (L * Lᵀ)⁻¹ k j
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
            L k i * (if k ≤ j then (L * Lᵀ)⁻¹ k j else (L * Lᵀ)⁻¹ j k) :=
          Finset.sum_congr rfl fun k _ => hsymm_term k
    _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
          L k i * (if k ≤ j then (L * Lᵀ)⁻¹ k j else (L * Lᵀ)⁻¹ j k) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk.1
        · intro k hk hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk hnot
          rw [hnot hk, zero_mul]

/-- Takahashi diagonal recursion:
`Z i i = (L i i)⁻¹ ^ 2 - (L i i)⁻¹ * ∑_{k > i, L k i ≠ 0} L k i * Z i k`. -/
theorem takahashi_diag_sparse_symm {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (i : Fin n) :
    let Z := (L * Lᵀ)⁻¹
    Z i i =
      ((L i i)⁻¹) ^ 2 -
        (L i i)⁻¹ *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0), L k i * Z i k := by
  intro Z
  have hL_unit : IsUnit L.det := isUnit_det_of_lowerTriangular L hL_tri hL_diag
  have hZ_symm : Zᵀ = Z := (cholesky_inv_symm_and_lt_mul L hL_unit).2.1
  have hrow := takahashi_row_equation L hL_tri hL_diag i i
  dsimp only at hrow
  rw [lowerTriangular_inv_diag L hL_tri hL_diag i] at hrow
  have hdiag : L i i ≠ 0 := hL_diag i
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * (L * Lᵀ)⁻¹ k i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
          L k i * (L * Lᵀ)⁻¹ i k := by
    have hsymm :
        ∀ k : Fin n, (L * Lᵀ)⁻¹ k i = (L * Lᵀ)⁻¹ i k := fun k => by
      have := congrFun (congrFun hZ_symm i) k
      simpa [Matrix.transpose_apply] using this
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * (L * Lᵀ)⁻¹ k i
          = ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), L k i * (L * Lᵀ)⁻¹ i k :=
            Finset.sum_congr rfl fun k _ => by rw [hsymm k]
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
            L k i * (L * Lᵀ)⁻¹ i k := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact hk.1
          · intro k hk hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk hnot
            rw [hnot hk, zero_mul]
  rw [hsum_eq] at hrow
  have hmul :
      L i i * (L * Lᵀ)⁻¹ i i =
        (L i i)⁻¹ - ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
          L k i * (L * Lᵀ)⁻¹ i k :=
    eq_sub_of_add_eq hrow
  dsimp only [Z]
  calc
    (L * Lᵀ)⁻¹ i i = (L i i)⁻¹ * (L i i * (L * Lᵀ)⁻¹ i i) := by
      rw [inv_mul_cancel_left₀ hdiag]
    _ = (L i i)⁻¹ * ((L i i)⁻¹ -
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
            L k i * (L * Lᵀ)⁻¹ i k) := by
      rw [hmul]
    _ = ((L i i)⁻¹) ^ 2 -
          (L i i)⁻¹ *
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k ∧ L k i ≠ 0),
              L k i * (L * Lᵀ)⁻¹ i k := by
      ring

/-! ## 2. AMD Permutation Congruence -/

/-- Row permutation matrix `(permMat σ) i j = 1` iff `j = σ i`. -/
def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j = σ i then 1 else 0

lemma permMat_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat σ * (permMat σ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hne]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

lemma permMat_transpose_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ)ᵀ * permMat σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : j ≠ i := Ne.symm hij
      simp [hij, hne]
  · intro k _ hk
    have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (σ.symm i)) h

lemma permMat_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permMat σ * A * (permMat σ)ᵀ) i j = A (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ (σ i)) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ (σ j)) h

/-- Permuting `H ↦ P H Pᵀ` under a fill-reducing ordering `σ` (such as AMD) preserves
determinant and commutes with matrix inversion: `(P H Pᵀ)⁻¹ i j = H⁻¹ (σ i) (σ j)`. -/
theorem perm_congruence_det_and_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (hH_unit : IsUnit H.det) :
    let P := permMat σ
    (P * H * Pᵀ).det = H.det ∧
    (P * H * Pᵀ)⁻¹ = P * H⁻¹ * Pᵀ ∧
    ∀ i j : Fin n, (P * H * Pᵀ)⁻¹ i j = H⁻¹ (σ i) (σ j) := by
  intro P
  have hPPt : P * Pᵀ = 1 := permMat_mul_transpose σ
  have hPtP : Pᵀ * P = 1 := permMat_transpose_mul σ
  have hPdet_sq : P.det * P.det = 1 := by
    have h := congrArg Matrix.det hPPt
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hdet : (P * H * Pᵀ).det = H.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      P.det * H.det * P.det = (P.det * P.det) * H.det := by ring
      _ = 1 * H.det := by rw [hPdet_sq]
      _ = H.det := one_mul _
  have hmul : (P * H * Pᵀ) * (P * H⁻¹ * Pᵀ) = 1 := by
    calc
      (P * H * Pᵀ) * (P * H⁻¹ * Pᵀ)
          = P * H * (Pᵀ * P) * H⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * (H * H⁻¹) * Pᵀ := by rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * 1 * Pᵀ := by rw [Matrix.mul_nonsing_inv H hH_unit]
      _ = P * Pᵀ := by rw [Matrix.mul_one]
      _ = 1 := hPPt
  have hinv : (P * H * Pᵀ)⁻¹ = P * H⁻¹ * Pᵀ :=
    Matrix.inv_eq_right_inv hmul
  refine ⟨hdet, hinv, fun i j => ?_⟩
  rw [hinv, permMat_conj_apply]

/-! ## 3. Support-Restricted Trace & Exact Log-Determinant Gradient -/

/-- For symmetric `dH` whose nonzero entries lie in `S : Finset (Fin n × Fin n)`,
`tr(Z * dH) = ∑ p ∈ S, Z p.1 p.2 * dH p.1 p.2`.
Hence `tr(H⁻¹ dH)` depends ONLY on the selected inverse entries `(i, j) ∈ S`. -/
theorem trace_mul_eq_sum_support {n : ℕ}
    (Z dH : Matrix (Fin n) (Fin n) ℝ)
    (hdH_symm : dHᵀ = dH)
    (S : Finset (Fin n × Fin n))
    (hsupp : ∀ i j : Fin n, dH i j ≠ 0 → (i, j) ∈ S) :
    Matrix.trace (Z * dH) = ∑ p ∈ S, Z p.1 p.2 * dH p.1 p.2 := by
  have hdH_eq : ∀ i j : Fin n, dH j i = dH i j := fun i j => by
    have := congrFun (congrFun hdH_symm i) j
    simpa [Matrix.transpose_apply] using this
  have htr : Matrix.trace (Z * dH) = ∑ p : Fin n × Fin n, Z p.1 p.2 * dH p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hdH_eq p.1 p.2]
  rw [htr]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) ?_
  intro p _ hp_not
  have hzero : dH p.1 p.2 = 0 := by
    by_contra hne
    exact hp_not (hsupp p.1 p.2 hne)
  rw [hzero, mul_zero]

/-- Symmetric half-triangle trace reduction: when both `Z` and `dH` are symmetric and `S`
contains `supp(dH)` and is closed under transposition, `tr(Z * dH)` equals the diagonal sum
plus twice the strict-lower-triangle sum over `S`. -/
theorem trace_mul_symm_lower_triangle {n : ℕ}
    (Z dH : Matrix (Fin n) (Fin n) ℝ)
    (hZ_symm : Zᵀ = Z) (hdH_symm : dHᵀ = dH)
    (S : Finset (Fin n × Fin n))
    (hsupp : ∀ i j : Fin n, dH i j ≠ 0 → (i, j) ∈ S)
    (hS_symm : ∀ p ∈ S, (p.2, p.1) ∈ S) :
    Matrix.trace (Z * dH) =
      (∑ i : Fin n, Z i i * dH i i) +
        2 * ∑ p ∈ S.filter (fun p => p.2 < p.1), Z p.1 p.2 * dH p.1 p.2 := by
  have hZ_eq : ∀ i j : Fin n, Z j i = Z i j := fun i j => by
    have := congrFun (congrFun hZ_symm i) j
    simpa [Matrix.transpose_apply] using this
  have hdH_eq : ∀ i j : Fin n, dH j i = dH i j := fun i j => by
    have := congrFun (congrFun hdH_symm i) j
    simpa [Matrix.transpose_apply] using this
  rw [trace_mul_eq_sum_support Z dH hdH_symm S hsupp]
  have hpart1 :
      ∑ p ∈ S, Z p.1 p.2 * dH p.1 p.2 =
        (∑ p ∈ S.filter (fun p => p.1 = p.2), Z p.1 p.2 * dH p.1 p.2) +
          ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), Z p.1 p.2 * dH p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2) _).symm
  have hdiag :
      ∑ p ∈ S.filter (fun p => p.1 = p.2), Z p.1 p.2 * dH p.1 p.2 =
        ∑ i : Fin n, Z i i * dH i i := by
    have hdiag_full :
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2),
          Z p.1 p.2 * dH p.1 p.2 = ∑ i : Fin n, Z i i * dH i i := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by rw [← h1, heq, h2])
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
      · intro p hp
        have h1 : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← h1]
    rw [← hdiag_full]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    · intro p hp hp_not
      have hzero : dH p.1 p.2 = 0 := by
        by_contra hne
        exact hp_not (Finset.mem_filter.mpr ⟨hsupp p.1 p.2 hne, (Finset.mem_filter.mp hp).2⟩)
      rw [hzero, mul_zero]
  have hoff_split :
      ∑ p ∈ S.filter (fun p => p.1 ≠ p.2), Z p.1 p.2 * dH p.1 p.2 =
        (∑ p ∈ S.filter (fun p => p.2 < p.1), Z p.1 p.2 * dH p.1 p.2) +
          ∑ p ∈ S.filter (fun p => p.1 < p.2), Z p.1 p.2 * dH p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => p.1 ≠ p.2))
      (fun p => p.2 < p.1)]
    congr 1
    · congr 1
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ne_of_gt h.2⟩, h.2⟩⟩
    · congr 1
      ext p
      simp only [Finset.mem_filter, not_lt]
      constructor
      · rintro ⟨⟨hpS, hne⟩, hle⟩
        exact ⟨hpS, lt_of_le_of_ne hle hne⟩
      · rintro ⟨hpS, hlt⟩
        exact ⟨⟨hpS, ne_of_lt hlt⟩, le_of_lt hlt⟩
  have hswap :
      ∑ p ∈ S.filter (fun p => p.1 < p.2), Z p.1 p.2 * dH p.1 p.2 =
        ∑ p ∈ S.filter (fun p => p.2 < p.1), Z p.1 p.2 * dH p.1 p.2 := by
    refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      exact Finset.mem_filter.mpr ⟨hS_symm p hpS, hlt⟩
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h2, h1⟩
      exact Prod.ext h1 h2
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hlt⟩
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨hS_symm q hqS, hlt⟩, Prod.ext rfl rfl⟩
    · intro p _
      simp only [hZ_eq p.1 p.2, hdH_eq p.1 p.2]
  rw [hpart1, hdiag, hoff_split, hswap]
  ring

/-- Helper: cofactor expansion along row `k` via the `k`-th column of `adjugate A`. -/
lemma sum_perm_sign_prod_erase_eq_adjugate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    (∑ σ : Equiv.Perm (Fin n),
      if σ i = k then
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ Finset.univ.erase i, A (σ j) j
      else 0) =
      A.adjugate i k := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  by_cases hσ : σ i = k
  · rw [ite_eq_left hσ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term : (A.updateRow k (Pi.single i (1 : ℝ))) (σ i) i = 1 := by
      rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
    have hrest :
        ∏ j ∈ Finset.univ.erase i, (A.updateRow k (Pi.single i (1 : ℝ))) (σ j) j =
          ∏ j ∈ Finset.univ.erase i, A (σ j) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : σ j ≠ k := by
        rw [← hσ]
        exact fun h => Finset.ne_of_mem_erase hj (σ.injective h)
      rw [Matrix.updateRow_ne hne]
    rw [hi_term, one_mul, hrest]
  · rw [ite_eq_right hσ]
    have hzero : ∏ j : Fin n, (A.updateRow k (Pi.single i (1 : ℝ))) (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
      have hne : σ.symm k ≠ i := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    rw [hzero, mul_zero]

/-- Jacobi's formula for the derivative of `t ↦ (H t).det`:
`d/dt det(H t)|_{t₀} = tr(adjugate(H t₀) * H')`. -/
theorem hasDerivAt_det_eq_trace_adjugate {n : ℕ}
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (H' : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hH : ∀ i j : Fin n, HasDerivAt (fun t => H t i j) (H' i j) t₀) :
    HasDerivAt (fun t => (H t).det) (Matrix.trace ((H t₀).adjugate * H')) t₀ := by
  have hdet_eq :
      (fun t => (H t).det) =
        fun t => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, H t (σ j) j := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hsum :
      HasDerivAt
        (fun t => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, H t (σ j) j)
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, H t₀ (σ j) j) * H' (σ i) i) t₀ := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => ?_
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun j t => H t (σ j) j) (f' := fun j => H' (σ j) j) fun j _ => hH (σ j) j
    simpa only [smul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  refine hsum.congr_deriv ?_
  calc
    ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, H t₀ (σ j) j) * H' (σ i) i
        = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (∏ j ∈ Finset.univ.erase i, H t₀ (σ j) j) * H' (σ i) i := by
          simp_rw [Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ k : Fin n,
          (∑ σ : Equiv.Perm (Fin n),
            if σ i = k then
              ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j ∈ Finset.univ.erase i, H t₀ (σ j) j
            else 0) * H' k i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_eq_single (σ i)]
          · simp
          · intro k _ hkne
            simp [Ne.symm hkne]
          · intro h
            exact absurd (Finset.mem_univ (σ i)) h
    _ = ∑ i : Fin n, ∑ k : Fin n, (H t₀).adjugate i k * H' k i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [sum_perm_sign_prod_erase_eq_adjugate (H t₀) i k]
    _ = Matrix.trace ((H t₀).adjugate * H') := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Exact log-determinant derivative restricted to the support `S` of `H'`:
for a differentiable family `H(t)` with `(H t₀).det > 0` and symmetric derivative `H'`
supported in `S`,
`d/dt [-(1 / 2) * log det H(t)]|_{t₀} = -(1 / 2) * ∑_{(i, j) ∈ S} (H t₀)⁻¹ i j * H' i j`. -/
theorem neg_half_logDet_hasDerivAt_support {n : ℕ}
    (H : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (H' : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hdet_pos : 0 < (H t₀).det)
    (hH'_symm : H'ᵀ = H')
    (S : Finset (Fin n × Fin n))
    (hsupp : ∀ i j : Fin n, H' i j ≠ 0 → (i, j) ∈ S)
    (hH : ∀ i j : Fin n, HasDerivAt (fun t => H t i j) (H' i j) t₀) :
    HasDerivAt (fun t => -(1 / 2 : ℝ) * Real.log (H t).det)
      (-(1 / 2 : ℝ) * ∑ p ∈ S, (H t₀)⁻¹ p.1 p.2 * H' p.1 p.2) t₀ := by
  have hdet := hasDerivAt_det_eq_trace_adjugate H H' t₀ hH
  have hlog := (hdet.log hdet_pos.ne').const_mul (-(1 / 2 : ℝ))
  refine hlog.congr_deriv ?_
  have hinv_def : (H t₀)⁻¹ = ((H t₀).det)⁻¹ • (H t₀).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have htr :
      Matrix.trace ((H t₀).adjugate * H') / (H t₀).det =
        Matrix.trace ((H t₀)⁻¹ * H') := by
    rw [hinv_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
  rw [htr, trace_mul_eq_sum_support (H t₀)⁻¹ H' hH'_symm S hsupp]

/-! ## 4. Woodbury Diagonal & Quadratic Trace Identities -/

/-- For `M = L * Lᵀ` with invertible `L`, `M⁻¹ = (L⁻¹)ᵀ * L⁻¹`. -/
theorem woodbury_inv_eq_lt_inv_mul_l_inv {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) :
    (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
  have hmul : (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) = 1 := by
    calc
      (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹)
          = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [Matrix.transpose_mul]
      _ = L * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * L⁻¹ := by rw [Matrix.nonsing_inv_mul L hL_unit]
      _ = L * L⁻¹ := by rw [Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hL_unit
  exact Matrix.inv_eq_right_inv hmul

/-- Woodbury diagonal identity: for `M = L * Lᵀ` with invertible `L`,
`(M⁻¹) i i = ∑ k, (L⁻¹ k i) ^ 2 = ‖(L⁻¹)_{·, i}‖₂²`.
Thus `diag(M⁻¹)` is the column-wise squared Euclidean norm of `L⁻¹`, avoiding off-diagonal
matrix inversion work. -/
theorem woodbury_diag_inv_eq_col_norm_sq {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) (i : Fin n) :
    (L * Lᵀ)⁻¹ i i = ∑ k : Fin n, (L⁻¹ k i) ^ 2 := by
  rw [woodbury_inv_eq_lt_inv_mul_l_inv L hL_unit, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, sq]

/-- Woodbury quadratic-form identity: for `M = L * Lᵀ` with invertible `L`,
`xᵀ M⁻¹ x = ∑ k, (L⁻¹ *ᵥ x) k ^ 2 = ‖L⁻¹ x‖₂²`. -/
theorem woodbury_quadform_inv_eq_norm_sq {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) (x : Fin n → ℝ) :
    dotProduct x ((L * Lᵀ)⁻¹ *ᵥ x) = ∑ k : Fin n, (L⁻¹ *ᵥ x) k ^ 2 := by
  rw [woodbury_inv_eq_lt_inv_mul_l_inv L hL_unit]
  calc
    dotProduct x (((L⁻¹)ᵀ * L⁻¹) *ᵥ x)
        = dotProduct x ((L⁻¹)ᵀ *ᵥ (L⁻¹ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct (L⁻¹ *ᵥ x) (L⁻¹ *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = ∑ k : Fin n, (L⁻¹ *ᵥ x) k ^ 2 := by
          simp only [dotProduct, sq]

/-- Woodbury diagonal trace identity: for any diagonal matrix `diagonal w` and `M = L * Lᵀ`,
`tr(M⁻¹ * diagonal w) = ∑ i, w i * ∑ k, (L⁻¹ k i) ^ 2`. -/
theorem woodbury_trace_diag_eq_sum_col_norm_sq {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL_unit : IsUnit L.det) (w : Fin n → ℝ) :
    Matrix.trace ((L * Lᵀ)⁻¹ * Matrix.diagonal w) =
      ∑ i : Fin n, w i * ∑ k : Fin n, (L⁻¹ k i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, woodbury_diag_inv_eq_col_norm_sq L hL_unit i, mul_comm]

end Cascade.Transforms.TakahashiSelectedInverse
