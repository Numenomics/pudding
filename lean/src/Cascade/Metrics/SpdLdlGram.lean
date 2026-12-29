import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized SPD Unitriangular LDL Factorization and Rank-Free Gram Orthogonal Equivalence

Adapted from `constantterm/gln` at commit `9924a353b78b2920c20fdf585ae0e302d6206451`
(Apache License, Version 2.0). Modified and reorganized into a self-contained `Cascade`
module with explicit unit-lower-triangular `L * D * Lᵀ` factorization and determinant
identities, real orthogonal column/row Gram equivalence corollaries, and concrete
non-vacuity witnesses.

Upstream sources ported and extended:
- `AutomorphicForms/GeneralLinear/Proofs/ConverseTheoremPreliminaries/RealDerivatives/Cholesky.lean`
  (generalized from `Aᵀ A` to arbitrary `Matrix.PosDef`)
- `ForMathlib/LinearAlgebra/UnitaryFactors/Gram.lean`
  (rank-free Gram isometry extension and unitary/orthogonal equivalence without any
  full-rank hypothesis)

## Main Results

1. **Generalized SPD LDL Factorization:**
   - `congruence_diag_entry`: `(M * S * Mᵀ) i i = star (M i) ⬝ᵥ (S *ᵥ M i)`.
   - `unitLowerTriangular_det` & `unitLowerTriangular_inv`: unit-lower-triangular matrices
     have determinant `1` and their inverses are unit-lower-triangular with determinant `1`.
   - `exists_unitriangular_ldl_congruence`: every real `Matrix.PosDef` matrix `S` admits a
     unit-lower-triangular `M` and strictly positive diagonal `D` with `M * S * Mᵀ = diagonal D`.
   - `exists_unitriangular_ldl_factorization`: every real `Matrix.PosDef` matrix `A` admits
     a unit-lower-triangular `L` and strictly positive diagonal `D` with
     `A = L * Matrix.diagonal D * Lᵀ`, `L.det = 1`, `A.det = ∏ i, D i`, and `0 < A.det`.
   - `posDef_det_pos_of_ldl`: direct positivity corollary `0 < A.det`.

2. **Rank-Free Gram Orthogonal & Unitary Equivalence:**
   - `exists_isometry_of_gram_eq`: equal Gram matrices of indexed vectors in a
     finite-dimensional inner product space imply a global linear isometry mapping one
     family to the other, with no linear-independence assumption.
   - `exists_unitary_mul_of_gram_eq`: `Xᴴ * X = Yᴴ * Y` implies `∃ U ∈ unitaryGroup m 𝕜, Y = U * X`.
   - `exists_orthogonal_mul_of_gram_eq`: for arbitrary real `m × n` matrices `A, B` (no
     full-rank assumption), `Aᵀ * A = Bᵀ * B` implies `∃ Q, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q * A = B`.
   - `exists_mul_orthogonal_of_row_gram_eq`: dual covariance-factor form — `A * Aᵀ = B * Bᵀ`
     implies `∃ Q, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A * Q = B`.

3. **Concrete Non-Vacuity Witnesses:**
   - `witness_2x2_spd_ldl`: non-diagonal `2 × 2` SPD matrix `!![4, 2; 2, 5]` with explicit
     unit-lower-triangular LDL factorization `L = !![1, 0; 1/2, 1]`, `D = ![4, 4]`, `det = 16`.
   - `witness_rank_deficient_gram_equiv`: singular rank-1 `2 × 2` matrices
     `A = !![1, 2; 0, 0]` and `B = !![0, 0; 1, 2]` (`det = 0`, genuinely exercising the
     rank-free hypothesis) with equal Gram matrices and orthogonal equivalence witness.
-/

noncomputable section

namespace Cascade.Metrics.SpdLdlGram

open Matrix
open scoped BigOperators Classical InnerProductSpace

/-! ## Part 1: Generalized SPD Unit-Lower-Triangular LDL Factorization -/

/-- Diagonal entry of a congruence `M * S * Mᵀ` equals the quadratic form on row `M i`. -/
theorem congruence_diag_entry {n : ℕ} (M S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (M * S * Mᵀ) i i = star (M i) ⬝ᵥ (S *ᵥ M i) := by
  rw [star_trivial]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- A unit-lower-triangular matrix has determinant `1`. -/
theorem unitLowerTriangular_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ i j : Fin n, i < j → M i j = 0) (h1 : ∀ i : Fin n, M i i = 1) :
    M.det = 1 := by
  have hlt : M.BlockTriangular OrderDual.toDual := fun i j hij =>
    h0 i j (OrderDual.toDual_lt_toDual.mp hij)
  rw [Matrix.det_of_isLowerTriangular M hlt]
  simp [h1]

/-- The inverse of a unit-lower-triangular matrix is unit-lower-triangular with determinant `1`. -/
theorem unitLowerTriangular_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ i j : Fin n, i < j → M i j = 0) (h1 : ∀ i : Fin n, M i i = 1) :
    (∀ i j : Fin n, i < j → M⁻¹ i j = 0) ∧ (∀ i : Fin n, M⁻¹ i i = 1) ∧ M⁻¹.det = 1 := by
  have hdet : M.det = 1 := unitLowerTriangular_det M h0 h1
  have hunit : IsUnit M.det := by
    rw [hdet]
    exact isUnit_one
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hinv0 : ∀ i j : Fin n, i < j → M⁻¹ i j = 0 := by
    intro i j hij
    induction hval : i.val using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      have hentry : (M * M⁻¹) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply] at hentry
      have hsingle : ∑ k : Fin n, M i k * M⁻¹ k j = M⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · rw [h1 i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · have hkj : k < j := lt_trans hlt hij
            have hkval : k.val < m := by
              rw [← hval]
              exact hlt
            rw [ih k.val hkval k hkj rfl, mul_zero]
          · rw [h0 i k hgt, zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsingle] at hentry
      exact hentry
  have hinv1 : ∀ i : Fin n, M⁻¹ i i = 1 := by
    intro i
    have hentry : (M * M⁻¹) i i = 1 := by
      rw [hmul, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hentry
    have hsingle : ∑ k : Fin n, M i k * M⁻¹ k i = M⁻¹ i i := by
      rw [Finset.sum_eq_single i]
      · rw [h1 i, one_mul]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hinv0 k i hlt, mul_zero]
        · rw [h0 i k hgt, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsingle] at hentry
    exact hentry
  exact ⟨hinv0, hinv1, unitLowerTriangular_det M⁻¹ hinv0 hinv1⟩

/-- Every real symmetric positive definite matrix admits a unit-lower-triangular congruence
`M * S * Mᵀ = diagonal D` with strictly positive diagonal `D`. -/
theorem exists_unitriangular_ldl_congruence {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      M.det = 1 ∧ (∀ i j, i < j → M i j = 0) ∧ (∀ i, M i i = 1) ∧
      ∃ D : Fin n → ℝ, (∀ i, 0 < D i) ∧ M * S * Mᵀ = diagonal D := by
  have hdiag : diagonal (LDL.diagEntries hS) = LDL.lowerInv hS * S * (LDL.lowerInv hS)ᵀ := by
    have := LDL.diag_eq_lowerInv_conj hS
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hPdet := (isUnit_det_of_invertible (LDL.lowerInv hS)).ne_zero
  have hP0 : ∀ i j, i < j → LDL.lowerInv hS i j = 0 := fun i j h =>
    LDL.isLowerTriangular_lowerInv hS (OrderDual.toDual_lt_toDual.2 h)
  generalize LDL.lowerInv hS = P at hdiag hPdet hP0
  generalize LDL.diagEntries hS = d0 at hdiag
  have hdg : ∀ i, P i i ≠ 0 := by
    have h := det_of_isLowerTriangular P (fun i j h => hP0 i j (OrderDual.toDual_lt_toDual.mp h))
    rw [h] at hPdet
    exact fun i => Finset.prod_ne_zero_iff.mp hPdet i (Finset.mem_univ i)
  let q : Fin n → ℝ := fun i => (P i i)⁻¹
  let M := diagonal q * P
  have hMa : ∀ i j, M i j = q i * P i j := fun i j => diagonal_mul q P i j
  have hM0 : ∀ i j, i < j → M i j = 0 := fun i j h => by rw [hMa, hP0 i j h, mul_zero]
  have hM1 : ∀ i, M i i = 1 := fun i => by rw [hMa]; exact inv_mul_cancel₀ (hdg i)
  have hMd : M.det = 1 := unitLowerTriangular_det M hM0 hM1
  have hMS : M * S * Mᵀ = diagonal fun i => q i * d0 i * q i := by
    have : M * S * Mᵀ = diagonal q * (P * S * Pᵀ) * diagonal q := by
      simp only [M, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [this, ← hdiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨M, hMd, hM0, hM1, _, ?_, hMS⟩
  intro i
  have hne : M i ≠ 0 := fun h0 => by
    have hz : M.det = 0 := det_eq_zero_of_row_eq_zero i fun j => congrFun h0 j
    linarith
  have := hS.dotProduct_mulVec_pos hne
  rw [← congruence_diag_entry, hMS, diagonal_apply_eq] at this
  exact this

/-- Every real symmetric positive definite (`Matrix.PosDef`) matrix admits a unit-lower-triangular
factorization `A = L * diagonal D * Lᵀ` with strictly positive diagonal `D` and exact determinant
`A.det = ∏ i, D i > 0`, without requiring any extra structure beyond `Matrix.PosDef`. -/
theorem exists_unitriangular_ldl_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ),
      (∀ i j, i < j → L i j = 0) ∧
      (∀ i, L i i = 1) ∧
      L.det = 1 ∧
      (∀ i, 0 < D i) ∧
      A = L * diagonal D * Lᵀ ∧
      A.det = ∏ i, D i ∧
      0 < A.det := by
  obtain ⟨M, hMdet, hM0, hM1, D, hDpos, hMS⟩ := exists_unitriangular_ldl_congruence A hA
  obtain ⟨hL0, hL1, hLdet⟩ := unitLowerTriangular_inv M hM0 hM1
  have hunit : IsUnit M.det := by
    rw [hMdet]
    exact isUnit_one
  have hLmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hRmul : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLmul, Matrix.transpose_one]
  have hfac : A = M⁻¹ * diagonal D * (M⁻¹)ᵀ := by
    calc A = 1 * A * 1 := by simp
      _ = (M⁻¹ * M) * A * (Mᵀ * (M⁻¹)ᵀ) := by rw [hLmul, hRmul]
      _ = M⁻¹ * (M * A * Mᵀ) * (M⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * diagonal D * (M⁻¹)ᵀ := by rw [hMS]
  have hAdet : A.det = ∏ i, D i := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, Matrix.det_diagonal]
    ring
  have hAdet_pos : 0 < A.det := by
    rw [hAdet]
    exact Finset.prod_pos fun i _ => hDpos i
  exact ⟨M⁻¹, D, hL0, hL1, hLdet, hDpos, hfac, hAdet, hAdet_pos⟩

/-- Direct positivity corollary: every real `Matrix.PosDef` matrix has strictly positive
determinant via its unitriangular LDL factorization. -/
theorem posDef_det_pos_of_ldl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    0 < A.det := by
  obtain ⟨_, _, _, _, _, _, _, _, hpos⟩ := exists_unitriangular_ldl_factorization A hA
  exact hpos

/-! ## Part 2: Rank-Free Gram Orthogonal & Unitary Equivalence -/

/-- Rank-free Gram isometry extension: if two finite families `u, w : n → E` in a
finite-dimensional inner product space have identical Gram matrices, there exists a global
linear isometry `Q : E →ₗᵢ[𝕜] E` with `Q (u a) = w a` for every `a`. No linear independence
assumption is required. -/
theorem exists_isometry_of_gram_eq {𝕜 n E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype n] {u w : n → E}
    (h : Matrix.gram 𝕜 u = Matrix.gram 𝕜 w) :
    ∃ Q : E →ₗᵢ[𝕜] E, ∀ a, Q (u a) = w a := by
  replace h (a b) : ⟪u a, u b⟫_𝕜 = ⟪w a, w b⟫_𝕜 := congrFun₂ h a b
  set Lu := Fintype.linearCombination 𝕜 u with hLu
  set Lw := Fintype.linearCombination 𝕜 w with hLw
  have hn (x) : ‖Lw x‖ = ‖Lu x‖ := by
    have : ⟪Lw x, Lw x⟫_𝕜 = ⟪Lu x, Lu x⟫_𝕜 := by
      simp only [hLu, hLw, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, h]
    rw [@norm_eq_sqrt_re_inner 𝕜, @norm_eq_sqrt_re_inner 𝕜 _ _ _ _ (Lu x), this]
  obtain ⟨s, hs⟩ := Lu.rangeRestrict.exists_rightInverse_of_surjective Lu.range_rangeRestrict
  have hs' (y : LinearMap.range Lu) : Lu (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  let f : LinearMap.range Lu →ₗᵢ[𝕜] E :=
    ⟨Lw ∘ₗ s, fun y => by rw [LinearMap.comp_apply, hn, hs']; rfl⟩
  refine ⟨f.extend, fun a => ?_⟩
  have e1 : Lu (Pi.single a 1) = u a := by simp [hLu]
  have e2 : Lw (Pi.single a 1) = w a := by simp [hLw]
  refine (f.extend_apply ⟨u a, _, e1⟩).trans ?_
  change Lw (s ⟨u a, _, e1⟩) = w a
  rw [← e2, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hs', e1]
  simp

/-- Rank-free unitary Gram equivalence over any `RCLike` field `𝕜` (`ℝ` or `ℂ`):
if `Xᴴ * X = Yᴴ * Y` for arbitrary `m × n` matrices, there exists `U ∈ unitaryGroup m 𝕜`
with `Y = U * X`. -/
theorem exists_unitary_mul_of_gram_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] {X Y : Matrix m n 𝕜} (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U ∈ Matrix.unitaryGroup m 𝕜, Y = U * X := by
  have g (Z : Matrix m n 𝕜) :
      Matrix.gram 𝕜 (fun j => (WithLp.toLp 2 (Z.col j) : EuclideanSpace 𝕜 m)) = Zᴴ * Z := by
    ext i j
    simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨Q, hQ⟩ := exists_isometry_of_gram_eq ((g X).trans (h.trans (g Y).symm))
  obtain ⟨U, hU⟩ := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := m)).surjective Q.toLinearMap
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.2 (toEuclideanLin.injective ?_), ?_⟩
  · rw [star_eq_conjTranspose, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint,
      hU, toLpLin_one]
    exact LinearMap.ext fun x => ext_inner_left 𝕜 fun y => by simp
  · ext i j
    have := congrArg (· i) ((LinearMap.congr_fun hU _).trans (hQ j))
    exact this.symm

/-- Rank-free real orthogonal Gram equivalence: for arbitrary real `m × n` matrices `A, B`
with `Aᵀ * A = Bᵀ * B` (no full-rank assumption required), there exists an orthogonal matrix
`Q : Matrix m m ℝ` satisfying `Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and `Q * A = B`. -/
theorem exists_orthogonal_mul_of_gram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A B : Matrix m n ℝ} (h : Aᵀ * A = Bᵀ * B) :
    ∃ Q : Matrix m m ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q * A = B := by
  have h' : Aᴴ * A = Bᴴ * B := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h
  obtain ⟨Q, hQmem, hQB⟩ := exists_unitary_mul_of_gram_eq h'
  have hQ1 : Qᵀ * Q = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.1 hQmem)
  have hQ2 : Q * Qᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.1 hQmem)
  exact ⟨Q, hQ1, hQ2, hQB.symm⟩

/-- Rank-free covariance square-root / row-Gram orthogonal equivalence: for arbitrary real
`m × n` matrices `A, B` with `A * Aᵀ = B * Bᵀ` (no full-rank assumption required), there
exists an orthogonal matrix `Q : Matrix n n ℝ` satisfying `Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and
`A * Q = B`. -/
theorem exists_mul_orthogonal_of_row_gram_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℝ} (h : A * Aᵀ = B * Bᵀ) :
    ∃ Q : Matrix n n ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A * Q = B := by
  have hT : (Aᵀ)ᵀ * Aᵀ = (Bᵀ)ᵀ * Bᵀ := by
    simpa [Matrix.transpose_transpose] using h
  obtain ⟨Q', hQ'1, hQ'2, hQ'A⟩ := exists_orthogonal_mul_of_gram_eq hT
  refine ⟨Q'ᵀ, ?_, ?_, ?_⟩
  · simpa [Matrix.transpose_transpose] using hQ'2
  · simpa [Matrix.transpose_transpose] using hQ'1
  · calc A * Q'ᵀ = (Q' * Aᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Bᵀ)ᵀ := by rw [hQ'A]
      _ = B := Matrix.transpose_transpose B

/-! ## Part 3: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for generalized SPD LDL factorization on a non-diagonal
`2 × 2` SPD matrix `A = !![4, 2; 2, 5]`: proves `A.PosDef`, `A 0 1 ≠ 0`, instantiates
`exists_unitriangular_ldl_factorization`, and verifies the explicit factorization
`L = !![1, 0; 1/2, 1]`, `D = ![4, 4]`, `A.det = ∏ i, D i = 16 > 0`. -/
theorem witness_2x2_spd_ldl :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 5]
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 2, 1]
    let D : Fin 2 → ℝ := ![4, 4]
    A.PosDef ∧
    A 0 1 ≠ 0 ∧
    (∀ i j, i < j → L i j = 0) ∧
    (∀ i, L i i = 1) ∧
    (∀ i, 0 < D i) ∧
    A = L * diagonal D * Lᵀ ∧
    A.det = ∏ i, D i ∧
    A.det = 16 ∧
    (∃ (L' : Matrix (Fin 2) (Fin 2) ℝ) (D' : Fin 2 → ℝ),
      (∀ i j, i < j → L' i j = 0) ∧ (∀ i, L' i i = 1) ∧ (∀ i, 0 < D' i) ∧
      A = L' * diagonal D' * L'ᵀ ∧ A.det = ∏ i, D' i ∧ 0 < A.det) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 5]
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 2, 1]
  let D : Fin 2 → ℝ := ![4, 4]
  have hHerm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hPos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x hx => ?_⟩
    have hq : star x ⬝ᵥ (A *ᵥ x) = (2 * x 0 + x 1) ^ 2 + 4 * (x 1) ^ 2 := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_contra hle
    have hle' : (2 * x 0 + x 1) ^ 2 + 4 * (x 1) ^ 2 ≤ 0 := not_lt.mp hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1), hx1]
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  have hoff : A 0 1 ≠ 0 := by norm_num [A]
  have hL0 : ∀ i j : Fin 2, i < j → L i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hL1 : ∀ i : Fin 2, L i i = 1 := by
    intro i
    fin_cases i <;> simp [L]
  have hDpos : ∀ i : Fin 2, 0 < D i := by
    intro i
    fin_cases i <;> norm_num [D]
  have hfac : A = L * diagonal D * Lᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, L, D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hdet16 : A.det = 16 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have hprod16 : (∏ i : Fin 2, D i) = 16 := by
    simp [D, Fin.prod_univ_two]
    norm_num
  obtain ⟨L', D', hL'0, hL'1, _, hD'pos, hfac', hdet', hpos'⟩ :=
    exists_unitriangular_ldl_factorization A hPos
  exact ⟨hPos, hoff, hL0, hL1, hDpos, hfac, by rw [hdet16, hprod16], hdet16,
    L', D', hL'0, hL'1, hD'pos, hfac', hdet', hpos'⟩

/-- Concrete rank-deficient (`rank = 1 < 2`) non-vacuity witness for rank-free Gram orthogonal
equivalence: `A = !![1, 2; 0, 0]` and `B = !![0, 0; 1, 2]` are both singular (`det = 0`),
distinct, nonzero, and share the exact rank-1 Gram matrix `!![1, 2; 2, 4]`. Instantiates
`exists_orthogonal_mul_of_gram_eq` and verifies the explicit orthogonal swap matrix
`Q = !![0, 1; 1, 0]`. -/
theorem witness_rank_deficient_gram_equiv :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    A.det = 0 ∧
    B.det = 0 ∧
    A ≠ B ∧
    A ≠ 0 ∧
    Aᵀ * A = Bᵀ * B ∧
    Qᵀ * Q = 1 ∧
    Q * Qᵀ = 1 ∧
    Q * A = B ∧
    (∃ Q' : Matrix (Fin 2) (Fin 2) ℝ, Q'ᵀ * Q' = 1 ∧ Q' * Q'ᵀ = 1 ∧ Q' * A = B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hAdet : A.det = 0 := by simp [A, Matrix.det_fin_two]
  have hBdet : B.det = 0 := by simp [B, Matrix.det_fin_two]
  have hne : A ≠ B := by
    intro h
    have h00 := congrFun₂ h 0 0
    norm_num [A, B] at h00
  have hnz : A ≠ 0 := by
    intro h
    have h00 := congrFun₂ h 0 0
    norm_num [A] at h00
  have hgram : Aᵀ * A = Bᵀ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ1 : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ2 : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQA : Q * A = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hex := exists_orthogonal_mul_of_gram_eq hgram
  exact ⟨hAdet, hBdet, hne, hnz, hgram, hQ1, hQ2, hQA, hex⟩

end Cascade.Metrics.SpdLdlGram
