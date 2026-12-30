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
Statement-only comparator challenge for `NumenomicsPPL.BijectorsV010`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: `PositiveOrdered` (`positive_ordered[K]`) -/

def posOrderedFwd {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  fun k => ∑ j : Fin K with j ≤ k, Real.exp (z j)

def posOrderedInv {K : ℕ} (x : Fin K → ℝ) : Fin K → ℝ :=
  fun k =>
    if h : k.val = 0 then Real.log (x k)
    else Real.log (x k - x ⟨k.val - 1, by omega⟩)

def posOrderedJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => if j ≤ i then Real.exp (z j) else 0

theorem posOrderedFwd_zero {m : ℕ} (z : Fin (m + 1) → ℝ) :
    posOrderedFwd z 0 = Real.exp (z 0) := by
  sorry

theorem posOrderedFwd_step {m : ℕ} (z : Fin (m + 1) → ℝ) (k : Fin m) :
    posOrderedFwd z k.succ = posOrderedFwd z k.castSucc + Real.exp (z k.succ) := by
  sorry

theorem posOrderedFwd_pos {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    0 < posOrderedFwd z k := by
  sorry

theorem posOrderedFwd_strictMono {K : ℕ} (z : Fin K → ℝ) :
    StrictMono (posOrderedFwd z) := by
  sorry

theorem posOrderedInv_posOrderedFwd {K : ℕ} (z : Fin K → ℝ) :
    posOrderedInv (posOrderedFwd z) = z := by
  sorry

theorem posOrderedFwd_posOrderedInv {K : ℕ} (x : Fin K → ℝ)
    (hpos : ∀ k, 0 < x k) (hmono : StrictMono x) :
    posOrderedFwd (posOrderedInv x) = x := by
  sorry

theorem posOrderedFwd_hasFDerivAt {K : ℕ} (z : Fin K → ℝ) :
    HasFDerivAt posOrderedFwd (Matrix.toLin' (posOrderedJac z)).toContinuousLinearMap z := by
  sorry

theorem posOrderedJac_lower {K : ℕ} (z : Fin K → ℝ) :
    ∀ i j : Fin K, i < j → posOrderedJac z i j = 0 := by
  sorry

theorem posOrderedJac_diag {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    posOrderedJac z k k = Real.exp (z k) := by
  sorry

theorem posOrderedJac_det {K : ℕ} (z : Fin K → ℝ) :
    (posOrderedJac z).det = ∏ k : Fin K, Real.exp (z k) := by
  sorry

theorem posOrderedJac_det_pos {K : ℕ} (z : Fin K → ℝ) :
    0 < (posOrderedJac z).det := by
  sorry

theorem posOrderedJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(posOrderedJac z).det| = ∑ k : Fin K, z k := by
  sorry

/-! ## Section 2: `ZeroSum` (`sum_to_zero_vector` & Plated `zero_sum(K+1)[G]`) -/

def helmertMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin K) ℝ :=
  Matrix.of fun i j =>
    let pos := 1 / Real.sqrt (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))
    let neg := -((j.val : ℝ) + 1) * pos
    if i.val ≤ j.val then pos
    else if i.val = j.val + 1 then neg
    else 0

theorem helmertMatrix_eq_helmert (K : ℕ) :
    helmertMatrix K = helmert (K + 1) := by
  sorry

theorem helmertMatrix_col_sum_zero (K : ℕ) (j : Fin K) :
    ∑ i : Fin (K + 1), helmertMatrix K i j = 0 := by
  sorry

theorem helmertMatrix_mulVec_sum_zero (K : ℕ) (u : Fin K → ℝ) :
    ∑ i : Fin (K + 1), (helmertMatrix K *ᵥ u) i = 0 := by
  sorry

theorem helmertMatrix_orthonormal (K : ℕ) :
    (helmertMatrix K)ᵀ * helmertMatrix K = 1 := by
  sorry

theorem helmertMatrix_isometry (K : ℕ) (u : Fin K → ℝ) :
    ∑ i : Fin (K + 1), ((helmertMatrix K *ᵥ u) i) ^ 2 = ∑ j : Fin K, (u j) ^ 2 := by
  sorry

theorem helmertMatrix_left_inv (K : ℕ) (u : Fin K → ℝ) :
    (helmertMatrix K)ᵀ *ᵥ (helmertMatrix K *ᵥ u) = u := by
  sorry

theorem helmertMatrix_right_inv (K : ℕ) (x : Fin (K + 1) → ℝ)
    (hsum : ∑ i : Fin (K + 1), x i = 0) :
    helmertMatrix K *ᵥ ((helmertMatrix K)ᵀ *ᵥ x) = x := by
  sorry

theorem helmertMatrix_log_jac (K : ℕ) :
    Real.log (Real.sqrt ((helmertMatrix K)ᵀ * helmertMatrix K).det) = 0 := by
  sorry

def platedZeroSumFwd (G K : ℕ) (u : Fin G → Fin K → ℝ) : Fin G → Fin (K + 1) → ℝ :=
  fun g => helmertMatrix K *ᵥ u g

theorem platedZeroSumFwd_sum_zero (G K : ℕ) (u : Fin G → Fin K → ℝ) (g : Fin G) :
    ∑ i : Fin (K + 1), platedZeroSumFwd G K u g i = 0 := by
  sorry

theorem platedZeroSumFwd_isometry (G K : ℕ) (u : Fin G → Fin K → ℝ) :
    ∑ g : Fin G, ∑ i : Fin (K + 1), (platedZeroSumFwd G K u g i) ^ 2 =
      ∑ g : Fin G, ∑ j : Fin K, (u g j) ^ 2 := by
  sorry

theorem platedZeroSumFwd_left_inv (G K : ℕ) (u : Fin G → Fin K → ℝ) :
    (fun g => (helmertMatrix K)ᵀ *ᵥ platedZeroSumFwd G K u g) = u := by
  sorry

theorem platedZeroSumFwd_right_inv (G K : ℕ) (x : Fin G → Fin (K + 1) → ℝ)
    (hsum : ∀ g : Fin G, ∑ i : Fin (K + 1), x g i = 0) :
    platedZeroSumFwd G K (fun g => (helmertMatrix K)ᵀ *ᵥ x g) = x := by
  sorry

def platedHelmertMatrix (G K : ℕ) : Matrix (Fin G × Fin (K + 1)) (Fin G × Fin K) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then helmertMatrix K p.2 q.2 else 0

theorem platedHelmertMatrix_orthonormal (G K : ℕ) :
    (platedHelmertMatrix G K)ᵀ * platedHelmertMatrix G K = 1 := by
  sorry

theorem platedHelmertMatrix_log_jac (G K : ℕ) :
    Real.log (Real.sqrt ((platedHelmertMatrix G K)ᵀ * platedHelmertMatrix G K).det) = 0 := by
  sorry

/-! ## Section 3: `SpdChol` (`cholesky_factor_cov`) & Full `Spd` (`Σ = L Lᵀ`, Bartlett Jacobian) -/

abbrev LowerIdx (M N : ℕ) := { p : Fin M × Fin N // p.2.val ≤ p.1.val }

def cholFactorFwd {M N : ℕ} (z : LowerIdx M N → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if h : j.val ≤ i.val then
      if i.val = j.val then Real.exp (z ⟨(i, j), h⟩)
      else z ⟨(i, j), h⟩
    else 0

def cholFactorInv {M N : ℕ} (L : Matrix (Fin M) (Fin N) ℝ) : LowerIdx M N → ℝ :=
  fun p =>
    if p.1.1.val = p.1.2.val then Real.log (L p.1.1 p.1.2)
    else L p.1.1 p.1.2

theorem cholFactorFwd_lower {M N : ℕ} (z : LowerIdx M N → ℝ) (i : Fin M) (j : Fin N)
    (hij : i.val < j.val) :
    cholFactorFwd z i j = 0 := by
  sorry

theorem cholFactorFwd_diag_pos {M N : ℕ} (z : LowerIdx M N → ℝ) (i : Fin M) (j : Fin N)
    (hij : i.val = j.val) :
    0 < cholFactorFwd z i j := by
  sorry

theorem cholFactorInv_fwd {M N : ℕ} (z : LowerIdx M N → ℝ) :
    cholFactorInv (cholFactorFwd z) = z := by
  sorry

theorem cholFactorFwd_inv {M N : ℕ} (L : Matrix (Fin M) (Fin N) ℝ)
    (hlow : ∀ i : Fin M, ∀ j : Fin N, i.val < j.val → L i j = 0)
    (hdiag : ∀ i : Fin M, ∀ j : Fin N, i.val = j.val → 0 < L i j) :
    cholFactorFwd (cholFactorInv L) = L := by
  sorry

theorem cholFactorFwd_det {D : ℕ} (z : LowerIdx D D → ℝ) :
    (cholFactorFwd z).det = ∏ i : Fin D, Real.exp (z ⟨(i, i), le_rfl⟩) := by
  sorry

theorem cholFactorFwd_det_pos {D : ℕ} (z : LowerIdx D D → ℝ) :
    0 < (cholFactorFwd z).det := by
  sorry

theorem cholFactorFwd_mul_transpose_posDef {D : ℕ} (z : LowerIdx D D → ℝ) :
    (cholFactorFwd z * (cholFactorFwd z)ᵀ).PosDef := by
  sorry

def cholPackFwd {M N : ℕ} (z : LowerIdx M N → ℝ) : LowerIdx M N → ℝ :=
  fun p => if p.1.1.val = p.1.2.val then Real.exp (z p) else z p

def cholPackJac {M N : ℕ} (z : LowerIdx M N → ℝ) : Matrix (LowerIdx M N) (LowerIdx M N) ℝ :=
  Matrix.diagonal fun p => if p.1.1.val = p.1.2.val then Real.exp (z p) else 1

theorem cholPackFwd_hasFDerivAt {M N : ℕ} (z : LowerIdx M N → ℝ) :
    HasFDerivAt (cholPackFwd (M := M) (N := N))
      (Matrix.toLin' (cholPackJac z)).toContinuousLinearMap z := by
  sorry

theorem cholPackJac_det_rect {M N : ℕ} (hMN : N ≤ M) (z : LowerIdx M N → ℝ) :
    (cholPackJac z).det =
      ∏ i : Fin N, Real.exp (z ⟨(⟨i.val, by omega⟩, i), le_rfl⟩) := by
  sorry

theorem cholPackJac_log_abs_det_rect {M N : ℕ} (hMN : N ≤ M) (z : LowerIdx M N → ℝ) :
    Real.log |(cholPackJac z).det| =
      ∑ i : Fin N, z ⟨(⟨i.val, by omega⟩, i), le_rfl⟩ := by
  sorry

theorem cholPackJac_log_abs_det {D : ℕ} (z : LowerIdx D D → ℝ) :
    Real.log |(cholPackJac z).det| = ∑ i : Fin D, z ⟨(i, i), le_rfl⟩ := by
  sorry

/-! ### Exact Bartlett Jacobian for Square `D × D` SPD (`L ↦ L Lᵀ` and `z ↦ L(z) L(z)ᵀ`) -/

abbrev LexLowerIdx (D : ℕ) := { p : Fin D ×ₗ Fin D // (ofLex p).2 ≤ (ofLex p).1 }

def unpackLowerSq {D : ℕ} (l : LexLowerIdx D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => if h : j ≤ i then l ⟨toLex (i, j), h⟩ else 0

def packLowerSq {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : LexLowerIdx D → ℝ :=
  fun p => M (ofLex p.1).1 (ofLex p.1).2

def spdFromCholMap {D : ℕ} (l : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  packLowerSq (unpackLowerSq l * (unpackLowerSq l)ᵀ)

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

def spdFromCholJac {D : ℕ} (l : LexLowerIdx D → ℝ) :
    Matrix (LexLowerIdx D) (LexLowerIdx D) ℝ :=
  Matrix.of fun p q => spdFromCholFDerivLin l (Pi.single q (1 : ℝ)) p

theorem spdFromCholMap_hasFDerivAt {D : ℕ} (l : LexLowerIdx D → ℝ) :
    HasFDerivAt (spdFromCholMap (D := D))
      (Matrix.toLin' (spdFromCholJac l)).toContinuousLinearMap l := by
  sorry

theorem spdFromCholJac_lower {D : ℕ} (l : LexLowerIdx D → ℝ) :
    ∀ p q : LexLowerIdx D, p < q → spdFromCholJac l p q = 0 := by
  sorry

theorem spdFromCholJac_diag {D : ℕ} (l : LexLowerIdx D → ℝ) (p : LexLowerIdx D) :
    spdFromCholJac l p p =
      if (ofLex p.1).1 = (ofLex p.1).2 then 2 * l p
      else l ⟨toLex ((ofLex p.1).2, (ofLex p.1).2), le_rfl⟩ := by
  sorry

theorem spdFromCholJac_det {D : ℕ} (l : LexLowerIdx D → ℝ) :
    (spdFromCholJac l).det =
      (2 : ℝ) ^ D * ∏ i : Fin D, (l ⟨toLex (i, i), le_rfl⟩) ^ (D - i.val) := by
  sorry

theorem spdFromCholJac_det_pos {D : ℕ} (l : LexLowerIdx D → ℝ)
    (hdiag : ∀ i : Fin D, 0 < l ⟨toLex (i, i), le_rfl⟩) :
    0 < (spdFromCholJac l).det := by
  sorry

theorem spdFromCholJac_log_abs_det {D : ℕ} (l : LexLowerIdx D → ℝ)
    (hdiag : ∀ i : Fin D, 0 < l ⟨toLex (i, i), le_rfl⟩) :
    Real.log |(spdFromCholJac l).det| =
      (D : ℝ) * Real.log 2 +
        ∑ i : Fin D, ((D - i.val : ℕ) : ℝ) * Real.log (l ⟨toLex (i, i), le_rfl⟩) := by
  sorry

def cholLexFwd {D : ℕ} (z : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  fun p => if (ofLex p.1).1 = (ofLex p.1).2 then Real.exp (z p) else z p

def cholLexJac {D : ℕ} (z : LexLowerIdx D → ℝ) : Matrix (LexLowerIdx D) (LexLowerIdx D) ℝ :=
  Matrix.diagonal fun p => if (ofLex p.1).1 = (ofLex p.1).2 then Real.exp (z p) else 1

def spdBijectorMap {D : ℕ} (z : LexLowerIdx D → ℝ) : LexLowerIdx D → ℝ :=
  spdFromCholMap (cholLexFwd z)

theorem cholLexFwd_hasFDerivAt {D : ℕ} (z : LexLowerIdx D → ℝ) :
    HasFDerivAt (cholLexFwd (D := D))
      (Matrix.toLin' (cholLexJac z)).toContinuousLinearMap z := by
  sorry

theorem spdBijectorMap_hasFDerivAt {D : ℕ} (z : LexLowerIdx D → ℝ) :
    HasFDerivAt (spdBijectorMap (D := D))
      (Matrix.toLin' (spdFromCholJac (cholLexFwd z) * cholLexJac z)).toContinuousLinearMap z := by
  sorry

theorem cholLexJac_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    (cholLexJac z).det = ∏ i : Fin D, Real.exp (z ⟨toLex (i, i), le_rfl⟩) := by
  sorry

theorem spdBijectorJac_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    (spdFromCholJac (cholLexFwd z) * cholLexJac z).det =
      (2 : ℝ) ^ D *
        ∏ i : Fin D, Real.exp (((D - i.val + 1 : ℕ) : ℝ) * z ⟨toLex (i, i), le_rfl⟩) := by
  sorry

theorem spdBijectorJac_log_abs_det {D : ℕ} (z : LexLowerIdx D → ℝ) :
    Real.log |(spdFromCholJac (cholLexFwd z) * cholLexJac z).det| =
      (D : ℝ) * Real.log 2 +
        ∑ i : Fin D, ((D - i.val + 1 : ℕ) : ℝ) * z ⟨toLex (i, i), le_rfl⟩ := by
  sorry

/-! ## Section 4: `UnitVector` (`S^{K-1}` via Radial-Projection Embedding) -/

def euclidNormSq {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (z i) ^ 2

def euclidNorm {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq z)

def unitVecProj {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => z i / euclidNorm z

def unitVecRadialPotential {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * euclidNormSq z

theorem euclidNormSq_nonneg {K : ℕ} (z : Fin K → ℝ) :
    0 ≤ euclidNormSq z := by
  sorry

theorem euclidNormSq_pos_of_ne_zero {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    0 < euclidNormSq z := by
  sorry

theorem euclidNorm_pos_of_ne_zero {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    0 < euclidNorm z := by
  sorry

theorem unitVecProj_norm_sq_eq_one {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    euclidNormSq (unitVecProj z) = 1 := by
  sorry

theorem unitVecProj_smul_pos {K : ℕ} {c : ℝ} (hc : 0 < c) (z : Fin K → ℝ) :
    unitVecProj (c • z) = unitVecProj z := by
  sorry

theorem orthogonal_mulVec_norm_sq {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    euclidNormSq (Q *ᵥ z) = euclidNormSq z := by
  sorry

theorem unitVecProj_orthogonal_equivariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    unitVecProj (Q *ᵥ z) = Q *ᵥ unitVecProj z := by
  sorry

theorem unitVecRadialPotential_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    unitVecRadialPotential (Q *ᵥ z) = unitVecRadialPotential z := by
  sorry

theorem stdGaussDensity_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (z : Fin K → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * euclidNormSq (Q *ᵥ z)) =
      Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) := by
  sorry

theorem unitVecTargetDensity_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) (p : (Fin K → ℝ) → ℝ)
    (hp_const : ∀ x y : Fin K → ℝ, euclidNormSq x = 1 → euclidNormSq y = 1 → p x = p y)
    {z : Fin K → ℝ} (hz : z ≠ 0) :
    p (unitVecProj (Q *ᵥ z)) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq (Q *ᵥ z)) =
      p (unitVecProj z) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z) := by
  sorry

def stdGaussMeasure (K : ℕ) : Measure (Fin K → ℝ) :=
  (volume : Measure (Fin K → ℝ)).withDensity fun z =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * euclidNormSq z))

theorem orthogonal_det_abs_eq_one {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  sorry

theorem orthogonal_mulVec_measurePreserving {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun z : Fin K → ℝ => Q *ᵥ z)
      (volume : Measure (Fin K → ℝ)) (volume : Measure (Fin K → ℝ)) := by
  sorry

theorem stdGaussMeasure_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    (stdGaussMeasure K).map (fun z : Fin K → ℝ => Q *ᵥ z) = stdGaussMeasure K := by
  sorry

theorem unitVecProj_pushforward_orthogonal_invariant {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Qᵀ * Q = 1) :
    ((stdGaussMeasure K).map unitVecProj).map (fun x : Fin K → ℝ => Q *ᵥ x) =
      (stdGaussMeasure K).map unitVecProj := by
  sorry

theorem unitVecProj_differentiableAt {K : ℕ} {z : Fin K → ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (unitVecProj (K := K)) z := by
  sorry

/-! ## Section 5: Vector-Valued Bounds (`LowerExp`, `UpperNegExp`, `IntervalLogit`) -/

def logSigmoid (z : ℝ) : ℝ := -Real.log (1 + Real.exp (-z))

theorem logSigmoid_eq_log_sigmoid (z : ℝ) :
    logSigmoid z = Real.log (sigmoid z) := by
  sorry

theorem log_sigmoid_mul_one_sub_eq_logSigmoid (z : ℝ) :
    Real.log (sigmoid z * (1 - sigmoid z)) = logSigmoid z + logSigmoid (-z) := by
  sorry

/-! ### 5A. `LowerExp` (`x_i = L_i + exp(z_i)`) -/

def vecLowerExp {K : ℕ} (L z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => L i + Real.exp (z i)

def vecLowerExpInv {K : ℕ} (L x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (x i - L i)

def vecLowerExpJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => Real.exp (z i)

theorem vecLowerExp_mem {K : ℕ} (L z : Fin K → ℝ) (i : Fin K) :
    L i < vecLowerExp L z i := by
  sorry

theorem vecLowerExp_left_inv {K : ℕ} (L z : Fin K → ℝ) :
    vecLowerExpInv L (vecLowerExp L z) = z := by
  sorry

theorem vecLowerExp_right_inv {K : ℕ} (L x : Fin K → ℝ) (hx : ∀ i, L i < x i) :
    vecLowerExp L (vecLowerExpInv L x) = x := by
  sorry

theorem vecLowerExp_hasFDerivAt {K : ℕ} (L z : Fin K → ℝ) :
    HasFDerivAt (vecLowerExp L) (Matrix.toLin' (vecLowerExpJac z)).toContinuousLinearMap z := by
  sorry

theorem vecLowerExpJac_det {K : ℕ} (z : Fin K → ℝ) :
    (vecLowerExpJac z).det = ∏ i : Fin K, Real.exp (z i) := by
  sorry

theorem vecLowerExpJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(vecLowerExpJac z).det| = ∑ i : Fin K, z i := by
  sorry

/-! ### 5B. `UpperNegExp` (`x_i = U_i - exp(z_i)`) -/

def vecUpperNegExp {K : ℕ} (U z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => U i - Real.exp (z i)

def vecUpperNegExpInv {K : ℕ} (U x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (U i - x i)

def vecUpperNegExpJac {K : ℕ} (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => -Real.exp (z i)

theorem vecUpperNegExp_mem {K : ℕ} (U z : Fin K → ℝ) (i : Fin K) :
    vecUpperNegExp U z i < U i := by
  sorry

theorem vecUpperNegExp_left_inv {K : ℕ} (U z : Fin K → ℝ) :
    vecUpperNegExpInv U (vecUpperNegExp U z) = z := by
  sorry

theorem vecUpperNegExp_right_inv {K : ℕ} (U x : Fin K → ℝ) (hx : ∀ i, x i < U i) :
    vecUpperNegExp U (vecUpperNegExpInv U x) = x := by
  sorry

theorem vecUpperNegExp_hasFDerivAt {K : ℕ} (U z : Fin K → ℝ) :
    HasFDerivAt (vecUpperNegExp U) (Matrix.toLin' (vecUpperNegExpJac z)).toContinuousLinearMap z := by
  sorry

theorem vecUpperNegExpJac_det {K : ℕ} (z : Fin K → ℝ) :
    (vecUpperNegExpJac z).det = (-1 : ℝ) ^ K * ∏ i : Fin K, Real.exp (z i) := by
  sorry

theorem vecUpperNegExpJac_log_abs_det {K : ℕ} (z : Fin K → ℝ) :
    Real.log |(vecUpperNegExpJac z).det| = ∑ i : Fin K, z i := by
  sorry

/-! ### 5C. `IntervalLogit` (`x_i = L_i + (U_i - L_i) * sigmoid(z_i)`) -/

def vecIntervalLogit {K : ℕ} (L U z : Fin K → ℝ) : Fin K → ℝ :=
  fun i => L i + (U i - L i) * sigmoid (z i)

def vecIntervalLogitInv {K : ℕ} (L U x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => Real.log (x i - L i) - Real.log (U i - x i)

def vecIntervalLogitJac {K : ℕ} (L U z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun i => (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i))

theorem vecIntervalLogit_mem {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) (i : Fin K) :
    L i < vecIntervalLogit L U z i ∧ vecIntervalLogit L U z i < U i := by
  sorry

theorem vecIntervalLogit_left_inv {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) :
    vecIntervalLogitInv L U (vecIntervalLogit L U z) = z := by
  sorry

theorem vecIntervalLogit_right_inv {K : ℕ} (L U x : Fin K → ℝ)
    (hx : ∀ i, L i < x i ∧ x i < U i) :
    vecIntervalLogit L U (vecIntervalLogitInv L U x) = x := by
  sorry

theorem vecIntervalLogit_hasFDerivAt {K : ℕ} (L U z : Fin K → ℝ) :
    HasFDerivAt (vecIntervalLogit L U)
      (Matrix.toLin' (vecIntervalLogitJac L U z)).toContinuousLinearMap z := by
  sorry

theorem vecIntervalLogitJac_det {K : ℕ} (L U z : Fin K → ℝ) :
    (vecIntervalLogitJac L U z).det =
      ∏ i : Fin K, (U i - L i) * sigmoid (z i) * (1 - sigmoid (z i)) := by
  sorry

theorem vecIntervalLogitJac_log_abs_det {K : ℕ} (L U z : Fin K → ℝ) (hLU : ∀ i, L i < U i) :
    Real.log |(vecIntervalLogitJac L U z).det| =
      ∑ i : Fin K, (Real.log (U i - L i) + logSigmoid (z i) + logSigmoid (-z i)) := by
  sorry

end NumenomicsPPL
