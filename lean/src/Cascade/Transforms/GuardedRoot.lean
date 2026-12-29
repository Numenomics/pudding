import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Grounded ICAR precision and a soft sum constraint via a single triangular solve. -/

noncomputable section
namespace Cascade.Transforms.GuardedRoot
open Matrix

variable {ι : Type*}

private theorem soft_psd (κ : ℝ) (hκ : 0 < κ) :
    (κ • vecMulVec (1 : ι → ℝ) 1).PosSemidef := by
  have he : (vecMulVec (1 : ι → ℝ) 1).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (1 : ι → ℝ)
  exact he.smul hκ.le

variable [Fintype ι] [DecidableEq ι]

/-- On a connected graph it suffices to penalize the constant mode. -/
theorem connected_icar_posDef (G : SimpleGraph ι) [DecidableRel G.Adj] (hg : G.Connected)
    (D : Matrix ι ι ℝ) (hd : D.PosSemidef) (hgnd : D *ᵥ 1 ≠ 0) :
    (G.lapMatrix ℝ + D).PosDef := by
  have hl := G.posSemidef_lapMatrix ℝ
  refine PosDef.of_dotProduct_mulVec_pos (hl.add hd).isHermitian fun x hx => ?_
  refine lt_of_le_of_ne' ((hl.add hd).dotProduct_mulVec_nonneg x) fun hz => ?_
  rw [add_mulVec, dotProduct_add, add_eq_zero_iff_of_nonneg
    (hl.dotProduct_mulVec_nonneg _) (hd.dotProduct_mulVec_nonneg _),
    hl.dotProduct_mulVec_zero_iff, hd.dotProduct_mulVec_zero_iff,
    G.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hz
  obtain ⟨i⟩ := hg.nonempty
  have he : x = x i • (1 : ι → ℝ) := by
    ext j
    simpa using hz.1 j i (hg.preconnected j i)
  have hn : x i ≠ 0 := fun h => hx (by conv_lhs => rw [he, h, zero_smul])
  have hzero := hz.2
  rw [he, mulVec_smul] at hzero
  exact smul_ne_zero hn hgnd hzero

theorem connected_softSum_posDef (G : SimpleGraph ι) [DecidableRel G.Adj] (hg : G.Connected)
    (κ : ℝ) (hκ : 0 < κ) :
    (G.lapMatrix ℝ + κ • vecMulVec 1 1).PosDef := by
  have := hg.nonempty
  refine connected_icar_posDef G hg _ (soft_psd κ hκ) ?_
  rw [smul_mulVec, vecMulVec_mulVec]
  apply smul_ne_zero hκ.ne'
  intro hz
  obtain ⟨i⟩ := hg.nonempty
  have h := congrFun hz i
  simp [dotProduct, Fintype.card_ne_zero] at h

theorem grounded_icar_posDef (G : SimpleGraph ι) [DecidableRel G.Adj]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (κ : ℝ) (hκ : 0 < κ) :
    let P := G.lapMatrix ℝ + diagonal d
    P.PosDef ∧ (P + κ • vecMulVec 1 1).PosDef := by
  have hp := (posDef_diagonal_iff.mpr hd).posSemidef_add (G.posSemidef_lapMatrix ℝ)
  exact ⟨hp, hp.add_posSemidef (soft_psd κ hκ)⟩

/-- Rationalized coefficient, well-defined even at zero. -/
def alpha (q : ℝ) := (Real.sqrt (1 + q) + 1)⁻¹

theorem alpha_spec {q : ℝ} (hq : 0 ≤ q) :
    0 < alpha q ∧ 1 + alpha q * q = Real.sqrt (1 + q) ∧
    2 * alpha q + alpha q ^ 2 * q = 1 ∧
    (q ≠ 0 → alpha q = (Real.sqrt (1 + q) - 1) / q) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + q by linarith)
  have hp : 0 < Real.sqrt (1 + q) + 1 := by positivity
  unfold alpha
  refine ⟨inv_pos.mpr hp, ?_, ?_, fun hn => ?_⟩ <;> field_simp <;> nlinarith

/-- The soft constraint adds one rank-one correction to the inverse core.
The formula also holds when the update vector vanishes. -/
theorem rankOne_core_inv (v : ι → ℝ) :
    let q := v ⬝ᵥ v
    let B := 1 + alpha q • vecMulVec v v
    let C := 1 - (alpha q / Real.sqrt (1 + q)) • vecMulVec v v
    B * C = 1 ∧ B⁻¹ = C := by
  intro q B C
  suffices h : B * C = 1 from ⟨h, Matrix.inv_eq_right_inv h⟩
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  obtain ⟨_, ha, _, _⟩ := alpha_spec hq
  have hs : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
  have hv : vecMulVec v v * vecMulVec v v = q • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  let β := alpha q / Real.sqrt (1 + q)
  have hc : alpha q - β - alpha q * β * q = 0 := by
    unfold β
    field_simp
    nlinarith
  unfold B C
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hv, smul_smul, smul_smul]
  calc
    _ = 1 + (alpha q - β - alpha q * β * q) • vecMulVec v v := by unfold β; module
    _ = 1 := by rw [hc, zero_smul, add_zero]

/-- Factor the updated precision as `R_root * R_rootᵀ`. The forward transport
uses `(R_root⁻¹)ᵀ`, as certified by `GuardedTransport.precisionRoot_forward`. -/
theorem softSum_rankOne_root (L : Matrix ι ι ℝ) (hL : IsUnit L.det)
    (κ : ℝ) (hκ : 0 < κ) :
    let v := Real.sqrt κ • (L⁻¹ *ᵥ (1 : ι → ℝ))
    let q := v ⬝ᵥ v
    let R_root := L * (1 + alpha q • vecMulVec v v)
    R_root * R_rootᵀ = L * Lᵀ + κ • vecMulVec 1 1 ∧
    R_root.det = (1 + alpha q * q) * L.det ∧ R_root.det = Real.sqrt (1 + q) * L.det := by
  intro v q R_root
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  obtain ⟨_, ha, hb, _⟩ := alpha_spec hq
  let V := vecMulVec v v
  have hv : V * V = q • V := by unfold V; rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hcore : (1 + alpha q • V) * (1 + alpha q • V)ᵀ = 1 + V := by
    have ht : Vᵀ = V := transpose_vecMulVec _ _
    rw [transpose_add, transpose_one, transpose_smul, ht, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hv,
      smul_smul, smul_smul, ← add_assoc, add_assoc 1, ← add_smul, add_assoc 1, ← add_smul]
    rw [show alpha q + alpha q + alpha q * alpha q * q = 1 by linarith, one_smul]
  have hd : R_root.det = (1 + alpha q * q) * L.det := by
    unfold R_root
    rw [det_mul, mul_comm, vecMulVec_eq Unit, ← Matrix.smul_mul, det_one_add_mul_comm,
      det_unique]
    simp [Matrix.mul_apply, dotProduct, q, Finset.mul_sum]
  refine ⟨?_, hd, by rw [hd, ha]⟩
  have hsolve : L *ᵥ v = Real.sqrt κ • (1 : ι → ℝ) := by
    unfold v
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]
  change L * (1 + alpha q • V) * (L * (1 + alpha q • V))ᵀ = _
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L, hcore, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul]
  unfold V
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hsolve, smul_vecMulVec,
    vecMulVec_smul, smul_smul, Real.mul_self_sqrt hκ.le]

end Cascade.Transforms.GuardedRoot
