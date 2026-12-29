import NumenomicsPPL.DenseGpKernel
import NumenomicsPPL.LogQuadMv

/-! # Dense Gaussian conditioning with full normalization constants

K and S are the independent prior and observation covariances. The planner
specializes S to σ² I. Keeping S general avoids any commutativity assumption.
-/

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NumenomicsPPL.DenseGp

variable {n : ℕ} {K S : Mat n}

def logPdf (K : Mat n) (x : Vec n) : ℝ :=
  -(n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log K.det / 2 - (x ⬝ᵥ K⁻¹ *ᵥ x) / 2

def pdf (K : Mat n) (x : Vec n) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (logPdf K x))

def gain (K S : Mat n) : Mat n := K * (K + S)⁻¹

def post (K S : Mat n) : Mat n := (K⁻¹ + S⁻¹)⁻¹

theorem post_posDef (hK : K.PosDef) (hS : S.PosDef) : (post K S).PosDef :=
  (hK.inv.add hS.inv).inv

lemma unitDet (hK : K.PosDef) : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'

open scoped MatrixOrder in
private lemma factor (hK : K.PosDef) : ∃ L : Mat n, K = L * Lᵀ := by
  refine ⟨CFC.sqrt K, ?_⟩
  have hs : (CFC.sqrt K)ᵀ = CFC.sqrt K :=
    (CFC.sqrt_nonneg K).posSemidef.isHermitian.isSymm
  rw [hs, CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg]

theorem normalized (hK : K.PosDef) : ∫⁻ x, pdf K x = 1 := by
  obtain ⟨L, hL⟩ := factor hK.inv
  have hdet : K.det⁻¹ = L.det * L.det := by
    rw [← Ring.inverse_eq_inv', ← det_nonsing_inv, hL, det_mul, det_transpose]
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h, zero_mul] at hdet
    exact inv_ne_zero hK.det_pos.ne' hdet
  have hl := congrArg Real.log hdet
  rw [Real.log_inv, Real.log_mul hu.ne_zero hu.ne_zero] at hl
  let q : LogQuadMv n := ⟨K⁻¹, 0, -(n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log K.det / 2⟩
  have he (x : Vec n) : logPdf K x = q.eval x := by
    simp [q, LogQuadMv.eval, logPdf]
    ring
  have hm : q.marginalLogZOf L 0 = 0 := by
    simp [q, LogQuadMv.marginalLogZOf, Real.log_abs]
    linarith
  simp_rw [pdf, he]
  exact (logQuadMv_lintegral_eq q L L⁻¹ (nonsing_inv_mul L hu) (mul_nonsing_inv L hu)
    hL 0 (by simp [q])).trans (by simp [hm])

private lemma precision_gain (hK : K.PosDef) (hS : S.PosDef) :
    (K⁻¹ + S⁻¹) * gain K S = S⁻¹ := by
  have he : (K⁻¹ + S⁻¹) * K = S⁻¹ * (K + S) := by
    rw [Matrix.add_mul, Matrix.mul_add, nonsing_inv_mul K (unitDet hK),
      nonsing_inv_mul S (unitDet hS), add_comm]
  rw [gain, ← Matrix.mul_assoc, he, mul_nonsing_inv_cancel_right _ _ (unitDet (hK.add hS))]

theorem post_eq_schur (hK : K.PosDef) (hS : S.PosDef) :
    post K S = K - gain K S * K := by
  apply inv_eq_right_inv
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, precision_gain hK hS,
    Matrix.add_mul, nonsing_inv_mul K (unitDet hK), add_sub_cancel_right]

private lemma det_identity (hK : K.PosDef) (hS : S.PosDef) :
    Real.log (post K S).det =
      Real.log K.det + Real.log S.det - Real.log (K + S).det := by
  have he : K * (K⁻¹ + S⁻¹) * S = K + S := by
    rw [Matrix.mul_add, mul_nonsing_inv K (unitDet hK), Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul S (unitDet hS), Matrix.mul_one, add_comm]
  have h := congrArg (fun M => Real.log (det M)) he
  simp only [det_mul] at h
  have hp := (hK.inv.add hS.inv).det_pos.ne'
  rw [Real.log_mul (mul_ne_zero hK.det_pos.ne' hp) hS.det_pos.ne',
    Real.log_mul hK.det_pos.ne' hp] at h
  rw [post, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  linarith

lemma symm_dot (hK : K.PosDef) (x y : Vec n) :
    x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
  have hs : Kᵀ = K := hK.isHermitian.isSymm
  rw [dotProduct_mulVec, ← vecMul_transpose, hs, dotProduct_comm]

private lemma quad_identity (hK : K.PosDef) (hS : S.PosDef) (r x : Vec n) :
    x ⬝ᵥ K⁻¹ *ᵥ x + (r - x) ⬝ᵥ S⁻¹ *ᵥ (r - x) =
    r ⬝ᵥ (K + S)⁻¹ *ᵥ r +
      (x - gain K S *ᵥ r) ⬝ᵥ (post K S)⁻¹ *ᵥ (x - gain K S *ᵥ r) := by
  let m := gain K S *ᵥ r
  have hm : (K⁻¹ + S⁻¹) *ᵥ m = S⁻¹ *ᵥ r := by
    rw [show m = gain K S *ᵥ r from rfl, mulVec_mulVec, precision_gain hK hS]
  have hr : r ⬝ᵥ (K + S)⁻¹ *ᵥ r = r ⬝ᵥ S⁻¹ *ᵥ r - m ⬝ᵥ S⁻¹ *ᵥ r := by
    have hh : S⁻¹ * gain K S = S⁻¹ - (K + S)⁻¹ := by
      have h := precision_gain hK hS
      rw [Matrix.add_mul, gain, nonsing_inv_mul_cancel_left _ _ (unitDet hK)] at h
      exact eq_sub_of_add_eq' h
    rw [symm_dot hS.inv m r, show m = gain K S *ᵥ r from rfl, mulVec_mulVec r S⁻¹ _,
      hh, sub_mulVec, dotProduct_sub, sub_sub_cancel]
  rw [hr, post, nonsing_inv_nonsing_inv _ (unitDet (hK.inv.add hS.inv))]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [symm_dot hS.inv r x, symm_dot (hK.inv.add hS.inv) m x, hm, add_mulVec, dotProduct_add]
  ring

/-- Joint Gaussian density factored into the evidence and the posterior density. -/
theorem factorization (hK : K.PosDef) (hS : S.PosDef) (r x : Vec n) :
    logPdf K x + logPdf S (r - x) =
      logPdf (K + S) r + logPdf (post K S) (x - gain K S *ᵥ r) := by
  unfold logPdf
  rw [det_identity hK hS]
  linarith [quad_identity hK hS r x]

end NumenomicsPPL.DenseGp
