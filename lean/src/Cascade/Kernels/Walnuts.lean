import Cascade.Specs.Milestone3Spec
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Slice 3: Low-Rank Metric, Omelyan MN2, & WALNUTS Micro-Stepping

Proves all 7 Slice 3 targets of `Cascade.Milestone3Spec`:
* `lowRankMetricSpd`: symmetry, `kineticEnergy p = ½ pᵀ M⁻¹ p`, and strict positive definiteness.
* `lowRankMetricLogDet`: exact whitening factorization `S Sᵀ = M⁻¹` and `log det(M⁻¹)`.
* `omelyanMn2Reversible`: exact time-reversibility and inverse step of Omelyan MN2.
* `omelyanMn2VolumePreserving`: Lebesgue volume preservation of Omelyan MN2 for measurable `g`.
* `walnutsForwardBackwardInvolution`: exact WALNUTS macro-step involution at the same dyadic level.
* `walnutsVolumePreserving`: WALNUTS accepted-region Lebesgue volume preservation.
* `walnutsMhInvariant`: canonical Boltzmann invariance of WALNUTS Metropolis-Hastings.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.Walnuts

open Cascade

/-! ## Section 1: Low-Rank + Block SPD Metric (`lowRankMetricSpd`, `lowRankMetricLogDet`) -/

section LowRankMetricSection

variable {d k : ℕ}

private def outerProd (u : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * u j

private lemma outerProd_transpose (u : Vec d) : (outerProd u)ᵀ = outerProd u := by
  ext i j
  simp [outerProd, mul_comm]

private lemma outerProd_mulVec (u w : Vec d) :
    outerProd u *ᵥ w = vecDot u w • u := by
  ext i
  simp only [outerProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, vecDot]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma outerProd_mul_outerProd (u v : Vec d) :
    outerProd u * outerProd v = vecDot u v • Matrix.of (fun i j => u i * v j) := by
  ext i j
  simp only [outerProd, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, vecDot, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma vecDot_mulVec (x : Vec d) (A : Matrix (Fin d) (Fin d) ℝ) (y : Vec d) :
    vecDot x (A *ᵥ y) = vecDot (Aᵀ *ᵥ x) y := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma lowRankCombo_transpose (m : LowRankMetric d k) (c : Fin k → ℝ) :
    (1 + ∑ a : Fin k, c a • outerProd (m.basis a))ᵀ =
      1 + ∑ a : Fin k, c a • outerProd (m.basis a) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_smul, outerProd_transpose]

private lemma invMassMat_transpose (m : LowRankMetric d k) :
    m.invMassMatᵀ = m.invMassMat := by
  unfold LowRankMetric.invMassMat
  have hD : m.sqrtDiagMatᵀ = m.sqrtDiagMat := Matrix.diagonal_transpose _
  have hF : m.lowRankFactorᵀ = m.lowRankFactor :=
    lowRankCombo_transpose m (fun a => m.eig a - 1)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD, hF, Matrix.mul_assoc]

private lemma invMassMat_quadForm (m : LowRankMetric d k) (p : Vec d) :
    vecDot p (m.invMassMat *ᵥ p) =
      let w := m.blockLᵀ *ᵥ (m.sqrtDiagMat *ᵥ p)
      sqn w + ∑ a : Fin k, (m.eig a - 1) * (vecDot (m.basis a) w) ^ 2 := by
  set w : Vec d := m.blockLᵀ *ᵥ (m.sqrtDiagMat *ᵥ p)
  have hD : m.sqrtDiagMatᵀ = m.sqrtDiagMat := Matrix.diagonal_transpose _
  have h1 : vecDot p (m.invMassMat *ᵥ p) = vecDot w (m.lowRankFactor *ᵥ w) := by
    unfold LowRankMetric.invMassMat
    simp only [← Matrix.mulVec_mulVec]
    rw [vecDot_mulVec, hD, vecDot_mulVec]
  rw [h1]
  have hFw : m.lowRankFactor *ᵥ w =
      w + ∑ a : Fin k, (m.eig a - 1) • (vecDot (m.basis a) w • m.basis a) := by
    unfold LowRankMetric.lowRankFactor
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mulVec]
    exact congrArg ((m.eig a - 1) • ·) (outerProd_mulVec (m.basis a) w)
  rw [hFw]
  have hdot : vecDot w (w + ∑ a : Fin k, (m.eig a - 1) • (vecDot (m.basis a) w • m.basis a)) =
      (∑ i : Fin d, w i * w i) +
      ∑ i : Fin d, ∑ a : Fin k, w i * ((m.eig a - 1) * (vecDot (m.basis a) w * m.basis a i)) := by
    simp only [vecDot, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hdot]
  congr 1
  · simp only [sqn, sq]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpull :
        ∑ i : Fin d, w i * ((m.eig a - 1) * (vecDot (m.basis a) w * m.basis a i)) =
          ((m.eig a - 1) * vecDot (m.basis a) w) * ∑ i : Fin d, m.basis a i * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull]
    change (m.eig a - 1) * vecDot (m.basis a) w * vecDot (m.basis a) w = _
    ring

private lemma bessel_identity (m : LowRankMetric d k) (hm : m.Valid) (w : Vec d) :
    sqn (fun i => w i - ∑ a : Fin k, vecDot (m.basis a) w * m.basis a i) +
      ∑ a : Fin k, (vecDot (m.basis a) w) ^ 2 = sqn w := by
  have hortho := hm.2.2.1
  let c : Fin k → ℝ := fun a => vecDot (m.basis a) w
  let s : Vec d := fun i => ∑ a : Fin k, c a * m.basis a i
  have hws : vecDot w s = ∑ a : Fin k, (c a) ^ 2 := by
    have h0 : vecDot w s = ∑ i : Fin d, ∑ a : Fin k, w i * (c a * m.basis a i) := by
      simp only [vecDot, s, Finset.mul_sum]
    rw [h0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ i : Fin d, w i * (c a * m.basis a i) = c a * vecDot (m.basis a) w := by
      simp only [vecDot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    change c a * c a = (c a) ^ 2
    ring
  have hss : vecDot s s = ∑ a : Fin k, (c a) ^ 2 := by
    have h0 : vecDot s s =
        ∑ i : Fin d, ∑ a : Fin k, ∑ b : Fin k, (c a * m.basis a i) * (c b * m.basis b i) := by
      simp only [vecDot, s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
    rw [h0, Finset.sum_comm]
    have h1 :
        ∑ a : Fin k, ∑ i : Fin d, ∑ b : Fin k, (c a * m.basis a i) * (c b * m.basis b i) =
          ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin d, (c a * m.basis a i) * (c b * m.basis b i) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 :
        ∑ b : Fin k, ∑ i : Fin d, (c a * m.basis a i) * (c b * m.basis b i) =
          ∑ b : Fin k, if a = b then (c a) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have h3 : ∑ i : Fin d, (c a * m.basis a i) * (c b * m.basis b i) =
          c a * c b * vecDot (m.basis a) (m.basis b) := by
        simp only [vecDot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h3, hortho a b]
      split_ifs with hab
      · subst hab; ring
      · ring
    rw [h2]
    simp
  have hexpand : sqn (fun i => w i - s i) = sqn w - 2 * vecDot w s + vecDot s s := by
    have h1 : sqn (fun i => w i - s i) =
        ∑ i : Fin d, (w i ^ 2 - 2 * (w i * s i) + s i * s i) := by
      unfold sqn
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hexpand, hws, hss]
  ring

private lemma sqn_nonneg_local (v : Vec d) : 0 ≤ sqn v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Target 14: Valid `LowRankMetric` has symmetric, strictly positive-definite `invMassMat`
and `kineticEnergy p = ½ pᵀ M⁻¹ p`. -/
theorem lowRankMetricSpd : Cascade.lowRankMetricSpd := by
  intro d k m hm
  refine ⟨invMassMat_transpose m, fun p => ?_, fun p hp => ?_⟩
  · unfold LowRankMetric.kineticEnergy
    rw [invMassMat_quadForm m p]
  · rw [invMassMat_quadForm m p]
    set w : Vec d := m.blockLᵀ *ᵥ (m.sqrtDiagMat *ᵥ p)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hdetT : IsUnit m.blockLᵀ.det := by
        rw [Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr hm.2.1
      have hDp0 : m.sqrtDiagMat *ᵥ p = 0 := by
        have h := congrArg (m.blockLᵀ⁻¹ *ᵥ ·) hw0
        dsimp only [w] at h
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT,
            Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      apply hp
      funext i
      have hi : (m.sqrtDiagMat *ᵥ p) i = 0 := congrFun hDp0 i
      simp only [LowRankMetric.sqrtDiagMat, Matrix.mulVec_diagonal] at hi
      have hsqrt_pos : 0 < Real.sqrt (m.diag i) := Real.sqrt_pos.mpr (hm.1 i)
      exact (mul_eq_zero.mp hi).resolve_left hsqrt_pos.ne'
    let r : Vec d := fun i => w i - ∑ a : Fin k, vecDot (m.basis a) w * m.basis a i
    have hbes := bessel_identity m hm w
    have hrewrite :
        sqn w + ∑ a : Fin k, (m.eig a - 1) * (vecDot (m.basis a) w) ^ 2 =
          sqn r + ∑ a : Fin k, m.eig a * (vecDot (m.basis a) w) ^ 2 := by
      rw [← hbes, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrewrite]
    have hr_nn : 0 ≤ sqn r := sqn_nonneg_local r
    have hsum_nn : 0 ≤ ∑ a : Fin k, m.eig a * (vecDot (m.basis a) w) ^ 2 :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hm.2.2.2 a).le (sq_nonneg _)
    by_contra hnot
    have hle : sqn r + ∑ a : Fin k, m.eig a * (vecDot (m.basis a) w) ^ 2 ≤ 0 := le_of_not_gt hnot
    have htot0 : sqn r + ∑ a : Fin k, m.eig a * (vecDot (m.basis a) w) ^ 2 = 0 :=
      le_antisymm hle (add_nonneg hr_nn hsum_nn)
    have hr0 : sqn r = 0 := by linarith
    have hsum0 : ∑ a : Fin k, m.eig a * (vecDot (m.basis a) w) ^ 2 = 0 := by linarith
    have hcoeff0 : ∀ a : Fin k, vecDot (m.basis a) w = 0 := by
      intro a
      have hterm0 : m.eig a * (vecDot (m.basis a) w) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          mul_nonneg (hm.2.2.2 b).le (sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
      have hsq0 : (vecDot (m.basis a) w) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (hm.2.2.2 a).ne'
      exact sq_eq_zero_iff.mp hsq0
    have hri0 : ∀ i : Fin d, r i = 0 := by
      intro i
      have hsq0 : r i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j)).mp hr0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    apply hw_ne
    funext i
    have hri := hri0 i
    simp only [r, hcoeff0, zero_mul, Finset.sum_const_zero, sub_zero] at hri
    exact hri

private lemma sqrtLowRankFactor_sq (m : LowRankMetric d k) (hm : m.Valid) :
    m.sqrtLowRankFactor * m.sqrtLowRankFactor = m.lowRankFactor := by
  have hortho := hm.2.2.1
  let c : Fin k → ℝ := fun a => Real.sqrt (m.eig a) - 1
  change (1 + ∑ a : Fin k, c a • outerProd (m.basis a)) *
      (1 + ∑ b : Fin k, c b • outerProd (m.basis b)) =
    1 + ∑ a : Fin k, (m.eig a - 1) • outerProd (m.basis a)
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
  have hprod :
      (∑ a : Fin k, c a • outerProd (m.basis a)) * (∑ b : Fin k, c b • outerProd (m.basis b)) =
        ∑ a : Fin k, (c a * c a) • outerProd (m.basis a) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    have hinner :
        ∑ b : Fin k, (c a • outerProd (m.basis a)) * (c b • outerProd (m.basis b)) =
          ∑ b : Fin k, if a = b then (c a * c a) • outerProd (m.basis a) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, outerProd_mul_outerProd, hortho a b]
      split_ifs with hab
      · subst hab; simp [outerProd]
      · simp
    rw [hinner]
    simp
  rw [hprod, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul, ← add_smul]
  congr 1
  have hsq : Real.sqrt (m.eig a) * Real.sqrt (m.eig a) = m.eig a :=
    Real.mul_self_sqrt (hm.2.2.2 a).le
  simp only [c]
  linarith

private lemma det_one_add_rankOne {u : Vec d} (hu : vecDot u u = 1) (α : ℝ) :
    (1 + (α - 1) • outerProd u).det = α := by
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j => (α - 1) * u j
  have hAB : A * B = (α - 1) • outerProd u := by
    ext i j
    simp only [A, B, outerProd, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_one]
    ring
  rw [← hAB, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply]
  have hsum : ∑ x : Fin d, (α - 1) * u x * u x = (α - 1) * vecDot u u := by
    simp only [vecDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, hu]
  ring

private lemma det_lowRankFactor_finset (m : LowRankMetric d k) (hm : m.Valid)
    (s : Finset (Fin k)) :
    (1 + ∑ a ∈ s, (m.eig a - 1) • outerProd (m.basis a)).det = ∏ a ∈ s, m.eig a := by
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    have hmul :
        (1 + (m.eig a - 1) • outerProd (m.basis a)) *
            (1 + ∑ b ∈ s, (m.eig b - 1) • outerProd (m.basis b)) =
          1 + ∑ b ∈ insert a s, (m.eig b - 1) • outerProd (m.basis b) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
      have hcross :
          ((m.eig a - 1) • outerProd (m.basis a)) *
              (∑ b ∈ s, (m.eig b - 1) • outerProd (m.basis b)) = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        rw [Matrix.smul_mul, Matrix.mul_smul, outerProd_mul_outerProd, hm.2.2.1 a b]
        simp [hne]
      rw [hcross, add_zero, Finset.sum_insert ha, add_assoc]
      abel
    rw [← hmul, Matrix.det_mul, ih, Finset.prod_insert ha]
    have hu : vecDot (m.basis a) (m.basis a) = 1 := by
      simpa using hm.2.2.1 a a
    rw [det_one_add_rankOne hu (m.eig a)]

/-- Target 15: Exact whitening factorization `S Sᵀ = M⁻¹` and exact `log det(M⁻¹)`. -/
theorem lowRankMetricLogDet : Cascade.lowRankMetricLogDet := by
  intro d k m hm
  constructor
  · unfold LowRankMetric.whitenMat LowRankMetric.invMassMat
    have hD : m.sqrtDiagMatᵀ = m.sqrtDiagMat := Matrix.diagonal_transpose _
    have hS : m.sqrtLowRankFactorᵀ = m.sqrtLowRankFactor :=
      lowRankCombo_transpose m (fun a => Real.sqrt (m.eig a) - 1)
    simp only [Matrix.transpose_mul, hD, hS, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc m.sqrtLowRankFactor m.sqrtLowRankFactor, sqrtLowRankFactor_sq m hm]
  · have hdet_D : m.sqrtDiagMat.det * m.sqrtDiagMat.det = ∏ i : Fin d, m.diag i := by
      unfold LowRankMetric.sqrtDiagMat
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (hm.1 i).le
    have hdet_F : m.lowRankFactor.det = ∏ a : Fin k, m.eig a :=
      det_lowRankFactor_finset m hm Finset.univ
    have hdet_M : m.invMassMat.det =
        (∏ i : Fin d, m.diag i) * |m.blockL.det| ^ 2 * (∏ a : Fin k, m.eig a) := by
      unfold LowRankMetric.invMassMat
      simp only [Matrix.det_mul, Matrix.det_transpose]
      have hL2 : m.blockL.det * m.blockL.det = |m.blockL.det| ^ 2 := by
        rw [sq_abs]; ring
      calc
        m.sqrtDiagMat.det * m.blockL.det * m.lowRankFactor.det * m.blockL.det * m.sqrtDiagMat.det
            = (m.sqrtDiagMat.det * m.sqrtDiagMat.det) * (m.blockL.det * m.blockL.det) * m.lowRankFactor.det := by
                ring
        _ = (∏ i : Fin d, m.diag i) * |m.blockL.det| ^ 2 * (∏ a : Fin k, m.eig a) := by
                rw [hdet_D, hL2, hdet_F]
    have hprodD_pos : 0 < ∏ i : Fin d, m.diag i :=
      Finset.prod_pos fun i _ => hm.1 i
    have hL2_pos : 0 < |m.blockL.det| ^ 2 :=
      sq_pos_of_pos (abs_pos.mpr hm.2.1)
    have hprodE_pos : 0 < ∏ a : Fin k, m.eig a :=
      Finset.prod_pos fun a _ => hm.2.2.2 a
    rw [hdet_M,
      Real.log_mul (mul_pos hprodD_pos hL2_pos).ne' hprodE_pos.ne',
      Real.log_mul hprodD_pos.ne' hL2_pos.ne',
      Real.log_prod fun i _ => (hm.1 i).ne',
      Real.log_pow,
      Real.log_prod fun a _ => (hm.2.2.2 a).ne']
    norm_num

end LowRankMetricSection

/-! ## Section 2: Omelyan MN2 Reversibility & Volume Preservation -/

section OmelyanSection

variable {d : ℕ}

private lemma momFlip_invol (qp : Vec d × Vec d) : momFlip (momFlip qp) = qp := by
  ext i <;> simp [momFlip]

private lemma matKick_comp (g : Vec d → Vec d) (h₁ h₂ : ℝ) (qp : Vec d × Vec d) :
    matKick g h₁ (matKick g h₂ qp) = matKick g (h₁ + h₂) qp := by
  ext i
  · rfl
  · simp only [matKick]; ring

private lemma matKick_zero (g : Vec d → Vec d) (qp : Vec d × Vec d) :
    matKick g 0 qp = qp := by
  ext i <;> simp [matKick]

private lemma matDrift_comp (MInv : Matrix (Fin d) (Fin d) ℝ) (h₁ h₂ : ℝ) (qp : Vec d × Vec d) :
    matDrift MInv h₁ (matDrift MInv h₂ qp) = matDrift MInv (h₁ + h₂) qp := by
  ext i
  · simp only [matDrift]; ring
  · rfl

private lemma matDrift_zero (MInv : Matrix (Fin d) (Fin d) ℝ) (qp : Vec d × Vec d) :
    matDrift MInv 0 qp = qp := by
  ext i <;> simp [matDrift]

private lemma momFlip_matKick (g : Vec d → Vec d) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (matKick g h (momFlip qp)) = matKick g (-h) qp := by
  ext i
  · rfl
  · simp only [momFlip, matKick, Pi.neg_apply]; ring

private lemma momFlip_matDrift (MInv : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) (qp : Vec d × Vec d) :
    momFlip (matDrift MInv h (momFlip qp)) = matDrift MInv (-h) qp := by
  ext i
  · simp only [momFlip, matDrift, Matrix.mulVec_neg, Pi.neg_apply]; ring
  · simp [momFlip, matDrift]

private lemma momFlip_omelyanMn2Step (g : Vec d → Vec d) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (lam h : ℝ) (qp : Vec d × Vec d) :
    momFlip (omelyanMn2Step g MInv lam h (momFlip qp)) = omelyanMn2Step g MInv lam (-h) qp := by
  unfold omelyanMn2Step
  have hstep : ∀ (a b c : ℝ) (x : Vec d × Vec d),
      momFlip (matKick g a (matDrift MInv b (matKick g c (matDrift MInv b (matKick g a (momFlip x)))))) =
        matKick g (-a) (matDrift MInv (-b) (matKick g (-c) (matDrift MInv (-b) (matKick g (-a) x)))) := by
    intro a b c x
    calc
      momFlip (matKick g a (matDrift MInv b (matKick g c (matDrift MInv b (matKick g a (momFlip x))))))
          = momFlip (matKick g a (momFlip (momFlip (matDrift MInv b (momFlip
              (momFlip (matKick g c (momFlip (momFlip (matDrift MInv b (momFlip
                (momFlip (matKick g a (momFlip x)))))))))))))) := by
              simp only [momFlip_invol]
      _ = matKick g (-a) (matDrift MInv (-b) (matKick g (-c) (matDrift MInv (-b) (matKick g (-a) x)))) := by
              rw [momFlip_matKick, momFlip_matDrift, momFlip_matKick, momFlip_matDrift, momFlip_matKick]
  rw [hstep]
  have h1 : -(lam * h) = lam * -h := by ring
  have h2 : -(h / 2) = -h / 2 := by ring
  have h3 : -((1 - 2 * lam) * h) = (1 - 2 * lam) * -h := by ring
  rw [h1, h2, h3]

private lemma omelyanMn2Step_neg_comp (g : Vec d → Vec d) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (lam h : ℝ) (qp : Vec d × Vec d) :
    omelyanMn2Step g MInv lam (-h) (omelyanMn2Step g MInv lam h qp) = qp := by
  unfold omelyanMn2Step
  rw [matKick_comp, show lam * -h + lam * h = 0 by ring, matKick_zero,
      matDrift_comp, show -h / 2 + h / 2 = 0 by ring, matDrift_zero,
      matKick_comp, show (1 - 2 * lam) * -h + (1 - 2 * lam) * h = 0 by ring, matKick_zero,
      matDrift_comp, show -h / 2 + h / 2 = 0 by ring, matDrift_zero,
      matKick_comp, show lam * -h + lam * h = 0 by ring, matKick_zero]

/-- Target 16: `omelyanMn2Step` is time-reversible under `momFlip` and inverted by `h ↦ -h`. -/
theorem omelyanMn2Reversible : Cascade.omelyanMn2Reversible := by
  intro d g MInv lam h qp
  refine ⟨?_, omelyanMn2Step_neg_comp g MInv lam h qp⟩
  rw [momFlip_omelyanMn2Step, omelyanMn2Step_neg_comp]

private lemma measurePreserving_lowerShear {φ : Vec d → Vec d} (hφ : Measurable φ) :
    MeasurePreserving (fun qp : Vec d × Vec d => (qp.1, qp.2 + φ qp.1))
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have hf : Measurable (fun qp : Vec d × Vec d => (qp.1, qp.2 + φ qp.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hφ.comp measurable_fst))
  refine ⟨hf, ?_⟩
  ext s hs
  rw [Measure.map_apply hf hs, Measure.volume_eq_prod, Measure.prod_apply (hf hs),
      Measure.prod_apply hs]
  refine lintegral_congr fun q => ?_
  have hpre : Prod.mk q ⁻¹' ((fun qp : Vec d × Vec d => (qp.1, qp.2 + φ qp.1)) ⁻¹' s) =
      (fun p : Vec d => p + φ q) ⁻¹' (Prod.mk q ⁻¹' s) := rfl
  rw [hpre]
  exact measure_preimage_add_right volume (φ q) (Prod.mk q ⁻¹' s)

private lemma measurePreserving_upperShear {ψ : Vec d → Vec d} (hψ : Measurable ψ) :
    MeasurePreserving (fun qp : Vec d × Vec d => (qp.1 + ψ qp.2, qp.2))
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have hswap : MeasurePreserving (Prod.swap : Vec d × Vec d → Vec d × Vec d)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hlow := measurePreserving_lowerShear hψ
  have hcomp :
      (fun qp : Vec d × Vec d => (qp.1 + ψ qp.2, qp.2)) =
        Prod.swap ∘ (fun pq : Vec d × Vec d => (pq.1, pq.2 + ψ pq.1)) ∘ Prod.swap := by
    funext ⟨q, p⟩; rfl
  rw [hcomp]
  exact hswap.comp (hlow.comp hswap)

private lemma measurePreserving_matKick {g : Vec d → Vec d} (hg : Measurable g) (h : ℝ) :
    MeasurePreserving (matKick g h)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have hφ : Measurable (fun q : Vec d => fun i : Fin d => h * g q i) :=
    Measurable.of_eval fun i => measurable_const.mul ((measurable_pi_apply i).comp hg)
  have heq : matKick g h = fun qp : Vec d × Vec d => (qp.1, qp.2 + fun i => h * g qp.1 i) := by
    funext ⟨q, p⟩; rfl
  rw [heq]
  exact measurePreserving_lowerShear hφ

private lemma measurePreserving_matDrift (MInv : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    MeasurePreserving (matDrift MInv h)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have hψ : Measurable (fun p : Vec d => fun i : Fin d => h * (MInv *ᵥ p) i) :=
    Measurable.of_eval fun i =>
      measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ =>
          measurable_const.mul (measurable_pi_apply j))
  have heq : matDrift MInv h =
      fun qp : Vec d × Vec d => (qp.1 + fun i => h * (MInv *ᵥ qp.2) i, qp.2) := by
    funext ⟨q, p⟩; rfl
  rw [heq]
  exact measurePreserving_upperShear hψ

/-- Target 17: `omelyanMn2Step` preserves Lebesgue measure on `ℝ^d × ℝ^d`. -/
theorem omelyanMn2VolumePreserving : Cascade.omelyanMn2VolumePreserving := by
  intro d g hg MInv lam h
  have hfun : omelyanMn2Step g MInv lam h =
      matKick g (lam * h) ∘
        matDrift MInv (h / 2) ∘
          matKick g ((1 - 2 * lam) * h) ∘
            matDrift MInv (h / 2) ∘
              matKick g (lam * h) := rfl
  rw [hfun]
  exact (measurePreserving_matKick hg (lam * h)).comp
    ((measurePreserving_matDrift MInv (h / 2)).comp
      ((measurePreserving_matKick hg ((1 - 2 * lam) * h)).comp
        ((measurePreserving_matDrift MInv (h / 2)).comp
          (measurePreserving_matKick hg (lam * h)))))

end OmelyanSection

/-! ## Section 3: WALNUTS Micro-Stepping Involution, Volume Preservation, & MH Invariance -/

section WalnutsSection

variable {d : ℕ}

private lemma step_iter_rev (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (r : ℝ) (n : ℕ) (z : Vec d × Vec d) :
    momFlip ((step r)^[n] (momFlip ((step r)^[n] z))) = z := by
  induction n with
  | zero => exact momFlip_invol z
  | succ n ih =>
    rw [Function.iterate_succ_apply (step r) n, Function.iterate_succ_apply' (step r) n z]
    have hstep : step r (momFlip (step r ((step r)^[n] z))) = momFlip ((step r)^[n] z) := by
      have h := congrArg momFlip (hRev r ((step r)^[n] z))
      simpa [momFlip_invol] using h
    rw [hstep, ih]

private lemma walnutsMicroTraj_rev (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (h : ℝ) (k : ℕ) (z : Vec d × Vec d) :
    momFlip (walnutsMicroTraj step h k (momFlip (walnutsMicroTraj step h k z))) = z :=
  step_iter_rev step hRev (h / (2 : ℝ) ^ k) (2 ^ k) z

private lemma walnutsMicroTraj_rev' (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (h : ℝ) (k : ℕ) (z : Vec d × Vec d) :
    walnutsMicroTraj step h k (momFlip (walnutsMicroTraj step h k z)) = momFlip z := by
  have := congrArg momFlip (walnutsMicroTraj_rev step hRev h k z)
  simpa [momFlip_invol] using this

private lemma walnutsSelectLevel_spec (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) :
    let k := walnutsSelectLevel step H tol h kMax z
    k ≤ kMax ∧
    (∀ j < k, tol < |H (walnutsMicroTraj step h j z) - H z|) ∧
    (k < kMax → |H (walnutsMicroTraj step h k z) - H z| ≤ tol) := by
  classical
  dsimp only [walnutsSelectLevel]
  let p : ℕ → Bool := fun j => decide (|H (walnutsMicroTraj step h j z) - H z| ≤ tol)
  change (match (List.range kMax).find? p with | some k => k | none => kMax) ≤ kMax ∧ _
  cases hf : (List.range kMax).find? p with
  | none =>
    refine ⟨le_rfl, fun j hj => ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
    have hmem : j ∈ List.range kMax := List.mem_range.mpr hj
    have hnot : ¬ (|H (walnutsMicroTraj step h j z) - H z| ≤ tol) := by
      simpa [p] using List.find?_eq_none.mp hf j hmem
    exact lt_of_not_ge hnot
  | some k =>
    obtain ⟨hpk, l₁, l₂, hrange, hl₁⟩ := List.find?_eq_some_iff_append.mp hf
    have hk_mem : k ∈ List.range kMax := by
      rw [hrange]
      simp
    have hk_lt : k < kMax := List.mem_range.mp hk_mem
    have hk_le : |H (walnutsMicroTraj step h k z) - H z| ≤ tol := by
      simpa [p] using hpk
    refine ⟨hk_lt.le, fun j hj => ?_, fun _ => hk_le⟩
    have hj_mem : j ∈ l₁ ++ k :: l₂ := by
      rw [← hrange]
      exact List.mem_range.mpr (lt_trans hj hk_lt)
    have hpw : (l₁ ++ k :: l₂).Pairwise (· < ·) := by
      rw [← hrange]
      exact List.pairwise_lt_range
    have hj_not_tail : j ∉ k :: l₂ := by
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem2
      · exact lt_irrefl _ hj
      · have hkl₂ : (k :: l₂).Pairwise (· < ·) := (List.pairwise_append.mp hpw).2.1
        have hkj : k < j := (List.pairwise_cons.mp hkl₂).1 j hmem2
        exact lt_asymm hj hkj
    have hj_l₁ : j ∈ l₁ := (List.mem_append.mp hj_mem).resolve_right hj_not_tail
    have hnot : ¬ (|H (walnutsMicroTraj step h j z) - H z| ≤ tol) := by
      simpa [p] using hl₁ j hj_l₁
    exact lt_of_not_ge hnot

private lemma walnutsSelectLevel_eq_iff (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z : Vec d × Vec d) (k : ℕ) :
    walnutsSelectLevel step H tol h kMax z = k ↔
      k ≤ kMax ∧
      (∀ j < k, tol < |H (walnutsMicroTraj step h j z) - H z|) ∧
      (k < kMax → |H (walnutsMicroTraj step h k z) - H z| ≤ tol) := by
  constructor
  · rintro rfl
    exact walnutsSelectLevel_spec step H tol h kMax z
  · rintro ⟨hk_le, hk_prev, hk_hit⟩
    obtain ⟨hs_le, hs_prev, hs_hit⟩ := walnutsSelectLevel_spec step H tol h kMax z
    set s := walnutsSelectLevel step H tol h kMax z
    rcases lt_trichotomy s k with hlt | heq | hgt
    · have hs_lt : s < kMax := lt_of_lt_of_le hlt hk_le
      exact absurd (hs_hit hs_lt) (not_le.mpr (hk_prev s hlt))
    · exact heq
    · have hk_lt : k < kMax := lt_of_lt_of_le hgt hs_le
      exact absurd (hk_hit hk_lt) (not_le.mpr (hs_prev k hgt))

private lemma walnutsStep_eq_some_iff (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z z' : Vec d × Vec d) (k : ℕ) :
    walnutsStep step H tol h kMax z = some (z', k) ↔
      walnutsSelectLevel step H tol h kMax z = k ∧
      walnutsMicroTraj step h k z = z' ∧
      ∀ j < k, tol < |H (walnutsMicroTraj step h j (momFlip z')) - H z'| := by
  classical
  dsimp only [walnutsStep]
  split_ifs with hback
  · constructor
    · intro heq
      injection heq with hpair
      injection hpair with hz'_eq hk_eq
      subst hk_eq
      subst hz'_eq
      exact ⟨rfl, rfl, hback⟩
    · rintro ⟨rfl, rfl, _⟩
      rfl
  · constructor
    · intro hno
      cases hno
    · rintro ⟨rfl, rfl, hback'⟩
      exact (hback hback').elim

/-- Target 18: Exact WALNUTS forward-backward involution at the identical dyadic level `k`. -/
theorem walnutsForwardBackwardInvolution : Cascade.walnutsForwardBackwardInvolution := by
  intro d step hRev H hHeven tol h kMax z z' k hstep
  obtain ⟨hk_eq, hz'_eq, hback⟩ := (walnutsStep_eq_some_iff step H tol h kMax z z' k).mp hstep
  subst hz'_eq
  obtain ⟨hk_le, hk_prev, hk_hit⟩ := (walnutsSelectLevel_eq_iff step H tol h kMax z k).mp hk_eq
  set z0' := walnutsMicroTraj step h k z
  set w := momFlip z0'
  have hHw : H w = H z0' := hHeven z0'
  have hrev_w : walnutsMicroTraj step h k w = momFlip z :=
    walnutsMicroTraj_rev' step hRev h k z
  rw [walnutsStep_eq_some_iff]
  refine ⟨?_, hrev_w, ?_⟩
  · rw [walnutsSelectLevel_eq_iff]
    refine ⟨hk_le, fun j hj => ?_, fun hlt => ?_⟩
    · rw [hHw]
      exact hback j hj
    · rw [hrev_w, hHeven z, hHw, abs_sub_comm]
      exact hk_hit hlt
  · intro j hj
    rw [momFlip_invol, hHeven z]
    exact hk_prev j hj

private lemma measurePreserving_momFlip :
    MeasurePreserving (momFlip : Vec d × Vec d → Vec d × Vec d)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have heq : (momFlip : Vec d × Vec d → Vec d × Vec d) = Prod.map id Neg.neg := by
    funext ⟨q, p⟩; rfl
  rw [heq, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma measurePreserving_iterate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} (hf : MeasurePreserving f μ μ) (n : ℕ) :
    MeasurePreserving (f^[n]) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih =>
    have hsucc : f^[n + 1] = f ∘ f^[n] := by
      funext x; exact Function.iterate_succ_apply' f n x
    rw [hsucc]
    exact hf.comp ih

private lemma measurePreserving_walnutsMicroTraj
    {step : ℝ → Vec d × Vec d → Vec d × Vec d}
    (hMP : ∀ r, MeasurePreserving (step r) volume volume) (h : ℝ) (k : ℕ) :
    MeasurePreserving (walnutsMicroTraj step h k)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) :=
  measurePreserving_iterate (hMP (h / (2 : ℝ) ^ k)) (2 ^ k)

/-- Target 19: Extending `momFlip ∘ walnutsStep` by `id` on rejected states yields a
Lebesgue-measure-preserving involution on `ℝ^d × ℝ^d`. -/
theorem walnutsVolumePreserving : Cascade.walnutsVolumePreserving := by
  classical
  intro d step _hMeas hMP hRev H hHMeas hHeven tol h kMax
  dsimp only
  set Ψ : Vec d × Vec d → Vec d × Vec d := fun z =>
    match walnutsStep step H tol h kMax z with
    | some (z', _) => momFlip z'
    | none => z
  let Φ : ℕ → Vec d × Vec d → Vec d × Vec d := walnutsMicroTraj step h
  let Ψk : ℕ → Vec d × Vec d → Vec d × Vec d := fun k => momFlip ∘ Φ k
  have hΦ_MP : ∀ k, MeasurePreserving (Φ k) volume volume :=
    fun k => measurePreserving_walnutsMicroTraj hMP h k
  have hΨk_MP : ∀ k, MeasurePreserving (Ψk k) volume volume :=
    fun k => measurePreserving_momFlip.comp (hΦ_MP k)
  have hΨ_invol : ∀ z, Ψ (Ψ z) = z := by
    intro z
    dsimp only [Ψ]
    cases hw : walnutsStep step H tol h kMax z with
    | none => simp [hw]
    | some p =>
      rcases p with ⟨z', k⟩
      have hback := walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax z z' k hw
      simp [hback, momFlip_invol]
  -- Partition ℝ^d × ℝ^d into the kMax + 1 accepted-level sets A_k and the rejected set R.
  let A : Fin (kMax + 1) → Set (Vec d × Vec d) := fun k =>
    {z | ∃ z', walnutsStep step H tol h kMax z = some (z', k.1)}
  let R : Set (Vec d × Vec d) :=
    {z | walnutsStep step H tol h kMax z = none}
  have hA_meas : ∀ k : Fin (kMax + 1), MeasurableSet (A k) := by
    intro k
    have hA_eq : A k =
        (⋂ j : Fin k.1, {z | tol < |H (Φ j.1 z) - H z|}) ∩
        (if k.1 < kMax then {z | |H (Φ k.1 z) - H z| ≤ tol} else Set.univ) ∩
        (⋂ j : Fin k.1, {z | tol < |H (Φ j.1 (momFlip (Φ k.1 z))) - H (Φ k.1 z)|}) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨z', hstep⟩
        obtain ⟨hk_eq, hz'_eq, hback⟩ := (walnutsStep_eq_some_iff step H tol h kMax z z' k.1).mp hstep
        subst hz'_eq
        obtain ⟨_, hk_prev, hk_hit⟩ :=
          (walnutsSelectLevel_eq_iff step H tol h kMax z k.1).mp hk_eq
        refine ⟨⟨fun j => hk_prev j.1 j.2, ?_⟩, fun j => hback j.1 j.2⟩
        split_ifs with hlt
        · exact hk_hit hlt
        · trivial
      · rintro ⟨⟨hprev, hhit⟩, hback⟩
        have hsel : walnutsSelectLevel step H tol h kMax z = k.1 := by
          rw [walnutsSelectLevel_eq_iff]
          refine ⟨Nat.lt_succ_iff.mp k.2, fun j hj => hprev ⟨j, hj⟩, fun hlt => ?_⟩
          simpa [hlt] using hhit
        refine ⟨Φ k.1 z, ?_⟩
        rw [walnutsStep_eq_some_iff]
        exact ⟨hsel, rfl, fun j hj => hback ⟨j, hj⟩⟩
    rw [hA_eq]
    have hdiff_meas : ∀ j : ℕ, Measurable fun z : Vec d × Vec d => |H (Φ j z) - H z| :=
      fun j => ((hHMeas.comp (hΦ_MP j).measurable).sub hHMeas).abs
    have hback_meas : ∀ j : ℕ, Measurable fun z : Vec d × Vec d =>
        |H (Φ j (momFlip (Φ k.1 z))) - H (Φ k.1 z)| :=
      fun j =>
        ((hHMeas.comp ((hΦ_MP j).measurable.comp (hΨk_MP k.1).measurable)).sub
          (hHMeas.comp (hΦ_MP k.1).measurable)).abs
    refine ((MeasurableSet.iInter fun j : Fin k.1 =>
        measurableSet_Ioi.preimage (hdiff_meas j.1)).inter ?_).inter
      (MeasurableSet.iInter fun j : Fin k.1 =>
        measurableSet_Ioi.preimage (hback_meas j.1))
    split_ifs
    · exact measurableSet_Iic.preimage (hdiff_meas k.1)
    · exact MeasurableSet.univ
  have hcover : (⋃ k : Fin (kMax + 1), A k) ∪ R = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    cases hw : walnutsStep step H tol h kMax z with
    | none => exact Or.inr hw
    | some p =>
      rcases p with ⟨z', k⟩
      obtain ⟨hk_eq, _, _⟩ := (walnutsStep_eq_some_iff step H tol h kMax z z' k).mp hw
      have hk_le : k ≤ kMax := by
        rw [← hk_eq]
        exact (walnutsSelectLevel_spec step H tol h kMax z).1
      exact Or.inl ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, z', hw⟩
  have hA_disj : Pairwise fun k₁ k₂ : Fin (kMax + 1) => Disjoint (A k₁) (A k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
    rw [h₁] at h₂
    injection h₂ with hpair
    injection hpair with _ hk
    exact hne (Fin.ext hk)
  have hAR_disj : Disjoint (⋃ k : Fin (kMax + 1), A k) R := by
    rw [Set.disjoint_left]
    rintro z hz hR
    rcases Set.mem_iUnion.mp hz with ⟨k, z', hstep⟩
    change walnutsStep step H tol h kMax z = none at hR
    rw [hstep] at hR
    cases hR
  have hR_meas : MeasurableSet R := by
    have hR_eq : R = (⋃ k : Fin (kMax + 1), A k)ᶜ := by
      ext z
      constructor
      · intro hR hU
        exact Set.disjoint_left.mp hAR_disj hU hR
      · intro hnotU
        have hz : z ∈ (⋃ k : Fin (kMax + 1), A k) ∪ R := by rw [hcover]; trivial
        exact hz.resolve_left hnotU
    rw [hR_eq]
    exact (MeasurableSet.iUnion hA_meas).compl
  have hΨ_on_A : ∀ (k : Fin (kMax + 1)) (z : Vec d × Vec d), z ∈ A k → Ψ z = Ψk k.1 z := by
    rintro k z ⟨z', hstep⟩
    obtain ⟨_, hz'_eq, _⟩ := (walnutsStep_eq_some_iff step H tol h kMax z z' k.1).mp hstep
    simp only [Ψ, hstep, ← hz'_eq, Ψk, Function.comp_apply, Φ]
  have hΨ_on_R : ∀ z : Vec d × Vec d, z ∈ R → Ψ z = z := by
    intro z hR
    change walnutsStep step H tol h kMax z = none at hR
    simp only [Ψ, hR]
  have hpre_A : ∀ (s : Set (Vec d × Vec d)) (k : Fin (kMax + 1)),
      (Ψ ⁻¹' s) ∩ A k = (Ψk k.1) ⁻¹' (s ∩ A k) := by
    intro s k
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hzs, hzA⟩
      have hEq := hΨ_on_A k z hzA
      rw [← hEq]
      refine ⟨hzs, ?_⟩
      rcases hzA with ⟨z', hstep⟩
      have hback := walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax z z' k.1 hstep
      exact ⟨momFlip z, by simpa [Ψ, hstep] using hback⟩
    · rintro ⟨hws, hwA⟩
      rcases hwA with ⟨w', hstep_w⟩
      obtain ⟨_, hw'_eq, _⟩ :=
        (walnutsStep_eq_some_iff step H tol h kMax (Ψk k.1 z) w' k.1).mp hstep_w
      have hw'_mom : w' = momFlip z := by
        rw [← hw'_eq]
        exact walnutsMicroTraj_rev' step hRev h k.1 z
      have hback := walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax
        (Ψk k.1 z) w' k.1 hstep_w
      rw [hw'_mom, momFlip_invol] at hback
      have hzA : z ∈ A k := ⟨momFlip (Ψk k.1 z), hback⟩
      have hEq := hΨ_on_A k z hzA
      exact ⟨hEq.symm ▸ hws, hzA⟩
  have hpre_R : ∀ s : Set (Vec d × Vec d), (Ψ ⁻¹' s) ∩ R = s ∩ R := by
    intro s
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hs, hR⟩ => ⟨hΨ_on_R z hR ▸ hs, hR⟩, fun ⟨hs, hR⟩ => ⟨(hΨ_on_R z hR).symm ▸ hs, hR⟩⟩
  have hsplit : ∀ s : Set (Vec d × Vec d),
      s = (⋃ k : Fin (kMax + 1), s ∩ A k) ∪ (s ∩ R) := by
    intro s
    rw [← Set.inter_iUnion, ← Set.inter_union_distrib_left, hcover, Set.inter_univ]
  have hΨ_meas : Measurable Ψ := by
    intro s hs
    rw [hsplit (Ψ ⁻¹' s)]
    refine (MeasurableSet.iUnion fun k => ?_).union ?_
    · rw [hpre_A s k]
      exact (hΨk_MP k.1).measurable (hs.inter (hA_meas k))
    · rw [hpre_R s]
      exact hs.inter hR_meas
  refine ⟨hΨ_invol, hΨ_meas, ?_⟩
  ext s hs
  change (Measure.map Ψ volume) s = volume s
  rw [Measure.map_apply hΨ_meas hs]
  have hmeas_union : ∀ t : Set (Vec d × Vec d), MeasurableSet t →
      volume t = (∑ k : Fin (kMax + 1), volume (t ∩ A k)) + volume (t ∩ R) := by
    intro t ht
    conv_lhs => rw [hsplit t]
    have hdisj_t : Disjoint (⋃ k : Fin (kMax + 1), t ∩ A k) (t ∩ R) := by
      rw [← Set.inter_iUnion]
      exact hAR_disj.mono Set.inter_subset_right Set.inter_subset_right
    have hdisj_k : Pairwise fun k₁ k₂ : Fin (kMax + 1) => Disjoint (t ∩ A k₁) (t ∩ A k₂) :=
      fun k₁ k₂ hne => (hA_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    rw [measure_union hdisj_t (ht.inter hR_meas),
        measure_iUnion hdisj_k (fun k => ht.inter (hA_meas k)),
        tsum_fintype]
  rw [hmeas_union (Ψ ⁻¹' s) (hΨ_meas hs), hmeas_union s hs, hpre_R s]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpre_A s k, (hΨk_MP k.1).measure_preimage (hs.inter (hA_meas k)).nullMeasurableSet]

private lemma mhAlpha_mul_self_local {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    mhAlpha a b * a = min a b := by
  unfold mhAlpha
  by_cases ha0 : a = 0
  · subst ha0; simp
  · simp only [ha0, ↓reduceIte]
    have hdiv : (b / a) * a = b := ENNReal.div_mul_cancel ha0 ha
    by_cases hle : a ≤ b
    · have h1 : 1 ≤ b / a := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl ha), one_mul]
        exact hle
      rw [min_eq_left h1, one_mul, min_eq_left hle]
    · have hlt : b ≤ a := le_of_not_ge hle
      have h2 : b / a ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl ha), one_mul]
        exact hlt
      rw [min_eq_right h2, hdiv, min_eq_right hlt]

private lemma one_sub_mhAlpha_mul_self_local {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (1 - mhAlpha a b) * a = a - min a b := by
  rw [ENNReal.sub_mul (fun _ _ => ha), one_mul, mhAlpha_mul_self_local ha]

private lemma measurable_mhAlpha_local :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => mhAlpha p.1 p.2 := by
  unfold mhAlpha
  have hset : MeasurableSet {p : ℝ≥0∞ × ℝ≥0∞ | p.1 = 0} :=
    (measurableSet_singleton 0).preimage measurable_fst
  exact Measurable.ite hset measurable_const
    (measurable_const.min (measurable_snd.div measurable_fst))

/-- Target 20: WALNUTS-proposal Metropolis-Hastings leaves the canonical Boltzmann measure
`exp(-H(q, p)) dq dp` strictly invariant. -/
theorem walnutsMhInvariant : Cascade.walnutsMhInvariant := by
  intro d step hMeas hMP hRev H hHMeas hHeven tol h kMax f hf
  let Ψ : Vec d × Vec d → Vec d × Vec d := fun z =>
    match walnutsStep step H tol h kMax z with
    | some (z', _) => momFlip z'
    | none => z
  have hΨ_all : (∀ z, Ψ (Ψ z) = z) ∧ MeasurePreserving Ψ volume volume :=
    walnutsVolumePreserving step hMeas hMP hRev H hHMeas hHeven tol h kMax
  obtain ⟨hΨ_invol, hΨ_MP⟩ := hΨ_all
  let w : Vec d × Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-H z))
  have hw_meas : Measurable w := hHMeas.neg.exp.ennreal_ofReal
  have hΨ_meas : Measurable Ψ := hΨ_MP.measurable
  have hexpect_eq : ∀ z,
      walnutsMhExpect step H tol h kMax f z =
        mhAlpha (w z) (w (Ψ z)) * f (Ψ z) + (1 - mhAlpha (w z) (w (Ψ z))) * f z := by
    intro z
    unfold walnutsMhExpect
    dsimp only [Ψ]
    cases hw : walnutsStep step H tol h kMax z with
    | none =>
      have hw0 : w z ≠ 0 := by
        simp only [w, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.exp_pos _
      have hα1 : mhAlpha (w z) (w z) = 1 := by
        unfold mhAlpha
        simp [hw0, ENNReal.div_self hw0 ENNReal.ofReal_ne_top]
      simp [hα1]
    | some p =>
      rcases p with ⟨z', k⟩
      simp only [w, hHeven z']
  have hα_meas : Measurable fun z => mhAlpha (w z) (w (Ψ z)) :=
    measurable_mhAlpha_local.comp (hw_meas.prodMk (hw_meas.comp hΨ_meas))
  have hT_meas : Measurable (walnutsMhExpect step H tol h kMax f) := by
    have hfun : walnutsMhExpect step H tol h kMax f =
        fun z => mhAlpha (w z) (w (Ψ z)) * f (Ψ z) + (1 - mhAlpha (w z) (w (Ψ z))) * f z :=
      funext hexpect_eq
    rw [hfun]
    exact (hα_meas.mul (hf.comp hΨ_meas)).add ((measurable_const.sub hα_meas).mul hf)
  rw [lintegral_withDensity_eq_lintegral_mul volume hw_meas hT_meas,
      lintegral_withDensity_eq_lintegral_mul volume hw_meas hf]
  have hsplit : ∀ z,
      w z * walnutsMhExpect step H tol h kMax f z =
        min (w z) (w (Ψ z)) * f (Ψ z) + (w z - min (w z) (w (Ψ z))) * f z := by
    intro z
    rw [hexpect_eq z, mul_add, ← mul_assoc, mul_comm (w z) (mhAlpha _ _),
        mhAlpha_mul_self_local ENNReal.ofReal_ne_top,
        ← mul_assoc, mul_comm (w z) (1 - mhAlpha _ _),
        one_sub_mhAlpha_mul_self_local ENNReal.ofReal_ne_top]
  simp only [Pi.mul_apply]
  simp_rw [hsplit]
  have hm_acc : Measurable fun z => min (w z) (w (Ψ z)) * f (Ψ z) :=
    (hw_meas.min (hw_meas.comp hΨ_meas)).mul (hf.comp hΨ_meas)
  have hm_acc_self : Measurable fun z => min (w z) (w (Ψ z)) * f z :=
    (hw_meas.min (hw_meas.comp hΨ_meas)).mul hf
  rw [lintegral_add_left hm_acc]
  have hacc_eq :
      ∫⁻ z, min (w z) (w (Ψ z)) * f (Ψ z) ∂volume =
        ∫⁻ z, min (w z) (w (Ψ z)) * f z ∂volume := by
    have hcov : ∫⁻ z, (fun x => min (w x) (w (Ψ x)) * f x) (Ψ z) ∂volume =
        ∫⁻ z, min (w z) (w (Ψ z)) * f z ∂volume := by
      rw [← lintegral_map hm_acc_self hΨ_meas, hΨ_MP.map_eq]
    rw [← hcov]
    congr 1
    funext z
    dsimp only
    rw [hΨ_invol z, min_comm]
  rw [hacc_eq, ← lintegral_add_left hm_acc_self]
  congr 1
  funext z
  rw [← add_mul, add_tsub_cancel_of_le (min_le_left _ _)]

end WalnutsSection

end Cascade.Walnuts
