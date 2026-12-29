import NumenomicsPPL.DenseGpDensity
import Cascade.Transforms.TakahashiSelectedInverse

/-! # Dense GP directional derivatives -/

noncomputable section

open Matrix Filter Topology
open Cascade.Transforms.TakahashiSelectedInverse

namespace NumenomicsPPL.DenseGp

variable {n d : ℕ} {t : ℝ} {C : ℝ → Mat n} {D : Mat n}
  {r : ℝ → Vec n} {dr : Vec n}

private lemma dot_deriv {x y : ℝ → Vec n} {dx dy : Vec n}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (dy i) t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (dx ⬝ᵥ y t + x t ⬝ᵥ dy) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hx i).mul (hy i)

/-- Cramer's rule establishes differentiability only. The derivative below
is expressed in solves, without differentiating a particular factorization. -/
private lemma solve_diff (h : (C t).PosDef)
    (hC : ∀ i j, HasDerivAt (fun s => C s i j) (D i j) t)
    (hr : ∀ i, HasDerivAt (fun s => r s i) (dr i) t) (i : Fin n) :
    DifferentiableAt ℝ (fun s => ((C s)⁻¹ *ᵥ r s) i) t := by
  let A (s : ℝ) := (C s).updateCol i (r s)
  have ha : ∀ j k, HasDerivAt (fun s => A s j k) (D.updateCol i dr j k) t := by
    intro j k
    by_cases hk : k = i
    · simpa [A, updateCol_apply, hk] using hr j
    · simpa [A, updateCol_apply, hk] using hC j k
  have hd := hasDerivAt_det_eq_trace_adjugate A _ t ha
  have hc := hasDerivAt_det_eq_trace_adjugate C _ t hC
  have he (s : ℝ) : ((C s)⁻¹ *ᵥ r s) i = (C s).det⁻¹ * (A s).det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← cramer_eq_adjugate_mulVec, cramer_apply]
  simp_rw [he]
  exact (hc.differentiableAt.inv h.det_pos.ne').mul hd.differentiableAt

private lemma quadratic_deriv (h : (C t).PosDef)
    (hC : ∀ i j, HasDerivAt (fun s => C s i j) (D i j) t)
    (hr : ∀ i, HasDerivAt (fun s => r s i) (dr i) t) :
    let a := (C t)⁻¹ *ᵥ r t
    HasDerivAt (fun s => r s ⬝ᵥ (C s)⁻¹ *ᵥ r s) (2 * (dr ⬝ᵥ a) - a ⬝ᵥ D *ᵥ a) t := by
  let x (s : ℝ) := (C s)⁻¹ *ᵥ r s
  let dx (i : Fin n) := deriv (fun s => x s i) t
  have hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t :=
    fun i => (solve_diff h hC hr i).hasDerivAt
  have hn := (hasDerivAt_det_eq_trace_adjugate C D t hC).continuousAt.eventually_ne h.det_pos.ne'
  have he (s : ℝ) (hs : (C s).det ≠ 0) : C s *ᵥ x s = r s := by
    rw [show x s = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),
      one_mulVec]
  have hd : D *ᵥ x t + C t *ᵥ dx = dr := by
    funext i
    have hu : HasDerivAt (fun s => C s i ⬝ᵥ x s) (dr i) t := by
      refine (hr i).congr_of_eventuallyEq ?_
      filter_upwards [hn] with s hs
      exact congrFun (he s hs) i
    exact (dot_deriv (x := fun s => C s i) (dx := D i) (hC i) hx).unique hu
  have hb : r t ⬝ᵥ dx = x t ⬝ᵥ dr - x t ⬝ᵥ D *ᵥ x t := by
    rw [← hd, dotProduct_add, add_sub_cancel_left, symm_dot h, he t h.det_pos.ne',
      dotProduct_comm]
  apply (dot_deriv hr hx).congr_deriv
  rw [hb, dotProduct_comm (x t) dr]
  dsimp only [x]
  ring

/-- Exact differential of the log evidence, including the residual tangent.
For fixed observations dr = -dm. -/
theorem logPdf_deriv (h : (C t).PosDef)
    (hC : ∀ i j, HasDerivAt (fun s => C s i j) (D i j) t)
    (hr : ∀ i, HasDerivAt (fun s => r s i) (dr i) t) :
    let a := (C t)⁻¹ *ᵥ r t
    HasDerivAt (fun s => logPdf (C s) (r s))
      ((a ⬝ᵥ D *ᵥ a - trace ((C t)⁻¹ * D)) / 2 - dr ⬝ᵥ a) t := by
  have hl := (hasDerivAt_det_eq_trace_adjugate C D t hC).log h.det_pos.ne'
  have ht : trace ((C t).adjugate * D) / (C t).det = trace ((C t)⁻¹ * D) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, trace_smul, smul_eq_mul,
      div_eq_inv_mul]
  rw [ht] at hl
  unfold logPdf
  refine (((hl.div_const 2).const_sub _).sub ((quadratic_deriv h hC hr).div_const 2)).congr_deriv ?_
  ring

/-- Tangent of K + σ² I. The fixed additive jitter contributes zero. -/
def tangent (X : Fin n → Vec d) (α ℓ σ dα dℓ dσ : ℝ) : Mat n :=
  of fun i j =>
    (2 * α * dα + α ^ 2 * distSq (X i) (X j) / ℓ ^ 3 * dℓ) * rbf X ℓ i j +
    2 * σ * dσ * (1 : Mat n) i j

private lemma rbf_deriv (X : Fin n → Vec d) {ℓ : ℝ → ℝ} {dℓ : ℝ}
    (hl : HasDerivAt ℓ dℓ t) (hp : 0 < ℓ t) (i j : Fin n) :
    HasDerivAt (fun s => rbf X (ℓ s) i j)
      (rbf X (ℓ t) i j * (distSq (X i) (X j) / ℓ t ^ 3 * dℓ)) t := by
  let a := distSq (X i) (X j)
  have he : HasDerivAt (fun s => -a / (2 * ℓ s ^ 2)) (a / ℓ t ^ 3 * dℓ) t := by
    refine ((hasDerivAt_const t (-a)).div ((hl.pow 2).const_mul 2)
      (by change 2 * ℓ t ^ 2 ≠ 0; positivity)).congr_deriv ?_
    dsimp
    field_simp
    ring
  exact he.exp

/-- All four planner adjoints as a single directional derivative. -/
theorem marginal_deriv (X : Fin n → Vec d) (y : Vec n) {jitter : ℝ} (hj : 0 < jitter)
    {α ℓ σ : ℝ → ℝ} {dα dℓ dσ : ℝ} {m : ℝ → Vec n} {dm : Vec n}
    (ha : HasDerivAt α dα t) (hl : HasDerivAt ℓ dℓ t) (hs : HasDerivAt σ dσ t)
    (hm : ∀ i, HasDerivAt (fun s => m s i) (dm i) t) (hp : 0 < ℓ t) :
    let A := fun s => prior X (α s) (ℓ s) jitter + σ s ^ 2 • (1 : Mat n)
    let a := (A t)⁻¹ *ᵥ (y - m t)
    let B := tangent X (α t) (ℓ t) (σ t) dα dℓ dσ
    HasDerivAt (fun s => logPdf (A s) (y - m s))
      ((a ⬝ᵥ B *ᵥ a - trace ((A t)⁻¹ * B)) / 2 + dm ⬝ᵥ a) t := by
  intro A a B
  have hA : (A t).PosDef :=
    (prior_posDef X _ _ hj).add_posSemidef (PosSemidef.one.smul (sq_nonneg _))
  have hd (i j : Fin n) : HasDerivAt (fun s => A s i j) (B i j) t := by
    simp only [A, prior, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, tangent, of_apply]
    refine ((((ha.pow 2).mul (rbf_deriv X hl hp i j)).add_const _).add
      ((hs.pow 2).mul_const _)).congr_deriv ?_
    dsimp
    ring
  have hr (i : Fin n) : HasDerivAt (fun s => (y - m s) i) ((-dm) i) t :=
    (hm i).const_sub (y i)
  simpa only [a, neg_dotProduct, sub_neg_eq_add] using
    logPdf_deriv (r := fun s => y - m s) (dr := -dm) hA hd hr

end NumenomicsPPL.DenseGp
