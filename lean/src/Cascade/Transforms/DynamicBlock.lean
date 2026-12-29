import Cascade.Transforms.SchurCollapseV06
import Cascade.Transforms.TakahashiSelectedInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Dynamic Gaussian elimination along a differentiable parameter path. -/

noncomputable section
namespace Cascade.Transforms.DynamicBlock
open Matrix Filter SchurCollapseV06 TakahashiSelectedInverse
open scoped Matrix.Norms.Elementwise Topology

variable {n : ℕ}

theorem scaledDesign_precision {r : Type*} [Fintype r] (A : Matrix r (Fin n) ℝ) :
    (1 + Aᵀ * A).PosDef := by
  apply PosDef.one.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

theorem groupedDesign_precision {ι : Type*} [Fintype ι] {r : ι → Type*}
    [∀ g, Fintype (r g)] (P : Matrix (Fin n) (Fin n) ℝ)
    (A : ∀ g, Matrix (r g) (Fin n) ℝ) (G : ∀ g, Matrix (r g) (r g) ℝ)
    (hp : P.PosDef) (hg : ∀ g, (G g).PosSemidef) :
    (P + ∑ g, (A g)ᵀ * G g * A g).PosDef := by
  apply hp.add_posSemidef
  refine posSemidef_sum _ fun g _ => ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hg g).conjTranspose_mul_mul_same (A g)

variable (base : ℝ → ℝ) (b : ℝ → Fin n → ℝ) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ)

def logMarginal (x : ℝ) : ℝ :=
  base x + (b x ⬝ᵥ ((Q x)⁻¹ *ᵥ b x) - Real.log (Q x).det) / 2

/-- Differentiate the solve via cofactors. No derivative of the factorization is assumed. -/
private theorem solve_diff (t : ℝ) (hp : (Q t).PosDef)
    (hb : DifferentiableAt ℝ b t) (hQ : DifferentiableAt ℝ Q t) (i : Fin n) :
    DifferentiableAt ℝ (fun x => ((Q x)⁻¹ *ᵥ b x) i) t := by
  have detDiff (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (hm : ∀ j k, DifferentiableAt ℝ (fun x => M x j k) t) :
      DifferentiableAt ℝ (fun x => (M x).det) t :=
    (hasDerivAt_det_eq_trace_adjugate M (of fun j k => deriv (fun x => M x j k) t) t
      fun j k => (hm j k).hasDerivAt).differentiableAt
  have hd : ∀ j k, DifferentiableAt ℝ (fun x => Q x j k) t :=
    fun j k => differentiableAt_pi.mp (differentiableAt_pi.mp hQ j) k
  unfold mulVec dotProduct
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul ?_ (differentiableAt_pi.mp hb j)
  change DifferentiableAt ℝ (fun x => (Q x)⁻¹ i j) t
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((detDiff Q hd).inv hp.det_pos.ne').mul
    (detDiff (fun x => (Q x).updateRow j (Pi.single i 1)) ?_)
  intro k l
  by_cases h : k = j
  · simp only [updateRow_apply, ite_eq_left h]
    exact differentiableAt_const _
  · simpa only [updateRow_apply, ite_eq_right h] using hd k l

/-- Differentiate the Gaussian marginal using the full trace. For a symmetric
precision derivative, `TakahashiSelectedInverse.trace_mul_eq_sum_support` rewrites
this trace as a sum over any set containing every nonzero derivative entry. -/
theorem dynamicBlock_logMarginal_deriv (t : ℝ) (hp : (Q t).PosDef)
    (hf : DifferentiableAt ℝ base t) (hb : DifferentiableAt ℝ b t)
    (hQ : DifferentiableAt ℝ Q t) (hs : (deriv Q t)ᵀ = deriv Q t) :
    let m := (Q t)⁻¹ *ᵥ b t
    deriv (logMarginal base b Q) t = deriv base t + deriv b t ⬝ᵥ m -
      (m ⬝ᵥ (deriv Q t *ᵥ m) + trace ((Q t)⁻¹ * deriv Q t)) / 2 := by
  let w := fun x => (Q x)⁻¹ *ᵥ b x
  have hd : ∀ i j, HasDerivAt (fun x => Q x i j) (deriv Q t i j) t :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hQ.hasDerivAt i) j
  have he (x : ℝ) (hx : (Q x).det ≠ 0) : Q x *ᵥ w x = b x := by
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx), one_mulVec]
  have hsym : (Q t)ᵀ = Q t := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hp.isHermitian
  have henv := (schur_envelope_theorem base b Q w _ _ _
    (fun i => deriv (fun x => w x i) t) t hsym (sub_eq_zero.mpr (he t hp.det_pos.ne').symm)
    hf.hasDerivAt (hasDerivAt_pi.mp hb.hasDerivAt) hd
    (fun i => (solve_diff b Q t hp hb hQ i).hasDerivAt)).1
  have supp : ∀ i j, deriv Q t i j ≠ 0 → (i, j) ∈ Finset.univ := fun _ _ _ => Finset.mem_univ _
  have hlog := neg_half_logDet_hasDerivAt_support Q _ t hp.det_pos hs _ supp hd
  rw [← trace_mul_eq_sum_support _ _ hs _ supp] at hlog
  have hdet := hasDerivAt_det_eq_trace_adjugate Q _ t hd
  have hlocal : logMarginal base b Q =ᶠ[𝓝 t]
      fun x => quadCondAt base b Q x (w x) + -(1 / 2 : ℝ) * Real.log (Q x).det := by
    filter_upwards [hdet.continuousAt.eventually_ne hp.det_pos.ne'] with x hx
    rw [quadCondAt, he x hx, dotProduct_comm (w x)]
    unfold logMarginal w
    ring
  dsimp only
  rw [((henv.add hlog).congr_of_eventuallyEq hlocal).deriv]
  unfold w
  ring

end Cascade.Transforms.DynamicBlock
