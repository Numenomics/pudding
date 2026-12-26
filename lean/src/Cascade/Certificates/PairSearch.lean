import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic

/-!
# Search over a pair of points instead of a point

For `f = -log p`, a point `x` and an offset `h`, pair search minimises

`F(x) = (f(x + h) + f(x - h)) / 2`.

## What is proven

1. On a centred funnel `f(e, c) = n e + exp(-2e) |c|² / 2` with `n > 0`, `F` is
   bounded below by an explicit constant if the offset moves `c`, and only then.
   `f` itself is not bounded below. The bound extends to several groups with
   affine log-scales and effects, plus a term that is bounded below.
2. On a quadratic with Hessian `P`, `F` is `f` plus the constant `⟨h, P h⟩ / 2`,
   so both have the same minimisers.
3. `F` does not change if `x` and `h` move with an affine map.
4. For `h ~ N(0, S)`, the mean of `-F(x)` plus the entropy of `N(x, S)` is at
   most the log evidence.
5. If a hop is kept only if a **fixed** objective falls, that objective never
   rises along a lane, and the end is the best point tried.

## Conditions that matter for the code

* **Compare values of one objective only.** Each offset gives its own objective.
  If the offset is redrawn between two searches, the stored value of the old
  point and the new value of the new point are not comparable: on a quadratic the
  worse point may win (`redrawn_offset_keeps_worse_point`). Computing both values
  at the newest offset makes one step valid, but a lane may still run in a circle
  (`redrawn_offset_can_cycle`). One offset kept for all comparisons of a lane, or
  the mean over a fixed set of offsets, satisfies part 5. The searches between
  the comparisons may use any offsets.
* Part 1 needs an offset that moves the effects of every group. A normal draw
  does so almost surely; this is not proven here. The bound needs a rest term
  that is bounded below. A density with another spike, such as an emission scale
  going to zero, is not covered.
* The lower bound depends on the offset, so it does not make values at different
  offsets comparable either.
* Part 4 is on the mean over `h`. One pair bounds nothing: it fails where both
  points lie in a singular set.
* `F` is no mass. It may order starts, but a high value is no reason to drop a
  basin. Pair search still has wrong local minima.
* Part 3 is on the objective. L-BFGS itself is not affine equivariant.
-/

namespace Cascade.Certificates.PairSearch

open scoped BigOperators Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Finset

/-- Mean of `f` over the pair `x + h`, `x - h`. -/
noncomputable def pairObjective {X : Type*} [AddCommGroup X] (f : X → ℝ) (h x : X) : ℝ :=
  (f (x + h) + f (x - h)) / 2

/-! ## 1. The pair closes a funnel -/

section Funnel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Centred funnel with log-scale `e` and effects `c`. -/
noncomputable def funnel (n : ℝ) (z : ℝ × E) : ℝ :=
  n * z.1 + Real.exp (-2 * z.1) * ‖z.2‖ ^ 2 / 2

/-- Lower bound of the pair objective for an offset that moves the log-scale by
`k` and the effects by `a`. -/
noncomputable def funnelFloor (n k : ℝ) (a : E) : ℝ :=
  n / 2 * (1 + Real.log (Real.exp (-2 * |k|) * ‖a‖ ^ 2 / n))

omit [InnerProductSpace ℝ E] in
/-- A funnel is not bounded below, already on the line `c = 0`. -/
theorem funnel_not_bddBelow {n : ℝ} (hn : 0 < n) :
    ¬ BddBelow (Set.range fun e : ℝ => funnel n (e, (0 : E))) := by
  rintro ⟨B, hB⟩
  have h := hB ⟨(B - 1) / n, rfl⟩
  simp only [funnel, norm_zero] at h
  rw [mul_div_cancel₀ _ hn.ne'] at h
  norm_num at h

/-- Before the log-scale is minimised out, the pair pays `exp(-2|k|) |a|²` like a
squared effect that cannot vanish. -/
theorem le_pair_funnel (n k e : ℝ) (a c : E) :
    n * e + Real.exp (-2 * |k|) * ‖a‖ ^ 2 * Real.exp (-2 * e) / 2 ≤
      pairObjective (funnel n) (k, a) (e, c) := by
  have hpar := parallelogram_law_with_norm ℝ c a
  have h1 : Real.exp (-2 * e) * Real.exp (-2 * |k|) ≤ Real.exp (-2 * (e + k)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self k])
  have h2 : Real.exp (-2 * e) * Real.exp (-2 * |k|) ≤ Real.exp (-2 * (e - k)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le k])
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖c + a‖)
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖c - a‖)
  have h5 : 0 ≤ Real.exp (-2 * e) * Real.exp (-2 * |k|) * ‖c‖ ^ 2 := by positivity
  have h6 : Real.exp (-2 * e) * Real.exp (-2 * |k|) * ‖c + a‖ ^ 2 +
      Real.exp (-2 * e) * Real.exp (-2 * |k|) * ‖c - a‖ ^ 2 =
      2 * (Real.exp (-2 * e) * Real.exp (-2 * |k|) * ‖c‖ ^ 2) +
      2 * (Real.exp (-2 * |k|) * ‖a‖ ^ 2 * Real.exp (-2 * e)) := by
    linear_combination (Real.exp (-2 * e) * Real.exp (-2 * |k|)) * hpar
  simp only [pairObjective, funnel, Prod.mk_add_mk, Prod.mk_sub_mk]
  linarith

/-- P1: the pair objective of a funnel is at least `funnelFloor` everywhere. -/
theorem funnelFloor_le_pair {n : ℝ} (hn : 0 < n) (k : ℝ) {a : E} (ha : a ≠ 0)
    (z : ℝ × E) : funnelFloor n k a ≤ pairObjective (funnel n) (k, a) z := by
  obtain ⟨e, c⟩ := z
  refine le_trans ?_ (le_pair_funnel n k e a c)
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set A := Real.exp (-2 * |k|) * ‖a‖ ^ 2 with hA
  have hApos : 0 < A := by positivity
  have hlog : Real.log (A / n) + -2 * e ≤ A / n * Real.exp (-2 * e) - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := A / n * Real.exp (-2 * e)) (by positivity)
    rwa [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
  have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ n / 2)
  have hcancel : n / 2 * (A / n * Real.exp (-2 * e) - 1) =
      A * Real.exp (-2 * e) / 2 - n / 2 := by
    field_simp
  rw [hcancel] at h
  unfold funnelFloor
  linarith

omit [InnerProductSpace ℝ E] in
/-- If the offset leaves the log-scale alone, the bound is attained at `c = 0`
and scale `|a| / √n`. The search stops there. -/
theorem pair_funnel_attained {n : ℝ} (hn : 0 < n) {a : E} (ha : a ≠ 0) :
    pairObjective (funnel n) (0, a) (Real.log (‖a‖ ^ 2 / n) / 2, 0) = funnelFloor n 0 a := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hexp : Real.exp (-2 * (Real.log (‖a‖ ^ 2 / n) / 2)) = n / ‖a‖ ^ 2 := by
    rw [show -2 * (Real.log (‖a‖ ^ 2 / n) / 2) = -Real.log (‖a‖ ^ 2 / n) by ring, Real.exp_neg,
      Real.exp_log (by positivity), inv_div]
  simp only [pairObjective, funnel, funnelFloor, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero,
    sub_zero, zero_add, zero_sub, norm_neg, hexp, abs_zero, mul_zero, Real.exp_zero, one_mul]
  field_simp
  ring

/-- The pair closes the funnel exactly if the offset moves the effects. -/
theorem pair_funnel_bddBelow_iff {n : ℝ} (hn : 0 < n) (k : ℝ) (a : E) :
    BddBelow (Set.range (pairObjective (funnel n) (k, a))) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨B, hB⟩ rfl
    have h := hB ⟨((B - 1) / n, 0), rfl⟩
    simp only [pairObjective, funnel, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero,
      norm_zero] at h
    have h2 : n * ((B - 1) / n) = B - 1 := mul_div_cancel₀ _ hn.ne'
    linarith
  · intro ha
    refine ⟨funnelFloor n k a, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact funnelFloor_le_pair hn k ha z

theorem affine_add {X V : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
    (φ : X →ᵃ[ℝ] V) (x h : X) : φ (x + h) = φ x + φ.linear h := by
  have := φ.map_vadd x h
  rw [vadd_eq_add, vadd_eq_add] at this
  rw [add_comm x h, this, add_comm]

theorem affine_sub {X V : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
    (φ : X →ᵃ[ℝ] V) (x h : X) : φ (x - h) = φ x - φ.linear h := by
  rw [sub_eq_add_neg, affine_add, map_neg, ← sub_eq_add_neg]

/-- Several groups whose log-scales and effects are affine in the search
coordinates, plus a rest term bounded below: the pair objective is bounded below
if the offset moves the effects of every group. -/
theorem pair_funnels_ge {X G : Type*} [AddCommGroup X] [Module ℝ X] [Fintype G]
    {E : G → Type*} [∀ g, NormedAddCommGroup (E g)] [∀ g, InnerProductSpace ℝ (E g)]
    (n : G → ℝ) (hn : ∀ g, 0 < n g) (e : G → X →ᵃ[ℝ] ℝ) (c : (g : G) → X →ᵃ[ℝ] E g)
    (r : X → ℝ) (B : ℝ) (hr : ∀ x, B ≤ r x) (h : X) (hh : ∀ g, (c g).linear h ≠ 0) (x : X) :
    ∑ g, funnelFloor (n g) ((e g).linear h) ((c g).linear h) + B ≤
      pairObjective (fun y => ∑ g, funnel (n g) (e g y, c g y) + r y) h x := by
  have hsum : ∑ g, funnelFloor (n g) ((e g).linear h) ((c g).linear h) ≤
      ∑ g, pairObjective (funnel (n g)) ((e g).linear h, (c g).linear h) (e g x, c g x) :=
    sum_le_sum fun g _ => funnelFloor_le_pair (hn g) _ (hh g) _
  have hsplit : pairObjective (fun y => ∑ g, funnel (n g) (e g y, c g y) + r y) h x =
      ∑ g, pairObjective (funnel (n g)) ((e g).linear h, (c g).linear h) (e g x, c g x) +
        (r (x + h) + r (x - h)) / 2 := by
    simp only [pairObjective, Prod.mk_add_mk, Prod.mk_sub_mk, ← sum_div, sum_add_distrib]
    simp only [affine_add, affine_sub]
    ring
  rw [hsplit]
  linarith [hr (x + h), hr (x - h)]

end Funnel

/-! ## 2. Quadratic basins -/

section Quadratic

variable {ι : Type*} [Fintype ι]

/-- Quadratic with Hessian `P` (for symmetric `P`), linear part `b` and constant `c`. -/
noncomputable def quadratic (P : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ P *ᵥ x) / 2 + b ⬝ᵥ x + c

/-- P2: on a quadratic the pair adds a constant. `P` need not be symmetric. -/
theorem pair_quadratic (P : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (h x : ι → ℝ) :
    pairObjective (quadratic P b c) h x = quadratic P b c x + (h ⬝ᵥ P *ᵥ h) / 2 := by
  simp only [pairObjective, quadratic, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
    dotProduct_sub, add_dotProduct, sub_dotProduct]
  ring

/-- On a quadratic, point and pair have the same minimisers. -/
theorem pair_quadratic_isMinOn_iff (P : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (h x : ι → ℝ)
    (s : Set (ι → ℝ)) :
    IsMinOn (pairObjective (quadratic P b c) h) s x ↔ IsMinOn (quadratic P b c) s x := by
  simp only [isMinOn_iff, pair_quadratic, add_le_add_iff_right]

end Quadratic

/-! ## 3. Affine maps -/

section Affine

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- P3: moving `x` by an affine map and `h` by its linear part gives the pair
objective of the pulled-back function. The map need not be invertible. -/
theorem pair_affine (f : Y → ℝ) (φ : X →ᵃ[ℝ] Y) (h x : X) :
    pairObjective f (φ.linear h) (φ x) = pairObjective (f ∘ φ) h x := by
  simp only [pairObjective, Function.comp_apply, affine_add, affine_sub]

/-- For an invertible map and a negative log density with its log-Jacobian `J`,
the pair objective moves with the map up to the same constant `J`. -/
theorem pair_affine_equiv (f : X → ℝ) (φ : X ≃ᵃ[ℝ] Y) (J : ℝ) (h x : X) :
    pairObjective (fun y => f (φ.symm y) + J) (φ.linear h) (φ x) = pairObjective f h x + J := by
  have := pair_affine (fun y => f (φ.symm y) + J) (φ : X →ᵃ[ℝ] Y) h x
  simp only [AffineEquiv.linear_toAffineMap, AffineEquiv.coe_toAffineMap,
    LinearEquiv.coe_toLinearMap] at this
  rw [this]
  simp only [pairObjective, Function.comp_apply,
    AffineEquiv.symm_apply_apply]
  ring

end Affine

/-! ## 4. The mean over Gaussian offsets bounds the evidence -/

section Evidence

variable {ι : Type*} [Fintype ι]

/-- Standard normal law on `ι → ℝ`. -/
noncomputable def stdNormal (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

noncomputable instance : IsProbabilityMeasure (stdNormal ι) := by
  unfold stdNormal
  infer_instance

/-- Density of `stdNormal`. -/
noncomputable def stdDensity (z : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (z i)

theorem stdDensity_pos (z : ι → ℝ) : 0 < stdDensity z :=
  prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

theorem measurable_stdDensity : Measurable (stdDensity (ι := ι)) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

theorem stdNormal_eq_withDensity :
    stdNormal ι = volume.withDensity fun z => ENNReal.ofReal (stdDensity z) := by
  unfold stdNormal
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : Integrable (stdDensity (ι := ι))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ : ι => gaussianPDFReal 0 1)
      fun i => (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (stdDensity_pos z).le)]
  unfold stdDensity
  rw [integral_fintype_prod_eq_prod (fun _ : ι => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

theorem log_stdDensity (z : ι → ℝ) :
    Real.log (stdDensity z) = ∑ i, (-(Real.log (2 * Real.pi) / 2) - z i ^ 2 / 2) := by
  unfold stdDensity
  rw [Real.log_prod fun i _ => (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']
  refine sum_congr rfl fun i _ => ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity)]
  ring

theorem integrable_sq_gaussian : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integral_sq_gaussian : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa using h

theorem integrable_log_stdDensity :
    Integrable (fun z => Real.log (stdDensity z)) (stdNormal ι) := by
  simp only [log_stdDensity]
  refine integrable_finsetSum _ fun i _ => (integrable_const _).sub ?_
  exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
    integrable_sq_gaussian).div_const 2

/-- The entropy of the standard normal law is `(d/2) log(2 π e)`. -/
theorem integral_log_stdDensity :
    ∫ z, Real.log (stdDensity z) ∂(stdNormal ι) =
      -((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1)) := by
  have hsq : ∀ i : ι, Integrable (fun z : ι → ℝ => z i ^ 2) (stdNormal ι) := fun i =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      integrable_sq_gaussian
  have hval : ∀ i : ι, ∫ z, z i ^ 2 ∂(stdNormal ι) = 1 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
    rw [← integral_sq_gaussian, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (by fun_prop)]
    rfl
  simp only [log_stdDensity]
  have hterm : ∀ i : ι, ∫ z, (-(Real.log (2 * Real.pi) / 2) - z i ^ 2 / 2) ∂(stdNormal ι) =
      -(Real.log (2 * Real.pi) / 2) - 1 / 2 := by
    intro i
    rw [integral_sub (integrable_const _) ((hsq i).div_const 2), integral_div, hval]
    simp
  have hint : ∀ i : ι, Integrable (fun z : ι → ℝ =>
      -(Real.log (2 * Real.pi) / 2) - z i ^ 2 / 2) (stdNormal ι) :=
    fun i => (integrable_const _).sub ((hsq i).div_const 2)
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [hterm, sum_const, card_univ, nsmul_eq_mul]
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Gibbs' inequality against the standard normal law. -/
theorem gibbs_stdNormal (g : (ι → ℝ) → ℝ) (hZ : Integrable fun z => Real.exp (-g z))
    (hg : Integrable g (stdNormal ι)) :
    -∫ z, g z ∂(stdNormal ι) +
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) ≤
      Real.log (∫ z, Real.exp (-g z)) := by
  set Z := ∫ z, Real.exp (-g z) with hZdef
  have hZpos : 0 < Z := integral_exp_pos hZ
  let ψ : (ι → ℝ) → ℝ := fun z => Real.exp (-g z) / stdDensity z
  have hmeas : Measurable fun z : ι → ℝ => ENNReal.ofReal (stdDensity z) :=
    measurable_stdDensity.ennreal_ofReal
  have hfin : ∀ᵐ z : ι → ℝ, ENNReal.ofReal (stdDensity z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hsmul : ∀ z : ι → ℝ,
      (ENNReal.ofReal (stdDensity z)).toReal • ψ z = Real.exp (-g z) := by
    intro z
    rw [ENNReal.toReal_ofReal (stdDensity_pos z).le, smul_eq_mul]
    exact mul_div_cancel₀ _ (stdDensity_pos z).ne'
  have hψint : Integrable ψ (stdNormal ι) := by
    rw [stdNormal_eq_withDensity, integrable_withDensity_iff_integrable_smul' hmeas hfin]
    simpa only [hsmul] using hZ
  have hψ : ∫ z, ψ z ∂(stdNormal ι) = Z := by
    rw [stdNormal_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hmeas hfin]
    simp only [hsmul, hZdef]
  have hpt : ∀ z, -g z - Real.log (stdDensity z) - Real.log Z ≤ ψ z / Z - 1 := by
    intro z
    have hpos : 0 < ψ z := div_pos (Real.exp_pos _) (stdDensity_pos z)
    have h := Real.log_le_sub_one_of_pos (div_pos hpos hZpos)
    rwa [Real.log_div hpos.ne' hZpos.ne', Real.log_div (Real.exp_ne_zero _)
      (stdDensity_pos z).ne', Real.log_exp] at h
  have hL := integrable_log_stdDensity (ι := ι)
  have hD : Integrable (fun z => -g z - Real.log (stdDensity z)) (stdNormal ι) := hg.neg.sub hL
  have hng : Integrable (fun z => -g z) (stdNormal ι) := hg.neg
  have h : ∫ z, (-g z - Real.log (stdDensity z) - Real.log Z) ∂(stdNormal ι) ≤
      ∫ z, (ψ z / Z - 1) ∂(stdNormal ι) :=
    integral_mono (hD.sub (integrable_const _)) ((hψint.div_const Z).sub (integrable_const 1)) hpt
  rw [integral_sub hD (integrable_const _), integral_sub hng hL,
    integral_sub (hψint.div_const Z) (integrable_const _), integral_div, hψ,
    div_self hZpos.ne', integral_neg, integral_log_stdDensity] at h
  simp only [integral_const, probReal_univ, one_smul, sub_self] at h
  linarith

theorem stdNormal_neg : MeasurePreserving (fun z : ι → ℝ => -z) (stdNormal ι) (stdNormal ι) := by
  have h : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  exact measurePreserving_pi _ _ fun _ => h

/-- P4 for the offset `h = A ξ` with `ξ` standard normal and `A` invertible. -/
theorem pair_evidence_bound_matrix [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hZ : Integrable fun y => Real.exp (-f y)) (A : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    (x : ι → ℝ) (hf : Integrable (fun ξ => f (x + A *ᵥ ξ)) (stdNormal ι)) :
    ∫ ξ, -pairObjective f (A *ᵥ ξ) x ∂(stdNormal ι) +
        ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + Real.log |A.det|) ≤
      Real.log (∫ y, Real.exp (-f y)) := by
  have hpair : ∫ ξ, -pairObjective f (A *ᵥ ξ) x ∂(stdNormal ι) =
      -∫ ξ, f (x + A *ᵥ ξ) ∂(stdNormal ι) := by
    have hneg : ∫ ξ, f (x + A *ᵥ (-ξ)) ∂(stdNormal ι) = ∫ ξ, f (x + A *ᵥ ξ) ∂(stdNormal ι) :=
      stdNormal_neg.integral_comp (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
        fun ξ => f (x + A *ᵥ ξ)
    have hf' : Integrable (fun ξ => f (x + A *ᵥ (-ξ))) (stdNormal ι) :=
      stdNormal_neg.integrable_comp_of_integrable hf
    have hform : ∀ ξ, pairObjective f (A *ᵥ ξ) x =
        (f (x + A *ᵥ ξ) + f (x + A *ᵥ (-ξ))) / 2 := by
      intro ξ
      rw [pairObjective, Matrix.mulVec_neg, ← sub_eq_add_neg]
    simp only [hform]
    rw [integral_neg, integral_div, integral_add hf hf', hneg]
    ring
  have hmap : Measure.map (fun ξ => A *ᵥ ξ) (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal |A.det⁻¹| • volume := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have hmul : Measurable fun ξ : ι → ℝ => A *ᵥ ξ :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  have hshift : Integrable fun y => Real.exp (-f (x + y)) := hZ.comp_add_left x
  have hshift' : Integrable (fun y => Real.exp (-f (x + y)))
      (Measure.map (fun ξ => A *ᵥ ξ) (volume : Measure (ι → ℝ))) := by
    rw [hmap]
    exact hshift.smul_measure ENNReal.ofReal_ne_top
  have hZ' : Integrable fun ξ => Real.exp (-f (x + A *ᵥ ξ)) := hshift'.comp_measurable hmul
  have hint : ∫ ξ, Real.exp (-f (x + A *ᵥ ξ)) = |A.det|⁻¹ * ∫ y, Real.exp (-f y) := by
    have h := integral_map hmul.aemeasurable hshift'.aestronglyMeasurable
    rw [← h, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      integral_add_left_eq_self (fun y => Real.exp (-f y)) x, abs_inv, smul_eq_mul]
  have h := gibbs_stdNormal (fun ξ => f (x + A *ᵥ ξ)) hZ' hf
  have hpos : 0 < ∫ y, Real.exp (-f y) := integral_exp_pos hZ
  rw [hint, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hA)) hpos.ne', Real.log_inv] at h
  rw [hpair]
  linarith

/-- `N(0, S)` is the law of `√S ξ` for standard normal `ξ`. -/
theorem measurePreserving_sqrt_mulVec [DecidableEq ι] (S : Matrix ι ι ℝ) :
    MeasurePreserving (fun ξ : ι → ℝ => WithLp.toLp 2 (CFC.sqrt S *ᵥ ξ)) (stdNormal ι)
      (multivariateGaussian 0 S) := by
  have hm : Measurable fun ξ : ι → ℝ => WithLp.toLp 2 (CFC.sqrt S *ᵥ ξ) :=
    (WithLp.measurable_toLp 2 _).comp
      (Matrix.mulVecLin (CFC.sqrt S)).continuous_of_finiteDimensional.measurable
  refine ⟨hm, ?_⟩
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop)
    (WithLp.measurable_toLp 2 _)]
  unfold stdNormal
  congr 1
  funext ξ
  simp [Matrix.toEuclideanCLM_toLp]

/-- `N(0, S)` is symmetric. -/
theorem multivariateGaussian_neg [DecidableEq ι] (S : Matrix ι ι ℝ) :
    MeasurePreserving (fun h : EuclideanSpace ℝ ι => -h) (multivariateGaussian 0 S)
      (multivariateGaussian 0 S) := by
  have hmp := measurePreserving_sqrt_mulVec S
  have hcomp := hmp.comp stdNormal_neg
  refine ⟨measurable_neg, ?_⟩
  rw [← hmp.map_eq, Measure.map_map measurable_neg hmp.measurable, hmp.map_eq, ← hcomp.map_eq]
  congr 1
  funext ξ
  simp [Matrix.mulVec_neg]

/-- The pair objective has a mean over offsets if `f` has one. -/
theorem integrable_pairObjective [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (hf : Integrable (fun h => f (x + h)) (multivariateGaussian 0 S)) :
    Integrable (fun h => pairObjective f h x) (multivariateGaussian 0 S) := by
  have h2 : Integrable (fun h => f (x + -h)) (multivariateGaussian 0 S) :=
    (multivariateGaussian_neg S).integrable_comp_of_integrable hf
  simp only [pairObjective, sub_eq_add_neg]
  exact (hf.add h2).div_const 2

theorem log_abs_det_sqrt [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det ≠ 0 ∧ Real.log |(CFC.sqrt S).det| = Real.log S.det / 2 := by
  have hdet : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hdet0 : (CFC.sqrt S).det ≠ 0 := by
    intro h0
    have := hS.det_pos
    rw [← hdet, h0, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨hdet0, ?_⟩
  rw [← hdet, Real.log_mul hdet0 hdet0, Real.log_abs]
  ring

theorem integral_comp_sqrt [DecidableEq ι] (S : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι → ℝ)
    (hg : AEStronglyMeasurable g (multivariateGaussian 0 S)) :
    ∫ h, g h ∂(multivariateGaussian 0 S) =
      ∫ ξ, g (WithLp.toLp 2 (CFC.sqrt S *ᵥ ξ)) ∂(stdNormal ι) := by
  have hmp := measurePreserving_sqrt_mulVec S
  rw [← hmp.map_eq] at hg ⊢
  exact integral_map hmp.measurable.aemeasurable hg

theorem integral_comp_toLp (g : EuclideanSpace ℝ ι → ℝ) (hg : Integrable g) :
    Integrable (fun y : ι → ℝ => g (WithLp.toLp 2 y)) ∧
      ∫ y : ι → ℝ, g (WithLp.toLp 2 y) = ∫ y, g y :=
  ⟨(PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable hg,
    (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding g⟩

/-- P4: for an offset `h ~ N(0, S)` with positive definite `S`, the mean of `-F(x)`
plus the entropy `(d/2) log(2 π e) + (1/2) log det S` of `N(x, S)` is at most the log
evidence. Needed are a finite evidence and a mean of `f` under `N(x, S)`. -/
theorem pair_evidence_bound [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (hZ : Integrable fun y => Real.exp (-f y)) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι)
    (hf : Integrable (fun h => f (x + h)) (multivariateGaussian 0 S)) :
    ∫ h, -pairObjective f h x ∂(multivariateGaussian 0 S) +
        ((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          Real.log S.det / 2) ≤
      Real.log (∫ y, Real.exp (-f y)) := by
  obtain ⟨hdet0, hlog⟩ := log_abs_det_sqrt hS
  have hmp := measurePreserving_sqrt_mulVec S
  have hF := (integrable_pairObjective f S x hf).neg.aestronglyMeasurable
  obtain ⟨hZ', hZeq⟩ := integral_comp_toLp (fun y => Real.exp (-f y)) hZ
  have hFeq := integral_comp_sqrt S (fun h => -pairObjective f h x) hF
  have hf' := hmp.integrable_comp_of_integrable hf
  simp only [Function.comp_def] at hf'
  rw [hFeq, ← hlog, ← hZeq]
  generalize CFC.sqrt S = A at hdet0 hf' ⊢
  have hadd : ∀ y : ι → ℝ, WithLp.toLp 2 (x.ofLp + y) = x + WithLp.toLp 2 y := fun _ => rfl
  have hsub : ∀ y : ι → ℝ, WithLp.toLp 2 (x.ofLp - y) = x - WithLp.toLp 2 y := fun _ => rfl
  have h := pair_evidence_bound_matrix (fun y => f (WithLp.toLp 2 y)) hZ' A hdet0 x.ofLp
    (by simpa only [hadd] using hf')
  simp only [pairObjective, hadd, hsub] at h ⊢
  exact h

end Evidence

/-! ## 5. Hops -/

section Hops

variable {α : Type*}

/-- Keep the candidate if the objective falls. -/
noncomputable def hop (J : α → ℝ) (cur cand : α) : α :=
  if J cand < J cur then cand else cur

/-- Point after `k` hops with candidates `y 0, …, y (k-1)`. The candidates may
depend on the past in any way, and on any random numbers. -/
noncomputable def lane (J : α → ℝ) (x₀ : α) (y : ℕ → α) : ℕ → α
  | 0 => x₀
  | k + 1 => hop J (lane J x₀ y k) (y k)

theorem hop_value (J : α → ℝ) (cur cand : α) :
    J (hop J cur cand) = min (J cand) (J cur) := by
  unfold hop
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

/-- P6: a fixed objective never rises along a lane. -/
theorem lane_antitone (J : α → ℝ) (x₀ : α) (y : ℕ → α) :
    Antitone fun k => J (lane J x₀ y k) :=
  antitone_nat_of_succ_le fun k => by
    simp only [lane, hop_value]
    exact min_le_right _ _

/-- The lane ends at least as low as every candidate it has tried. -/
theorem lane_le_candidate (J : α → ℝ) (x₀ : α) (y : ℕ → α) {j k : ℕ} (hjk : j < k) :
    J (lane J x₀ y k) ≤ J (y j) :=
  (lane_antitone J x₀ y (Nat.succ_le_of_lt hjk)).trans (by
    simp only [lane, hop_value]
    exact min_le_left _ _)

/-- Pair objective with one offset `h` for all comparisons of the lane. -/
theorem lane_pair_antitone {X : Type*} [AddCommGroup X] (f : X → ℝ) (h x₀ : X) (y : ℕ → X) :
    Antitone fun k => pairObjective f h (lane (pairObjective f h) x₀ y k) :=
  lane_antitone _ x₀ y

/-- On a quadratic, two values at different offsets differ by more than the two
points do: the offsets add `(⟨h, P h⟩ - ⟨h', P h'⟩) / 2`. -/
theorem pair_quadratic_sub {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (h h' x y : ι → ℝ) :
    pairObjective (quadratic P b c) h x - pairObjective (quadratic P b c) h' y =
      quadratic P b c x - quadratic P b c y + (h ⬝ᵥ P *ᵥ h - h' ⬝ᵥ P *ᵥ h') / 2 := by
  rw [pair_quadratic, pair_quadratic]
  ring

/-- With `f(x) = x² / 2`, the old point `0` at offset `2` loses against the new point
`1` at offset `1/2`, though `0` is better for `f` and at every common offset. -/
theorem redrawn_offset_keeps_worse_point :
    let f : ℝ → ℝ := fun x => x ^ 2 / 2
    pairObjective f (1 / 2) 1 < pairObjective f 2 0 ∧ f 0 < f 1 ∧
      ∀ h, pairObjective f h 0 < pairObjective f h 1 := by
  refine ⟨by norm_num [pairObjective], by norm_num, fun h => ?_⟩
  simp only [pairObjective]
  nlinarith

/-- Computing both values at the newest offset does not order the points over a
lane: at offset `1` the point `0` beats `10`, at offset `2` the point `10` beats `0`. -/
theorem redrawn_offset_can_cycle :
    ∃ f : ℝ → ℝ, hop (pairObjective f 1) 10 0 = 0 ∧ hop (pairObjective f 2) 0 10 = 10 := by
  refine ⟨fun x => if x = 11 ∨ x = 2 then 1 else 0, ?_, ?_⟩
  · norm_num [hop, pairObjective]
  · norm_num [hop, pairObjective]

end Hops

end Cascade.Certificates.PairSearch
