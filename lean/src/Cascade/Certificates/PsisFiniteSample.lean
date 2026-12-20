import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Pareto quantile averages and the effect of normalizing a tail correction. -/

noncomputable section
namespace Cascade.PsisFiniteSample

open Real Set Filter Topology

/-- Average of the shifted Pareto quantiles, indexed from zero. -/
def Q (M : ℕ) (k δ : ℝ) : ℝ :=
  1 / (M : ℝ) * ∑ j ∈ Finset.range M, (((j : ℝ) + δ) / M) ^ (-k)

private theorem pareto_convex {k : ℝ} (hk : 0 < k) :
    StrictConvexOn ℝ (Ioi 0) (fun u : ℝ => u ^ (-k)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) ?_ ?_
  · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (show 0 < x from hx))
  rw [interior_Ioi]
  intro x hx y _ hxy
  rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
  exact mul_lt_mul_of_neg_left (rpow_lt_rpow_of_neg hx hxy (by linarith)) (by linarith)

/-- The midpoint gap on a cell of radius t has positive derivative by strict
Jensen at x ± t. The primitive stays continuous even if the left endpoint is zero. -/
private theorem midpoint_cell {x h k : ℝ} (hh : 0 < h) (hx : h ≤ x)
    (hk : 0 < k) (hk' : k < 1) :
    2 * h * x ^ (-k) <
      (x + h) ^ (1 - k) / (1 - k) - (x - h) ^ (1 - k) / (1 - k) := by
  let F := fun u : ℝ => u ^ (1 - k) / (1 - k)
  have hc : Continuous F :=
    (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ 1 - k))).div_const _
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt F (u ^ (-k)) u := by
    have d := (hasDerivAt_rpow_const (p := 1 - k) (Or.inl hu.ne')).div_const (1 - k)
    rwa [show 1 - k - 1 = -k by ring, mul_div_cancel_left₀ _ (by linarith : 1 - k ≠ 0)] at d
  let gap := fun t : ℝ => F (x + t) - F (x - t) - t * (2 * x ^ (-k))
  have mono : StrictMonoOn gap (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · unfold gap
      fun_prop
    rw [interior_Icc]
    rintro t ⟨ht, ht'⟩
    have hp : 0 < x + t := by linarith
    have hm : 0 < x - t := by linarith
    have hj := (pareto_convex hk).2 (show x + t ∈ Ioi 0 from hp)
      (show x - t ∈ Ioi 0 from hm) (by linarith) (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul, show 1/2 * (x + t) + 1/2 * (x - t) = x by ring] at hj
    have d := (((hd _ hp).comp t ((hasDerivAt_id' t).const_add x)).sub
      ((hd _ hm).comp t ((hasDerivAt_id' t).const_sub x))).sub
        ((hasDerivAt_id' t).mul_const (2 * x ^ (-k)))
    rw [show deriv gap t = (x + t) ^ (-k) * 1 - (x - t) ^ (-k) * -1 -
      1 * (2 * x ^ (-k)) from d.deriv]
    linarith
  have g := mono (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh
  simp only [gap, F, add_zero, sub_zero, sub_self, zero_mul] at g
  linarith

theorem psis_midpoint_strict_underestimation {M : ℕ} (hM : 1 ≤ M)
    {k : ℝ} (hk : 0 < k) (hk' : k < 1) : Q M k (1/2) < 1 / (1 - k) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  let F := fun j : ℕ => ((j : ℝ) / M) ^ (1 - k) / (1 - k)
  unfold Q
  rw [Finset.mul_sum]
  calc
    _ < ∑ j ∈ Finset.range M, (F (j + 1) - F j) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hM⟩ fun j _ => ?_
      let x : ℝ := ((j : ℝ) + 1/2) / M
      let h : ℝ := 1/2 / (M : ℝ)
      have cell := midpoint_cell (x := x) (h := h) (by unfold h; positivity)
        (div_le_div_of_nonneg_right (by simp) hm.le) hk hk'
      rw [show x + h = ((↑(j + 1) : ℝ) / M) by unfold x h; push_cast; ring,
        show x - h = (j : ℝ) / M by unfold x h; ring,
        show 2 * h = 1 / (M : ℝ) by unfold h; ring] at cell
      exact cell
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [F, div_self hm.ne', Real.zero_rpow (by linarith : 1 - k ≠ 0)]

theorem psis_strictAntiOn {M : ℕ} (hM : 1 ≤ M) {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (Q M k) (Ioi 0) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  intro x hx y _ hxy
  change 0 < x at hx
  unfold Q
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hM⟩ fun j _ => ?_
  exact rpow_lt_rpow_of_neg (by positivity)
    (div_lt_div_of_pos_right (by linarith) hm) (by linarith)

theorem psis_tendsto_atTop {M : ℕ} (hM : 1 ≤ M) {k : ℝ} (hk : 0 < k) :
    Tendsto (Q M k) (𝓝[>] 0) atTop := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hk)).const_mul_atTop
    (by positivity : 0 < 1 / (M : ℝ)))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  unfold Q
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℕ => (((j : ℝ) + δ) / M) ^ (-k))
    (fun j _ => rpow_nonneg (by positivity) _) (Finset.mem_range.mpr hM : 0 ∈ Finset.range M))
  simp only [Nat.cast_zero, zero_add]
  exact rpow_le_rpow_of_nonpos (by positivity) (div_le_self hδ.le hm) (by linarith)

theorem psis_zero_bias_offset_exists_unique {M : ℕ} (hM : 1 ≤ M)
    {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    ∃! δ : ℝ, δ ∈ Ioo 0 (1/2) ∧ Q M k δ = 1 / (1 - k) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨a, ha, hqa⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 (1/2) from
    Ioo_mem_nhdsGT (by norm_num)).and ((psis_tendsto_atTop hM hk).eventually
      (eventually_gt_atTop (1 / (1 - k))))).exists
  have hc : ContinuousOn (Q M k) (Icc a (1/2)) := by
    unfold Q
    refine continuousOn_const.mul (continuousOn_finsetSum (Finset.range M)
      (f := fun (j : ℕ) (δ : ℝ) => (((j : ℝ) + δ) / M) ^ (-k)) fun j _ => ?_)
    apply ContinuousOn.rpow_const (by fun_prop)
    intro δ hδ
    have : 0 < δ := ha.1.trans_le hδ.1
    exact Or.inl (by positivity)
  obtain ⟨δ, hδ, he⟩ := intermediate_value_Ioo' ha.2.le hc
    (show 1 / (1 - k) ∈ Ioo _ _ from ⟨psis_midpoint_strict_underestimation hM hk hk', hqa⟩)
  have hpos := ha.1.trans hδ.1
  exact ⟨δ, ⟨⟨hpos, hδ.2⟩, he⟩, fun y hy =>
    (psis_strictAntiOn hM hk).injOn hy.1.1 hpos (hy.2.trans he.symm)⟩

theorem snis_ratio_error_decomp {N Z Nhat Zhat ΔN ΔZ μ : ℝ}
    (hZ : 0 < Z) (hZh : 0 < Zhat) (hn : Nhat = N + ΔN)
    (hz : Zhat = Z + ΔZ) (hμ : μ = N / Z) :
    Nhat / Zhat - N / Z = (ΔN - μ * ΔZ) / Zhat := by
  rw [hn, hμ]
  field_simp
  rw [hz]
  ring

/-- The body contributes (N,Z) = (0,1), and the tail observation is 1.
For target (5/2,3), shrinking the tail weight from 3 to 2 fixes Z but
doubles the absolute ratio error from 1/12 to 1/6. -/
theorem snis_unnormalized_debiasing_reversal :
    let N := (5/2 : ℝ)
    let Z := (3 : ℝ)
    let μ := N / Z
    let num := fun w : ℝ => w * 1
    let den := fun w : ℝ => 1 + w
    let w := (3 : ℝ)
    let w' := (2/3 : ℝ) * w
    den w ≠ Z ∧ den w' = Z ∧
    0 < |num w - N - μ * (den w - Z)| ∧
    |num w - N - μ * (den w - Z)| < |num w - N| ∧
    (num w / den w - μ)^2 < (num w' / den w' - μ)^2 := by
  norm_num

end Cascade.PsisFiniteSample
