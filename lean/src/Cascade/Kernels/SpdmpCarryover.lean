import Cascade.Specs.EnginePhase2Spec
/-!
# Phase-1 carry-overs: windowed-parallel scheduler and sticky BPS release

Proves the `CascadeVNext.Spec2` statements of section 7 for
`numenomics-cert-pdmp/src/spdmp.rs`:

* `run_windowed_parallel_sticky_zigzag` (F-9): a deferred evaluation on a snapshot is stable
  under disjoint writes, so one windowed round equals the sequential engine; the greedy
  loop selects a 2-hop independent set; disjoint local events commute, while a commit
  that reads a 2-hop coordinate need not.
* `run_sticky_bps` (S10): the flux normaliser `E|v| = sqrt(2/π)`, the two-sided Rayleigh(1)
  release density and its sampler `sqrt(-2 ln u)`, and the flux-weighted boundary balance.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal
namespace CascadeVNext

/-! ## Scheduler helpers -/

namespace Sched

/-- Generalised induction for `sched_round_eq_sequential`: start from any state that
agrees with the snapshot on every remaining neighbourhood. -/
theorem round_aux {V S O : Type} (nb : V → Set V) (eval : V → (V → S) → O)
    (commit : V → O → (V → S) → (V → S)) (σ0 : V → S)
    (hf : ∀ c, DependsOn (nb c) (eval c)) (hg : ∀ c o, WritesWithin (nb c) (commit c o)) :
    ∀ (cs : List V) (σ : V → S), cs.Pairwise (fun a b => Disjoint (nb a) (nb b)) →
      (∀ c ∈ cs, ∀ v ∈ nb c, σ v = σ0 v) →
      (cs.map fun c => (c, eval c σ0)).foldl (fun σ co => commit co.1 co.2 σ) σ
        = cs.foldl (fun σ c => commit c (eval c σ) σ) σ := by
  intro cs
  induction cs with
  | nil => intro σ _ _; rfl
  | cons c cs ih =>
    intro σ hp hag
    simp only [List.map_cons, List.foldl_cons]
    rw [List.pairwise_cons] at hp
    have he : eval c σ = eval c σ0 := hf c σ σ0 (hag c (by simp))
    rw [he]
    refine ih _ hp.2 ?_
    intro c' hc' v hv
    have hv' : v ∉ nb c := Set.disjoint_right.1 (hp.1 c' hc') hv
    rw [hg c _ σ v hv']
    exact hag c' (by simp [hc']) v hv

/-- Generalised invariant of the greedy loop: the output is pairwise 2-hop independent
and every selected closed neighbourhood avoids the initial blocked set. -/
theorem select_aux {V : Type} [DecidableEq V] (nb : V → Finset V) (ok : V → Bool) :
    ∀ (cands : List V) (blocked : Finset V),
      (select nb ok cands blocked).Pairwise
          (fun a b => Disjoint (insert a (nb a)) (insert b (nb b)))
        ∧ ∀ b ∈ select nb ok cands blocked, Disjoint (insert b (nb b)) blocked := by
  intro cands
  induction cands with
  | nil => intro blocked; simp [select]
  | cons c rest ih =>
    intro blocked
    simp only [select]
    split_ifs with h
    · exact ih blocked
    · obtain ⟨ih1, ih2⟩ := ih (blocked ∪ insert c (nb c))
      refine ⟨List.pairwise_cons.2 ⟨fun b hb => ?_, ih1⟩, ?_⟩
      · exact (Finset.disjoint_union_right.1 (ih2 b hb)).2.symm
      · intro b hb
        rcases List.mem_cons.1 hb with hbc | hb
        · subst hbc
          refine Finset.disjoint_left.2 fun x hx hxb => ?_
          rcases Finset.mem_insert.1 hx with hxc | hx
          · subst hxc
            exact h (Or.inl hxb)
          · exact h (Or.inr (Or.inl ⟨x, hx, hxb⟩))
        · exact (Finset.disjoint_union_right.1 (ih2 b hb)).1

end Sched

/-! ## Sticky BPS helpers -/

namespace StickyBps

theorem tendsto_exp_neg_sq_half :
    Filter.Tendsto (fun v : ℝ => Real.exp (-v ^ 2 / 2)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun v : ℝ => -v ^ 2 / 2) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun v : ℝ => v ^ 2 / 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    refine (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun v => ?_
    simp [neg_div]
  exact Real.tendsto_exp_atBot.comp h

theorem hasDerivAt_neg_exp (v : ℝ) :
    HasDerivAt (fun v : ℝ => -Real.exp (-v ^ 2 / 2)) (v * Real.exp (-v ^ 2 / 2)) v := by
  have h1 : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-v) v := by
    have := ((hasDerivAt_pow 2 v).neg).div_const 2
    convert this using 1
    ring
  convert (h1.exp).neg using 1
  ring

/-- Core Rayleigh tail integral: `∫_r^∞ v exp(-v²/2) dv = exp(-r²/2)` for `r ≥ 0`. -/
theorem integral_Ioi_mul_exp (r : ℝ) (hr : 0 ≤ r) :
    ∫ v in Set.Ioi r, v * Real.exp (-v ^ 2 / 2) = Real.exp (-r ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Set.Ici r,
      HasDerivAt (fun v : ℝ => -Real.exp (-v ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x :=
    fun x _ => hasDerivAt_neg_exp x
  have hlim : Filter.Tendsto (fun v : ℝ => -Real.exp (-v ^ 2 / 2)) Filter.atTop
      (nhds (-0)) := tendsto_exp_neg_sq_half.neg
  rw [neg_zero] at hlim
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi r) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun x hx => mul_nonneg (hr.trans (le_of_lt hx)) (Real.exp_pos _).le) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  ring

/-- `∫ |v| exp(-v²/2) dv = 2`. -/
theorem integral_abs_mul_exp : ∫ v : ℝ, |v| * Real.exp (-v ^ 2 / 2) = 2 := by
  have h := integral_comp_abs (f := fun v : ℝ => v * Real.exp (-v ^ 2 / 2))
  simp only [sq_abs] at h
  rw [h, integral_Ioi_mul_exp 0 le_rfl]
  simp

theorem sqrt_two_pi_pos : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)

theorem sqrt2OverPi_pos : 0 < sqrt2OverPi := Real.sqrt_pos.2 (by positivity)

theorem sqrt_mul_sqrt2OverPi : Real.sqrt (2 * π) * sqrt2OverPi = 2 := by
  rw [sqrt2OverPi, ← Real.sqrt_mul (by positivity),
    show 2 * π * (2 / π) = 2 ^ 2 by field_simp]
  exact Real.sqrt_sq (by norm_num)

theorem integral_abs_mul_phi : ∫ v : ℝ, |v| * phi v = sqrt2OverPi := by
  have h : (fun v : ℝ => |v| * phi v)
      = fun v => |v| * Real.exp (-v ^ 2 / 2) / Real.sqrt (2 * π) := by
    funext v
    rw [phi, mul_div_assoc]
  rw [h, integral_div, integral_abs_mul_exp, div_eq_iff sqrt_two_pi_pos.ne',
    mul_comm, sqrt_mul_sqrt2OverPi]

theorem releaseDensity_eq (v : ℝ) : releaseDensity v = |v| * phi v / sqrt2OverPi := by
  rw [releaseDensity, phi,
    show |v| * (Real.exp (-v ^ 2 / 2) / Real.sqrt (2 * π)) / sqrt2OverPi
      = |v| * Real.exp (-v ^ 2 / 2) / (Real.sqrt (2 * π) * sqrt2OverPi) by ring,
    sqrt_mul_sqrt2OverPi]

end StickyBps

/-! ## Scheduler (F-9) -/

theorem sched_eval_stable : Spec2.sched_eval_stable := by
  intro V S O A B f g hf hg hAB σ
  exact hf _ _ fun v hv => hg σ v (Set.disjoint_left.1 hAB hv)

theorem sched_round_eq_sequential : Spec2.sched_round_eq_sequential := by
  intro V S O nb eval commit cs σ0 hf hg hp
  exact Sched.round_aux nb eval commit σ0 hf hg cs σ0 hp fun _ _ _ _ => rfl

theorem sched_greedy_two_hop_independent : Spec2.sched_greedy_two_hop_independent := by
  intro V _ nb ok cands
  exact (Sched.select_aux nb ok cands ∅).1

theorem sched_commute : Spec2.sched_commute := by
  intro V S A B g h hg hh hAB σ
  funext v
  by_cases hA : v ∈ A
  · have hB : v ∉ B := Set.disjoint_left.1 hAB hA
    rw [hh.1 (g σ) v hB]
    exact hg.2 (h σ) σ (fun w hw => hh.1 σ w (Set.disjoint_left.1 hAB hw)) v hA
  · by_cases hB : v ∈ B
    · rw [hg.1 (h σ) v hA]
      exact (hh.2 (g σ) σ (fun w hw => hg.1 σ w (Set.disjoint_right.1 hAB hw)) v hB).symm
    · rw [hg.1 (h σ) v hA, hh.1 σ v hB, hh.1 (g σ) v hB, hg.1 σ v hA]

theorem sched_two_hop_iff : Spec2.sched_two_hop_iff := by
  intro V G a b
  constructor
  · intro hd
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact Set.disjoint_left.1 hd (Set.mem_insert a _) (Set.mem_insert a _)
    · intro hab
      exact Set.disjoint_left.1 hd
        (Set.mem_insert_of_mem a ((G.mem_neighborSet a b).2 hab)) (Set.mem_insert b _)
    · rintro m ⟨ham, hbm⟩
      exact Set.disjoint_left.1 hd
        (Set.mem_insert_of_mem a ((G.mem_neighborSet a m).2 ham))
        (Set.mem_insert_of_mem b ((G.mem_neighborSet b m).2 hbm))
  · rintro ⟨hne, hab, hm⟩
    rw [Set.disjoint_left]
    intro x hxa hxb
    simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet] at hxa hxb
    rcases hxa with h1 | h1 <;> rcases hxb with h2 | h2
    · exact hne (h1.symm.trans h2)
    · subst h1
      exact hab h2.symm
    · subst h2
      exact hab h1
    · exact hm x ⟨h1, h2⟩

theorem sched_two_hop_read_noncommute : Spec2.sched_two_hop_read_noncommute := by
  refine ⟨fun σ => Function.update σ 1 (σ 2), fun σ => Function.update σ 2 (σ 2 + 1),
    ?_, ?_, 0, ?_⟩
  · intro σ v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    simp [hv.2]
  · intro σ v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    simp [hv.1]
  · intro heq
    have h1 := congrFun heq 1
    simp at h1

/-! ## Sticky BPS (S10) -/

theorem sticky_flux_normalizer : Spec2.sticky_flux_normalizer :=
  StickyBps.integral_abs_mul_phi

theorem sticky_release_density_eq_flux : Spec2.sticky_release_density_eq_flux :=
  StickyBps.releaseDensity_eq

theorem sticky_release_density_normalized : Spec2.sticky_release_density_normalized := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · unfold StickyBps.releaseDensity
    positivity
  · simp only [StickyBps.releaseDensity, abs_neg, neg_sq]
  · simp only [StickyBps.releaseDensity]
    rw [integral_div, StickyBps.integral_abs_mul_exp]
    norm_num

theorem sticky_release_survival : Spec2.sticky_release_survival := by
  intro r hr
  have h : ∀ v ∈ Set.Ioi r,
      StickyBps.releaseDensity v = v * Real.exp (-v ^ 2 / 2) / 2 := by
    intro v hv
    rw [StickyBps.releaseDensity, abs_of_nonneg (hr.trans (le_of_lt hv))]
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_div,
    StickyBps.integral_Ioi_mul_exp r hr]

theorem sticky_release_sampler : Spec2.sticky_release_sampler := by
  intro r hr
  have hle : Real.exp (-r ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
  have hset : {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ r < Real.sqrt (-2 * Real.log u)}
      = Set.Ioo 0 (Real.exp (-r ^ 2 / 2)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hu0, _⟩, hlt⟩
      refine ⟨hu0, ?_⟩
      rw [Real.lt_sqrt hr] at hlt
      rw [← Real.log_lt_iff_lt_exp hu0]
      linarith
    · rintro ⟨hu0, hlt⟩
      refine ⟨⟨hu0, lt_of_lt_of_le hlt hle⟩, ?_⟩
      rw [Real.lt_sqrt hr]
      rw [← Real.log_lt_iff_lt_exp hu0] at hlt
      linarith
  rw [hset, Real.volume_Ioo, sub_zero]

theorem sticky_boundary_balance : Spec2.sticky_boundary_balance := by
  intro kappa U0 hk
  have hs := StickyBps.sqrt2OverPi_pos
  refine ⟨fun v => ?_, ?_⟩
  · rw [StickyBps.releaseDensity_eq, StickyBps.unstickRate]
    field_simp
  · rw [integral_const_mul, StickyBps.integral_abs_mul_phi, StickyBps.unstickRate]
    field_simp

theorem sticky_gaussian_release_unbalanced : Spec2.sticky_gaussian_release_unbalanced := by
  refine ⟨0, ?_⟩
  rw [abs_zero, zero_mul, zero_div]
  unfold StickyBps.phi
  exact (div_pos (Real.exp_pos _) StickyBps.sqrt_two_pi_pos).ne'

end CascadeVNext
