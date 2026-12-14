import Cascade.Specs.EnginePhase2Spec

/-!
# Anti-vacuity witnesses, Phase 2

Five Phase-2 hypothesis bundles have their witness in the frozen spec itself and are proved
in the proof modules: `Spec2.smc_valid_ladder_witness` (a valid SMC stage),
`Spec2.mbar_selfconsistent_witness`, `Spec2.gls_triangle_witness` (a cyclic graph with
non-zero holonomy), `Spec2.ilt_anchor_valid_witness` and `Spec2.exists_isRN` (a
round-to-nearest function for every precision).

This file adds concrete inhabitants for the remaining bundles: the two `quick_two_sum`
contracts of `df_add`, the bounded-meeting hypotheses of the coupled estimator, the
Gauss–Markov hypotheses, the bridge hypotheses, and a 2-hop independent selection.
-/

noncomputable section

namespace CascadeVNext.Sanity2

open CascadeVNext MeasureTheory Matrix
open scoped ENNReal

/-- A round-to-nearest function fixes representable numbers. -/
theorem rn_fix {p : ℕ} {rn : ℝ → ℝ} (h : Dekker.IsRN p rn) {x : ℝ} (hx : x ∈ Dekker.Fmt p) :
    rn x = x := by
  have := h.nearest x x hx
  simp only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this.symm

/-- The `DfContract` of `df_add` holds on real inputs: `1 + 1` in double-float, for every
precision and every round-to-nearest, and the result is exact. -/
theorem df_contract_witness (p : ℕ) (rn : ℝ → ℝ) (hp : 1 ≤ p) (h : Dekker.IsRN p rn) :
    Dekker.DfContract rn (1, 0) (1, 0) ∧ Dekker.val (Dekker.dfAdd rn (1, 0) (1, 0)) = 2 := by
  have hpow : (1 : ℤ) < 2 ^ p := by
    exact_mod_cast Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hp)
  have h0 : rn 0 = 0 := rn_fix h ⟨0, 0, by simp, by simp⟩
  have h1 : rn 1 = 1 := rn_fix h ⟨1, 0, by simpa using hpow, by simp⟩
  have h2 : rn 2 = 2 := rn_fix h ⟨1, 1, by simpa using hpow, by simp⟩
  have hts : Dekker.twoSum rn 1 1 = (2, 0) := by
    simp only [Dekker.twoSum]
    norm_num [h0, h1, h2]
  have hts0 : Dekker.twoSum rn 0 0 = (0, 0) := by
    simp only [Dekker.twoSum]
    norm_num [h0]
  have hc : Dekker.dfAddC rn (1, 0) (1, 0) = 0 := by
    simp only [Dekker.dfAddC, hts, hts0]
    norm_num [h0]
  have hv : Dekker.dfAddV rn (1, 0) (1, 0) = (2, 0) := by
    simp only [Dekker.dfAddV, hc, hts, Dekker.quickTwoSum]
    norm_num [h0, h2]
  have hw : Dekker.dfAddW rn (1, 0) (1, 0) = 0 := by
    simp only [Dekker.dfAddW, hv, hts0]
    norm_num [h0]
  refine ⟨?_, ?_⟩
  · simp only [Dekker.DfContract, hc, hts, hw, hv]
    norm_num
  · simp only [Dekker.dfAdd, hv, hw, Dekker.quickTwoSum, Dekker.val]
    norm_num [h0, h2]

/-- The bounded-meeting hypotheses of `coupled_unbiased_bounded_meeting` hold for a pair
of non-constant chains that meet at time `3` with lag `1`. -/
theorem coupled_meeting_witness :
    ∃ (X Y : ℕ → Unit → ℝ) (a : ℕ → ℝ) (ainf : ℝ),
      (∀ t, Integrable (X t) (Measure.dirac ())) ∧ (∀ t, Integrable (Y t) (Measure.dirac ()))
        ∧ (∀ t, ∫ ω, X t ω ∂(Measure.dirac ()) = a t)
        ∧ (∀ t, ∫ ω, Y t ω ∂(Measure.dirac ()) = a t)
        ∧ Filter.Tendsto a Filter.atTop (nhds ainf)
        ∧ (∀ ω t, 3 ≤ t → X t ω = Y (t - 1) ω) ∧ X 0 ≠ X 2 := by
  refine ⟨fun t _ => if t < 2 then 1 else 0, fun t _ => if t < 2 then 1 else 0,
    fun t => if t < 2 then 1 else 0, 0, fun _ => integrable_const _, fun _ => integrable_const _,
    fun t => by simp, fun t => by simp, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    simp [Nat.not_lt.mpr ht]
  · intro _ t ht
    have h1 : ¬ t < 2 := by omega
    have h2 : ¬ t - 1 < 2 := by omega
    simp [h1, h2]
  · intro h
    have := congrFun h ()
    simp at this

/-- The hypotheses of `gls_gauss_markov` hold for one edge and one free vertex. -/
theorem gauss_markov_hypotheses :
    IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
        * Matrix.diagonal (fun _ : Fin 1 => ((1 : ℝ))⁻¹) * (1 : Matrix (Fin 1) (Fin 1) ℝ)).det
      ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 = 1 := by
  refine ⟨?_, by simp⟩
  simp

/-- The hypotheses of `poe_bridge_unbiased` hold for a normalised conditional on a
two-point mixture-weight space with a non-constant rung-0 density. -/
theorem poe_bridge_hypotheses :
    ∃ (lam : Measure Bool) (r0 pc : Bool × Unit → ℝ≥0∞),
      (∀ z, r0 z ≠ 0) ∧ (∀ z, r0 z ≠ ⊤) ∧ (∀ θ, ∫⁻ a, pc (a, θ) ∂lam = 1)
        ∧ r0 (true, ()) ≠ r0 (false, ()) := by
  refine ⟨Measure.dirac true, fun z => if z.1 then 1 else 2, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only
    split_ifs <;> simp
  · intro z
    dsimp only
    split_ifs <;> simp
  · intro _
    simp
  · simp

/-- Neighbourhoods of the path graph `0 - 1 - 2 - 3`. -/
def pathNb : Fin 4 → Finset (Fin 4) := ![{1}, {0, 2}, {1, 3}, {2}]

/-- On the path `0 - 1 - 2 - 3` with every candidate a local minimum, the greedy loop
selects the two end points: a non-trivial 2-hop independent set. -/
theorem greedy_selection_witness :
    Sched.select pathNb (fun _ => true) [0, 1, 2, 3] ∅ = [0, 3] := by
  decide

end CascadeVNext.Sanity2
