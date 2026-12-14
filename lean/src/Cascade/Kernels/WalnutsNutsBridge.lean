import Cascade.Specs.Milestone5Spec
import Cascade.Kernels.Walnuts
import Cascade.Kernels.NutsOrbit

/-!
# Numenomics Cascade v5.4 — Milestone 5, Slice 1: WALNUTS-inside-NUTS Bridge

Proves all 4 Slice 1 targets of `Cascade/Milestone5Spec.lean`:
- `walnutsPartialInvolutionBijection`
- `partialOrbitStochastic`
- `partialNutsOrbitInvariant`
- `walnutsNutsCombinedInvariant`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.WalnutsNutsBridge

open Cascade

/-! ## Shared Helpers -/

private lemma momFlip_invol {d : ℕ} (qp : Vec d × Vec d) : momFlip (momFlip qp) = qp := by
  ext i <;> simp [momFlip]

private lemma measurePreserving_momFlip {d : ℕ} :
    MeasurePreserving (momFlip : Vec d × Vec d → Vec d × Vec d)
      (volume : Measure (Vec d × Vec d)) (volume : Measure (Vec d × Vec d)) := by
  have heq : (momFlip : Vec d × Vec d → Vec d × Vec d) = Prod.map id Neg.neg := by
    funext ⟨q, p⟩; rfl
  rw [heq, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private lemma measurable_iterate {α : Type*} [MeasurableSpace α] {f : α → α}
    (hf : Measurable f) : ∀ n : ℕ, Measurable (f^[n])
  | 0 => measurable_id
  | n + 1 => by
      have hsucc : f^[n + 1] = f ∘ f^[n] := by
        funext x; exact Function.iterate_succ_apply' f n x
      rw [hsucc]
      exact hf.comp (measurable_iterate hf n)

private lemma measurable_walnutsMicroTraj {d : ℕ}
    {step : ℝ → Vec d × Vec d → Vec d × Vec d} (hMeas : ∀ r, Measurable (step r))
    (h : ℝ) (k : ℕ) :
    Measurable (walnutsMicroTraj step h k) :=
  measurable_iterate (hMeas (h / (2 : ℝ) ^ k)) (2 ^ k)

private lemma walnutsSelectLevel_spec {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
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

private lemma walnutsSelectLevel_eq_iff {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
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

private lemma walnutsStep_eq_some_iff {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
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

private lemma walnutsFwd_eq_some_iff {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z z' : Vec d × Vec d) :
    walnutsFwd step H tol h kMax z = some z' ↔
      ∃ k : ℕ, walnutsStep step H tol h kMax z = some (z', k) := by
  unfold walnutsFwd
  cases hw : walnutsStep step H tol h kMax z with
  | none =>
    simp
  | some p =>
    rcases p with ⟨w, k⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact ⟨k, rfl, rfl⟩
    · rintro ⟨k', rfl, _⟩
      rfl

private lemma walnutsBwd_eq_some_iff {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z' z : Vec d × Vec d) :
    walnutsBwd step H tol h kMax z' = some z ↔
      ∃ k : ℕ, walnutsStep step H tol h kMax (momFlip z') = some (momFlip z, k) := by
  unfold walnutsBwd
  cases hw : walnutsStep step H tol h kMax (momFlip z') with
  | none =>
    simp
  | some p =>
    rcases p with ⟨w, k⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro hflip
      refine ⟨k, ?_, rfl⟩
      have h1 := congrArg momFlip hflip
      simpa [momFlip_invol] using h1
    · rintro ⟨k', hw_eq, _⟩
      rw [hw_eq, momFlip_invol]

private lemma walnutsBwd_eq_some_iff_fwd {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (H : Vec d × Vec d → ℝ) (tol h : ℝ) (kMax : ℕ) (z' z : Vec d × Vec d) :
    walnutsBwd step H tol h kMax z' = some z ↔
      walnutsFwd step H tol h kMax (momFlip z') = some (momFlip z) := by
  rw [walnutsBwd_eq_some_iff, walnutsFwd_eq_some_iff]

private lemma measurableSet_walnutsDomFwd {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d) (hMeas : ∀ r, Measurable (step r))
    (H : Vec d × Vec d → ℝ) (hHMeas : Measurable H) (tol h : ℝ) (kMax : ℕ) :
    MeasurableSet {z : Vec d × Vec d | (walnutsFwd step H tol h kMax z).isSome} := by
  classical
  let Φ : ℕ → Vec d × Vec d → Vec d × Vec d := walnutsMicroTraj step h
  have hΦ_meas : ∀ j, Measurable (Φ j) := fun j => measurable_walnutsMicroTraj hMeas h j
  let A : Fin (kMax + 1) → Set (Vec d × Vec d) := fun k =>
    (⋂ j : Fin k.1, {z | tol < |H (Φ j.1 z) - H z|}) ∩
    (if k.1 < kMax then {z | |H (Φ k.1 z) - H z| ≤ tol} else Set.univ) ∩
    (⋂ j : Fin k.1, {z | tol < |H (Φ j.1 (momFlip (Φ k.1 z))) - H (Φ k.1 z)|})
  have hdom_eq :
      {z : Vec d × Vec d | (walnutsFwd step H tol h kMax z).isSome} = ⋃ k : Fin (kMax + 1), A k := by
    ext z
    simp only [Set.mem_ofPred_eq, Option.isSome_iff_exists, walnutsFwd_eq_some_iff, Set.mem_iUnion,
      A, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨z', k, hstep⟩
      obtain ⟨hk_eq, hz'_eq, hback⟩ := (walnutsStep_eq_some_iff step H tol h kMax z z' k).mp hstep
      subst hz'_eq
      obtain ⟨hk_le, hk_prev, hk_hit⟩ :=
        (walnutsSelectLevel_eq_iff step H tol h kMax z k).mp hk_eq
      refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨fun j => hk_prev j.1 j.2, ?_⟩, fun j => hback j.1 j.2⟩
      split_ifs with hlt
      · exact hk_hit hlt
      · trivial
    · rintro ⟨k, ⟨hprev, hhit⟩, hback⟩
      have hsel : walnutsSelectLevel step H tol h kMax z = k.1 := by
        rw [walnutsSelectLevel_eq_iff]
        refine ⟨Nat.lt_succ_iff.mp k.2, fun j hj => hprev ⟨j, hj⟩, fun hlt => ?_⟩
        simpa [hlt] using hhit
      refine ⟨Φ k.1 z, k.1, ?_⟩
      rw [walnutsStep_eq_some_iff]
      exact ⟨hsel, rfl, fun j hj => hback ⟨j, hj⟩⟩
  rw [hdom_eq]
  refine MeasurableSet.iUnion fun k => ?_
  have hdiff_meas : ∀ j : ℕ, Measurable fun z : Vec d × Vec d => |H (Φ j z) - H z| :=
    fun j => ((hHMeas.comp (hΦ_meas j)).sub hHMeas).abs
  have hback_meas : ∀ j : ℕ, Measurable fun z : Vec d × Vec d =>
      |H (Φ j (momFlip (Φ k.1 z))) - H (Φ k.1 z)| :=
    fun j =>
      ((hHMeas.comp ((hΦ_meas j).comp (measurePreserving_momFlip.measurable.comp (hΦ_meas k.1)))).sub
        (hHMeas.comp (hΦ_meas k.1))).abs
  refine ((MeasurableSet.iInter fun j : Fin k.1 =>
      measurableSet_Ioi.preimage (hdiff_meas j.1)).inter ?_).inter
    (MeasurableSet.iInter fun j : Fin k.1 =>
      measurableSet_Ioi.preimage (hback_meas j.1))
  split_ifs
  · exact measurableSet_Iic.preimage (hdiff_meas k.1)
  · exact MeasurableSet.univ

/-! ## Target 1: `walnutsPartialInvolutionBijection` -/

theorem walnutsPartialInvolutionBijection : Cascade.walnutsPartialInvolutionBijection := by
  intro d step hMeas hMP hRev H hHMeas hHeven tol h kMax
  let fwd := walnutsFwd step H tol h kMax
  let bwd := walnutsBwd step H tol h kMax
  let Ψ : Vec d × Vec d → Vec d × Vec d := fun z =>
    match walnutsStep step H tol h kMax z with
    | some (z', _) => momFlip z'
    | none => z
  obtain ⟨hΨ_invol, hΨ_MP⟩ :=
    Cascade.Walnuts.walnutsVolumePreserving step hMeas hMP hRev H hHMeas hHeven tol h kMax
  have hdomFwd_meas : MeasurableSet {z : Vec d × Vec d | (fwd z).isSome} :=
    measurableSet_walnutsDomFwd step hMeas H hHMeas tol h kMax
  have hsymm : ∀ z z' : Vec d × Vec d, fwd z = some z' ↔ bwd z' = some z := by
    intro z z'
    rw [walnutsFwd_eq_some_iff, walnutsBwd_eq_some_iff]
    constructor
    · rintro ⟨k, hstep⟩
      exact ⟨k, Cascade.Walnuts.walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax z z' k hstep⟩
    · rintro ⟨k, hstep⟩
      have hback :=
        Cascade.Walnuts.walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax
          (momFlip z') (momFlip z) k hstep
      exact ⟨k, by simpa only [momFlip_invol] using hback⟩
  have hfwd_eq_momΨ : ∀ z z' : Vec d × Vec d, fwd z = some z' → momFlip (Ψ z) = z' := by
    intro z z' hfz
    obtain ⟨k, hstep⟩ := (walnutsFwd_eq_some_iff step H tol h kMax z z').mp hfz
    dsimp only [Ψ]
    rw [hstep, momFlip_invol]
  have hmeas_fwd : ∀ s : Set (Vec d × Vec d), MeasurableSet s →
      MeasurableSet {z : Vec d × Vec d | ∃ z' ∈ s, fwd z = some z'} := by
    intro s hs
    have hset : {z : Vec d × Vec d | ∃ z' ∈ s, fwd z = some z'} =
        {z : Vec d × Vec d | (fwd z).isSome} ∩ (momFlip ∘ Ψ) ⁻¹' s := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
        Option.isSome_iff_exists]
      constructor
      · rintro ⟨z', hz's, hfz⟩
        exact ⟨⟨z', hfz⟩, (hfwd_eq_momΨ z z' hfz).symm ▸ hz's⟩
      · rintro ⟨⟨z', hfz⟩, hms⟩
        exact ⟨z', hfwd_eq_momΨ z z' hfz ▸ hms, hfz⟩
    rw [hset]
    exact hdomFwd_meas.inter ((measurePreserving_momFlip.measurable.comp hΨ_MP.measurable) hs)
  have hmeas_bwd : ∀ s : Set (Vec d × Vec d), MeasurableSet s →
      MeasurableSet {z : Vec d × Vec d | ∃ z' ∈ s, bwd z = some z'} := by
    intro s hs
    have hset : {z : Vec d × Vec d | ∃ z' ∈ s, bwd z = some z'} =
        momFlip ⁻¹' {u : Vec d × Vec d | ∃ w' ∈ momFlip ⁻¹' s, fwd u = some w'} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨z', hz's, hbz⟩
        refine ⟨momFlip z', ?_, (walnutsBwd_eq_some_iff_fwd step H tol h kMax z z').mp hbz⟩
        simpa [momFlip_invol] using hz's
      · rintro ⟨w', hw's, hfw⟩
        refine ⟨momFlip w', hw's, (walnutsBwd_eq_some_iff_fwd step H tol h kMax z (momFlip w')).mpr ?_⟩
        simpa [momFlip_invol] using hfw
    rw [hset]
    exact measurePreserving_momFlip.measurable (hmeas_fwd _ (measurePreserving_momFlip.measurable hs))
  have hΨ_pre_dom : ∀ z : Vec d × Vec d, (fwd (Ψ z)).isSome ↔ (fwd z).isSome := by
    intro z
    rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
    constructor
    · rintro ⟨w, hfw⟩
      obtain ⟨k, hstep⟩ := (walnutsFwd_eq_some_iff step H tol h kMax (Ψ z) w).mp hfw
      dsimp only [Ψ] at hstep
      cases hz : walnutsStep step H tol h kMax z with
      | none =>
        rw [hz] at hstep
        exact ⟨w, (walnutsFwd_eq_some_iff step H tol h kMax z w).mpr ⟨k, hstep⟩⟩
      | some p =>
        exact ⟨p.1, (walnutsFwd_eq_some_iff step H tol h kMax z p.1).mpr ⟨p.2, hz⟩⟩
    · rintro ⟨z', hfz⟩
      obtain ⟨k, hstep⟩ := (walnutsFwd_eq_some_iff step H tol h kMax z z').mp hfz
      refine ⟨momFlip z, (walnutsFwd_eq_some_iff step H tol h kMax (Ψ z) (momFlip z)).mpr ⟨k, ?_⟩⟩
      dsimp only [Ψ]
      rw [hstep]
      exact Cascade.Walnuts.walnutsForwardBackwardInvolution step hRev H hHeven tol h kMax z z' k hstep
  refine ⟨⟨{
    fwd := fwd
    bwd := bwd
    meas_fwd := hmeas_fwd
    meas_bwd := hmeas_bwd
    symm := hsymm
    mp := by
      intro g hg
      let domFwd : Set (Vec d × Vec d) := {z | (fwd z).isSome}
      let F : Vec d × Vec d → ℝ≥0∞ := domFwd.indicator (fun w => g (momFlip w))
      have hF_meas : Measurable F := (hg.comp measurePreserving_momFlip.measurable).indicator hdomFwd_meas
      have hlhs : ∀ z, (match fwd z with | some z' => g z' | none => 0) = F (Ψ z) := by
        intro z
        dsimp only [F]
        cases hfz : fwd z with
        | none =>
          have hnot : Ψ z ∉ domFwd := by
            simp only [domFwd, Set.mem_ofPred_eq, hΨ_pre_dom z, hfz, Option.isSome_none,
              Bool.false_eq_true, not_false_eq_true]
          rw [Set.indicator_of_notMem hnot]
        | some z' =>
          have hmem : Ψ z ∈ domFwd := by
            simp only [domFwd, Set.mem_ofPred_eq, hΨ_pre_dom z, hfz, Option.isSome_some]
          rw [Set.indicator_of_mem hmem, hfwd_eq_momΨ z z' hfz]
      have hrhs : ∀ z', (match bwd z' with | some _ => g z' | none => 0) = F (momFlip z') := by
        intro z'
        dsimp only [F]
        cases hbz : bwd z' with
        | none =>
          have hnot : momFlip z' ∉ domFwd := by
            simp only [domFwd, Set.mem_ofPred_eq, Option.isSome_iff_exists, not_exists]
            intro w hfw
            have hbz' : bwd z' = some (momFlip w) :=
              (walnutsBwd_eq_some_iff_fwd step H tol h kMax z' (momFlip w)).mpr
                (by simpa [momFlip_invol] using hfw)
            rw [hbz] at hbz'
            cases hbz'
          rw [Set.indicator_of_notMem hnot]
        | some z =>
          have hmem : momFlip z' ∈ domFwd := by
            simp only [domFwd, Set.mem_ofPred_eq, Option.isSome_iff_exists]
            exact ⟨momFlip z, (walnutsBwd_eq_some_iff_fwd step H tol h kMax z' z).mp hbz⟩
          rw [Set.indicator_of_mem hmem, momFlip_invol]
      have h1 : ∫⁻ z, F (Ψ z) ∂volume = ∫⁻ w, F w ∂volume := hΨ_MP.lintegral_comp hF_meas
      have h2 : ∫⁻ z', F (momFlip z') ∂volume = ∫⁻ w, F w ∂volume :=
        measurePreserving_momFlip.lintegral_comp hF_meas
      refine (lintegral_congr fun z => ?_).trans
        ((h1.trans h2.symm).trans (lintegral_congr fun z' => ?_).symm)
      · exact (by cases fwd z <;> rfl : _ = match fwd z with | some z' => g z' | none => 0).trans (hlhs z)
      · exact (by cases bwd z' <;> rfl : _ = match bwd z' with | some _ => g z' | none => 0).trans (hrhs z')
  }, rfl, rfl⟩⟩

/-! ## Target 2: `partialOrbitStochastic` and Finite-Orbit Boltzmann Invariance -/

private lemma fin_pow2_sum_split {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : Fin (2 ^ (d + 1)) → M) :
    ∑ j : Fin (2 ^ (d + 1)), f j =
      (∑ j : Fin (2 ^ d), f ⟨j.1, by omega⟩) +
      (∑ j : Fin (2 ^ d), f ⟨2 ^ d + j.1, by omega⟩) := by
  have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by omega
  let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
    finSumFinEquiv.trans (finCongr h2)
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    ext
    simp [e]
  · refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    ext
    simp [e]
    omega

private lemma fin_pow2_sum_pos (d : ℕ) (w : Fin (2 ^ d) → ℝ) (hw : ∀ i, 0 < w i) :
    0 < ∑ j : Fin (2 ^ d), w j := by
  have hne : (Finset.univ : Finset (Fin (2 ^ d))).Nonempty := by
    refine ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ => hw j) hne

private lemma mul_min_one_div_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * min 1 (a / b) = a * min 1 (b / a) := by
  rw [mul_min_of_nonneg _ _ hb.le, mul_min_of_nonneg _ _ ha.le,
    mul_one, mul_one, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ ha.ne', min_comm]

private lemma partialOrbitStochastic_and_boltzmann {α : Type*}
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (D : ℕ) (orb : Fin (2 ^ D) → Option α) (weight : α → ℝ)
    (hw : ∀ x, 0 < weight x) :
    (∀ i j, 0 ≤ partialNutsDoublingKernel valid bridgeOk D orb weight i j) ∧
    (∀ i, (orb i).isSome →
      (∀ j, orb j = none → partialNutsDoublingKernel valid bridgeOk D orb weight i j = 0) ∧
      ∑ j : Fin (2 ^ D), partialNutsDoublingKernel valid bridgeOk D orb weight i j = 1) ∧
    (∀ j,
      let wOpt : Option α → ℝ := fun o => match o with | some x => weight x | none => 0
      ∑ i : Fin (2 ^ D),
        wOpt (orb i) * partialNutsDoublingKernel valid bridgeOk D orb weight i j = wOpt (orb j)) := by
  induction D with
  | zero =>
    refine ⟨fun _ _ => by simp [partialNutsDoublingKernel], fun i hi => ⟨fun j hj => ?_, ?_⟩, fun j => ?_⟩
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [hj] at hi
    · simp [partialNutsDoublingKernel]
    · dsimp only
      rw [Fintype.sum_eq_single j fun i hi => (hi (Fin.ext (by omega))).elim]
      simp [partialNutsDoublingKernel]
  | succ D ih =>
    let orbL : Fin (2 ^ D) → Option α := fun k => orb ⟨k.1, by omega⟩
    let orbR : Fin (2 ^ D) → Option α := fun k => orb ⟨2 ^ D + k.1, by omega⟩
    let wOpt : Option α → ℝ := fun o => match o with | some x => weight x | none => 0
    let sumL : ℝ := ∑ k : Fin (2 ^ D), wOpt (orbL k)
    let sumR : ℝ := ∑ k : Fin (2 ^ D), wOpt (orbR k)
    let canCross : Prop :=
      ∃ (totL totR : Fin (2 ^ D) → α),
        (∀ k, orbL k = some (totL k)) ∧
        (∀ k, orbR k = some (totR k)) ∧
        valid D totL ∧ valid D totR ∧ bridgeOk D totL totR
    have hwOpt_nn : ∀ o : Option α, 0 ≤ wOpt o := by
      intro o
      cases o with
      | none => exact le_rfl
      | some x => exact (hw x).le
    have hsumL_nn : 0 ≤ sumL := Finset.sum_nonneg fun k _ => hwOpt_nn _
    have hsumR_nn : 0 ≤ sumR := Finset.sum_nonneg fun k _ => hwOpt_nn _
    have hcross_pos : canCross → 0 < sumL ∧ 0 < sumR := by
      rintro ⟨totL, totR, hL, hR, _, _, _⟩
      constructor
      · exact fin_pow2_sum_pos D (fun k => wOpt (orbL k)) fun k => by
          rw [hL k]; exact hw (totL k)
      · exact fin_pow2_sum_pos D (fun k => wOpt (orbR k)) fun k => by
          rw [hR k]; exact hw (totR k)
    have hcross_some : canCross → ∀ k : Fin (2 ^ (D + 1)), (orb k).isSome := by
      rintro ⟨totL, totR, hL, hR, _, _, _⟩ k
      by_cases hk : k.1 < 2 ^ D
      · have heq : orb k = orbL ⟨k.1, hk⟩ := rfl
        rw [heq, hL ⟨k.1, hk⟩]
        rfl
      · have heq : orb k = orbR ⟨k.1 - 2 ^ D, by omega⟩ := by
          dsimp only [orbR]
          congr 1; ext; dsimp; omega
        rw [heq, hR ⟨k.1 - 2 ^ D, by omega⟩]
        rfl
    obtain ⟨hL_nn, hL_stoch, hL_inv⟩ := ih orbL
    obtain ⟨hR_nn, hR_stoch, hR_inv⟩ := ih orbR
    have hαL_nn : 0 ≤ min 1 (sumR / sumL) := le_min zero_le_one (div_nonneg hsumR_nn hsumL_nn)
    have hαR_nn : 0 ≤ min 1 (sumL / sumR) := le_min zero_le_one (div_nonneg hsumL_nn hsumR_nn)
    have h1αL_nn : 0 ≤ 1 - min 1 (sumR / sumL) := sub_nonneg.mpr (min_le_left _ _)
    have h1αR_nn : 0 ≤ 1 - min 1 (sumL / sumR) := sub_nonneg.mpr (min_le_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- 1. Nonnegativity
      intro i j
      rw [partialNutsDoublingKernel]
      dsimp only
      split_ifs with hi hj hc hc hj hc hc
      · exact mul_nonneg h1αL_nn (hL_nn _ _)
      · exact hL_nn _ _
      · exact mul_nonneg hαL_nn (div_nonneg (hwOpt_nn _) hsumR_nn)
      · exact le_rfl
      · exact mul_nonneg hαR_nn (div_nonneg (hwOpt_nn _) hsumL_nn)
      · exact le_rfl
      · exact mul_nonneg h1αR_nn (hR_nn _ _)
      · exact hR_nn _ _
    · -- 2. Zero on `none` and row sums equal 1
      intro i hiSome
      constructor
      · intro j hjNone
        have hnotCross : ¬ canCross := by
          intro hc
          have hjs := hcross_some hc j
          simp [hjNone] at hjs
        dsimp only [canCross, orbL, orbR] at hnotCross
        rw [partialNutsDoublingKernel]
        dsimp only
        by_cases hi : i.1 < 2 ^ D
        · by_cases hj : j.1 < 2 ^ D
          · simp only [hi, hj, ↓reduceDIte, hnotCross, ↓reduceIte]
            exact (hL_stoch ⟨i.1, hi⟩ hiSome).1 ⟨j.1, hj⟩ hjNone
          · simp only [hi, hj, ↓reduceDIte, hnotCross, ↓reduceIte]
        · by_cases hj : j.1 < 2 ^ D
          · simp only [hi, hj, ↓reduceDIte, hnotCross, ↓reduceIte]
          · simp only [hi, hj, ↓reduceDIte, hnotCross, ↓reduceIte]
            have hiR : (orbR ⟨i.1 - 2 ^ D, by omega⟩).isSome := by
              have heq : orbR ⟨i.1 - 2 ^ D, by omega⟩ = orb i := by
                dsimp only [orbR]; congr 1; ext; dsimp; omega
              rw [heq]; exact hiSome
            have hjR : orbR ⟨j.1 - 2 ^ D, by omega⟩ = none := by
              have heq : orbR ⟨j.1 - 2 ^ D, by omega⟩ = orb j := by
                dsimp only [orbR]; congr 1; ext; dsimp; omega
              rw [heq]; exact hjNone
            exact (hR_stoch ⟨i.1 - 2 ^ D, by omega⟩ hiR).1 ⟨j.1 - 2 ^ D, by omega⟩ hjR
      · rw [fin_pow2_sum_split D]
        by_cases hi : i.1 < 2 ^ D
        · have hLrow := (hL_stoch ⟨i.1, hi⟩ hiSome).2
          by_cases hc : canCross
          · obtain ⟨hsumL_pos, hsumR_pos⟩ := hcross_pos hc
            dsimp only [canCross, orbL, orbR] at hc
            have hleft : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩ =
                (1 - min 1 (sumR / sumL)) * 1 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D),
                      (1 - min 1 (sumR / sumL)) *
                        partialNutsDoublingKernel valid bridgeOk D orbL weight ⟨i.1, hi⟩ j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
                    rfl
                _ = (1 - min 1 (sumR / sumL)) *
                      ∑ j : Fin (2 ^ D),
                        partialNutsDoublingKernel valid bridgeOk D orbL weight ⟨i.1, hi⟩ j := by
                    rw [← Finset.mul_sum]
                _ = (1 - min 1 (sumR / sumL)) * 1 := by rw [hLrow]
            have hright : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                  ⟨2 ^ D + j.1, by omega⟩ =
                min 1 (sumR / sumL) := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                      ⟨2 ^ D + j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D), min 1 (sumR / sumL) * (wOpt (orbR j) / sumR) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                    simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
                    congr 2
                    congr 2
                    ext; dsimp; omega
                _ = min 1 (sumR / sumL) * ((∑ j : Fin (2 ^ D), wOpt (orbR j)) / sumR) := by
                    rw [← Finset.mul_sum, ← Finset.sum_div]
                _ = min 1 (sumR / sumL) := by
                    change min 1 (sumR / sumL) * (sumR / sumR) = min 1 (sumR / sumL)
                    rw [div_self hsumR_pos.ne', mul_one]
            rw [hleft, hright]
            ring
          · dsimp only [canCross, orbL, orbR] at hc
            have hleft : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩ = 1 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D),
                      partialNutsDoublingKernel valid bridgeOk D orbL weight ⟨i.1, hi⟩ j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
                    rfl
                _ = 1 := hLrow
            have hright : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                  ⟨2 ^ D + j.1, by omega⟩ = 0 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                      ⟨2 ^ D + j.1, by omega⟩
                  = ∑ _j : Fin (2 ^ D), (0 : ℝ) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                    simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
                _ = 0 := Finset.sum_const_zero
            rw [hleft, hright, add_zero]
        · have hiR : (orbR ⟨i.1 - 2 ^ D, by omega⟩).isSome := by
            have heq : orbR ⟨i.1 - 2 ^ D, by omega⟩ = orb i := by
              dsimp only [orbR]; congr 1; ext; dsimp; omega
            rw [heq]; exact hiSome
          have hRrow := (hR_stoch ⟨i.1 - 2 ^ D, by omega⟩ hiR).2
          by_cases hc : canCross
          · obtain ⟨hsumL_pos, hsumR_pos⟩ := hcross_pos hc
            dsimp only [canCross, orbL, orbR] at hc
            have hleft : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩ =
                min 1 (sumL / sumR) := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D), min 1 (sumL / sumR) * (wOpt (orbL j) / sumL) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
                    rfl
                _ = min 1 (sumL / sumR) * ((∑ j : Fin (2 ^ D), wOpt (orbL j)) / sumL) := by
                    rw [← Finset.mul_sum, ← Finset.sum_div]
                _ = min 1 (sumL / sumR) := by
                    change min 1 (sumL / sumR) * (sumL / sumL) = min 1 (sumL / sumR)
                    rw [div_self hsumL_pos.ne', mul_one]
            have hright : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                  ⟨2 ^ D + j.1, by omega⟩ =
                (1 - min 1 (sumL / sumR)) * 1 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                      ⟨2 ^ D + j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D),
                      (1 - min 1 (sumL / sumR)) *
                        partialNutsDoublingKernel valid bridgeOk D orbR weight
                          ⟨i.1 - 2 ^ D, by omega⟩ j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                    simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
                    congr 2
                    ext; dsimp; omega
                _ = (1 - min 1 (sumL / sumR)) *
                      ∑ j : Fin (2 ^ D),
                        partialNutsDoublingKernel valid bridgeOk D orbR weight
                          ⟨i.1 - 2 ^ D, by omega⟩ j := by
                    rw [← Finset.mul_sum]
                _ = (1 - min 1 (sumL / sumR)) * 1 := by rw [hRrow]
            rw [hleft, hright]
            ring
          · dsimp only [canCross, orbL, orbR] at hc
            have hleft : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩ = 0 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i ⟨j.1, by omega⟩
                  = ∑ _j : Fin (2 ^ D), (0 : ℝ) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    simp only [hi, j.2, ↓reduceDIte, hc, ↓reduceIte]
                _ = 0 := Finset.sum_const_zero
            have hright : ∑ j : Fin (2 ^ D),
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                  ⟨2 ^ D + j.1, by omega⟩ = 1 := by
              calc
                ∑ j : Fin (2 ^ D),
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i
                      ⟨2 ^ D + j.1, by omega⟩
                  = ∑ j : Fin (2 ^ D),
                      partialNutsDoublingKernel valid bridgeOk D orbR weight
                        ⟨i.1 - 2 ^ D, by omega⟩ j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [partialNutsDoublingKernel]
                    dsimp only
                    have hnot : ¬ (2 ^ D + j.1 < 2 ^ D) := by omega
                    simp only [hi, hnot, ↓reduceDIte, hc, ↓reduceIte]
                    congr 1
                    ext; dsimp; omega
                _ = 1 := hRrow
            rw [hleft, hright, zero_add]
    · -- 3. Boltzmann invariance (for ALL `j : Fin (2 ^ (D + 1))`)
      intro j
      change (∑ i : Fin (2 ^ (D + 1)),
        wOpt (orb i) * partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight i j) = wOpt (orb j)
      rw [fin_pow2_sum_split D]
      by_cases hj : j.1 < 2 ^ D
      · have hwj : wOpt (orb j) = wOpt (orbL ⟨j.1, hj⟩) := rfl
        rw [hwj]
        by_cases hc : canCross
        · obtain ⟨hsumL_pos, hsumR_pos⟩ := hcross_pos hc
          dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j =
              (1 - min 1 (sumR / sumL)) * wOpt (orbL ⟨j.1, hj⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    (1 - min 1 (sumR / sumL)) *
                      (wOpt (orbL i) *
                        partialNutsDoublingKernel valid bridgeOk D orbL weight i ⟨j.1, hj⟩) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte]
                  change wOpt (orbL i) * ((1 - min 1 (sumR / sumL)) * _) = _
                  ring
              _ = (1 - min 1 (sumR / sumL)) *
                    ∑ i : Fin (2 ^ D),
                      wOpt (orbL i) *
                        partialNutsDoublingKernel valid bridgeOk D orbL weight i ⟨j.1, hj⟩ := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumR / sumL)) * wOpt (orbL ⟨j.1, hj⟩) := by
                  rw [hL_inv ⟨j.1, hj⟩]
          have hright : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                  ⟨2 ^ D + i.1, by omega⟩ j =
              min 1 (sumR / sumL) * wOpt (orbL ⟨j.1, hj⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                      ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wOpt (orbR i) * (min 1 (sumL / sumR) * (wOpt (orbL ⟨j.1, hj⟩) / sumL)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte]
                  rfl
              _ = (∑ i : Fin (2 ^ D), wOpt (orbR i)) *
                    (min 1 (sumL / sumR) * (wOpt (orbL ⟨j.1, hj⟩) / sumL)) := by
                  rw [← Finset.sum_mul]
              _ = (sumR * min 1 (sumL / sumR)) * (wOpt (orbL ⟨j.1, hj⟩) / sumL) := by
                  change sumR * (min 1 (sumL / sumR) * (wOpt (orbL ⟨j.1, hj⟩) / sumL)) = _
                  ring
              _ = (sumL * min 1 (sumR / sumL)) * (wOpt (orbL ⟨j.1, hj⟩) / sumL) := by
                  rw [mul_min_one_div_comm hsumL_pos hsumR_pos]
              _ = min 1 (sumR / sumL) * wOpt (orbL ⟨j.1, hj⟩) := by
                  have hne : sumL ≠ 0 := hsumL_pos.ne'
                  field_simp
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j =
              wOpt (orbL ⟨j.1, hj⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wOpt (orbL i) *
                      partialNutsDoublingKernel valid bridgeOk D orbL weight i ⟨j.1, hj⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte]
                  rfl
              _ = wOpt (orbL ⟨j.1, hj⟩) := hL_inv ⟨j.1, hj⟩
          have hright : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                  ⟨2 ^ D + i.1, by omega⟩ j = 0 := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                      ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ _i : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte, mul_zero]
              _ = 0 := Finset.sum_const_zero
          rw [hleft, hright, add_zero]
      · have hwj : wOpt (orb j) = wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
          dsimp only [orbR]; congr 2; ext; dsimp; omega
        rw [hwj]
        by_cases hc : canCross
        · obtain ⟨hsumL_pos, hsumR_pos⟩ := hcross_pos hc
          dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j =
              min 1 (sumL / sumR) * wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wOpt (orbL i) *
                      (min 1 (sumR / sumL) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte]
                  rfl
              _ = (∑ i : Fin (2 ^ D), wOpt (orbL i)) *
                    (min 1 (sumR / sumL) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)) := by
                  rw [← Finset.sum_mul]
              _ = (sumL * min 1 (sumR / sumL)) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR) := by
                  change sumL * (min 1 (sumR / sumL) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)) = _
                  ring
              _ = (sumR * min 1 (sumL / sumR)) * (wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) / sumR) := by
                  rw [← mul_min_one_div_comm hsumL_pos hsumR_pos]
              _ = min 1 (sumL / sumR) * wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
                  have hne : sumR ≠ 0 := hsumR_pos.ne'
                  field_simp
          have hright : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                  ⟨2 ^ D + i.1, by omega⟩ j =
              (1 - min 1 (sumL / sumR)) * wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                      ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    (1 - min 1 (sumL / sumR)) *
                      (wOpt (orbR i) *
                        partialNutsDoublingKernel valid bridgeOk D orbR weight i
                          ⟨j.1 - 2 ^ D, by omega⟩) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte]
                  have hi' : (⟨2 ^ D + i.1 - 2 ^ D, by omega⟩ : Fin (2 ^ D)) = i := by
                    ext; dsimp; omega
                  rw [hi']
                  change wOpt (orbR i) * ((1 - min 1 (sumL / sumR)) * _) = _
                  ring
              _ = (1 - min 1 (sumL / sumR)) *
                    ∑ i : Fin (2 ^ D),
                      wOpt (orbR i) *
                        partialNutsDoublingKernel valid bridgeOk D orbR weight i
                          ⟨j.1 - 2 ^ D, by omega⟩ := by
                  rw [← Finset.mul_sum]
              _ = (1 - min 1 (sumL / sumR)) * wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
                  rw [hR_inv ⟨j.1 - 2 ^ D, by omega⟩]
          rw [hleft, hright]
          ring
        · dsimp only [canCross, orbL, orbR] at hc
          have hleft : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j = 0 := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight ⟨i.1, by omega⟩ j
                = ∑ _i : Fin (2 ^ D), (0 : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  simp only [i.2, hj, ↓reduceDIte, hc, ↓reduceIte, mul_zero]
              _ = 0 := Finset.sum_const_zero
          have hright : ∑ i : Fin (2 ^ D),
              wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                  ⟨2 ^ D + i.1, by omega⟩ j =
              wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := by
            calc
              ∑ i : Fin (2 ^ D),
                  wOpt (orb ⟨2 ^ D + i.1, by omega⟩) *
                    partialNutsDoublingKernel valid bridgeOk (D + 1) orb weight
                      ⟨2 ^ D + i.1, by omega⟩ j
                = ∑ i : Fin (2 ^ D),
                    wOpt (orbR i) *
                      partialNutsDoublingKernel valid bridgeOk D orbR weight i
                        ⟨j.1 - 2 ^ D, by omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [partialNutsDoublingKernel]
                  dsimp only
                  have hnot : ¬ (2 ^ D + i.1 < 2 ^ D) := by omega
                  simp only [hnot, hj, ↓reduceDIte, hc, ↓reduceIte]
                  have hi' : (⟨2 ^ D + i.1 - 2 ^ D, by omega⟩ : Fin (2 ^ D)) = i := by
                    ext; dsimp; omega
                  rw [hi']
              _ = wOpt (orbR ⟨j.1 - 2 ^ D, by omega⟩) := hR_inv ⟨j.1 - 2 ^ D, by omega⟩
          rw [hleft, hright, zero_add]

theorem partialOrbitStochastic : Cascade.partialOrbitStochastic := by
  intro α valid bridgeOk D orb weight hw
  obtain ⟨hnn, hstoch, _⟩ := partialOrbitStochastic_and_boltzmann valid bridgeOk D orb weight hw
  exact ⟨hnn, hstoch⟩

/-! ## Partial Iteration Lemmas for `PartialRevStep` -/

private lemma partialIterNat_add {α : Type*} (step : α → Option α) (m n : ℕ) (z : α) :
    partialIterNat step (m + n) z = (partialIterNat step m z).bind (partialIterNat step n) := by
  induction n with
  | zero =>
    simp [partialIterNat]
  | succ n ih =>
    rw [← Nat.add_assoc, partialIterNat, ih, Option.bind_assoc]
    rfl

private lemma partialIterNat_succ_left {α : Type*} (step : α → Option α) (n : ℕ) (z : α) :
    partialIterNat step (n + 1) z = (step z).bind (partialIterNat step n) := by
  have h1 : partialIterNat step 1 z = step z := by simp [partialIterNat]
  rw [Nat.add_comm, partialIterNat_add, h1]

private lemma partialIterNat_symm {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (n : ℕ) (z z' : α) :
    partialIterNat s.fwd n z = some z' ↔ partialIterNat s.bwd n z' = some z := by
  induction n generalizing z z' with
  | zero =>
    simp [partialIterNat, eq_comm]
  | succ n ih =>
    rw [partialIterNat, partialIterNat_succ_left]
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w, hzw, hwz'⟩
      exact ⟨w, (s.symm w z').mp hwz', (ih z w).mp hzw⟩
    · rintro ⟨w, hz'w, hwz⟩
      exact ⟨w, (ih z w).mpr hwz, (s.symm w z').mpr hz'w⟩

private lemma partialIter_symm {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (k : ℤ) (z z' : α) :
    partialIter s.fwd s.bwd k z = some z' ↔ partialIter s.fwd s.bwd (-k) z' = some z := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      simp [partialIter, partialIterNat, eq_comm]
    | succ n =>
      have hneg : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
      rw [hneg]
      exact partialIterNat_symm s (n + 1) z z'
  | negSucc n =>
    have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hneg]
    exact (partialIterNat_symm s (n + 1) z' z).symm

private lemma partialIter_add_one_of_some {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (a : ℤ) (z w u : α)
    (ha : partialIter s.fwd s.bwd a z = some w) (hu : s.fwd w = some u) :
    partialIter s.fwd s.bwd (a + 1) z = some u := by
  cases a with
  | ofNat n =>
    have hadd : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [hadd]
    change (partialIterNat s.fwd n z).bind s.fwd = some u
    change partialIterNat s.fwd n z = some w at ha
    rw [ha]
    exact hu
  | negSucc n =>
    cases n with
    | zero =>
      have hadd : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [hadd]
      change some z = some u
      change (some z).bind s.bwd = some w at ha
      simp only [Option.bind_some] at ha
      have hfw : s.fwd w = some z := (s.symm w z).mpr ha
      rw [hfw] at hu
      exact hu
    | succ n =>
      have hadd : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hadd]
      change partialIterNat s.bwd (n + 1) z = some u
      change (partialIterNat s.bwd (n + 1) z).bind s.bwd = some w at ha
      rcases Option.bind_eq_some_iff.mp ha with ⟨v, hv, hvw⟩
      have hfv : s.fwd w = some v := (s.symm w v).mpr hvw
      rw [hfv] at hu
      injection hu with hvu
      subst hvu
      exact hv

private lemma partialIter_sub_one_of_some {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (a : ℤ) (z w u : α)
    (ha : partialIter s.fwd s.bwd a z = some w) (hu : s.bwd w = some u) :
    partialIter s.fwd s.bwd (a - 1) z = some u := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      have hsub : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
      rw [hsub]
      change (some z).bind s.bwd = some u
      change some z = some w at ha
      injection ha with hzw
      subst hzw
      simpa using hu
    | succ n =>
      have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hsub]
      change partialIterNat s.fwd n z = some u
      change (partialIterNat s.fwd n z).bind s.fwd = some w at ha
      rcases Option.bind_eq_some_iff.mp ha with ⟨v, hv, hvw⟩
      have hbv : s.bwd w = some v := (s.symm v w).mp hvw
      rw [hbv] at hu
      injection hu with hvu
      subst hvu
      exact hv
  | negSucc n =>
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [hsub]
    change (partialIterNat s.bwd (n + 1) z).bind s.bwd = some u
    change partialIterNat s.bwd (n + 1) z = some w at ha
    rw [ha]
    exact hu

private lemma partialIter_add_of_some {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (a b : ℤ) (z w u : α)
    (ha : partialIter s.fwd s.bwd a z = some w)
    (hb : partialIter s.fwd s.bwd b w = some u) :
    partialIter s.fwd s.bwd (a + b) z = some u := by
  cases b with
  | ofNat n =>
    induction n generalizing u with
    | zero =>
      change some w = some u at hb
      injection hb with hwu
      subst hwu
      simpa using ha
    | succ n ih =>
      change (partialIterNat s.fwd n w).bind s.fwd = some u at hb
      rcases Option.bind_eq_some_iff.mp hb with ⟨v, hv, hvu⟩
      have h1 : partialIter s.fwd s.bwd (a + Int.ofNat n) z = some v := ih v hv
      have hadd : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hadd]
      exact partialIter_add_one_of_some s (a + Int.ofNat n) z v u h1 hvu
  | negSucc n =>
    induction n generalizing u with
    | zero =>
      change (some w).bind s.bwd = some u at hb
      simp only [Option.bind_some] at hb
      have hsub : a + Int.negSucc 0 = a - 1 := by omega
      rw [hsub]
      exact partialIter_sub_one_of_some s a z w u ha hb
    | succ n ih =>
      change (partialIterNat s.bwd (n + 1) w).bind s.bwd = some u at hb
      rcases Option.bind_eq_some_iff.mp hb with ⟨v, hv, hvu⟩
      have h1 : partialIter s.fwd s.bwd (a + Int.negSucc n) z = some v := ih v hv
      have hsub : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by omega
      rw [hsub]
      exact partialIter_sub_one_of_some s (a + Int.negSucc n) z v u h1 hvu

private lemma partialOrbit_eq_of_some {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) {D : ℕ} (i j : Fin (2 ^ D)) (z z' : α)
    (hstep : partialIter s.fwd s.bwd ((j.1 : ℤ) - (i.1 : ℤ)) z = some z') :
    (fun k : Fin (2 ^ D) => partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z) =
    (fun k : Fin (2 ^ D) => partialIter s.fwd s.bwd ((k.1 : ℤ) - (j.1 : ℤ)) z') := by
  have hrev : partialIter s.fwd s.bwd ((i.1 : ℤ) - (j.1 : ℤ)) z' = some z := by
    have hneg : -((j.1 : ℤ) - (i.1 : ℤ)) = (i.1 : ℤ) - (j.1 : ℤ) := by omega
    rw [← hneg]
    exact (partialIter_symm s ((j.1 : ℤ) - (i.1 : ℤ)) z z').mp hstep
  funext k
  cases hL : partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z with
  | none =>
    cases hR : partialIter s.fwd s.bwd ((k.1 : ℤ) - (j.1 : ℤ)) z' with
    | none => rfl
    | some u =>
      have h1 := partialIter_add_of_some s ((j.1 : ℤ) - (i.1 : ℤ)) ((k.1 : ℤ) - (j.1 : ℤ))
        z z' u hstep hR
      have hsum : ((j.1 : ℤ) - (i.1 : ℤ)) + ((k.1 : ℤ) - (j.1 : ℤ)) = (k.1 : ℤ) - (i.1 : ℤ) := by
        omega
      rw [hsum, hL] at h1
      cases h1
  | some u =>
    have h1 := partialIter_add_of_some s ((i.1 : ℤ) - (j.1 : ℤ)) ((k.1 : ℤ) - (i.1 : ℤ))
      z' z u hrev hL
    have hsum : ((i.1 : ℤ) - (j.1 : ℤ)) + ((k.1 : ℤ) - (i.1 : ℤ)) = (k.1 : ℤ) - (j.1 : ℤ) := by
      omega
    rw [hsum] at h1
    exact h1.symm

private lemma measurable_match_option {α : Type*} [MeasurableSpace α]
    {step : α → Option α}
    (hstep : ∀ t : Set α, MeasurableSet t → MeasurableSet {z | ∃ z' ∈ t, step z = some z'})
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun z => match step z with | some z' => g z' | none => 0 := by
  intro B hB
  let dom : Set α := {z | ∃ z' ∈ Set.univ, step z = some z'}
  have hdom : MeasurableSet dom := hstep Set.univ MeasurableSet.univ
  have hpre : MeasurableSet {z | ∃ z' ∈ g ⁻¹' B, step z = some z'} := hstep (g ⁻¹' B) (hg hB)
  by_cases h0 : (0 : ℝ≥0∞) ∈ B
  · have heq : (fun z => match step z with | some z' => g z' | none => 0) ⁻¹' B =
        domᶜ ∪ {z | ∃ z' ∈ g ⁻¹' B, step z = some z'} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, dom]
      cases hz : step z with
      | none =>
        simp [h0]
      | some z' =>
        simp
    rw [heq]
    exact hdom.compl.union hpre
  · have heq : (fun z => match step z with | some z' => g z' | none => 0) ⁻¹' B =
        {z | ∃ z' ∈ g ⁻¹' B, step z = some z'} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      cases hz : step z with
      | none =>
        simp [h0]
      | some z' =>
        simp
    rw [heq]
    exact hpre

private lemma meas_partialIterNat {α : Type*} [MeasurableSpace α]
    {step : α → Option α}
    (hstep : ∀ t : Set α, MeasurableSet t → MeasurableSet {z | ∃ z' ∈ t, step z = some z'})
    (n : ℕ) :
    ∀ t : Set α, MeasurableSet t → MeasurableSet {z | ∃ z' ∈ t, partialIterNat step n z = some z'} := by
  induction n with
  | zero =>
    intro t ht
    have heq : {z : α | ∃ z' ∈ t, partialIterNat step 0 z = some z'} = t := by
      ext z; simp [partialIterNat]
    rw [heq]
    exact ht
  | succ n ih =>
    intro t ht
    have heq : {z : α | ∃ z' ∈ t, partialIterNat step (n + 1) z = some z'} =
        {z : α | ∃ w ∈ {w : α | ∃ z' ∈ t, step w = some z'}, partialIterNat step n z = some w} := by
      ext z
      simp only [Set.mem_ofPred_eq, partialIterNat, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨z', hz't, w, hzw, hwz'⟩
        exact ⟨w, ⟨z', hz't, hwz'⟩, hzw⟩
      · rintro ⟨w, ⟨z', hz't, hwz'⟩, hzw⟩
        exact ⟨z', hz't, w, hzw, hwz'⟩
    rw [heq]
    exact ih _ (hstep t ht)

private lemma meas_partialIter {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (k : ℤ) :
    ∀ t : Set α, MeasurableSet t →
      MeasurableSet {z | ∃ z' ∈ t, partialIter s.fwd s.bwd k z = some z'} := by
  cases k with
  | ofNat n => exact meas_partialIterNat s.meas_fwd n
  | negSucc n => exact meas_partialIterNat s.meas_bwd (n + 1)

private lemma partialRevStep_mp_bwd {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, (match s.bwd z with | some z' => g z' | none => 0) ∂μ₀ =
      ∫⁻ z', (match s.fwd z' with | some _ => g z' | none => 0) ∂μ₀ := by
  let h : α → ℝ≥0∞ := fun z' => match s.bwd z' with | some z => g z | none => 0
  have hh : Measurable h := measurable_match_option s.meas_bwd hg
  have hmp := s.mp h hh
  have hlhs : ∀ z, (match s.fwd z with | some z' => h z' | none => 0) =
      match s.fwd z with | some _ => g z | none => 0 := by
    intro z
    cases hf : s.fwd z with
    | none => rfl
    | some z' =>
      dsimp only [h]
      rw [(s.symm z z').mp hf]
  have hrhs : ∀ z', (match s.bwd z' with | some _ => h z' | none => 0) =
      match s.bwd z' with | some z => g z | none => 0 := by
    intro z'
    cases hb : s.bwd z' with
    | none => rfl
    | some z =>
      dsimp only [h]
      rw [hb]
  calc
    ∫⁻ z, (match s.bwd z with | some z' => g z' | none => 0) ∂μ₀
      = ∫⁻ z', (match s.bwd z' with | some _ => h z' | none => 0) ∂μ₀ :=
        (lintegral_congr hrhs).symm
    _ = ∫⁻ z, (match s.fwd z with | some z' => h z' | none => 0) ∂μ₀ := hmp.symm
    _ = ∫⁻ z', (match s.fwd z' with | some _ => g z' | none => 0) ∂μ₀ :=
        lintegral_congr hlhs

private def partialRevStep_flip {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) : PartialRevStep μ₀ where
  fwd := s.bwd
  bwd := s.fwd
  meas_fwd := s.meas_bwd
  meas_bwd := s.meas_fwd
  symm z z' := (s.symm z' z).symm
  mp := partialRevStep_mp_bwd s

private lemma partialIterNat_mp {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (n : ℕ) :
    ∀ g : α → ℝ≥0∞, Measurable g →
      ∫⁻ z, (match partialIterNat s.fwd n z with | some z' => g z' | none => 0) ∂μ₀ =
        ∫⁻ z', (match partialIterNat s.bwd n z' with | some _ => g z' | none => 0) ∂μ₀ := by
  induction n with
  | zero =>
    intro g _
    simp [partialIterNat]
  | succ n ih =>
    intro g hg
    let h : α → ℝ≥0∞ := fun w => match s.fwd w with | some z' => g z' | none => 0
    have hh : Measurable h := measurable_match_option s.meas_fwd hg
    let p : α → ℝ≥0∞ := fun z' => match partialIterNat s.bwd (n + 1) z' with | some _ => g z' | none => 0
    have hp : Measurable p := by
      have hdom : MeasurableSet {z' : α | ∃ u ∈ Set.univ, partialIterNat s.bwd (n + 1) z' = some u} :=
        meas_partialIterNat s.meas_bwd (n + 1) Set.univ MeasurableSet.univ
      have heq : p = {z' : α | ∃ u ∈ Set.univ, partialIterNat s.bwd (n + 1) z' = some u}.indicator g := by
        funext z'
        dsimp only [p]
        cases hb : partialIterNat s.bwd (n + 1) z' with
        | none =>
          rw [Set.indicator_of_notMem]
          simp [hb]
        | some u =>
          rw [Set.indicator_of_mem]
          simp [hb]
      rw [heq]
      exact hg.indicator hdom
    have hstep1 :
        (fun z => match partialIterNat s.fwd (n + 1) z with | some z' => g z' | none => 0) =
        fun z => match partialIterNat s.fwd n z with | some w => h w | none => 0 := by
      funext z
      rw [partialIterNat]
      cases partialIterNat s.fwd n z with
      | none => rfl
      | some w => rfl
    have hstep2 :
        (fun w => match partialIterNat s.bwd n w with | some _ => h w | none => 0) =
        fun w => match s.fwd w with | some z' => p z' | none => 0 := by
      funext w
      dsimp only [h, p]
      cases hfw : s.fwd w with
      | none =>
        cases partialIterNat s.bwd n w <;> rfl
      | some z' =>
        dsimp only
        have hbz' : s.bwd z' = some w := (s.symm w z').mp hfw
        rw [partialIterNat_succ_left, hbz', Option.bind_some]
    have hstep3 :
        (fun z' => match s.bwd z' with | some _ => p z' | none => 0) = p := by
      funext z'
      dsimp only [p]
      cases hbz' : s.bwd z' with
      | none =>
        rw [partialIterNat_succ_left, hbz']
        rfl
      | some _ => rfl
    calc
      ∫⁻ z, (match partialIterNat s.fwd (n + 1) z with | some z' => g z' | none => 0) ∂μ₀
        = ∫⁻ z, (match partialIterNat s.fwd n z with | some w => h w | none => 0) ∂μ₀ := by
            rw [hstep1]
      _ = ∫⁻ w, (match partialIterNat s.bwd n w with | some _ => h w | none => 0) ∂μ₀ :=
            ih h hh
      _ = ∫⁻ w, (match s.fwd w with | some z' => p z' | none => 0) ∂μ₀ := by
            rw [hstep2]
      _ = ∫⁻ z', (match s.bwd z' with | some _ => p z' | none => 0) ∂μ₀ :=
            s.mp p hp
      _ = ∫⁻ z', p z' ∂μ₀ := by
            rw [hstep3]

private lemma partialIter_mp {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (k : ℤ) (g : α → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, (match partialIter s.fwd s.bwd k z with | some z' => g z' | none => 0) ∂μ₀ =
      ∫⁻ z', (match partialIter s.fwd s.bwd (-k) z' with | some _ => g z' | none => 0) ∂μ₀ := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      simp [partialIter, partialIterNat]
    | succ n =>
      have hneg : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
      rw [hneg]
      exact partialIterNat_mp s (n + 1) g hg
  | negSucc n =>
    have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hneg]
    exact partialIterNat_mp (partialRevStep_flip s) (n + 1) g hg

/-! ## Target 3: `partialNutsOrbitInvariant` -/

theorem partialNutsOrbitInvariant : Cascade.partialNutsOrbitInvariant := by
  intro α _ μ₀ s H hHMeas valid bridgeOk hKernMeas D f hf
  let ρ : α → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-H z))
  let wt : α → ℝ := fun x => Real.exp (-H x)
  let wOpt : Option α → ℝ := fun o => match o with | some x => wt x | none => 0
  let orbOf : Fin (2 ^ D) → α → Fin (2 ^ D) → Option α :=
    fun i z k => partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z
  have hρMeas : Measurable ρ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hHMeas.neg)
  let K : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ := fun i j z =>
    partialNutsDoublingKernel valid bridgeOk D (orbOf i z) wt i j
  have hKMeas : ∀ i j : Fin (2 ^ D), Measurable (K i j) := fun i j => hKernMeas D i j
  let term : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ≥0∞ := fun i j z =>
    match orbOf i z j with
    | some z' => ENNReal.ofReal (K i j z) * f z'
    | none => 0
  have htermMeas : ∀ i j : Fin (2 ^ D), Measurable (term i j) := by
    intro i j
    have heq : term i j = fun z =>
        ENNReal.ofReal (K i j z) *
          (match orbOf i z j with | some z' => f z' | none => 0) := by
      funext z
      dsimp only [term]
      cases orbOf i z j <;> simp
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp (hKMeas i j)).mul
      (measurable_match_option (meas_partialIter s ((j.1 : ℤ) - (i.1 : ℤ))) hf)
  have hExpectMeas : Measurable (partialNutsOrbitExpect s.fwd s.bwd H valid bridgeOk D f) := by
    change Measurable fun z =>
      ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), term i j z
    exact (Finset.measurable_sum Finset.univ fun i _ =>
      Finset.measurable_sum Finset.univ fun j _ => htermMeas i j).const_mul _
  let ρterm : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ≥0∞ := fun i j z => ρ z * term i j z
  have hρtermMeas : ∀ i j : Fin (2 ^ D), Measurable (ρterm i j) :=
    fun i j => hρMeas.mul (htermMeas i j)
  let G : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ≥0∞ := fun i j z' =>
    (match partialIter s.fwd s.bwd ((i.1 : ℤ) - (j.1 : ℤ)) z' with
     | some z => ρ z * ENNReal.ofReal (K i j z)
     | none => 0) * f z'
  have hGMeas : ∀ i j : Fin (2 ^ D), Measurable (G i j) := by
    intro i j
    have hinner : Measurable fun z => ρ z * ENNReal.ofReal (K i j z) :=
      hρMeas.mul (ENNReal.measurable_ofReal.comp (hKMeas i j))
    exact (measurable_match_option (meas_partialIter s ((i.1 : ℤ) - (j.1 : ℤ))) hinner).mul hf
  have hpairEq : ∀ i j : Fin (2 ^ D),
      ∫⁻ z, ρterm i j z ∂μ₀ = ∫⁻ z', G i j z' ∂μ₀ := by
    intro i j
    have hlhs : ∀ z, ρterm i j z =
        match partialIter s.fwd s.bwd ((j.1 : ℤ) - (i.1 : ℤ)) z with
        | some z' => G i j z'
        | none => 0 := by
      intro z
      dsimp only [ρterm, term, orbOf, G]
      cases hz : partialIter s.fwd s.bwd ((j.1 : ℤ) - (i.1 : ℤ)) z with
      | none => simp
      | some z' =>
        dsimp only
        have hrev : partialIter s.fwd s.bwd ((i.1 : ℤ) - (j.1 : ℤ)) z' = some z := by
          have hneg : -((j.1 : ℤ) - (i.1 : ℤ)) = (i.1 : ℤ) - (j.1 : ℤ) := by omega
          rw [← hneg]
          exact (partialIter_symm s ((j.1 : ℤ) - (i.1 : ℤ)) z z').mp hz
        rw [hrev]
        dsimp only
        rw [mul_assoc]
    have hrhs : ∀ z', G i j z' =
        match partialIter s.fwd s.bwd (-((j.1 : ℤ) - (i.1 : ℤ))) z' with
        | some _ => G i j z'
        | none => 0 := by
      intro z'
      have hneg : -((j.1 : ℤ) - (i.1 : ℤ)) = (i.1 : ℤ) - (j.1 : ℤ) := by omega
      rw [hneg]
      dsimp only [G]
      cases partialIter s.fwd s.bwd ((i.1 : ℤ) - (j.1 : ℤ)) z' <;> simp
    calc
      ∫⁻ z, ρterm i j z ∂μ₀
        = ∫⁻ z, (match partialIter s.fwd s.bwd ((j.1 : ℤ) - (i.1 : ℤ)) z with
            | some z' => G i j z' | none => 0) ∂μ₀ := lintegral_congr hlhs
      _ = ∫⁻ z', (match partialIter s.fwd s.bwd (-((j.1 : ℤ) - (i.1 : ℤ))) z' with
            | some _ => G i j z' | none => 0) ∂μ₀ :=
          partialIter_mp s ((j.1 : ℤ) - (i.1 : ℤ)) (G i j) (hGMeas i j)
      _ = ∫⁻ z', G i j z' ∂μ₀ := (lintegral_congr hrhs).symm
  have hGsum : ∀ (j : Fin (2 ^ D)) (z' : α),
      ∑ i : Fin (2 ^ D), G i j z' = ρ z' * f z' := by
    intro j z'
    have hwtPos : ∀ x : α, 0 < wt x := fun x => Real.exp_pos (-H x)
    obtain ⟨hK_nn, _, hK_inv⟩ :=
      partialOrbitStochastic_and_boltzmann valid bridgeOk D (orbOf j z') wt hwtPos
    have hG_rew : ∀ i : Fin (2 ^ D),
        G i j z' =
          ENNReal.ofReal
            (wOpt (orbOf j z' i) *
              partialNutsDoublingKernel valid bridgeOk D (orbOf j z') wt i j) * f z' := by
      intro i
      dsimp only [G, K]
      cases hstep : partialIter s.fwd s.bwd ((i.1 : ℤ) - (j.1 : ℤ)) z' with
      | none =>
        have horbi : orbOf j z' i = none := hstep
        simp [horbi, wOpt]
      | some z =>
        dsimp only
        have horbi : orbOf j z' i = some z := hstep
        have horbEq : orbOf i z = orbOf j z' :=
          (partialOrbit_eq_of_some s j i z' z hstep).symm
        rw [horbEq, horbi]
        dsimp only [wOpt, ρ, wt]
        rw [ENNReal.ofReal_mul (Real.exp_pos (-H z)).le]
    have hnn_term : ∀ i : Fin (2 ^ D),
        0 ≤ wOpt (orbOf j z' i) *
          partialNutsDoublingKernel valid bridgeOk D (orbOf j z') wt i j := by
      intro i
      have hwOpt_nn : 0 ≤ wOpt (orbOf j z' i) := by
        cases orbOf j z' i with
        | none => exact le_rfl
        | some x => exact (hwtPos x).le
      exact mul_nonneg hwOpt_nn (hK_nn i j)
    calc
      ∑ i : Fin (2 ^ D), G i j z'
        = ∑ i : Fin (2 ^ D),
            ENNReal.ofReal
              (wOpt (orbOf j z' i) *
                partialNutsDoublingKernel valid bridgeOk D (orbOf j z') wt i j) * f z' :=
          Finset.sum_congr rfl fun i _ => hG_rew i
      _ = (∑ i : Fin (2 ^ D),
            ENNReal.ofReal
              (wOpt (orbOf j z' i) *
                partialNutsDoublingKernel valid bridgeOk D (orbOf j z') wt i j)) * f z' := by
          rw [← Finset.sum_mul]
      _ = ENNReal.ofReal
            (∑ i : Fin (2 ^ D),
              wOpt (orbOf j z' i) *
                partialNutsDoublingKernel valid bridgeOk D (orbOf j z') wt i j) * f z' := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn_term i)]
      _ = ENNReal.ofReal (wOpt (orbOf j z' j)) * f z' := by
          rw [hK_inv j]
      _ = ρ z' * f z' := by
          have horbj : orbOf j z' j = some z' := by
            dsimp only [orbOf]
            rw [sub_self]
            rfl
          rw [horbj]
  have hInner :
      ∫⁻ z, ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), ρterm i j z ∂μ₀ =
        ∑ _j : Fin (2 ^ D), ∫⁻ z', ρ z' * f z' ∂μ₀ := by
    calc
      ∫⁻ z, ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), ρterm i j z ∂μ₀
        = ∑ i : Fin (2 ^ D), ∫⁻ z, ∑ j : Fin (2 ^ D), ρterm i j z ∂μ₀ :=
          lintegral_finsetSum Finset.univ fun i _ =>
            Finset.measurable_sum Finset.univ fun j _ => hρtermMeas i j
      _ = ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), ∫⁻ z, ρterm i j z ∂μ₀ :=
          Finset.sum_congr rfl fun i _ =>
            lintegral_finsetSum Finset.univ fun j _ => hρtermMeas i j
      _ = ∑ j : Fin (2 ^ D), ∑ i : Fin (2 ^ D), ∫⁻ z, ρterm i j z ∂μ₀ :=
          Finset.sum_comm
      _ = ∑ j : Fin (2 ^ D), ∑ i : Fin (2 ^ D), ∫⁻ z', G i j z' ∂μ₀ :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hpairEq i j
      _ = ∑ j : Fin (2 ^ D), ∫⁻ z', ∑ i : Fin (2 ^ D), G i j z' ∂μ₀ :=
          Finset.sum_congr rfl fun j _ =>
            (lintegral_finsetSum Finset.univ fun i _ => hGMeas i j).symm
      _ = ∑ j : Fin (2 ^ D), ∫⁻ z', ρ z' * f z' ∂μ₀ :=
          Finset.sum_congr rfl fun j _ => lintegral_congr (hGsum j)
  rw [lintegral_withDensity_eq_lintegral_mul μ₀ hρMeas hExpectMeas,
    lintegral_withDensity_eq_lintegral_mul μ₀ hρMeas hf]
  calc
    ∫⁻ z, ρ z * partialNutsOrbitExpect s.fwd s.bwd H valid bridgeOk D f z ∂μ₀
      = ∫⁻ z, ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), ρterm i j z ∂μ₀ := by
        refine lintegral_congr fun z => ?_
        change ρ z * (((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), term i j z) = _
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ *
          ∫⁻ z, ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), ρterm i j z ∂μ₀ := by
        rw [lintegral_const_mul _
          (Finset.measurable_sum Finset.univ fun i _ =>
            Finset.measurable_sum Finset.univ fun j _ => hρtermMeas i j)]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ _j : Fin (2 ^ D), ∫⁻ z', ρ z' * f z' ∂μ₀ := by
        rw [hInner]
    _ = ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * (((2 ^ D : ℕ) : ℝ≥0∞) * ∫⁻ z', ρ z' * f z' ∂μ₀) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = ∫⁻ z', ρ z' * f z' ∂μ₀ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
        · exact Nat.cast_ne_zero.mpr (by positivity)
        · exact ENNReal.natCast_ne_top _

/-! ## Target 4: `walnutsNutsCombinedInvariant` -/

theorem walnutsNutsCombinedInvariant : Cascade.walnutsNutsCombinedInvariant := by
  intro d step hMeas hMP hRev H hHMeas hHeven tol h kMax valid bridgeOk hKernMeas D
  obtain ⟨⟨s, hfwd, hbwd⟩⟩ :=
    walnutsPartialInvolutionBijection step hMeas hMP hRev H hHMeas hHeven tol h kMax
  have hInv := partialNutsOrbitInvariant volume s H hHMeas valid bridgeOk
    (by simpa only [hfwd, hbwd] using hKernMeas) D
  simpa only [hfwd, hbwd] using hInv

/-! ## S1 Bridge Extensions: Rust Selection/Stopping Order & Target-Marginal `π`-Invariance -/

/-- Arbitrary-depth Rust selection/stopping order (`nuts.rs:5088–5140`):
In `nuts_transition`, the symmetric merged energy-diameter guard (`diamOk`, passed as
`bridgeOk`) is checked *before* biased progressive proposal selection (`nuts.rs:5090–5101`),
while `check_merged_no_u_turn` (`turnOk`) is checked *after* proposal selection
(`nuts.rs:5113–5140`) to halt further doubling at depth `D + 2`.

Instantiating `partialNutsDoublingKernel` with `bridgeOk := diamOk` and putting `turnOk`
into `valid (d + 1)` establishes the exact symmetric arbitrary-depth behavior for every `D : ℕ`:
1. At depth `D + 1`, when both halves `totL, totR` are valid and `diamOk D totL totR` holds
   (even when `¬ turnOk D totL totR`), both cross-half directions (L→R and R→L) receive their
   exact biased-progressive probabilities.
2. At depth `D + 2`, for ANY extended orbit `orb2` containing `orb` as EITHER its left half
   OR its right half, `¬ valid (D + 1)` causes `canCross` to fail: EVERY cross-half transition
   (both L→R and R→L) has probability `0`, and within-half transitions in BOTH the left half
   and the right half preserve their depth `D + 1` kernels verbatim. -/
theorem rustOrderWalnutsNuts_arbitrary_depth {α : Type*}
    (diamOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (turnOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (leafOk : α → Prop) :
    let valid : ∀ d : ℕ, (Fin (2 ^ d) → α) → Prop :=
      Nat.rec (fun f => leafOk (f 0)) fun d prev f =>
        let fL : Fin (2 ^ d) → α := fun k => f ⟨k.1, by omega⟩
        let fR : Fin (2 ^ d) → α := fun k => f ⟨2 ^ d + k.1, by omega⟩
        prev fL ∧ prev fR ∧ diamOk d fL fR ∧ turnOk d fL fR
    ∀ (D : ℕ) (totL totR : Fin (2 ^ D) → α) (weight : α → ℝ),
      valid D totL → valid D totR →
      diamOk D totL totR → ¬ turnOk D totL totR →
      let orb : Fin (2 ^ (D + 1)) → Option α := fun k =>
        if hk : k.1 < 2 ^ D then some (totL ⟨k.1, hk⟩) else some (totR ⟨k.1 - 2 ^ D, by omega⟩)
      let sumL : ℝ := ∑ k : Fin (2 ^ D), weight (totL k)
      let sumR : ℝ := ∑ k : Fin (2 ^ D), weight (totR k)
      -- (1) Depth D+1 selects across the merge in both directions with exact biased-progressive probs
      ((∀ (i j : Fin (2 ^ (D + 1))), i.1 < 2 ^ D → ¬ j.1 < 2 ^ D →
          partialNutsDoublingKernel valid diamOk (D + 1) orb weight i j =
            min 1 (sumR / sumL) * (weight (totR ⟨j.1 - 2 ^ D, by omega⟩) / sumR)) ∧
       (∀ (i j : Fin (2 ^ (D + 1))) (hi : ¬ i.1 < 2 ^ D) (hj : j.1 < 2 ^ D),
          partialNutsDoublingKernel valid diamOk (D + 1) orb weight i j =
            min 1 (sumL / sumR) * (weight (totL ⟨j.1, hj⟩) / sumL))) ∧
      -- (2) Depth D+2: for EITHER left-half or right-half embedding of `orb`, both crossing
      -- directions have probability 0 and both halves preserve their depth D+1 kernels verbatim
      (∀ (orb2 : Fin (2 ^ (D + 2)) → Option α),
        ((∀ k : Fin (2 ^ (D + 1)),
            orb2 ⟨k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = orb k) ∨
         (∀ k : Fin (2 ^ (D + 1)),
            orb2 ⟨2 ^ (D + 1) + k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = orb k)) →
        (∀ (i j : Fin (2 ^ (D + 2))), i.1 < 2 ^ (D + 1) → ¬ j.1 < 2 ^ (D + 1) →
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j = 0) ∧
        (∀ (i j : Fin (2 ^ (D + 2))), ¬ i.1 < 2 ^ (D + 1) → j.1 < 2 ^ (D + 1) →
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j = 0) ∧
        (∀ (i j : Fin (2 ^ (D + 2))) (hi : i.1 < 2 ^ (D + 1)) (hj : j.1 < 2 ^ (D + 1)),
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j =
            partialNutsDoublingKernel valid diamOk (D + 1)
              (fun k => orb2 ⟨k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)
              weight ⟨i.1, hi⟩ ⟨j.1, hj⟩) ∧
        (∀ (i j : Fin (2 ^ (D + 2))) (hi : ¬ i.1 < 2 ^ (D + 1)) (hj : ¬ j.1 < 2 ^ (D + 1)),
          partialNutsDoublingKernel valid diamOk (D + 2) orb2 weight i j =
            partialNutsDoublingKernel valid diamOk (D + 1)
              (fun k => orb2 ⟨2 ^ (D + 1) + k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)
              weight ⟨i.1 - 2 ^ (D + 1), by have := i.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩
              ⟨j.1 - 2 ^ (D + 1), by have := j.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩)) := by
  intro valid D totL totR weight hL hR hdiam hnoturn orb sumL sumR
  have horbL : ∀ k : Fin (2 ^ D), orb ⟨k.1, by omega⟩ = some (totL k) := fun k => by
    simp [orb, k.2]
  have horbR : ∀ k : Fin (2 ^ D), orb ⟨2 ^ D + k.1, by omega⟩ = some (totR k) := fun k => by
    have hnot : ¬ (2 ^ D + k.1 < 2 ^ D) := by omega
    simp only [orb, hnot, ↓reduceDIte]
    congr 2
    ext
    dsimp
    omega
  have hcan1 : ∃ (tL tR : Fin (2 ^ D) → α),
      (∀ k : Fin (2 ^ D), orb ⟨k.1, by omega⟩ = some (tL k)) ∧
      (∀ k : Fin (2 ^ D), orb ⟨2 ^ D + k.1, by omega⟩ = some (tR k)) ∧
      valid D tL ∧ valid D tR ∧ diamOk D tL tR :=
    ⟨totL, totR, horbL, horbR, hL, hR, hdiam⟩
  have hnotValid1 : ∀ t : Fin (2 ^ (D + 1)) → α,
      (∀ k : Fin (2 ^ (D + 1)), orb k = some (t k)) → ¬ valid (D + 1) t := by
    intro t ht hv
    rcases hv with ⟨_, _, _, hturn⟩
    have htL : (fun k : Fin (2 ^ D) => t ⟨k.1, by omega⟩) = totL := by
      funext k
      have h1 := ht ⟨k.1, by omega⟩
      rw [horbL k] at h1
      exact (Option.some.inj h1).symm
    have htR : (fun k : Fin (2 ^ D) => t ⟨2 ^ D + k.1, by omega⟩) = totR := by
      funext k
      have h1 := ht ⟨2 ^ D + k.1, by omega⟩
      rw [horbR k] at h1
      exact (Option.some.inj h1).symm
    rw [htL, htR] at hturn
    exact hnoturn hturn
  constructor
  · constructor
    · intro i j hi hj
      unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_left hcan1]
      have hjEq : orb ⟨2 ^ D + (j.1 - 2 ^ D), by omega⟩ = some (totR ⟨j.1 - 2 ^ D, by omega⟩) := by
        have hnot : ¬ (2 ^ D + (j.1 - 2 ^ D) < 2 ^ D) := by omega
        simp only [orb, hnot, ↓reduceDIte]
        congr 2
        ext
        dsimp
        omega
      simp only [horbL, horbR, hjEq]
      rfl
    · intro i j hi hj
      unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_left hcan1]
      have hjEq : orb ⟨j.1, by omega⟩ = some (totL ⟨j.1, hj⟩) := horbL ⟨j.1, hj⟩
      simp only [horbL, horbR, hjEq]
      rfl
  · intro orb2 horb2
    have hnoCan2 : ¬ ∃ (tL tR : Fin (2 ^ (D + 1)) → α),
        (∀ k : Fin (2 ^ (D + 1)), orb2 ⟨k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = some (tL k)) ∧
        (∀ k : Fin (2 ^ (D + 1)), orb2 ⟨2 ^ (D + 1) + k.1, by have := k.2; have h2 : 2 ^ (D + 2) = 2 ^ (D + 1) * 2 := Nat.pow_succ 2 (D + 1); omega⟩ = some (tR k)) ∧
        valid (D + 1) tL ∧ valid (D + 1) tR ∧ diamOk (D + 1) tL tR := by
      rintro ⟨tL, tR, htL, htR, hvL, hvR, _⟩
      rcases horb2 with horb2L | horb2R
      · exact hnotValid1 tL (fun k => by rw [← horb2L k, htL k]) hvL
      · exact hnotValid1 tR (fun k => by rw [← horb2R k, htR k]) hvR
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      conv_lhs => unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_right hnoCan2]
    · intro i j hi hj
      conv_lhs => unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_right hnoCan2]
    · intro i j hi hj
      conv_lhs => unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_right hnoCan2]
    · intro i j hi hj
      conv_lhs => unfold partialNutsDoublingKernel
      dsimp only
      simp only [hi, hj, ↓reduceDIte]
      rw [ite_eq_right hnoCan2]

/-- Depth-1 specialization of `rustOrderWalnutsNuts_arbitrary_depth`: with equal weights,
valid singletons, valid merged energy-diameter, and a failed merged turn check, crossing
from index `0` to `1` has probability `1`, while `¬ valid 1` halts depth-2 crossing. -/
theorem rustOrderWalnutsNuts_selects_on_merged_turn {α : Type*}
    (diamOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (turnOk : ∀ d : ℕ, (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (leafOk : α → Prop) :
    let valid : ∀ d : ℕ, (Fin (2 ^ d) → α) → Prop :=
      Nat.rec (fun f => leafOk (f 0)) fun d prev f =>
        let fL : Fin (2 ^ d) → α := fun k => f ⟨k.1, by omega⟩
        let fR : Fin (2 ^ d) → α := fun k => f ⟨2 ^ d + k.1, by omega⟩
        prev fL ∧ prev fR ∧ diamOk d fL fR ∧ turnOk d fL fR
    ∀ (x y : α) (weight : α → ℝ),
      0 < weight x → weight y = weight x →
      leafOk x → leafOk y →
      diamOk 0 (fun _ => x) (fun _ => y) →
      ¬ turnOk 0 (fun _ => x) (fun _ => y) →
      let orb1 : Fin (2 ^ 1) → Option α := fun k => if k.1 = 0 then some x else some y
      partialNutsDoublingKernel valid diamOk 1 orb1 weight ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
        ¬ valid 1 (fun k => if k.1 = 0 then x else y) := by
  intro valid x y weight hwx hwy hx hy hdiam hnoturn orb1
  have hcan : ∃ (totL totR : Fin (2 ^ 0) → α),
      (∀ k : Fin (2 ^ 0), orb1 ⟨k.1, by omega⟩ = some (totL k)) ∧
      (∀ k : Fin (2 ^ 0), orb1 ⟨2 ^ 0 + k.1, by omega⟩ = some (totR k)) ∧
      valid 0 totL ∧ valid 0 totR ∧ diamOk 0 totL totR := by
    refine ⟨fun _ => x, fun _ => y, ?_, ?_, hx, hy, hdiam⟩
    · intro k
      simp [orb1]
    · intro k
      simp [orb1]
  constructor
  · unfold partialNutsDoublingKernel
    dsimp only
    have h0lt : (0 : ℕ) < 2 ^ 0 := by decide
    have h1nlt : ¬ ((1 : ℕ) < 2 ^ 0) := by decide
    simp only [h0lt, h1nlt, ↓reduceDIte]
    rw [ite_eq_left hcan]
    have hne : weight x ≠ 0 := hwx.ne'
    simp [orb1, hwy, div_self hne]
  · intro hv
    rcases hv with ⟨_, _, _, ht⟩
    have hL : (fun k : Fin (2 ^ 0) => if k.1 = 0 then x else y) = (fun _ => x) := by
      funext k
      simp
    have hR : (fun k : Fin (2 ^ 0) => if 2 ^ 0 + k.1 = 0 then x else y) = (fun _ => y) := by
      funext k
      simp
    have ht' : turnOk 0 (fun _ => x) (fun _ => y) := by
      simpa only [hL, hR] using ht
    exact hnoturn ht'

/-- `LowRankMetric.kineticEnergy` is even in momentum (`K(-p) = K(p)`), so any separable
Hamiltonian `H(q, p) = U(q) + M.kineticEnergy p` satisfies `H (momFlip z) = H z`. -/
theorem lowRankMetric_kinetic_even {d k : ℕ} (M : LowRankMetric d k) (p : Vec d) :
    M.kineticEnergy (-p) = M.kineticEnergy p := by
  unfold LowRankMetric.kineticEnergy
  have hw : M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ (-p)) = -(M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ p)) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg]
  rw [hw]
  have hsq : sqn (-(M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ p))) =
      sqn (M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ p)) := by
    simp [sqn]
  have hdot : ∀ a : Fin k,
      vecDot (M.basis a) (-(M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ p))) =
        -(vecDot (M.basis a) (M.blockLᵀ *ᵥ (M.sqrtDiagMat *ᵥ p))) := by
    intro a
    simp [vecDot, Finset.sum_neg_distrib]
  simp only [hsq, hdot, neg_sq]

private lemma measurable_partialNutsOrbitExpect {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    (s : PartialRevStep μ₀) (H : α → ℝ)
    (valid : ∀ (d : ℕ), (Fin (2 ^ d) → α) → Prop)
    (bridgeOk : ∀ (d : ℕ), (Fin (2 ^ d) → α) → (Fin (2 ^ d) → α) → Prop)
    (hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : α =>
        let orb : Fin (2 ^ D) → Option α := fun k => partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z
        partialNutsDoublingKernel valid bridgeOk D orb (fun x => Real.exp (-H x)) i j)
    (D : ℕ) {f : α → ℝ≥0∞} (hf : Measurable f) :
    Measurable (partialNutsOrbitExpect s.fwd s.bwd H valid bridgeOk D f) := by
  let orbOf : Fin (2 ^ D) → α → Fin (2 ^ D) → Option α :=
    fun i z k => partialIter s.fwd s.bwd ((k.1 : ℤ) - (i.1 : ℤ)) z
  let K : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ := fun i j z =>
    partialNutsDoublingKernel valid bridgeOk D (orbOf i z) (fun x => Real.exp (-H x)) i j
  let term : Fin (2 ^ D) → Fin (2 ^ D) → α → ℝ≥0∞ := fun i j z =>
    match orbOf i z j with
    | some z' => ENNReal.ofReal (K i j z) * f z'
    | none => 0
  have htermMeas : ∀ i j : Fin (2 ^ D), Measurable (term i j) := by
    intro i j
    have heq : term i j = fun z =>
        ENNReal.ofReal (K i j z) *
          (match orbOf i z j with | some z' => f z' | none => 0) := by
      funext z
      dsimp only [term]
      cases orbOf i z j <;> simp
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp (hKernMeas D i j)).mul
      (measurable_match_option (meas_partialIter s ((j.1 : ℤ) - (i.1 : ℤ))) hf)
  change Measurable fun z =>
    ((2 ^ D : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (2 ^ D), ∑ j : Fin (2 ^ D), term i j z
  exact (Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun j _ => htermMeas i j).const_mul _

/-- Full **WALNUTS-inside-NUTS target-marginal `π`-invariance**:
composing the phase-space WALNUTS-NUTS orbit (`walnutsNutsCombinedInvariant`) with independent
momentum refresh `p ~ μp` for a separable Hamiltonian `H (q, p) = U q + K p` (such as
`K = M.kineticEnergy` for a `LowRankMetric`) leaves the target marginal
`μθ = volume.withDensity (exp (-U ·))` strictly invariant! -/
theorem walnutsNutsTargetMarginalInvariant {d : ℕ}
    (step : ℝ → Vec d × Vec d → Vec d × Vec d)
    (hMeas : ∀ r, Measurable (step r))
    (hMP : ∀ r, MeasurePreserving (step r) volume volume)
    (hRev : ∀ r z, momFlip (step r (momFlip (step r z))) = z)
    (U K : Vec d → ℝ) (hUMeas : Measurable U) (hKMeas : Measurable K)
    (hKeven : ∀ p, K (-p) = K p)
    (Zp : ℝ) (hZp : 0 < Zp)
    (hProbP : IsProbabilityMeasure
      ((volume : Measure (Vec d)).withDensity fun p =>
        ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p))))
    (tol h : ℝ) (kMax : ℕ)
    (valid : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (bridgeOk : ∀ (m : ℕ), (Fin (2 ^ m) → Vec d × Vec d) → (Fin (2 ^ m) → Vec d × Vec d) → Prop)
    (hKernMeas : ∀ (D : ℕ) (i j : Fin (2 ^ D)),
      Measurable fun z : Vec d × Vec d =>
        let orb := fun k : Fin (2 ^ D) =>
          partialIter (walnutsFwd step (fun qp => U qp.1 + K qp.2) tol h kMax)
            (walnutsBwd step (fun qp => U qp.1 + K qp.2) tol h kMax)
            ((k.1 : ℤ) - (i.1 : ℤ)) z
        partialNutsDoublingKernel valid bridgeOk D orb
          (fun x => Real.exp (-(U x.1 + K x.2))) i j)
    (D : ℕ) :
    let H : Vec d × Vec d → ℝ := fun qp => U qp.1 + K qp.2
    let μθ : Measure (Vec d) :=
      (volume : Measure (Vec d)).withDensity fun q => ENNReal.ofReal (Real.exp (-U q))
    let μp : Measure (Vec d) :=
      (volume : Measure (Vec d)).withDensity fun p => ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p))
    IsInvariantOp μθ
      (nutsMarginalExpect μp
        (partialNutsOrbitExpect (walnutsFwd step H tol h kMax) (walnutsBwd step H tol h kMax)
          H valid bridgeOk D)) := by
  intro H μθ μp
  have hHMeas : Measurable H := (hUMeas.comp measurable_fst).add (hKMeas.comp measurable_snd)
  have hHeven : ∀ z : Vec d × Vec d, H (momFlip z) = H z := fun ⟨q, p⟩ => by
    simp [H, momFlip, hKeven p]
  have hPhaseInv : IsInvariantOp
      ((volume : Measure (Vec d × Vec d)).withDensity fun z => ENNReal.ofReal (Real.exp (-H z)))
      (partialNutsOrbitExpect (walnutsFwd step H tol h kMax) (walnutsBwd step H tol h kMax)
        H valid bridgeOk D) :=
    walnutsNutsCombinedInvariant step hMeas hMP hRev H hHMeas hHeven tol h kMax
      valid bridgeOk hKernMeas D
  obtain ⟨⟨s, hfwd, hbwd⟩⟩ :=
    walnutsPartialInvolutionBijection step hMeas hMP hRev H hHMeas hHeven tol h kMax
  have hTorbMeas : ∀ g : Vec d × Vec d → ℝ≥0∞, Measurable g →
      Measurable (partialNutsOrbitExpect (walnutsFwd step H tol h kMax)
        (walnutsBwd step H tol h kMax) H valid bridgeOk D g) := by
    intro g hg
    have hm := measurable_partialNutsOrbitExpect s H valid bridgeOk
      (by simpa only [hfwd, hbwd] using hKernMeas) D hg
    simpa only [hfwd, hbwd] using hm
  have hIterated : ∀ φ : Vec d × Vec d → ℝ≥0∞, Measurable φ →
      ∫⁻ q, (∫⁻ p, φ (q, p) ∂μp) ∂μθ =
        ENNReal.ofReal Zp⁻¹ *
          ∫⁻ qp, φ qp ∂((volume : Measure (Vec d × Vec d)).withDensity
            fun z => ENNReal.ofReal (Real.exp (-H z))) := by
    intro φ hφ
    have hρU : Measurable fun q : Vec d => ENNReal.ofReal (Real.exp (-U q)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hUMeas.neg)
    have hρK : Measurable fun p : Vec d => ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.measurable_exp.comp hKMeas.neg))
    have hρH : Measurable fun z : Vec d × Vec d => ENNReal.ofReal (Real.exp (-H z)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hHMeas.neg)
    have hProdEq : ∀ q p : Vec d,
        ENNReal.ofReal (Real.exp (-U q)) * (ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p)) =
          ENNReal.ofReal Zp⁻¹ * (ENNReal.ofReal (Real.exp (-H (q, p))) * φ (q, p)) := by
      intro q p
      have hZpPos : 0 ≤ Zp⁻¹ := inv_nonneg.mpr hZp.le
      have hExp : Real.exp (-H (q, p)) = Real.exp (-U q) * Real.exp (-K p) := by
        dsimp only [H]
        rw [neg_add, Real.exp_add]
      rw [hExp, ENNReal.ofReal_mul hZpPos, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    have hInner : ∀ q : Vec d,
        ∫⁻ p, φ (q, p) ∂μp =
          ∫⁻ p, ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p) ∂volume := fun q =>
      lintegral_withDensity_eq_lintegral_mul volume hρK (hφ.comp (measurable_const.prodMk measurable_id))
    simp_rw [hInner]
    have hOuterMeas : Measurable fun q : Vec d =>
        ∫⁻ p, ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p) ∂volume :=
      Measurable.lintegral_prod_right' ((hρK.comp measurable_snd).mul hφ)
    rw [lintegral_withDensity_eq_lintegral_mul volume hρU hOuterMeas]
    have hPull : ∀ q : Vec d,
        ENNReal.ofReal (Real.exp (-U q)) *
            ∫⁻ p, ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p) ∂volume =
          ∫⁻ p, ENNReal.ofReal (Real.exp (-U q)) *
            (ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p)) ∂volume := fun q =>
      (lintegral_const_mul _ (hρK.mul (hφ.comp (measurable_const.prodMk measurable_id)))).symm
    have hRewrite :
        ∫⁻ q, ENNReal.ofReal (Real.exp (-U q)) *
            ∫⁻ p, ENNReal.ofReal (Zp⁻¹ * Real.exp (-K p)) * φ (q, p) ∂volume ∂volume =
          ∫⁻ q, ∫⁻ p, ENNReal.ofReal Zp⁻¹ *
            (ENNReal.ofReal (Real.exp (-H (q, p))) * φ (q, p)) ∂volume ∂volume :=
      lintegral_congr fun q => (hPull q).trans (lintegral_congr fun p => hProdEq q p)
    simp only [Pi.mul_apply]
    rw [hRewrite]
    rw [← lintegral_prod (fun qp : Vec d × Vec d =>
        ENNReal.ofReal Zp⁻¹ * (ENNReal.ofReal (Real.exp (-H qp)) * φ qp))
        (measurable_const.mul (hρH.mul hφ)).aemeasurable]
    change ∫⁻ qp, ENNReal.ofReal Zp⁻¹ * (ENNReal.ofReal (Real.exp (-H qp)) * φ qp)
        ∂(volume : Measure (Vec d × Vec d)) = _
    rw [lintegral_const_mul _
          (show Measurable (fun qp : Vec d × Vec d => ENNReal.ofReal (Real.exp (-H qp)) * φ qp)
            from hρH.mul hφ),
      lintegral_withDensity_eq_lintegral_mul volume hρH hφ]
    rfl
  intro f hf
  let g : Vec d × Vec d → ℝ≥0∞ := fun qp => f qp.1
  have hg : Measurable g := hf.comp measurable_fst
  let Torb := partialNutsOrbitExpect (walnutsFwd step H tol h kMax)
    (walnutsBwd step H tol h kMax) H valid bridgeOk D
  calc
    ∫⁻ q, nutsMarginalExpect μp Torb f q ∂μθ
      = ∫⁻ q, (∫⁻ p, Torb g (q, p) ∂μp) ∂μθ := rfl
    _ = ENNReal.ofReal Zp⁻¹ *
          ∫⁻ qp, Torb g qp ∂((volume : Measure (Vec d × Vec d)).withDensity
            fun z => ENNReal.ofReal (Real.exp (-H z))) :=
        hIterated (Torb g) (hTorbMeas g hg)
    _ = ENNReal.ofReal Zp⁻¹ *
          ∫⁻ qp, g qp ∂((volume : Measure (Vec d × Vec d)).withDensity
            fun z => ENNReal.ofReal (Real.exp (-H z))) := by
        rw [hPhaseInv g hg]
    _ = ∫⁻ q, (∫⁻ p, f q ∂μp) ∂μθ := (hIterated g hg).symm
    _ = ∫⁻ q, f q * μp Set.univ ∂μθ := by simp [lintegral_const]
    _ = ∫⁻ q, f q ∂μθ := by simp

end Cascade.WalnutsNutsBridge
