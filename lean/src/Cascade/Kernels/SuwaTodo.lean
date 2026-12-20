import Cascade.Specs.Milestone2Spec
import Mathlib.MeasureTheory.Function.Floor

/-!
# Suwa–Todo (2010) Geometric Allocation & Route F Pool-MCMC

Proves all 6 Slice 3 frozen target statements from `Cascade.Milestone2Spec`:
1. `suwa_todo_row_sum`
2. `suwa_todo_global_balance`
3. `suwa_todo_zero_rejection`
4. `suwa_todo_rejection_free`
5. `suwa_todo_closed_form`
6. `suwa_todo_pool_mcmc_invariant`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Cascade.SuwaTodo

/-! ### Prefix sums and partition of `[0, 1)` -/

section PrefixPartition

variable {p : ℕ} (w : Fin p → ℝ)

private theorem prefixSum_zero : prefixSum w 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_succ (i : Fin p) :
    prefixSum w (i.1 + 1) = prefixSum w i.1 + w i := by
  unfold prefixSum
  have hpt : ∀ j : Fin p,
      (if (j : ℕ) < i.1 + 1 then w j else 0) =
        (if (j : ℕ) < i.1 then w j else 0) + (if j = i then w j else 0) := by
    intro j
    by_cases hlt : (j : ℕ) < i.1
    · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt' : (j : ℕ) < i.1 + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt', hne]
    · by_cases heq : j = i
      · subst heq
        simp
      · have hne_val : (j : ℕ) ≠ i.1 := fun h => heq (Fin.ext h)
        have hlt' : ¬ (j : ℕ) < i.1 + 1 := by omega
        simp [hlt, hlt', heq]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

private theorem prefixSum_of_ge {k : ℕ} (hk : p ≤ k) :
    prefixSum w k = ∑ j : Fin p, w j := by
  unfold prefixSum
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j : ℕ) < k := lt_of_lt_of_le j.2 hk
  simp [hj]

private theorem prefixSum_mono (hnn : ∀ i, 0 ≤ w i) : Monotone (prefixSum w) := by
  intro a b hab
  unfold prefixSum
  apply Finset.sum_le_sum
  intro j _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact hnn j
  · exact le_rfl

private theorem prefixSum_nonneg (hnn : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ≤ prefixSum w k := by
  rw [← prefixSum_zero w]
  exact prefixSum_mono w hnn (Nat.zero_le k)

private theorem prefixSum_le_sum (hnn : ∀ i, 0 ≤ w i) (k : ℕ) :
    prefixSum w k ≤ ∑ j : Fin p, w j := by
  unfold prefixSum
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact hnn j

private theorem prefixSum_one (hp : 0 < p) : prefixSum w 1 = w ⟨0, hp⟩ := by
  simpa [prefixSum_zero] using prefixSum_succ w ⟨0, hp⟩

private theorem stInterval_subset_Ico (hnn : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (i : Fin p) :
    stInterval w i ⊆ Set.Ico 0 1 := by
  intro x hx
  refine ⟨le_trans (prefixSum_nonneg w hnn i.1) hx.1, ?_⟩
  exact lt_of_lt_of_le hx.2 (by simpa [hsum] using prefixSum_le_sum w hnn (i.1 + 1))

private theorem stInterval_volume (i : Fin p) :
    volume (stInterval w i) = ENNReal.ofReal (w i) := by
  simp [stInterval, Real.volume_Ico, prefixSum_succ]

private theorem stInterval_pairwise_disjoint (hnn : ∀ i, 0 ≤ w i) :
    Pairwise fun i j : Fin p => Disjoint (stInterval w i) (stInterval w j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : prefixSum w (i.1 + 1) ≤ prefixSum w j.1 :=
      prefixSum_mono w hnn (Nat.succ_le_of_lt hlt)
    linarith [hxi.2, hxj.1]
  · have hle : prefixSum w (j.1 + 1) ≤ prefixSum w i.1 :=
      prefixSum_mono w hnn (Nat.succ_le_of_lt hgt)
    linarith [hxj.2, hxi.1]

private theorem exists_stInterval_of_lt_prefixSum (k : ℕ) (hk : k ≤ p) {x : ℝ}
    (hx0 : 0 ≤ x) (hxk : x < prefixSum w k) :
    ∃ i : Fin p, i.1 < k ∧ x ∈ stInterval w i := by
  induction k with
  | zero =>
    rw [prefixSum_zero] at hxk
    linarith
  | succ k ih =>
    by_cases hlt : x < prefixSum w k
    · obtain ⟨i, hik, hxi⟩ := ih (Nat.le_of_succ_le hk) hlt
      exact ⟨i, Nat.lt_succ_of_lt hik, hxi⟩
    · refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, ?_, hxk⟩
      exact le_of_not_gt hlt

private theorem iUnion_stInterval (hnn : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (⋃ i : Fin p, stInterval w i) = Set.Ico 0 1 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hxi⟩
    exact stInterval_subset_Ico w hnn hsum i hxi
  · intro hx
    have hxk : x < prefixSum w p := by
      rw [prefixSum_of_ge w le_rfl, hsum]
      exact hx.2
    obtain ⟨i, -, hxi⟩ := exists_stInterval_of_lt_prefixSum w p le_rfl hx.1 hxk
    exact ⟨i, hxi⟩

end PrefixPartition

/-! ### `wrapUnit` helpers -/

private theorem wrapUnit_mem_Ico (y : ℝ) : wrapUnit y ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩

private theorem measurable_wrapUnit : Measurable wrapUnit :=
  measurable_fract

private theorem wrapUnit_eq_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : wrapUnit y = y :=
  Int.fract_eq_self.2 ⟨h0, h1⟩

private theorem wrapUnit_eq_sub_one {y : ℝ} (h1 : 1 ≤ y) (h2 : y < 2) : wrapUnit y = y - 1 := by
  unfold wrapUnit
  have hfl : ⌊y⌋ = (1 : ℤ) := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [Int.fract, hfl]
  norm_num

private theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (le_of_not_ge hx)]

private theorem measurableSet_stFlow_set {p : ℕ} (hp : 0 < p) (w : Fin p → ℝ) (i j : Fin p) :
    MeasurableSet {x : ℝ | x ∈ stInterval w i ∧ wrapUnit (x + w ⟨0, hp⟩) ∈ stInterval w j} := by
  have h1 : MeasurableSet (stInterval w i) := measurableSet_Ico
  have h2 : MeasurableSet {x : ℝ | wrapUnit (x + w ⟨0, hp⟩) ∈ stInterval w j} :=
    measurableSet_Ico.preimage (measurable_wrapUnit.comp (measurable_id.add_const _))
  exact h1.inter h2

/-! ### S3.1: Row-sum stochasticity -/

theorem suwa_todo_row_sum : Cascade.Milestone2Spec.suwa_todo_row_sum := by
  intro p w hw i
  set hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
  let A : Fin p → Set ℝ := fun j =>
    {x : ℝ | x ∈ stInterval w i ∧ wrapUnit (x + w ⟨0, hp0⟩) ∈ stInterval w j}
  have hmeas : ∀ j, MeasurableSet (A j) := fun j => measurableSet_stFlow_set hp0 w i j
  have hdisj : Pairwise fun j k => Disjoint (A j) (A k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    exact Set.disjoint_left.1 (stInterval_pairwise_disjoint w hw.nonneg hjk) hxj.2 hxk.2
  have hunion : (⋃ j : Fin p, A j) = stInterval w i := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hxi, _⟩; exact hxi
    · intro hxi
      have hmem : wrapUnit (x + w ⟨0, hp0⟩) ∈ ⋃ j : Fin p, stInterval w j := by
        rw [iUnion_stInterval w hw.nonneg hw.sum_one]
        exact wrapUnit_mem_Ico _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
      exact ⟨j, hxi, hj⟩
  change ∑ j : Fin p, volume (A j) = ENNReal.ofReal (w i)
  rw [← measure_biUnion_finset (s := Finset.univ)
    (fun a _ b _ hab => hdisj hab) (fun a _ => hmeas a)]
  simp only [Finset.mem_univ, Set.iUnion_true]
  rw [hunion, stInterval_volume]

/-! ### S3.2: Column-sum global balance -/

theorem suwa_todo_global_balance : Cascade.Milestone2Spec.suwa_todo_global_balance := by
  intro p w hw j
  set hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
  set w0 : ℝ := w ⟨0, hp0⟩
  have hw0_nn : 0 ≤ w0 := hw.nonneg ⟨0, hp0⟩
  have hw0_le : w0 ≤ 1 := by
    have := prefixSum_le_sum w hw.nonneg 1
    rwa [prefixSum_one w hp0, hw.sum_one] at this
  let B : Fin p → Set ℝ := fun i =>
    {x : ℝ | x ∈ stInterval w i ∧ wrapUnit (x + w0) ∈ stInterval w j}
  have hmeasB : ∀ i, MeasurableSet (B i) := fun i => measurableSet_stFlow_set hp0 w i j
  have hdisjB : Pairwise fun i k => Disjoint (B i) (B k) := by
    intro i k hik
    rw [Set.disjoint_left]
    intro x hxi hxk
    exact Set.disjoint_left.1 (stInterval_pairwise_disjoint w hw.nonneg hik) hxi.1 hxk.1
  let S : Set ℝ := {x : ℝ | x ∈ Set.Ico 0 1 ∧ wrapUnit (x + w0) ∈ stInterval w j}
  have hunionB : (⋃ i : Fin p, B i) = S := by
    ext x
    simp only [Set.mem_iUnion, B, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hxi, hxj⟩
      exact ⟨stInterval_subset_Ico w hw.nonneg hw.sum_one i hxi, hxj⟩
    · rintro ⟨hx01, hxj⟩
      have hmem : x ∈ ⋃ i : Fin p, stInterval w i := by
        rw [iUnion_stInterval w hw.nonneg hw.sum_one]
        exact hx01
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
      exact ⟨i, hi, hxj⟩
  let S₁ : Set ℝ := (fun x => x + w0) ⁻¹' (stInterval w j ∩ Set.Ico w0 1)
  let S₂ : Set ℝ := (fun x => x + (w0 - 1)) ⁻¹' (stInterval w j ∩ Set.Ico 0 w0)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext x
    simp only [S, S₁, S₂, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxj⟩
      by_cases hlt : x + w0 < 1
      · left
        have hwrap : wrapUnit (x + w0) = x + w0 := wrapUnit_eq_self (by linarith) hlt
        rw [hwrap] at hxj
        exact ⟨hxj, by linarith, hlt⟩
      · right
        have hge : 1 ≤ x + w0 := le_of_not_gt hlt
        have hwrap : wrapUnit (x + w0) = x + w0 - 1 := wrapUnit_eq_sub_one hge (by linarith)
        have hwrap' : wrapUnit (x + w0) = x + (w0 - 1) := by linarith
        rw [hwrap'] at hxj
        exact ⟨hxj, by linarith, by linarith⟩
    · rintro (⟨hxj, hxlo, hxhi⟩ | ⟨hxj, hxlo, hxhi⟩)
      · have hwrap : wrapUnit (x + w0) = x + w0 := wrapUnit_eq_self (by linarith) hxhi
        exact ⟨⟨by linarith, by linarith⟩, by rwa [hwrap]⟩
      · have hwrap : wrapUnit (x + w0) = x + w0 - 1 :=
          wrapUnit_eq_sub_one (by linarith) (by linarith)
        have hwrap' : wrapUnit (x + w0) = x + (w0 - 1) := by linarith
        exact ⟨⟨by linarith, by linarith⟩, by rwa [hwrap']⟩
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hmeasS₂ : MeasurableSet S₂ :=
    (measurableSet_Ico.inter measurableSet_Ico).preimage (measurable_id.add_const _)
  have hvolS₁ : volume S₁ = volume (stInterval w j ∩ Set.Ico w0 1) :=
    measure_preimage_add_right volume w0 (stInterval w j ∩ Set.Ico w0 1)
  have hvolS₂ : volume S₂ = volume (stInterval w j ∩ Set.Ico 0 w0) :=
    measure_preimage_add_right volume (w0 - 1) (stInterval w j ∩ Set.Ico 0 w0)
  have hdisjT : Disjoint (stInterval w j ∩ Set.Ico w0 1) (stInterval w j ∩ Set.Ico 0 w0) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2.1, hy2.2.2]
  have hunionT : (stInterval w j ∩ Set.Ico w0 1) ∪ (stInterval w j ∩ Set.Ico 0 w0) =
      stInterval w j := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      have hy01 : y ∈ Set.Ico 0 1 := stInterval_subset_Ico w hw.nonneg hw.sum_one j hy
      by_cases hlt : y < w0
      · right; exact ⟨hy, hy01.1, hlt⟩
      · left; exact ⟨hy, le_of_not_gt hlt, hy01.2⟩
  change ∑ i : Fin p, volume (B i) = ENNReal.ofReal (w j)
  rw [← measure_biUnion_finset (s := Finset.univ)
    (fun a _ b _ hab => hdisjB hab) (fun a _ => hmeasB a)]
  simp only [Finset.mem_univ, Set.iUnion_true]
  rw [hunionB, hS_eq,
    measure_union hdisjS hmeasS₂, hvolS₁, hvolS₂,
    ← measure_union hdisjT (measurableSet_Ico.inter measurableSet_Ico),
    hunionT, stInterval_volume]

/-! ### S3.5: Closed-form Suwa–Todo flow -/

theorem suwa_todo_closed_form : Cascade.Milestone2Spec.suwa_todo_closed_form := by
  intro p w hw hp0 i j
  set w0 : ℝ := w ⟨0, hp0⟩
  have hw0_nn : 0 ≤ w0 := hw.nonneg ⟨0, hp0⟩
  have hw0_le : w0 ≤ 1 := by
    have := prefixSum_le_sum w hw.nonneg 1
    rwa [prefixSum_one w hp0, hw.sum_one] at this
  set a : ℝ := prefixSum w i.1 + w0
  set b : ℝ := prefixSum w (i.1 + 1) + w0
  set c : ℝ := prefixSum w j.1
  set d : ℝ := prefixSum w (j.1 + 1)
  have hc0 : 0 ≤ c := prefixSum_nonneg w hw.nonneg j.1
  have hd1 : d ≤ 1 := by
    have := prefixSum_le_sum w hw.nonneg (j.1 + 1)
    rwa [hw.sum_one] at this
  have hSi0 : 0 ≤ prefixSum w i.1 := prefixSum_nonneg w hw.nonneg i.1
  have hSi1 : prefixSum w (i.1 + 1) ≤ 1 := by
    have := prefixSum_le_sum w hw.nonneg (i.1 + 1)
    rwa [hw.sum_one] at this
  let E : Set ℝ := {x : ℝ | x ∈ stInterval w i ∧ wrapUnit (x + w0) ∈ stInterval w j}
  let E₁ : Set ℝ := (fun x => x + w0) ⁻¹' (Set.Ico a b ∩ Set.Ico c d)
  let E₂ : Set ℝ := (fun x => x + (w0 - 1)) ⁻¹' (Set.Ico (a - 1) (b - 1) ∩ Set.Ico c d)
  have hE_eq : E = E₁ ∪ E₂ := by
    ext x
    simp only [E, E₁, E₂, stInterval, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hxi1, hxi2⟩, hxj1, hxj2⟩
      by_cases hlt : x + w0 < 1
      · left
        have hwrap : wrapUnit (x + w0) = x + w0 := wrapUnit_eq_self (by linarith) hlt
        rw [hwrap] at hxj1 hxj2
        exact ⟨⟨by linarith, by linarith⟩, hxj1, hxj2⟩
      · right
        have hge : 1 ≤ x + w0 := le_of_not_gt hlt
        have hwrap : wrapUnit (x + w0) = x + w0 - 1 := wrapUnit_eq_sub_one hge (by linarith)
        rw [hwrap] at hxj1 hxj2
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · have hwrap : wrapUnit (x + w0) = x + w0 :=
          wrapUnit_eq_self (by linarith) (by linarith)
        rw [hwrap]
        exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
      · have hwrap : wrapUnit (x + w0) = x + w0 - 1 :=
          wrapUnit_eq_sub_one (by linarith) (by linarith)
        rw [hwrap]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hdisjE : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [E₁, E₂, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2
    linarith [hx1.2.2, hx2.2.1, hc0, hd1]
  have hmeasE₂ : MeasurableSet E₂ :=
    (measurableSet_Ico.inter measurableSet_Ico).preimage (measurable_id.add_const _)
  have hvolE₁ : volume E₁ = ENNReal.ofReal (max 0 (min b d - max a c)) := by
    rw [measure_preimage_add_right volume w0, Set.Ico_inter_Ico, Real.volume_Ico,
      ofReal_max_zero]
  have hvolE₂ : volume E₂ = ENNReal.ofReal (max 0 (min (b - 1) d - max (a - 1) c)) := by
    rw [measure_preimage_add_right volume (w0 - 1), Set.Ico_inter_Ico, Real.volume_Ico,
      ofReal_max_zero]
  change volume E = ENNReal.ofReal (stClosedForm hp0 w i j)
  rw [hE_eq, measure_union hdisjE hmeasE₂, hvolE₁, hvolE₂,
    ← ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _)]
  rfl

/-! ### S3.3: Zero-rejection optimality -/

theorem suwa_todo_zero_rejection : Cascade.Milestone2Spec.suwa_todo_zero_rejection := by
  intro p w hw
  set hp0 : 0 < p := lt_of_lt_of_le (by decide) hw.hp
  set w0 : ℝ := w ⟨0, hp0⟩
  have hw0_nn : 0 ≤ w0 := hw.nonneg ⟨0, hp0⟩
  have hw0_le : w0 ≤ 1 := by
    have := prefixSum_le_sum w hw.nonneg 1
    rwa [prefixSum_one w hp0, hw.sum_one] at this
  constructor
  · intro i hi
    rw [suwa_todo_closed_form p w hw i i]
    unfold stClosedForm
    have hne : i ≠ ⟨0, hp0⟩ := fun h => hi (congrArg Fin.val h)
    have hwi_le : w i ≤ w0 := hw.antitone (Fin.mk_le_mk.2 (Nat.zero_le i.1))
    have hsum2 : w0 + w i ≤ 1 := by
      have hsub : ({⟨0, hp0⟩, i} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw.nonneg k)
      rw [Finset.sum_pair hne.symm, hw.sum_one] at hle
      exact hle
    have hsucc : prefixSum w (i.1 + 1) = prefixSum w i.1 + w i := prefixSum_succ w i
    have hterm1 : max 0 (min (prefixSum w (i.1 + 1) + w0) (prefixSum w (i.1 + 1)) -
        max (prefixSum w i.1 + w0) (prefixSum w i.1)) = 0 := by
      apply max_eq_left
      have h1 : min (prefixSum w (i.1 + 1) + w0) (prefixSum w (i.1 + 1)) ≤ prefixSum w (i.1 + 1) :=
        min_le_right _ _
      have h2 : prefixSum w i.1 + w0 ≤ max (prefixSum w i.1 + w0) (prefixSum w i.1) :=
        le_max_left _ _
      linarith
    have hterm2 : max 0 (min (prefixSum w (i.1 + 1) + w0 - 1) (prefixSum w (i.1 + 1)) -
        max (prefixSum w i.1 + w0 - 1) (prefixSum w i.1)) = 0 := by
      apply max_eq_left
      have h1 : min (prefixSum w (i.1 + 1) + w0 - 1) (prefixSum w (i.1 + 1)) ≤
          prefixSum w (i.1 + 1) + w0 - 1 := min_le_left _ _
      have h2 : prefixSum w i.1 ≤ max (prefixSum w i.1 + w0 - 1) (prefixSum w i.1) :=
        le_max_right _ _
      linarith
    change ENNReal.ofReal
      (max 0 (min (prefixSum w (i.1 + 1) + w0) (prefixSum w (i.1 + 1)) -
        max (prefixSum w i.1 + w0) (prefixSum w i.1)) +
       max 0 (min (prefixSum w (i.1 + 1) + w0 - 1) (prefixSum w (i.1 + 1)) -
        max (prefixSum w i.1 + w0 - 1) (prefixSum w i.1))) = 0
    rw [hterm1, hterm2]
    simp
  · rw [suwa_todo_closed_form p w hw ⟨0, hp0⟩ ⟨0, hp0⟩]
    unfold stClosedForm
    have hS0 : prefixSum w 0 = 0 := prefixSum_zero w
    have hS1 : prefixSum w 1 = w0 := prefixSum_one w hp0
    have hmin1 : min (w0 + w0) w0 = w0 := min_eq_right (by linarith)
    have hmin2 : min (w0 + w0 - 1) w0 = 2 * w0 - 1 := by
      rw [min_eq_left (by linarith)]; ring
    have hmax2 : max (w0 - 1) 0 = 0 := max_eq_right (by linarith)
    change ENNReal.ofReal
      (max 0 (min (prefixSum w 1 + w0) (prefixSum w 1) -
        max (prefixSum w 0 + w0) (prefixSum w 0)) +
       max 0 (min (prefixSum w 1 + w0 - 1) (prefixSum w 1) -
        max (prefixSum w 0 + w0 - 1) (prefixSum w 0))) =
      ENNReal.ofReal (max 0 (2 * w0 - 1))
    simp [hS0, hS1, hmin1, hmin2, hmax2]

/-! ### S3.4: Rejection-free regime -/

theorem suwa_todo_rejection_free : Cascade.Milestone2Spec.suwa_todo_rejection_free := by
  intro p w hw hp0 hw0_half i
  obtain ⟨hpos, hzero⟩ := suwa_todo_zero_rejection p w hw
  by_cases hi : i.1 = 0
  · have hi_eq : i = ⟨0, hp0⟩ := Fin.ext hi
    rw [hi_eq, hzero]
    have hle : 2 * w ⟨0, hp0⟩ - 1 ≤ 0 := by linarith
    simp [max_eq_left hle]
  · exact hpos i hi

/-! ### S3.6: Route F Pool-MCMC `π`-invariance -/

theorem suwa_todo_pool_mcmc_invariant : Cascade.Milestone2Spec.suwa_todo_pool_mcmc_invariant := by
  intro d P hP q0_dens γ hq0_meas hγ_meas hq0_pf hq0_int K_pool hK_meas hK_equiv hK_bal f hf
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 1 := ⟨P - 1, by omega⟩
  let q0m : Measure (Vec d) := volume.withDensity q0_dens
  have hq0_prob : IsProbabilityMeasure q0m :=
    ⟨by simp [q0m, withDensity_apply _ MeasurableSet.univ, hq0_int]⟩
  let μ_rest : Measure (Fin n → Vec d) := Measure.pi (fun _ : Fin n => q0m)
  let μP : Measure (Fin (n + 1) → Vec d) := Measure.pi (fun _ : Fin (n + 1) => q0m)
  let W : Vec d → ℝ≥0∞ := fun z => γ z / q0_dens z
  have hW_meas : Measurable W := hγ_meas.div hq0_meas
  have hW_mul : ∀ z, q0_dens z * W z = γ z := fun z =>
    ENNReal.mul_div_cancel (hq0_pf z).1 (hq0_pf z).2
  -- Helper: `∫⁻ z, h z ∂(volume.withDensity γ) = ∫⁻ z, W z * h z ∂q0m`
  have hγ_to_q0 : ∀ (h : Vec d → ℝ≥0∞), Measurable h →
      ∫⁻ z, h z ∂(volume.withDensity γ) = ∫⁻ z, W z * h z ∂q0m := by
    intro h hh
    have hWh : Measurable fun z => W z * h z := hW_meas.mul hh
    simp only [q0m]
    rw [lintegral_withDensity_eq_lintegral_mul _ hγ_meas hh,
      lintegral_withDensity_eq_lintegral_mul _ hq0_meas hWh]
    congr 1
    funext z
    simp only [Pi.mul_apply, ← mul_assoc, hW_mul z]
  -- Define the pool integrand `G i pool = W (pool i) * ∑ j, K_pool pool i j * f (pool j)`
  let G : Fin (n + 1) → (Fin (n + 1) → Vec d) → ℝ≥0∞ := fun i pool =>
    W (pool i) * ∑ j : Fin (n + 1), K_pool pool i j * f (pool j)
  have hG_meas : ∀ i, Measurable (G i) := fun i =>
    (hW_meas.comp (measurable_pi_apply i)).mul
      (Finset.measurable_sum _ fun j _ =>
        (hK_meas i j).mul (hf.comp (measurable_pi_apply j)))
  -- Step 1: Identify `cons` with `MeasurableEquiv.piFinSuccAbove ... 0` inverse
  let eCons : (Vec d × (Fin n → Vec d)) ≃ᵐ (Fin (n + 1) → Vec d) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Vec d) 0).symm
  have heCons_mp : MeasurePreserving eCons (q0m.prod μ_rest) μP :=
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => q0m) 0).symm
  have heCons_apply : ∀ (z0 : Vec d) (rest : Fin n → Vec d) (idx : Fin (n + 1)),
      eCons (z0, rest) idx =
        if h : idx.1 = 0 then z0 else rest ⟨idx.1 - 1, by omega⟩ := by
    intro z0 rest idx
    refine Fin.cases ?_ ?_ idx
    · simp [eCons, MeasurableEquiv.piFinSuccAbove]
    · intro k
      simp [eCons, MeasurableEquiv.piFinSuccAbove]
  -- Step 2: Rewrite LHS as `∫⁻ pool, G 0 pool ∂μP`
  let H : Vec d × (Fin n → Vec d) → ℝ≥0∞ := fun p =>
    ∑ j : Fin (n + 1), K_pool (eCons p) 0 j * f (eCons p j)
  have hH_meas : Measurable H :=
    Finset.measurable_sum _ fun j _ =>
      ((hK_meas 0 j).comp eCons.measurable).mul
        (hf.comp ((measurable_pi_apply j).comp eCons.measurable))
  have hPool_eq : ∀ z0 : Vec d,
      poolMcmcExpect (by omega) q0m K_pool f z0 = ∫⁻ rest, H (z0, rest) ∂μ_rest := by
    intro z0
    unfold poolMcmcExpect
    congr 1
    funext rest
    have hpool : (fun idx : Fin (n + 1) =>
        if h : idx.1 = 0 then z0 else rest ⟨idx.1 - 1, by omega⟩) = eCons (z0, rest) := by
      funext idx; exact (heCons_apply z0 rest idx).symm
    apply Finset.sum_congr rfl
    intro j _
    simp only [hpool, ← heCons_apply z0 rest j]
    rfl
  have hPool_meas : Measurable (poolMcmcExpect (by omega) q0m K_pool f) := by
    have hfun : poolMcmcExpect (by omega) q0m K_pool f = fun z0 => ∫⁻ rest, H (z0, rest) ∂μ_rest :=
      funext hPool_eq
    rw [hfun]
    exact hH_meas.lintegral_prod_right'
  have hLHS : ∫⁻ z0, poolMcmcExpect (by omega) q0m K_pool f z0 ∂(volume.withDensity γ) =
      ∫⁻ pool, G 0 pool ∂μP := by
    rw [hγ_to_q0 _ hPool_meas]
    simp_rw [hPool_eq]
    have hpush : ∀ z0, W z0 * ∫⁻ rest, H (z0, rest) ∂μ_rest =
        ∫⁻ rest, G 0 (eCons (z0, rest)) ∂μ_rest := by
      intro z0
      have hHz : Measurable fun rest => H (z0, rest) :=
        hH_meas.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hHz]
      congr 1
    simp_rw [hpush]
    rw [← lintegral_prod (fun p => G 0 (eCons p)) ((hG_meas 0).comp eCons.measurable).aemeasurable]
    exact heCons_mp.lintegral_comp (hG_meas 0)
  -- Step 3: Symmetry under swapping slot `0` and slot `i`
  have hsym : ∀ i : Fin (n + 1), ∫⁻ pool, G i pool ∂μP = ∫⁻ pool, G 0 pool ∂μP := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let eSwap : (Fin (n + 1) → Vec d) ≃ᵐ (Fin (n + 1) → Vec d) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => Vec d) σ
    have heSwap_mp : MeasurePreserving eSwap μP μP :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => q0m) σ
    have hcomp : ∀ pool, G 0 (eSwap pool) = G i pool := by
      intro pool
      have heSwap_eq : eSwap pool = pool ∘ σ.symm := by
        funext k
        simp [eSwap, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
      have hσ_symm : σ.symm = σ := Equiv.symm_swap 0 i
      rw [heSwap_eq, hσ_symm]
      simp only [G, Function.comp_apply, σ, Equiv.swap_apply_left]
      congr 1
      have hsum_eq :
          (∑ j : Fin (n + 1), K_pool (pool ∘ Equiv.swap 0 i) 0 j * f (pool (Equiv.swap 0 i j))) =
          ∑ j : Fin (n + 1), K_pool pool i (Equiv.swap 0 i j) * f (pool (Equiv.swap 0 i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hK_equiv (Equiv.swap 0 i) pool 0 j, Equiv.swap_apply_left]
      rw [hsum_eq]
      exact Equiv.sum_comp (Equiv.swap 0 i) (fun k => K_pool pool i k * f (pool k))
    calc ∫⁻ pool, G i pool ∂μP
        = ∫⁻ pool, G 0 (eSwap pool) ∂μP := by simp_rw [hcomp]
      _ = ∫⁻ pool, G 0 pool ∂μP := heSwap_mp.lintegral_comp (hG_meas 0)
  -- Step 4: Sum over `i`, apply global balance `hK_bal`, and project each `j`
  have hsum_lhs : ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ pool, G 0 pool ∂μP =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z, f z ∂(volume.withDensity γ) := by
    calc ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ pool, G 0 pool ∂μP
        = ∑ _i : Fin (n + 1), ∫⁻ pool, G 0 pool ∂μP := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin (n + 1), ∫⁻ pool, G i pool ∂μP := by
          apply Finset.sum_congr rfl; intro i _; exact (hsym i).symm
      _ = ∫⁻ pool, ∑ i : Fin (n + 1), G i pool ∂μP :=
          (lintegral_finsetSum _ fun i _ => hG_meas i).symm
      _ = ∫⁻ pool, ∑ j : Fin (n + 1), W (pool j) * f (pool j) ∂μP := by
          congr 1
          funext pool
          simp only [G, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          exact hK_bal pool j
      _ = ∑ j : Fin (n + 1), ∫⁻ pool, W (pool j) * f (pool j) ∂μP :=
          lintegral_finsetSum _ fun j _ =>
            (hW_meas.comp (measurable_pi_apply j)).mul (hf.comp (measurable_pi_apply j))
      _ = ∑ _j : Fin (n + 1), ∫⁻ z, W z * f z ∂q0m := by
          apply Finset.sum_congr rfl
          intro j _
          have hmp : MeasurePreserving (Function.eval j) μP q0m :=
            MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) => q0m) j
          exact hmp.lintegral_comp (hW_meas.mul hf)
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z, W z * f z ∂q0m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z, f z ∂(volume.withDensity γ) := by
          rw [hγ_to_q0 f hf]
  -- Step 5: Cancel `n + 1`
  rw [hLHS]
  have hne0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnetop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  exact (ENNReal.mul_right_inj hne0 hnetop).1 hsum_lhs

end Cascade.SuwaTodo
