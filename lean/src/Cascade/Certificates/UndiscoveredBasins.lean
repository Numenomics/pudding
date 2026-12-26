import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# How much start mass leads to basins that no search has found?

Cascade starts `n` independent searches ("lanes") and labels each by the basin
it ends in. The laws of the starts may differ.

## What is proven

1. Splitting labels further never lowers the number of singletons, with the
   exact change if one lane gets a label of its own.
2. The Good–Turing bound `U ≤ E[(singletons + 1) / (n + 1)]` holds for
   independent starts with different laws, and still holds for split labels.
3. The same for lane ends on any probability space: a measurable search applied
   to independent starts gives independent ends. If every lane hits a set of
   basins with probability at least `p`, all miss with probability at most
   `(1 - p) ^ n`.
4. If the best of several lanes is counted as one start, the bound fails for the
   law of a single lane (`best_of_four_breaks_goodTuring`).

## What the statements are about

* `U` is the probability that one more lane, whose law is that of a uniformly
  chosen old one, ends in an unseen basin. It is not posterior mass.
* Random numbers used inside a search belong to the start of that lane and have
  to be independent between lanes. If all lanes share a random number, such as
  one common pair offset, the lanes are independent only given that number. The
  bounds then hold for each fixed value of it, with `U` and `p` taken at that value.
* Winners of disjoint groups of lanes are independent starts, but of the law of
  a winner. The bound then concerns the basin of the next winner, and says
  nothing on basins that lanes find and winners hide.
* The label of a lane must be its true basin or a finer one. Two basins under one
  label may break the bound.
-/

namespace Cascade.Certificates.UndiscoveredBasins

open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

/-! ## 1. Singletons and labels -/

section Singletons

variable {ι β γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [DecidableEq γ]

/-- Number of indices whose label no other index has. -/
def singletonCount (f : ι → β) : ℕ :=
  (univ.filter fun i => ∀ j, j ≠ i → f j ≠ f i).card

/-- Number of indices with the same label as `i`, `i` included. -/
def classSize (f : ι → β) (i : ι) : ℕ :=
  (univ.filter fun j => f j = f i).card

/-- Splitting labels further never lowers the number of singletons. So any set
of explorers may get labels of their own. -/
theorem singletonCount_le_of_refines (f : ι → β) (g : ι → γ)
    (h : ∀ i j, g i = g j → f i = f j) : singletonCount f ≤ singletonCount g := by
  refine card_le_card fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact fun j hj hg => hi j hj (h j i hg)

/-- A new label for `i` alone adds nothing if `i` was a singleton, two if `i` was
in a pair (its partner becomes a singleton as well) and one otherwise. -/
theorem singletonCount_update_fresh (f : ι → β) (i : ι) (b : β)
    (hb : ∀ j, j ≠ i → f j ≠ b) :
    singletonCount (Function.update f i b) = singletonCount f +
      (if classSize f i = 1 then 0 else if classSize f i = 2 then 2 else 1) := by
  have hnew : ∀ j, (∀ k, k ≠ j → Function.update f i b k ≠ Function.update f i b j) ↔
      j = i ∨ ∀ k, k ≠ j → k ≠ i → f k ≠ f j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [true_or, iff_true]
      intro k hk
      rw [Function.update_of_ne hk, Function.update_self]
      exact hb k hk
    · simp only [hj, false_or, Function.update_of_ne hj]
      constructor
      · intro h k hk hki
        simpa [Function.update_of_ne hki] using h k hk
      · intro h k hk
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
          exact (hb j hj).symm
        · rw [Function.update_of_ne hki]
          exact h k hk hki
  have hset : (univ.filter fun j => ∀ k, k ≠ j →
      Function.update f i b k ≠ Function.update f i b j) =
      univ.filter fun j => j = i ∨ ∀ k, k ≠ j → k ≠ i → f k ≠ f j :=
    filter_congr fun j _ => hnew j
  have himem : i ∈ univ.filter fun j => f j = f i := by simp
  unfold singletonCount
  rw [hset]
  by_cases h1 : classSize f i = 1
  · rw [ite_eq_left h1, add_zero]
    have hcls : (univ.filter fun j => f j = f i) = {i} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      rw [ha] at himem ⊢
      rw [mem_singleton.mp himem]
    have hi : ∀ k, f k = f i → k = i := by
      intro k hk
      have : k ∈ univ.filter fun j => f j = f i := by simp [hk]
      rw [hcls] at this
      exact mem_singleton.mp this
    congr 1
    refine filter_congr fun j _ => ?_
    constructor
    · rintro (rfl | h)
      · exact fun k hk hf => hk (hi k hf)
      · intro k hk hf
        by_cases hki : k = i
        · subst hki
          exact hk (hi j hf.symm).symm
        · exact h k hk hki hf
    · exact fun h => Or.inr fun k hk _ => h k hk
  · rw [ite_eq_right h1]
    have hex : ∃ p, p ≠ i ∧ f p = f i := by
      by_contra hno
      push Not at hno
      refine h1 (card_eq_one.mpr ⟨i, ?_⟩)
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => by_contra fun hne => hno j hne hj, fun hj => by rw [hj]⟩
    obtain ⟨p, hpi, hpf⟩ := hex
    have hi_old : i ∉ univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j := by
      simp only [mem_filter, mem_univ, true_and, not_forall]
      exact ⟨p, hpi, fun h => h hpf⟩
    by_cases h2 : classSize f i = 2
    · rw [ite_eq_left h2]
      have hcls : ∀ k, f k = f i → k = i ∨ k = p := by
        have hsub : ({i, p} : Finset ι) ⊆ univ.filter fun j => f j = f i := by
          intro k hk
          rcases mem_insert.mp hk with rfl | hk
          · simp
          · simp [mem_singleton.mp hk, hpf]
        have heq := eq_of_subset_of_card_le hsub
          (by rw [card_pair hpi.symm]; exact h2.le)
        intro k hk
        have : k ∈ univ.filter fun j => f j = f i := by simp [hk]
        rw [← heq] at this
        simpa using this
      have hp_old : p ∉ univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j := by
        simp only [mem_filter, mem_univ, true_and, not_forall]
        exact ⟨i, hpi.symm, fun h => h hpf.symm⟩
      have hip : i ∉ insert p (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j) := by
        rw [mem_insert, not_or]
        exact ⟨hpi.symm, hi_old⟩
      rw [show (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j).card + 2 =
        (insert i (insert p (univ.filter fun j => ∀ k, k ≠ j → f k ≠ f j))).card by
          rw [card_insert_of_notMem hip, card_insert_of_notMem hp_old]]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hji : f j = f i
          · rcases hcls j hji with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · refine Or.inr (Or.inr fun k hk hf => ?_)
            by_cases hki : k = i
            · subst hki
              exact hji hf.symm
            · exact h k hk hki hf
      · rintro (h | rfl | h)
        · exact Or.inl h
        · refine Or.inr fun k hk hki hf => ?_
          rcases hcls k (hf.trans hpf) with h' | h'
          · exact hki h'
          · exact hk h'
        · exact Or.inr fun k hk _ => h k hk
    · rw [ite_eq_right h2, ← card_insert_of_notMem hi_old]
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hj : j = i
          · exact Or.inl hj
          refine Or.inr fun k hk hf => ?_
          by_cases hki : k = i
          · subst hki
            refine h2 ?_
            have : (univ.filter fun l => f l = f k) = {k, j} := by
              ext l
              simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
              constructor
              · intro hl
                by_contra hne
                rw [not_or] at hne
                exact h l hne.2 hne.1 (hl.trans hf)
              · rintro (rfl | rfl)
                · rfl
                · exact hf.symm
            rw [classSize, this, card_pair (Ne.symm hj)]
          · exact h k hk hki hf
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr fun k hk _ => h k hk

/-- A label of its own for one index never lowers the number of singletons. -/
theorem singletonCount_le_update_fresh (f : ι → β) (i : ι) (b : β)
    (hb : ∀ j, j ≠ i → f j ≠ b) :
    singletonCount f ≤ singletonCount (Function.update f i b) := by
  rw [singletonCount_update_fresh f i b hb]
  exact Nat.le_add_right _ _

end Singletons

/-! ## 2. Good–Turing for independent starts with different laws -/

section GoodTuring

variable {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- Average probability of basin `b` over the starts. -/
noncomputable def pooled (q : Fin n → β → ℝ) (b : β) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, q i b

/-- Expected pooled mass of the basins that no start hits. -/
noncomputable def unseenMass (q : Fin n → β → ℝ) : ℝ :=
  ∑ b, pooled q b * ∏ i, (1 - q i b)

/-- Closed form of the expected number of singletons. -/
noncomputable def singletonMass (q : Fin n → β → ℝ) : ℝ :=
  ∑ b, ∑ i, q i b * ∏ j ∈ univ.erase i, (1 - q j b)

/-- Mean of `F` if start `i` lands in basin `b` with probability `q i b`,
independently of the others. -/
noncomputable def expect (q : Fin n → β → ℝ) (F : (Fin n → β) → ℝ) : ℝ :=
  ∑ w : Fin n → β, (∏ i, q i (w i)) * F w

omit [DecidableEq β] in
theorem expect_prod (q h : Fin n → β → ℝ) :
    expect q (fun w => ∏ i, h i (w i)) = ∏ i, ∑ c, q i c * h i c := by
  unfold expect
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => prod_mul_distrib.symm

omit [DecidableEq β] in
theorem expect_sum {κ : Type*} (s : Finset κ) (q : Fin n → β → ℝ)
    (F : κ → (Fin n → β) → ℝ) :
    expect q (fun w => ∑ a ∈ s, F a w) = ∑ a ∈ s, expect q (F a) := by
  unfold expect
  simp only [mul_sum]
  exact sum_comm

omit [DecidableEq β] in
theorem expect_const_mul (q : Fin n → β → ℝ) (c : ℝ) (F : (Fin n → β) → ℝ) :
    expect q (fun w => c * F w) = c * expect q F := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun w _ => by ring

omit [DecidableEq β] in
theorem expect_const (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) (c : ℝ) :
    expect q (fun _ => c) = c := by
  have h := expect_prod q (fun _ _ => 1)
  simp only [prod_const_one, mul_one, hsum] at h
  have h2 := expect_const_mul q c (fun _ => 1)
  rw [h] at h2
  simpa using h2

omit [DecidableEq β] in
theorem expect_mono (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    {F G : (Fin n → β) → ℝ} (h : ∀ w, F w ≤ G w) : expect q F ≤ expect q G :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (prod_nonneg fun i _ => hq0 i _)

theorem sum_mul_ne_ite (p : β → ℝ) (hp : ∑ c, p c = 1) (b : β) :
    ∑ c, p c * (if c ≠ b then 1 else 0) = 1 - p b := by
  have h : ∀ c, p c * (if c ≠ b then 1 else 0) = p c - if c = b then p c else 0 := by
    intro c
    by_cases hc : c = b <;> simp [hc]
  simp only [h, sum_sub_distrib, hp, sum_ite_eq', mem_univ, ite_true]

/-- `unseenMass` is the expected pooled mass of the unseen basins. -/
theorem expect_unseen (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) :
    expect q (fun w => ∑ b, pooled q b * if ∀ i, w i ≠ b then 1 else 0) = unseenMass q := by
  rw [expect_sum, unseenMass]
  refine sum_congr rfl fun b _ => ?_
  rw [expect_const_mul]
  congr 1
  have h : (fun w : Fin n → β => if ∀ i, w i ≠ b then (1 : ℝ) else 0) =
      fun w => ∏ i, if w i ≠ b then (1 : ℝ) else 0 := by
    funext w
    rw [prod_boole]
    simp
  rw [h, expect_prod q (fun _ c => if c ≠ b then 1 else 0)]
  exact prod_congr rfl fun i _ => sum_mul_ne_ite (q i) (hsum i) b

/-- `singletonMass` is the expected number of starts that are alone in their basin. -/
theorem expect_singletonCount (q : Fin n → β → ℝ) (hsum : ∀ i, ∑ b, q i b = 1) :
    expect q (fun w => (singletonCount w : ℝ)) = singletonMass q := by
  let h : Fin n → β → Fin n → β → ℝ := fun i b j c =>
    if j = i then (if c = b then 1 else 0) else (if c ≠ b then 1 else 0)
  have hcount : (fun w : Fin n → β => (singletonCount w : ℝ)) =
      fun w => ∑ b, ∑ i, ∏ j, h i b j (w j) := by
    funext w
    rw [sum_comm, singletonCount, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have hterm : ∀ b, ∏ j, h i b j (w j) =
        (if w i = b then 1 else 0) * ∏ j ∈ univ.erase i, if w j ≠ b then (1 : ℝ) else 0 := by
      intro b
      rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [h]
      · exact prod_congr rfl fun j hj => by simp [h, ne_of_mem_erase hj]
    simp only [hterm, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [prod_boole]
    simp
  rw [hcount, expect_sum, singletonMass]
  refine sum_congr rfl fun b _ => ?_
  rw [expect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_prod q (h i b), ← mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp [h]
  · refine prod_congr rfl fun j hj => ?_
    simp only [h, ite_eq_right (ne_of_mem_erase hj)]
    exact sum_mul_ne_ite (q j) (hsum j) b

omit [DecidableEq β] in
/-- The gap between expected singletons and `n` times the unseen mass. -/
theorem singletonMass_sub_unseenMass (q : Fin n → β → ℝ) :
    singletonMass q - n * unseenMass q =
      ∑ b, ∑ i, q i b ^ 2 * ∏ j ∈ univ.erase i, (1 - q j b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [singletonMass]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [singletonMass, unseenMass, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [pooled, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn', one_mul, sum_mul,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ (fun j => 1 - q j b) (mem_univ i)]
    ring

omit [DecidableEq β] in
/-- `n U` is at most the expected number of singletons. Only `q i b ≤ 1` is
needed, neither a common law nor a total mass of one. -/
theorem mul_unseenMass_le_singletonMass (q : Fin n → β → ℝ) (hq1 : ∀ i b, q i b ≤ 1) :
    n * unseenMass q ≤ singletonMass q := by
  rw [← sub_nonneg, singletonMass_sub_unseenMass]
  exact sum_nonneg fun b _ => sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => sub_nonneg.mpr (hq1 j b))

omit [DecidableEq β] in
/-- Starts with different laws miss no more mass than the same number of starts
from the pooled law. -/
theorem unseenMass_le_pooled (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hq1 : ∀ i b, q i b ≤ 1) :
    unseenMass q ≤ ∑ b, pooled q b * (1 - pooled q b) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [unseenMass, pooled]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (sum_nonneg fun i _ => hq0 i b))
    have hz : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ 1 - q i b :=
      fun i _ => sub_nonneg.mpr (hq1 i b)
    have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (n : ℝ)⁻¹)
      (fun i => 1 - q i b) (fun _ _ => by positivity) (by simp [hn']) hz
    rw [Real.finsetProd_rpow _ _ hz] at h
    have hmean : ∑ i, (n : ℝ)⁻¹ * (1 - q i b) = 1 - pooled q b := by
      rw [← mul_sum, sum_sub_distrib, pooled]
      simp [mul_sub, hn']
    rw [hmean] at h
    have hprod : 0 ≤ ∏ i, (1 - q i b) := prod_nonneg hz
    calc ∏ i, (1 - q i b) = ((∏ i, (1 - q i b)) ^ (n : ℝ)⁻¹) ^ n :=
          (Real.rpow_inv_natCast_pow hprod hn.ne').symm
      _ ≤ (1 - pooled q b) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) h n

omit [DecidableEq β] in
theorem unseenMass_le_one (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hsum : ∀ i, ∑ b, q i b = 1) : unseenMass q ≤ 1 := by
  have hq1 : ∀ i b, q i b ≤ 1 := fun i b =>
    (single_le_sum (fun c _ => hq0 i c) (mem_univ b)).trans (hsum i).le
  calc unseenMass q ≤ ∑ b, pooled q b :=
        sum_le_sum fun b _ => mul_le_of_le_one_right
          (mul_nonneg (by positivity) (sum_nonneg fun i _ => hq0 i b))
          (prod_le_one₀ (fun i _ => sub_nonneg.mpr (hq1 i b)) fun i _ => by linarith [hq0 i b])
    _ = (n : ℝ)⁻¹ * n := by
        unfold pooled
        rw [← mul_sum, sum_comm]
        simp [hsum]
    _ ≤ 1 := inv_mul_le_one

/-- The Good–Turing bound still holds in expectation if labels are split further,
for instance if each explorer in doubt gets a label of its own. The split may
depend on the outcome. -/
theorem unseenMass_le_expect_goodTuring_of_refines {γ : Type*} [DecidableEq γ]
    (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b) (hsum : ∀ i, ∑ b, q i b = 1)
    (label : (Fin n → β) → Fin n → γ)
    (hlabel : ∀ w i j, label w i = label w j → w i = w j) :
    unseenMass q ≤
      expect q (fun w => ((singletonCount (label w) : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have hq1 : ∀ i b, q i b ≤ 1 := fun i b =>
    (single_le_sum (fun c _ => hq0 i c) (mem_univ b)).trans (hsum i).le
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsingle : expect q (fun w => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) =
      (singletonMass q + 1) / ((n : ℝ) + 1) := by
    rw [← expect_singletonCount q hsum]
    have h1 : (fun w : Fin n → β => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) =
        fun w => ((n : ℝ) + 1)⁻¹ * ∑ a ∈ (univ : Finset Bool),
          (if a then (singletonCount w : ℝ) else 1) := by
      funext w
      simp [div_eq_inv_mul]
    rw [h1, expect_const_mul, expect_sum]
    simp [expect_const q hsum, div_eq_inv_mul]
  calc unseenMass q ≤ (singletonMass q + 1) / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hpos]
        linarith [mul_unseenMass_le_singletonMass q hq1, unseenMass_le_one q hq0 hsum]
    _ = _ := hsingle.symm
    _ ≤ _ := expect_mono q hq0 fun w => by
        have := singletonCount_le_of_refines w (label w) (hlabel w)
        gcongr

/-- `U ≤ E[(singletons + 1) / (n + 1)]` for independent starts with different laws. -/
theorem unseenMass_le_expect_goodTuring (q : Fin n → β → ℝ) (hq0 : ∀ i b, 0 ≤ q i b)
    (hsum : ∀ i, ∑ b, q i b = 1) :
    unseenMass q ≤ expect q (fun w => ((singletonCount w : ℝ) + 1) / ((n : ℝ) + 1)) :=
  unseenMass_le_expect_goodTuring_of_refines q hq0 hsum (fun w => w) fun _ _ _ h => h

end GoodTuring

/-! ## 3. Lanes on a probability space -/

section Lanes

variable {n : ℕ} {β S Ω : Type*} [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Probability that lane `i` ends in basin `b`. -/
noncomputable def laneLaw (μ : Measure Ω) (Y : Fin n → Ω → β) (i : Fin n) (b : β) : ℝ :=
  (μ.map (Y i)).real {b}

omit [Fintype β] [MeasurableSingletonClass β] [IsProbabilityMeasure μ] in
theorem laneLaw_nonneg (Y : Fin n → Ω → β) (i : Fin n) (b : β) : 0 ≤ laneLaw μ Y i b :=
  measureReal_nonneg

theorem laneLaw_sum (Y : Fin n → Ω → β) (hY : ∀ i, Measurable (Y i)) (i : Fin n) :
    ∑ b, laneLaw μ Y i b = 1 := by
  have : IsProbabilityMeasure (μ.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).mpr inferInstance
  simp [laneLaw]

/-- The mean over independent lane ends is the finite sum `expect`. -/
theorem integral_eq_expect (Y : Fin n → Ω → β) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (F : (Fin n → β) → ℝ) :
    ∫ ω, F (fun i => Y i ω) ∂μ = expect (laneLaw μ Y) F := by
  have hprob : ∀ i, IsProbabilityMeasure (μ.map (Y i)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (hY i).aemeasurable).mpr inferInstance
  have hmeas : Measurable fun ω => fun i => Y i ω := Measurable.of_eval hY
  have hF : AEStronglyMeasurable F (μ.map fun ω => fun i => Y i ω) :=
    (measurable_of_finite F).aestronglyMeasurable
  rw [← integral_map hmeas.aemeasurable hF,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).mp hind,
    integral_fintype Integrable.of_finite, expect]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

omit [Fintype β] [MeasurableSingletonClass β] [IsProbabilityMeasure μ] in
/-- Searches applied to independent starts give independent ends. The start `X i`
may contain the random numbers that lane `i` uses. -/
theorem laneEnds_iIndepFun (X : Fin n → Ω → S) (hind : iIndepFun X μ)
    (search : Fin n → S → β) (hs : ∀ i, Measurable (search i)) :
    iIndepFun (fun i ω => search i (X i ω)) μ :=
  hind.comp search hs

/-- The Good–Turing bound for lane ends, with labels that may split basins. -/
theorem laneEnds_unseenMass_le [DecidableEq β] {γ : Type*} [DecidableEq γ]
    (X : Fin n → Ω → S) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (search : Fin n → S → β) (hs : ∀ i, Measurable (search i))
    (label : (Fin n → β) → Fin n → γ)
    (hlabel : ∀ w i j, label w i = label w j → w i = w j) :
    unseenMass (laneLaw μ fun i ω => search i (X i ω)) ≤
      ∫ ω, ((singletonCount (label fun i => search i (X i ω)) : ℝ) + 1) / ((n : ℝ) + 1) ∂μ := by
  have hY : ∀ i, Measurable fun ω => search i (X i ω) := fun i => (hs i).comp (hX i)
  rw [integral_eq_expect (fun i ω => search i (X i ω)) hY
    (laneEnds_iIndepFun X hind search hs)
    (fun w => ((singletonCount (label w) : ℝ) + 1) / ((n : ℝ) + 1))]
  exact unseenMass_le_expect_goodTuring_of_refines _ (laneLaw_nonneg _) (laneLaw_sum _ hY)
    label hlabel

omit [Fintype β] [MeasurableSingletonClass β] in
/-- If each of `n` independent lanes ends in `G` with probability at least `p`,
all miss `G` with probability at most `(1 - p) ^ n`. -/
theorem lanes_all_miss_le (Y : Fin n → Ω → β) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) {G : Set β} (hG : MeasurableSet G) {p : ℝ}
    (hp : ∀ i, p ≤ μ.real (Y i ⁻¹' G)) :
    μ.real (⋂ i, Y i ⁻¹' Gᶜ) ≤ (1 - p) ^ n := by
  have h := hind.measure_inter_preimage_eq_mul univ (sets := fun _ => Gᶜ) fun _ _ => hG.compl
  simp only [mem_univ, Set.iInter_true] at h
  rw [measureReal_def, h, ENNReal.toReal_prod]
  calc ∏ i, (μ (Y i ⁻¹' Gᶜ)).toReal ≤ ∏ _i : Fin n, (1 - p) := by
        refine prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => ?_
        have hc := probReal_compl_eq_one_sub (μ := μ) (hY i hG)
        rw [Set.preimage_compl, ← measureReal_def, hc]
        linarith [hp i]
    _ = (1 - p) ^ n := by simp

end Lanes

/-! ## 4. The best of several lanes is not one start -/

/-- A lane that ends in either of two basins with probability one half. -/
noncomputable def coinLaw : Bool → ℝ := fun _ => 1 / 2

/-- Basin of the best of four lanes if basin `true` has the better value. -/
def bestOfFour (v : Fin 4 → Bool) : Bool := decide (∃ i, v i = true)

/-- Law of the basin of the best of four lanes. -/
noncomputable def bestLaw (b : Bool) : ℝ :=
  expect (fun _ : Fin 4 => coinLaw) fun v => if bestOfFour v = b then 1 else 0

theorem bestLaw_false : bestLaw false = 1 / 16 := by
  have h : (fun v : Fin 4 → Bool => if bestOfFour v = false then (1 : ℝ) else 0) =
      fun v => ∏ i, if v i = false then (1 : ℝ) else 0 := by
    funext v
    rw [prod_boole]
    simp [bestOfFour]
  rw [bestLaw, h, expect_prod (fun _ : Fin 4 => coinLaw) (fun _ c => if c = false then 1 else 0)]
  norm_num [coinLaw]

theorem bestLaw_true : bestLaw true = 15 / 16 := by
  have h := expect_const (fun _ : Fin 4 => coinLaw) (fun _ => by norm_num [coinLaw]) 1
  have h2 := expect_sum (univ : Finset Bool) (fun _ : Fin 4 => coinLaw)
    (fun b v => if bestOfFour v = b then 1 else 0)
  simp only [sum_ite_eq, mem_univ, ite_true] at h2
  rw [h, Fintype.sum_bool] at h2
  have h3 := bestLaw_false
  unfold bestLaw at h3 ⊢
  linarith

/-- Two counted starts, each the best of four lanes. The unseen mass of a single
lane exceeds the Good–Turing value computed from the two winners. -/
theorem best_of_four_breaks_goodTuring :
    expect (fun _ : Fin 2 => bestLaw)
        (fun w => ((singletonCount w : ℝ) + 1) / (((2 : ℕ) : ℝ) + 1)) <
      expect (fun _ : Fin 2 => bestLaw)
        (fun w => ∑ b, coinLaw b * if ∀ i, w i ≠ b then 1 else 0) := by
  have hsum : ∀ F : (Fin 2 → Bool) → ℝ, ∑ w, F w =
      F ![true, true] + F ![true, false] + F ![false, true] + F ![false, false] := by
    intro F
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [finTwoArrowEquiv, add_assoc]
  have h1 : singletonCount ![true, true] = 0 := by decide
  have h2 : singletonCount ![true, false] = 2 := by decide
  have h3 : singletonCount ![false, true] = 2 := by decide
  have h4 : singletonCount ![false, false] = 0 := by decide
  unfold expect
  rw [hsum, hsum]
  dsimp only
  rw [h1, h2, h3, h4]
  simp [Fin.prod_univ_two, Fin.forall_fin_two, bestLaw_true, bestLaw_false, coinLaw]
  norm_num

end Cascade.Certificates.UndiscoveredBasins
