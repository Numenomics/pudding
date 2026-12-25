import Cascade.Certificates.CrownCert
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# CROWN-OS* Sweep-Line Balanced BSP & Blockwise CertifiedCore Invariance

Formalizes the mathematical foundations for Win #23:

1. **1D Sweep-Line Guillotine Lemma** (`sweep_active_eq_straddling_card`,
   `sweep_active_eq_zero_iff_guillotine`, `sweep_closed_open_partition_card`):
   For finite non-degenerate intervals `[lo_i, hi_i]` (`lo_i < hi_i`), accumulating `+1` for
   every opening `lo_i < s` and `-1` for every closing `hi_i ≤ s` (equivalently sorting
   endpoint events `(hi_i, -1)` before `(lo_i, +1)` at tied coordinates) equals the exact
   number of strictly straddling intervals `|{i | lo_i < s ∧ s < hi_i}|`. Consequently
   `active(s) = 0` iff no interval strictly straddles `s`, in which case the closed count
   equals the left partition size and the remaining intervals lie strictly to the right.

2. **Exact Axis-Aligned Partition Soundness & Completeness**
   (`guillotine_partition_disjoint`, `guillotine_cross_disjoint`,
   `guillotine_exact_partition_iff`, `leaf_duplicate_implies_overlap`,
   `clamped_cut_overlap_iff`, `clamped_cut_cover_iff`, `clamped_cut_exact_partition_iff`):
   - A guillotine cut partitions boxes into disjoint left and right subsets whose boxes are
     automatically pairwise interior-disjoint across the cut, and the full box set is an exact
     pairwise-disjoint covering of `B` iff the left and right subsets are exact coverings of
     `B_L` and `B_R`.
   - At a leaf where one cell contains `B` and another cell overlaps the interior of `B`, the
     two cells necessarily strictly overlap (soundness of reporting `OverlappingOrInvalidCell`).
   - Across an arbitrary (non-guillotine) cut `s ∈ (bLo k, bHi k)`, clamping straddling boxes
     to `B_L` and `B_R` preserves both strict pairwise disjointness and exact coverage as an
     equivalence (soundness & completeness on arbitrary non-guillotine tilings such as 2D
     pinwheels).

3. **Blockwise Factorized Partition / Independence Lemma**
   (`blockwise_prod_perm_invariant`, `blockwise_log_sum_perm_invariant`,
   `blockwise_log_prod_eq_sum_log`, `blockwise_tv_survival_perm_invariant`,
   `blockwise_ordered_collection_invariant`):
   Independent block evaluations collected in deterministic index order `0 .. B-1` yield
   identical normalizing-constant products, log-evidence sums, TV survival bounds, and
   ordered output lists under any parallel evaluation permutation.
-/

noncomputable section

open Real Set Finset
open scoped BigOperators

namespace Cascade.Certificates.CrownOsSweepLineBsp

open Cascade

/-! ## Section 1: 1D Sweep-Line Guillotine Lemma -/

/-- Number of intervals opened strictly before `s`: `|{i | lo i < s}|`. -/
def sweepOpened {n : ℕ} (lo : Fin n → ℝ) (s : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => lo i < s).card

/-- Number of intervals closed at or before `s`: `|{i | hi i ≤ s}|`. -/
def sweepClosed {n : ℕ} (hi : Fin n → ℝ) (s : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => hi i ≤ s).card

/-- Number of intervals strictly straddling `s`: `|{i | lo i < s ∧ s < hi i}|`. -/
def sweepStraddling {n : ℕ} (lo hi : Fin n → ℝ) (s : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => lo i < s ∧ s < hi i).card

/-- Signed sweep-line accumulator at coordinate `s`:
`+1` for every opening `lo_i < s` and `-1` for every closing `hi_i ≤ s`
(processing closures `(hi_i, -1)` before openings `(lo_i, +1)` at ties). -/
def sweepActiveInt {n : ℕ} (lo hi : Fin n → ℝ) (s : ℝ) : ℤ :=
  (∑ i : Fin n, if lo i < s then (1 : ℤ) else 0) +
  (∑ i : Fin n, if hi i ≤ s then (-1 : ℤ) else 0)

/-- The opened set decomposes as the disjoint union of the closed set and the straddling set. -/
private lemma opened_eq_closed_union_straddling {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ i, lo i < hi i) (s : ℝ) :
    (Finset.univ.filter fun i : Fin n => lo i < s) =
      (Finset.univ.filter fun i : Fin n => hi i ≤ s) ∪
      (Finset.univ.filter fun i : Fin n => lo i < s ∧ s < hi i) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hlo
    rcases le_or_gt (hi i) s with hle | hgt
    · exact Or.inl hle
    · exact Or.inr ⟨hlo, hgt⟩
  · rintro (hle | ⟨hlo, _⟩)
    · exact lt_of_lt_of_le (hlt i) hle
    · exact hlo

/-- The signed sweep-line active count equals the exact cardinality of strictly straddling
intervals `|{i | lo_i < s ∧ s < hi_i}|`. -/
theorem sweep_active_eq_straddling_card {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ i, lo i < hi i) (s : ℝ) :
    sweepActiveInt lo hi s = (sweepStraddling lo hi s : ℤ) := by
  unfold sweepActiveInt sweepStraddling
  have h1 : (∑ i : Fin n, if lo i < s then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun i : Fin n => lo i < s).card : ℤ) := by
    rw [Finset.sum_boole]
  have h2 : (∑ i : Fin n, if hi i ≤ s then (-1 : ℤ) else 0) =
      -((Finset.univ.filter fun i : Fin n => hi i ≤ s).card : ℤ) := by
    have hneg : ∀ i : Fin n,
        (if hi i ≤ s then (-1 : ℤ) else 0) = -(if hi i ≤ s then (1 : ℤ) else 0) := by
      intro i; split_ifs <;> simp
    simp_rw [hneg, Finset.sum_neg_distrib, Finset.sum_boole]
  rw [h1, h2]
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => hi i ≤ s)
      (Finset.univ.filter fun i : Fin n => lo i < s ∧ s < hi i) := by
    rw [Finset.disjoint_filter]
    intro i _ hle hstr
    linarith [hstr.2]
  have hcard : (Finset.univ.filter fun i : Fin n => lo i < s).card =
      (Finset.univ.filter fun i : Fin n => hi i ≤ s).card +
      (Finset.univ.filter fun i : Fin n => lo i < s ∧ s < hi i).card := by
    rw [opened_eq_closed_union_straddling hlt s, Finset.card_union_of_disjoint hdisj]
  omega

/-- Exact guillotine characterization: `sweepActiveInt lo hi s = 0` iff no interval
strictly straddles `s` (`∀ i, hi i ≤ s ∨ s ≤ lo i`). -/
theorem sweep_active_eq_zero_iff_guillotine {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ i, lo i < hi i) (s : ℝ) :
    sweepActiveInt lo hi s = 0 ↔ ∀ i : Fin n, hi i ≤ s ∨ s ≤ lo i := by
  rw [sweep_active_eq_straddling_card hlt s]
  unfold sweepStraddling
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    have hi_not := h (Finset.mem_univ i)
    push Not at hi_not
    rcases lt_or_ge (lo i) s with hlo | hge
    · exact Or.inl (hi_not hlo)
    · exact Or.inr hge
  · intro h i _
    rintro ⟨hlo, hhi⟩
    rcases h i with hle | hge <;> linarith

/-- At any guillotine cut (`sweepActiveInt lo hi s = 0`), the closed count `|{i | hi_i ≤ s}|`
and right count `|{i | s ≤ lo_i}|` sum to `n` and partition `Fin n`. -/
theorem sweep_closed_open_partition_card {n : ℕ} {lo hi : Fin n → ℝ}
    (hlt : ∀ i, lo i < hi i) {s : ℝ} (hguil : sweepActiveInt lo hi s = 0) :
    sweepClosed hi s + (Finset.univ.filter fun i : Fin n => s ≤ lo i).card = n := by
  have hno := (sweep_active_eq_zero_iff_guillotine hlt s).mp hguil
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => hi i ≤ s)
      (Finset.univ.filter fun i : Fin n => s ≤ lo i) := by
    rw [Finset.disjoint_filter]
    intro i _ hle hge
    linarith [hlt i]
  have hunion :
      (Finset.univ.filter fun i : Fin n => hi i ≤ s) ∪
      (Finset.univ.filter fun i : Fin n => s ≤ lo i) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hno i
  unfold sweepClosed
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: Exact Axis-Aligned Partition Soundness & Completeness -/

/-- A finite indexed family of boxes `(cellLo, cellHi)` is an exact axis-aligned partition of
`[domLo, domHi]` when every box is non-degenerate and contained in `[domLo, domHi]`, the boxes
are pairwise interior-disjoint, and their union covers `[domLo, domHi]`. -/
structure IsExactBoxPartition {d : ℕ} {ι : Type*}
    (cellLo cellHi : ι → Vec d) (domLo domHi : Vec d) : Prop where
  nondeg : ∀ i j, cellLo i j < cellHi i j
  contained : ∀ i j, domLo j ≤ cellLo i j ∧ cellHi i j ≤ domHi j
  disjoint : ∀ i₁ i₂, i₁ ≠ i₂ →
    ¬ boxesOverlapStrictly (cellLo i₁) (cellHi i₁) (cellLo i₂) (cellHi i₂)
  covers : ∀ x, x ∈ boxSet domLo domHi → ∃ i, x ∈ boxSet (cellLo i) (cellHi i)

/-- A guillotine cut along axis `k` at coordinate `s` partitions the indices into two disjoint
sets `L = {i | cellHi i k ≤ s}` and `R = {i | s ≤ cellLo i k}`. -/
theorem guillotine_partition_disjoint {d n : ℕ} {cellLo cellHi : Fin n → Vec d}
    (hnondeg : ∀ i j, cellLo i j < cellHi i j) (k : Fin d) (s : ℝ) :
    Disjoint
      (Finset.univ.filter fun i : Fin n => cellHi i k ≤ s)
      (Finset.univ.filter fun i : Fin n => s ≤ cellLo i k) := by
  rw [Finset.disjoint_filter]
  intro i _ hle hge
  linarith [hnondeg i k]

/-- Every box on the left of a cut `s` (`aHi k ≤ s`) is strictly interior-disjoint from
every box on the right (`s ≤ bLo k`). -/
theorem guillotine_cross_disjoint {d : ℕ} {aLo aHi bLo bHi : Vec d}
    {k : Fin d} {s : ℝ} (hL : aHi k ≤ s) (hR : s ≤ bLo k) :
    ¬ boxesOverlapStrictly aLo aHi bLo bHi := by
  intro hov
  have hk := hov k
  have h1 : s ≤ max (aLo k) (bLo k) := le_trans hR (le_max_right _ _)
  have h2 : min (aHi k) (bHi k) ≤ s := le_trans (min_le_left _ _) hL
  linarith

/-- Helper: clamping a box's upper face on axis `k` to `min (cHi k) s`. -/
def clampHi {d : ℕ} (cHi : Vec d) (k : Fin d) (s : ℝ) : Vec d :=
  Function.update cHi k (min (cHi k) s)

/-- Helper: clamping a box's lower face on axis `k` to `max (cLo k) s`. -/
def clampLo {d : ℕ} (cLo : Vec d) (k : Fin d) (s : ℝ) : Vec d :=
  Function.update cLo k (max (cLo k) s)

/-- Soundness of leaf duplicate detection: if cell `c₁` covers `B = [bLo, bHi]` and cell `c₂`
strictly overlaps `B`, then `c₁` and `c₂` strictly overlap. -/
theorem leaf_duplicate_implies_overlap {d : ℕ} {bLo bHi c1Lo c1Hi c2Lo c2Hi : Vec d}
    (hc1 : ∀ j, c1Lo j ≤ bLo j ∧ bHi j ≤ c1Hi j)
    (hc2 : boxesOverlapStrictly bLo bHi c2Lo c2Hi) :
    boxesOverlapStrictly c1Lo c1Hi c2Lo c2Hi := by
  intro j
  have hj := hc2 j
  have hlo : max (c1Lo j) (c2Lo j) ≤ max (bLo j) (c2Lo j) := max_le_max_right _ (hc1 j).1
  have hhi : min (bHi j) (c2Hi j) ≤ min (c1Hi j) (c2Hi j) := min_le_min_right _ (hc1 j).2
  linarith

/-- Non-guillotine cut overlap equivalence: two boxes strictly overlap iff either both
extend strictly left of `s` and their left-clamped portions strictly overlap, or both
extend strictly right of `s` and their right-clamped portions strictly overlap. -/
theorem clamped_cut_overlap_iff {d : ℕ} (aLo aHi bLo bHi : Vec d) (k : Fin d) (s : ℝ) :
    boxesOverlapStrictly aLo aHi bLo bHi ↔
      (aLo k < s ∧ bLo k < s ∧
        boxesOverlapStrictly aLo (clampHi aHi k s) bLo (clampHi bHi k s)) ∨
      (s < aHi k ∧ s < bHi k ∧
        boxesOverlapStrictly (clampLo aLo k s) aHi (clampLo bLo k s) bHi) := by
  constructor
  · intro hov
    have hk := hov k
    by_cases hlt : max (aLo k) (bLo k) < s
    · left
      refine ⟨lt_of_le_of_lt (le_max_left _ _) hlt,
              lt_of_le_of_lt (le_max_right _ _) hlt, fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        simp only [clampHi, Function.update_self]
        exact lt_min (lt_min (lt_of_lt_of_le hk (min_le_left _ _)) hlt)
                     (lt_min (lt_of_lt_of_le hk (min_le_right _ _)) hlt)
      · simp only [clampHi, Function.update_of_ne hjk]
        exact hov j
    · right
      have hge : s ≤ max (aLo k) (bLo k) := le_of_not_gt hlt
      refine ⟨lt_of_le_of_lt hge (lt_of_lt_of_le hk (min_le_left _ _)),
              lt_of_le_of_lt hge (lt_of_lt_of_le hk (min_le_right _ _)), fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        simp only [clampLo, Function.update_self]
        exact max_lt (max_lt (lt_of_le_of_lt (le_max_left _ _) hk) (lt_of_le_of_lt hge hk))
                     (max_lt (lt_of_le_of_lt (le_max_right _ _) hk) (lt_of_le_of_lt hge hk))
      · simp only [clampLo, Function.update_of_ne hjk]
        exact hov j
  · rintro (⟨_, _, hL⟩ | ⟨_, _, hR⟩)
    · intro j
      have hj := hL j
      by_cases hjk : j = k
      · subst hjk
        simp only [clampHi, Function.update_self] at hj
        exact lt_of_lt_of_le hj (min_le_min (min_le_left _ _) (min_le_left _ _))
      · simp only [clampHi, Function.update_of_ne hjk] at hj
        exact hj
    · intro j
      have hj := hR j
      by_cases hjk : j = k
      · subst hjk
        simp only [clampLo, Function.update_self] at hj
        exact lt_of_le_of_lt (max_le_max (le_max_left _ _) (le_max_left _ _)) hj
      · simp only [clampLo, Function.update_of_ne hjk] at hj
        exact hj

/-- Non-guillotine cut coverage equivalence: a finite family of boxes covers `B = [bLo, bHi]`
iff the left-clamped boxes with `cellLo i k < s` cover `B_L = [bLo, bHi[k := s]]` AND the
right-clamped boxes with `s < cellHi i k` cover `B_R = [bLo[k := s], bHi]`. -/
theorem clamped_cut_cover_iff {d n : ℕ}
    (cellLo cellHi : Fin n → Vec d) (bLo bHi : Vec d) (k : Fin d) (s : ℝ)
    (hsL : bLo k < s) (hsR : s < bHi k) :
    (∀ x, x ∈ boxSet bLo bHi → ∃ i : Fin n, x ∈ boxSet (cellLo i) (cellHi i)) ↔
      (∀ x, x ∈ boxSet bLo (Function.update bHi k s) →
        ∃ i : Fin n, cellLo i k < s ∧ x ∈ boxSet (cellLo i) (clampHi (cellHi i) k s)) ∧
      (∀ x, x ∈ boxSet (Function.update bLo k s) bHi →
        ∃ i : Fin n, s < cellHi i k ∧ x ∈ boxSet (clampLo (cellLo i) k s) (cellHi i)) := by
  constructor
  · intro hcov
    constructor
    · -- Left half `B_L`
      intro x hx
      have hxB : x ∈ boxSet bLo bHi := by
        intro j
        have hxj := hx j
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self] at hxj
          exact ⟨hxj.1, hxj.2.trans hsR.le⟩
        · simp only [Function.update_of_ne hjk] at hxj
          exact hxj
      by_cases hxs : x k < s
      · obtain ⟨i, hi⟩ := hcov x hxB
        refine ⟨i, lt_of_le_of_lt (hi k).1 hxs, fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [clampHi, Function.update_self]
          exact ⟨(hi j).1, le_min (hi j).2 hxs.le⟩
        · simp only [clampHi, Function.update_of_ne hjk]
          exact hi j
      · have hx_eq : x k = s := by
          have hxk := hx k
          simp only [Function.update_self] at hxk
          linarith
        let S_lt : Finset ℝ :=
          insert (bLo k)
            ((Finset.univ.filter fun i : Fin n => cellHi i k < s).image fun i => cellHi i k)
        have hS_ne : S_lt.Nonempty := ⟨bLo k, Finset.mem_insert_self _ _⟩
        let m := S_lt.max' hS_ne
        have hm_lt : m < s := by
          have hm_mem : m ∈ S_lt := Finset.max'_mem S_lt hS_ne
          simp only [S_lt, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hm_mem
          rcases hm_mem with hm_eq | ⟨i, hlt_i, hm_eq⟩
          · rw [hm_eq]; exact hsL
          · rw [← hm_eq]; exact hlt_i
        have hm_ge_lo : bLo k ≤ m := Finset.le_max' S_lt (bLo k) (Finset.mem_insert_self _ _)
        let t := (m + s) / 2
        have ht_gt_m : m < t := by dsimp only [t]; linarith
        have ht_lt_s : t < s := by dsimp only [t]; linarith
        let y : Vec d := Function.update x k t
        have hyB : y ∈ boxSet bLo bHi := by
          intro j
          by_cases hjk : j = k
          · subst hjk
            simp only [y, Function.update_self]
            exact ⟨by linarith, by linarith⟩
          · simp only [y, Function.update_of_ne hjk]
            exact hxB j
        obtain ⟨i, hi⟩ := hcov y hyB
        have hyk := hi k
        simp only [y, Function.update_self] at hyk
        have hhi_ge_s : s ≤ cellHi i k := by
          by_contra hlt_s
          push Not at hlt_s
          have hmem : cellHi i k ∈ S_lt := by
            simp only [S_lt, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨i, hlt_s, rfl⟩
          have hle_m : cellHi i k ≤ m := Finset.le_max' S_lt _ hmem
          linarith
        refine ⟨i, lt_of_le_of_lt hyk.1 ht_lt_s, fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [clampHi, Function.update_self]
          exact ⟨by linarith, le_min (by linarith) (by linarith)⟩
        · simp only [clampHi, Function.update_of_ne hjk]
          have hyj := hi j
          simp only [y, Function.update_of_ne hjk] at hyj
          exact hyj
    · -- Right half `B_R`
      intro x hx
      have hxB : x ∈ boxSet bLo bHi := by
        intro j
        have hxj := hx j
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self] at hxj
          exact ⟨hsL.le.trans hxj.1, hxj.2⟩
        · simp only [Function.update_of_ne hjk] at hxj
          exact hxj
      by_cases hxs : s < x k
      · obtain ⟨i, hi⟩ := hcov x hxB
        refine ⟨i, lt_of_lt_of_le hxs (hi k).2, fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [clampLo, Function.update_self]
          exact ⟨max_le (hi j).1 hxs.le, (hi j).2⟩
        · simp only [clampLo, Function.update_of_ne hjk]
          exact hi j
      · have hx_eq : x k = s := by
          have hxk := hx k
          simp only [Function.update_self] at hxk
          linarith
        let S_gt : Finset ℝ :=
          insert (bHi k)
            ((Finset.univ.filter fun i : Fin n => s < cellLo i k).image fun i => cellLo i k)
        have hS_ne : S_gt.Nonempty := ⟨bHi k, Finset.mem_insert_self _ _⟩
        let m := S_gt.min' hS_ne
        have hm_gt : s < m := by
          have hm_mem : m ∈ S_gt := Finset.min'_mem S_gt hS_ne
          simp only [S_gt, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hm_mem
          rcases hm_mem with hm_eq | ⟨i, hgt_i, hm_eq⟩
          · rw [hm_eq]; exact hsR
          · rw [← hm_eq]; exact hgt_i
        have hm_le_hi : m ≤ bHi k := Finset.min'_le S_gt (bHi k) (Finset.mem_insert_self _ _)
        let t := (s + m) / 2
        have ht_gt_s : s < t := by dsimp only [t]; linarith
        have ht_lt_m : t < m := by dsimp only [t]; linarith
        let y : Vec d := Function.update x k t
        have hyB : y ∈ boxSet bLo bHi := by
          intro j
          by_cases hjk : j = k
          · subst hjk
            simp only [y, Function.update_self]
            exact ⟨by linarith, by linarith⟩
          · simp only [y, Function.update_of_ne hjk]
            exact hxB j
        obtain ⟨i, hi⟩ := hcov y hyB
        have hyk := hi k
        simp only [y, Function.update_self] at hyk
        have hlo_le_s : cellLo i k ≤ s := by
          by_contra hgt_s
          push Not at hgt_s
          have hmem : cellLo i k ∈ S_gt := by
            simp only [S_gt, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨i, hgt_s, rfl⟩
          have hge_m : m ≤ cellLo i k := Finset.min'_le S_gt _ hmem
          linarith
        refine ⟨i, lt_of_lt_of_le ht_gt_s hyk.2, fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp only [clampLo, Function.update_self]
          exact ⟨max_le (by linarith) (by linarith), by linarith⟩
        · simp only [clampLo, Function.update_of_ne hjk]
          have hyj := hi j
          simp only [y, Function.update_of_ne hjk] at hyj
          exact hyj
  · rintro ⟨hL, hR⟩ x hx
    rcases le_total (x k) s with hle | hge
    · have hxL : x ∈ boxSet bLo (Function.update bHi k s) := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simp [(hx j).1, hle]
        · simp [Function.update_of_ne hjk, hx j]
      obtain ⟨i, _, hi⟩ := hL x hxL
      refine ⟨i, fun j => ?_⟩
      have hij := hi j
      by_cases hjk : j = k
      · subst hjk
        simp only [clampHi, Function.update_self] at hij
        exact ⟨hij.1, hij.2.trans (min_le_left _ _)⟩
      · simp only [clampHi, Function.update_of_ne hjk] at hij
        exact hij
    · have hxR : x ∈ boxSet (Function.update bLo k s) bHi := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simp [hge, (hx j).2]
        · simp [Function.update_of_ne hjk, hx j]
      obtain ⟨i, _, hi⟩ := hR x hxR
      refine ⟨i, fun j => ?_⟩
      have hij := hi j
      by_cases hjk : j = k
      · subst hjk
        simp only [clampLo, Function.update_self] at hij
        exact ⟨(le_max_left _ _).trans hij.1, hij.2⟩
      · simp only [clampLo, Function.update_of_ne hjk] at hij
        exact hij

/-- Full soundness and completeness of an arbitrary (non-guillotine) clamped BSP split:
given non-degenerate boxes contained in `B = [bLo, bHi]` and any internal cut `s ∈ (bLo k, bHi k)`,
the boxes form an exact partition of `B` iff the left-clamped active boxes form an exact
partition of `B_L` and the right-clamped active boxes form an exact partition of `B_R`. -/
theorem clamped_cut_exact_partition_iff {d n : ℕ}
    (cellLo cellHi : Fin n → Vec d) (bLo bHi : Vec d) (k : Fin d) (s : ℝ)
    (hnondeg : ∀ i j, cellLo i j < cellHi i j)
    (hcont : ∀ i j, bLo j ≤ cellLo i j ∧ cellHi i j ≤ bHi j)
    (hsL : bLo k < s) (hsR : s < bHi k) :
    IsExactBoxPartition cellLo cellHi bLo bHi ↔
      IsExactBoxPartition
        (fun i : {i : Fin n // cellLo i k < s} => cellLo i.1)
        (fun i : {i : Fin n // cellLo i k < s} => clampHi (cellHi i.1) k s)
        bLo (Function.update bHi k s) ∧
      IsExactBoxPartition
        (fun i : {i : Fin n // s < cellHi i k} => clampLo (cellLo i.1) k s)
        (fun i : {i : Fin n // s < cellHi i k} => cellHi i.1)
        (Function.update bLo k s) bHi := by
  have hnondegL : ∀ (i : {i : Fin n // cellLo i k < s}) (j : Fin d),
      cellLo i.1 j < clampHi (cellHi i.1) k s j := by
    intro i j
    by_cases hjk : j = k
    · subst hjk; simp [clampHi, lt_min (hnondeg i.1 j) i.2]
    · simp [clampHi, Function.update_of_ne hjk, hnondeg i.1 j]
  have hnondegR : ∀ (i : {i : Fin n // s < cellHi i k}) (j : Fin d),
      clampLo (cellLo i.1) k s j < cellHi i.1 j := by
    intro i j
    by_cases hjk : j = k
    · subst hjk; simp [clampLo, max_lt (hnondeg i.1 j) i.2]
    · simp [clampLo, Function.update_of_ne hjk, hnondeg i.1 j]
  have hcontL : ∀ (i : {i : Fin n // cellLo i k < s}) (j : Fin d),
      bLo j ≤ cellLo i.1 j ∧ clampHi (cellHi i.1) k s j ≤ Function.update bHi k s j := by
    intro i j
    by_cases hjk : j = k
    · subst hjk; simp [clampHi, (hcont i.1 j).1]
    · simp [clampHi, Function.update_of_ne hjk, hcont i.1 j]
  have hcontR : ∀ (i : {i : Fin n // s < cellHi i k}) (j : Fin d),
      Function.update bLo k s j ≤ clampLo (cellLo i.1) k s j ∧ cellHi i.1 j ≤ bHi j := by
    intro i j
    by_cases hjk : j = k
    · subst hjk; simp [clampLo, (hcont i.1 j).2]
    · simp [clampLo, Function.update_of_ne hjk, hcont i.1 j]
  constructor
  · intro hp
    have ⟨hcovL, hcovR⟩ := (clamped_cut_cover_iff cellLo cellHi bLo bHi k s hsL hsR).mp hp.covers
    constructor
    · refine ⟨hnondegL, hcontL, ?_, ?_⟩
      · intro i₁ i₂ hne hov
        apply hp.disjoint i₁.1 i₂.1 (fun h => hne (Subtype.ext h))
        exact (clamped_cut_overlap_iff _ _ _ _ k s).mpr (Or.inl ⟨i₁.2, i₂.2, hov⟩)
      · intro x hx
        obtain ⟨i, hlt, hi⟩ := hcovL x hx
        exact ⟨⟨i, hlt⟩, hi⟩
    · refine ⟨hnondegR, hcontR, ?_, ?_⟩
      · intro i₁ i₂ hne hov
        apply hp.disjoint i₁.1 i₂.1 (fun h => hne (Subtype.ext h))
        exact (clamped_cut_overlap_iff _ _ _ _ k s).mpr (Or.inr ⟨i₁.2, i₂.2, hov⟩)
      · intro x hx
        obtain ⟨i, hgt, hi⟩ := hcovR x hx
        exact ⟨⟨i, hgt⟩, hi⟩
  · intro ⟨hL, hR⟩
    refine ⟨hnondeg, hcont, ?_, ?_⟩
    · intro i₁ i₂ hne hov
      rcases (clamped_cut_overlap_iff _ _ _ _ k s).mp hov with ⟨h1, h2, hovL⟩ | ⟨h1, h2, hovR⟩
      · exact hL.disjoint ⟨i₁, h1⟩ ⟨i₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) hovL
      · exact hR.disjoint ⟨i₁, h1⟩ ⟨i₂, h2⟩ (fun h => hne (congrArg Subtype.val h)) hovR
    · refine (clamped_cut_cover_iff cellLo cellHi bLo bHi k s hsL hsR).mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨⟨i, hlt⟩, hi⟩ := hL.covers x hx
        exact ⟨i, hlt, hi⟩
      · intro x hx
        obtain ⟨⟨i, hgt⟩, hi⟩ := hR.covers x hx
        exact ⟨i, hgt, hi⟩

/-- Soundness and completeness of a guillotine BSP cut: given non-degenerate boxes contained
in `B = [bLo, bHi]` with no box straddling `s ∈ (bLo k, bHi k)`, the full family is an exact
partition of `B` iff the left subfamily `L = {i | cellHi i k ≤ s}` is an exact partition of
`B_L` and the right subfamily `R = {i | s ≤ cellLo i k}` is an exact partition of `B_R`. -/
theorem guillotine_exact_partition_iff {d n : ℕ}
    (cellLo cellHi : Fin n → Vec d) (bLo bHi : Vec d) (k : Fin d) (s : ℝ)
    (hnondeg : ∀ i j, cellLo i j < cellHi i j)
    (hcont : ∀ i j, bLo j ≤ cellLo i j ∧ cellHi i j ≤ bHi j)
    (hsL : bLo k < s) (hsR : s < bHi k)
    (hguil : ∀ i : Fin n, cellHi i k ≤ s ∨ s ≤ cellLo i k) :
    IsExactBoxPartition cellLo cellHi bLo bHi ↔
      IsExactBoxPartition
        (fun i : {i : Fin n // cellHi i k ≤ s} => cellLo i.1)
        (fun i : {i : Fin n // cellHi i k ≤ s} => cellHi i.1)
        bLo (Function.update bHi k s) ∧
      IsExactBoxPartition
        (fun i : {i : Fin n // s ≤ cellLo i k} => cellLo i.1)
        (fun i : {i : Fin n // s ≤ cellLo i k} => cellHi i.1)
        (Function.update bLo k s) bHi := by
  have hiffL : ∀ i : Fin n, cellLo i k < s ↔ cellHi i k ≤ s := by
    intro i
    constructor
    · intro hlt
      rcases hguil i with hle | hge
      · exact hle
      · linarith
    · intro hle
      exact lt_of_lt_of_le (hnondeg i k) hle
  have hiffR : ∀ i : Fin n, s < cellHi i k ↔ s ≤ cellLo i k := by
    intro i
    constructor
    · intro hgt
      rcases hguil i with hle | hge
      · linarith
      · exact hge
    · intro hge
      exact lt_of_le_of_lt hge (hnondeg i k)
  have hclampHi_eq : ∀ i : Fin n, cellHi i k ≤ s → clampHi (cellHi i) k s = cellHi i := by
    intro i hle
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [clampHi, min_eq_left hle]
    · simp [clampHi, Function.update_of_ne hjk]
  have hclampLo_eq : ∀ i : Fin n, s ≤ cellLo i k → clampLo (cellLo i) k s = cellLo i := by
    intro i hge
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [clampLo, max_eq_left hge]
    · simp [clampLo, Function.update_of_ne hjk]
  rw [clamped_cut_exact_partition_iff cellLo cellHi bLo bHi k s hnondeg hcont hsL hsR]
  constructor
  · intro ⟨hL, hR⟩
    constructor
    · refine ⟨fun i j => hnondeg i.1 j, ?_, ?_, ?_⟩
      · intro i j
        have hc := hL.contained ⟨i.1, (hiffL i.1).mpr i.2⟩ j
        simpa [hclampHi_eq i.1 i.2] using hc
      · intro i₁ i₂ hne
        have hd := hL.disjoint ⟨i₁.1, (hiffL i₁.1).mpr i₁.2⟩ ⟨i₂.1, (hiffL i₂.1).mpr i₂.2⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        simpa [hclampHi_eq i₁.1 i₁.2, hclampHi_eq i₂.1 i₂.2] using hd
      · intro x hx
        obtain ⟨⟨i, hlt⟩, hi⟩ := hL.covers x hx
        have hle : cellHi i k ≤ s := (hiffL i).mp hlt
        exact ⟨⟨i, hle⟩, by simpa [hclampHi_eq i hle] using hi⟩
    · refine ⟨fun i j => hnondeg i.1 j, ?_, ?_, ?_⟩
      · intro i j
        have hc := hR.contained ⟨i.1, (hiffR i.1).mpr i.2⟩ j
        simpa [hclampLo_eq i.1 i.2] using hc
      · intro i₁ i₂ hne
        have hd := hR.disjoint ⟨i₁.1, (hiffR i₁.1).mpr i₁.2⟩ ⟨i₂.1, (hiffR i₂.1).mpr i₂.2⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        simpa [hclampLo_eq i₁.1 i₁.2, hclampLo_eq i₂.1 i₂.2] using hd
      · intro x hx
        obtain ⟨⟨i, hgt⟩, hi⟩ := hR.covers x hx
        have hge : s ≤ cellLo i k := (hiffR i).mp hgt
        exact ⟨⟨i, hge⟩, by simpa [hclampLo_eq i hge] using hi⟩
  · intro ⟨hL, hR⟩
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j
        have hle := (hiffL i.1).mp i.2
        simpa [hclampHi_eq i.1 hle] using hnondeg i.1 j
      · intro i j
        have hle := (hiffL i.1).mp i.2
        simpa [hclampHi_eq i.1 hle] using hL.contained ⟨i.1, hle⟩ j
      · intro i₁ i₂ hne
        have hle₁ := (hiffL i₁.1).mp i₁.2
        have hle₂ := (hiffL i₂.1).mp i₂.2
        have hd := hL.disjoint ⟨i₁.1, hle₁⟩ ⟨i₂.1, hle₂⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        simpa [hclampHi_eq i₁.1 hle₁, hclampHi_eq i₂.1 hle₂] using hd
      · intro x hx
        obtain ⟨⟨i, hle⟩, hi⟩ := hL.covers x hx
        exact ⟨⟨i, (hiffL i).mpr hle⟩, by simpa [hclampHi_eq i hle] using hi⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j
        have hge := (hiffR i.1).mp i.2
        simpa [hclampLo_eq i.1 hge] using hnondeg i.1 j
      · intro i j
        have hge := (hiffR i.1).mp i.2
        simpa [hclampLo_eq i.1 hge] using hR.contained ⟨i.1, hge⟩ j
      · intro i₁ i₂ hne
        have hge₁ := (hiffR i₁.1).mp i₁.2
        have hge₂ := (hiffR i₂.1).mp i₂.2
        have hd := hR.disjoint ⟨i₁.1, hge₁⟩ ⟨i₂.1, hge₂⟩
          (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        simpa [hclampLo_eq i₁.1 hge₁, hclampLo_eq i₂.1 hge₂] using hd
      · intro x hx
        obtain ⟨⟨i, hge⟩, hi⟩ := hR.covers x hx
        exact ⟨⟨i, (hiffR i).mpr hge⟩, by simpa [hclampLo_eq i hge] using hi⟩

/-! ## Section 3: Blockwise Factorized Partition / Independence Lemma -/

/-- Factorized product normalizing constant `∏_b Z_b` is invariant to any parallel block
evaluation permutation `σ`. -/
theorem blockwise_prod_perm_invariant {B : ℕ} (Z : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ∏ b : Fin B, Z (σ b) = ∏ b : Fin B, Z b :=
  Equiv.prod_comp σ Z

/-- Combined log-evidence `∑_b log(Z_b)` is invariant to any parallel block evaluation
permutation `σ`. -/
theorem blockwise_log_sum_perm_invariant {B : ℕ} (Z : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ∑ b : Fin B, Real.log (Z (σ b)) = ∑ b : Fin B, Real.log (Z b) :=
  Equiv.sum_comp σ (fun b => Real.log (Z b))

/-- For strictly positive block normalizing constants `Z_b > 0`, the log of the factorized
product equals the sum of the block log-evidences. -/
theorem blockwise_log_prod_eq_sum_log {B : ℕ} (Z : Fin B → ℝ) (hpos : ∀ b, 0 < Z b) :
    Real.log (∏ b : Fin B, Z b) = ∑ b : Fin B, Real.log (Z b) :=
  Real.log_prod fun b _ => (hpos b).ne'

/-- Combined blockwise TV upper bound `1 - ∏_b (1 - tv_b)` is invariant to any parallel
block evaluation permutation `σ`. -/
theorem blockwise_tv_survival_perm_invariant {B : ℕ} (tv : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    1 - ∏ b : Fin B, (1 - tv (σ b)) = 1 - ∏ b : Fin B, (1 - tv b) := by
  rw [Equiv.prod_comp σ (fun b => 1 - tv b)]

/-- Indexed collection invariance: evaluating independent block computations `f : Fin B → α`
in any parallel order `σ : Equiv.Perm (Fin B)` and collecting by original block index
`b ↦ (f ∘ σ) (σ⁻¹ b)` reproduces the exact ordered list `List.ofFn f`. -/
theorem blockwise_ordered_collection_invariant {B : ℕ} {α : Type*}
    (f : Fin B → α) (σ : Equiv.Perm (Fin B)) :
    List.ofFn (fun b : Fin B => f (σ (σ.symm b))) = List.ofFn f := by
  simp

end Cascade.Certificates.CrownOsSweepLineBsp
