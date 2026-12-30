import Cascade.Specs.Milestone2Spec
import Cascade.Bridges.DefensiveIS

/-!
# Milestone 2, Slice 2 — Systematic / Chart-Sorted Resampling, Waste-Free SMC, & Tempered SMC `Ẑ`

Proves all 7 Slice 2 target statements of `Cascade.Milestone2Spec`:
- `systematic_resample_total_count`
- `systematic_resample_stratified_bounds`
- `systematic_resample_unbiased`
- `chart_sorted_resample_unbiased`
- `waste_free_preserves_invariant`
- `feynman_kac_step_unbiased`
- `tempered_smc_zhat_telescoping`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Cascade.TemperedSmc

open Cascade

/-! ## Prefix sum & `sysOffspringCount` helpers -/

private lemma prefixSum_zero {m : ℕ} (w : Fin m → ℝ) : prefixSum w 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_eq_sum {m : ℕ} (w : Fin m → ℝ) {k : ℕ} (hk : m ≤ k) :
    prefixSum w k = ∑ j : Fin m, w j := by
  unfold prefixSum
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [lt_of_lt_of_le j.2 hk]

private lemma prefixSum_succ {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    prefixSum w (i.1 + 1) = prefixSum w i.1 + w i := by
  unfold prefixSum
  have hsplit : ∀ j : Fin m,
      (if (j : ℕ) < i.1 + 1 then w j else 0) =
      (if (j : ℕ) < i.1 then w j else 0) + (if j = i then w j else 0) := by
    intro j
    by_cases hlt : (j : ℕ) < i.1
    · have hne : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : j = i
      · subst heq
        simp
      · have hnot : ¬ (j : ℕ) < i.1 + 1 := by
          intro h
          have : (j : ℕ) = i.1 := by omega
          exact heq (Fin.ext this)
        simp [hlt, heq, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

private lemma prefixSum_mono {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (prefixSum w) := by
  intro a b hab
  unfold prefixSum
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact hw j
  · exact le_rfl

private lemma prefixSum_nonneg {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ prefixSum w k := by
  rw [← prefixSum_zero w]
  exact prefixSum_mono hw (Nat.zero_le k)

private lemma prefixSum_le_one {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (k : ℕ) :
    prefixSum w k ≤ 1 := by
  rw [← hsum]
  unfold prefixSum
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact hw j

private lemma existsUnique_sysSlotContains {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃! i : Fin m, sysSlotContains w i u := by
  classical
  have hex : ∃ k : ℕ, k ≤ m ∧ u < prefixSum w k :=
    ⟨m, le_rfl, by rw [prefixSum_eq_sum w le_rfl, hsum]; exact hu1⟩
  let k := Nat.find hex
  have hk_spec : k ≤ m ∧ u < prefixSum w k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have : u < prefixSum w 0 := hk0 ▸ hk_spec.2
    rw [prefixSum_zero] at this
    linarith
  let i : Fin m := ⟨k - 1, by omega⟩
  have hi_succ : i.1 + 1 = k := by simp [i]; omega
  have hi_le : prefixSum w i.1 ≤ u := by
    by_contra hlt
    have hmin := Nat.find_min hex (show i.1 < k by simp [i]; omega)
    exact hmin ⟨by omega, lt_of_not_ge hlt⟩
  refine ⟨i, ⟨hi_le, hi_succ ▸ hk_spec.2⟩, fun j hj => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : prefixSum w (j.1 + 1) ≤ prefixSum w i.1 := prefixSum_mono hw (by omega)
    linarith [hj.2, hi_le, hle]
  · have hle : prefixSum w (i.1 + 1) ≤ prefixSum w j.1 := prefixSum_mono hw (by omega)
    linarith [hj.1, hi_succ ▸ hk_spec.2, hle]

/-- `sysOffspringCount` expressed directly as a cardinality over `Finset.range n_out : Finset ℕ`
(unwrapping the monadic `ℕ → ℝ` coercion on `Finset.range n_out`). -/
private lemma sysOffspringCount_eq_card_nat {m : ℕ} (w : Fin m → ℝ) (n_out : ℕ) (u0 : ℝ)
    (i : Fin m) :
    open Classical in
    sysOffspringCount w n_out u0 i =
      ((Finset.range n_out).filter fun k : ℕ =>
        sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ))).card := by
  classical
  unfold sysOffspringCount
  have himg :
      (do
        let a ← Finset.range n_out
        pure (a : ℝ) : Finset ℝ) =
      (Finset.range n_out).image (Nat.cast : ℕ → ℝ) := by
    ext x
    simp [Finset.mem_image]
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ Nat.cast_injective]

/-! ## S2.1: Systematic resampling total count -/

theorem systematic_resample_total_count :
    Cascade.Milestone2Spec.systematic_resample_total_count := by
  intro m n_out _hm hn w hw hsum u0 hu0_nonneg hu0_lt
  classical
  have hn_pos : (0 : ℝ) < (n_out : ℝ) := by exact_mod_cast (by omega : 0 < n_out)
  have hcard : ∀ i : Fin m,
      sysOffspringCount w n_out u0 i =
        ∑ k ∈ Finset.range n_out,
          if sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ)) then 1 else 0 := by
    intro i
    rw [sysOffspringCount_eq_card_nat, Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range n_out,
      (∑ i : Fin m,
        if sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ)) then (1 : ℕ) else 0) = 1 := by
    intro k hk
    have hk_lt : k < n_out := Finset.mem_range.1 hk
    have hgrid0 : 0 ≤ u0 + (k : ℝ) / (n_out : ℝ) :=
      add_nonneg hu0_nonneg (div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_pos))
    have hgrid1 : u0 + (k : ℝ) / (n_out : ℝ) < 1 := by
      have hk1 : ((k : ℝ) + 1) ≤ (n_out : ℝ) := by exact_mod_cast hk_lt
      calc u0 + (k : ℝ) / (n_out : ℝ)
          < 1 / (n_out : ℝ) + (k : ℝ) / (n_out : ℝ) := by linarith
        _ = ((k : ℝ) + 1) / (n_out : ℝ) := by ring
        _ ≤ (n_out : ℝ) / (n_out : ℝ) := div_le_div_of_nonneg_right hk1 (le_of_lt hn_pos)
        _ = 1 := div_self (ne_of_gt hn_pos)
    obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_sysSlotContains hw hsum hgrid0 hgrid1
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hine
      exact ite_eq_right_iff.2 fun hi => absurd (huniq i hi) hine
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot
  rw [Finset.sum_congr rfl hinner]
  simp

/-! ## S2.2: Systematic resampling stratified bounds -/

theorem systematic_resample_stratified_bounds :
    Cascade.Milestone2Spec.systematic_resample_stratified_bounds := by
  intro m n_out _hm hn w hw hsum u0 hu0_nonneg hu0_lt i
  classical
  have hn_pos : (0 : ℝ) < (n_out : ℝ) := by exact_mod_cast (by omega : 0 < n_out)
  set a : ℝ := (n_out : ℝ) * (prefixSum w i.1 - u0)
  set b : ℝ := (n_out : ℝ) * (prefixSum w (i.1 + 1) - u0)
  have hba : b - a = (n_out : ℝ) * w i := by
    simp only [a, b, prefixSum_succ]
    ring
  have hab : a ≤ b := by
    have : 0 ≤ (n_out : ℝ) * w i := mul_nonneg (le_of_lt hn_pos) (hw i)
    linarith
  have ha_gt : (-1 : ℝ) < a := by
    have hci : 0 ≤ prefixSum w i.1 := prefixSum_nonneg hw i.1
    have hmul : (n_out : ℝ) * u0 < 1 := by
      have := (lt_div_iff₀ hn_pos).1 hu0_lt
      linarith
    have hci_mul : 0 ≤ (n_out : ℝ) * prefixSum w i.1 := mul_nonneg (le_of_lt hn_pos) hci
    dsimp only [a]
    linarith
  have hb_le : b ≤ (n_out : ℝ) := by
    have hci1 : prefixSum w (i.1 + 1) ≤ 1 := prefixSum_le_one hw hsum (i.1 + 1)
    have h1 : prefixSum w (i.1 + 1) - u0 ≤ 1 := by linarith
    calc b = (n_out : ℝ) * (prefixSum w (i.1 + 1) - u0) := rfl
      _ ≤ (n_out : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      _ = (n_out : ℝ) := mul_one _
  have hca_nonneg : (0 : ℤ) ≤ ⌈a⌉ := by
    have : (-1 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha_gt)
    omega
  have hcb_le : ⌈b⌉ ≤ (n_out : ℤ) := Int.ceil_le.2 (by exact_mod_cast hb_le)
  have hca_le_cb : ⌈a⌉ ≤ ⌈b⌉ := Int.ceil_mono hab
  set lo : ℕ := ⌈a⌉.toNat
  set hi : ℕ := ⌈b⌉.toNat
  have hlo_cast : (lo : ℤ) = ⌈a⌉ := Int.toNat_of_nonneg hca_nonneg
  have hhi_cast : (hi : ℤ) = ⌈b⌉ := Int.toNat_of_nonneg (le_trans hca_nonneg hca_le_cb)
  have hlo_le_hi : lo ≤ hi := by omega
  have hhi_le_n : hi ≤ n_out := by omega
  have hset_eq :
      ((Finset.range n_out).filter fun k : ℕ =>
        sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ))) =
      Finset.Ico lo hi := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold sysSlotContains
    have hcond :
        (prefixSum w i.1 ≤ u0 + (k : ℝ) / (n_out : ℝ) ∧
          u0 + (k : ℝ) / (n_out : ℝ) < prefixSum w (i.1 + 1)) ↔
        (lo ≤ k ∧ k < hi) := by
      have h1 : prefixSum w i.1 ≤ u0 + (k : ℝ) / (n_out : ℝ) ↔ a ≤ (k : ℝ) := by
        constructor
        · intro h
          have h' : prefixSum w i.1 - u0 ≤ (k : ℝ) / (n_out : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left h' (le_of_lt hn_pos)
          rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
        · intro h
          have h' : prefixSum w i.1 - u0 ≤ (k : ℝ) / (n_out : ℝ) := by
            rw [le_div_iff₀ hn_pos]
            linarith
          linarith
      have h2 : u0 + (k : ℝ) / (n_out : ℝ) < prefixSum w (i.1 + 1) ↔ (k : ℝ) < b := by
        constructor
        · intro h
          have h' : (k : ℝ) / (n_out : ℝ) < prefixSum w (i.1 + 1) - u0 := by linarith
          have := mul_lt_mul_of_pos_left h' hn_pos
          rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
        · intro h
          have h' : (k : ℝ) / (n_out : ℝ) < prefixSum w (i.1 + 1) - u0 := by
            rw [div_lt_iff₀ hn_pos]
            linarith
          linarith
      have h3 : a ≤ (k : ℝ) ↔ lo ≤ k := by
        rw [← Int.cast_natCast (R := ℝ) k, ← Int.ceil_le, ← hlo_cast]
        exact Int.ofNat_le
      have h4 : (k : ℝ) < b ↔ k < hi := by
        rw [← Int.cast_natCast (R := ℝ) k, ← Int.lt_ceil, ← hhi_cast]
        exact Int.ofNat_lt
      rw [h1, h2, h3, h4]
    rw [hcond]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨lt_of_lt_of_le h.2 hhi_le_n, h⟩⟩
  have hcount : sysOffspringCount w n_out u0 i = hi - lo := by
    rw [sysOffspringCount_eq_card_nat, hset_eq, Nat.card_Ico]
  rw [hcount]
  have hlo_real : (lo : ℝ) = (⌈a⌉ : ℝ) := by exact_mod_cast hlo_cast
  have hhi_real : (hi : ℝ) = (⌈b⌉ : ℝ) := by exact_mod_cast hhi_cast
  have hdiff_real : ((hi - lo : ℕ) : ℝ) = (⌈b⌉ : ℝ) - (⌈a⌉ : ℝ) := by
    rw [Nat.cast_sub hlo_le_hi, hlo_real, hhi_real]
  have ha_le : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have ha_lt : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hb_le' : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  have hb_lt : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
  set x : ℝ := (n_out : ℝ) * w i
  have hx_nonneg : 0 ≤ x := mul_nonneg (le_of_lt hn_pos) (hw i)
  constructor
  · have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hlt_real : (⌊x⌋₊ : ℝ) < ((hi - lo + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hlt_nat : ⌊x⌋₊ < hi - lo + 1 := by exact_mod_cast hlt_real
    omega
  · have hcl : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hlt_real : ((hi - lo : ℕ) : ℝ) < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hlt_nat : hi - lo < ⌈x⌉₊ + 1 := by exact_mod_cast hlt_real
    omega

/-! ## S2.3: Systematic resampling unbiasedness -/

private lemma biUnion_grid_Ico {n_out : ℕ} (hn : 1 ≤ n_out) :
    (⋃ k ∈ Finset.range n_out,
      Set.Ico ((k : ℝ) / (n_out : ℝ)) (((k + 1 : ℕ) : ℝ) / (n_out : ℝ))) =
    Set.Ico (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n_out : ℝ) := by exact_mod_cast (by omega : 0 < n_out)
  have haux : ∀ N : ℕ,
      (⋃ k ∈ Finset.range N,
        Set.Ico ((k : ℝ) / (n_out : ℝ)) (((k + 1 : ℕ) : ℝ) / (n_out : ℝ))) =
      Set.Ico (0 : ℝ) ((N : ℝ) / (n_out : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ih]
      refine Set.Ico_union_Ico_eq_Ico ?_ ?_
      · exact div_nonneg (Nat.cast_nonneg N) (le_of_lt hn_pos)
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ N) (le_of_lt hn_pos)
  rw [haux n_out, div_self (ne_of_gt hn_pos)]

theorem systematic_resample_unbiased :
    Cascade.Milestone2Spec.systematic_resample_unbiased := by
  intro m n_out _hm hn w hw hsum i
  classical
  have hn_pos : (0 : ℝ) < (n_out : ℝ) := by exact_mod_cast (by omega : 0 < n_out)
  set I : Set ℝ := Set.Ico (0 : ℝ) (1 / (n_out : ℝ))
  set Si : Set ℝ := Set.Ico (prefixSum w i.1) (prefixSum w (i.1 + 1))
  let A : ℕ → Set ℝ := fun k => {u0 : ℝ | u0 + (k : ℝ) / (n_out : ℝ) ∈ Si}
  let B : ℕ → Set ℝ := fun k =>
    Si ∩ Set.Ico ((k : ℝ) / (n_out : ℝ)) (((k + 1 : ℕ) : ℝ) / (n_out : ℝ))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_Ico.preimage (measurable_id.add measurable_const)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_Ico.inter measurableSet_Ico
  have hrew : ∀ u0 : ℝ,
      (sysOffspringCount w n_out u0 i : ℝ≥0∞) =
        ∑ k ∈ Finset.range n_out, Set.indicator (A k) (1 : ℝ → ℝ≥0∞) u0 := by
    intro u0
    rw [sysOffspringCount_eq_card_nat, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : sysSlotContains w i (u0 + (k : ℝ) / (n_out : ℝ))
    · have h' : u0 ∈ A k := h
      simp [Set.indicator_of_mem h', h]
    · have h' : u0 ∉ A k := h
      simp [Set.indicator_of_notMem h', h]
  simp_rw [hrew]
  rw [lintegral_finsetSum _ (fun k _ => measurable_one.indicator (hA_meas k))]
  have hterm : ∀ k : ℕ,
      ∫⁻ u0 in I, Set.indicator (A k) (1 : ℝ → ℝ≥0∞) u0 = volume (B k) := by
    intro k
    rw [lintegral_indicator_one (hA_meas k), Measure.restrict_apply (hA_meas k)]
    have hpre : A k ∩ I = (fun u0 : ℝ => u0 + (k : ℝ) / (n_out : ℝ)) ⁻¹' B k := by
      ext u0
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico, A, B, I]
      have hadd : ((k + 1 : ℕ) : ℝ) / (n_out : ℝ) = 1 / (n_out : ℝ) + (k : ℝ) / (n_out : ℝ) := by
        push_cast
        ring
      rw [hadd]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by linarith, by linarith⟩
    rw [hpre]
    exact (measurePreserving_add_right volume ((k : ℝ) / (n_out : ℝ))).measure_preimage
      (hB_meas k).nullMeasurableSet
  simp_rw [hterm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n_out) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (((k₁ + 1 : ℕ) : ℝ) / (n_out : ℝ)) ≤ (k₂ : ℝ) / (n_out : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) (le_of_lt hn_pos)
      linarith [hx₁.2.2, hx₂.2.1, hle]
    · have hle : (((k₂ + 1 : ℕ) : ℝ) / (n_out : ℝ)) ≤ (k₁ : ℝ) / (n_out : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) (le_of_lt hn_pos)
      linarith [hx₂.2.2, hx₁.2.1, hle]
  rw [← measure_biUnion_finset hdisj (fun k _ => hB_meas k)]
  have hunion : (⋃ k ∈ Finset.range n_out, B k) = Si := by
    simp only [B, ← Set.inter_iUnion₂, biUnion_grid_Ico hn]
    refine Set.inter_eq_left.2 ?_
    intro x hx
    exact ⟨le_trans (prefixSum_nonneg hw i.1) hx.1,
      lt_of_lt_of_le hx.2 (prefixSum_le_one hw hsum (i.1 + 1))⟩
  rw [hunion, Real.volume_Ico, prefixSum_succ, add_sub_cancel_left]
  rw [← ENNReal.ofReal_natCast n_out, ← ENNReal.ofReal_mul (Nat.cast_nonneg n_out)]

/-! ## S2.4: Chart-sorted systematic resampling unbiasedness -/

theorem chart_sorted_resample_unbiased :
    Cascade.Milestone2Spec.chart_sorted_resample_unbiased := by
  intro m n_out hm hn σ w hw hsum i
  have hw' : ∀ r : Fin m, 0 ≤ (w ∘ σ) r := fun r => hw (σ r)
  have hsum' : ∑ r : Fin m, (w ∘ σ) r = 1 := by
    simpa [Function.comp] using (Equiv.sum_comp σ w).trans hsum
  simpa [sortedOffspringCount] using
    systematic_resample_unbiased m n_out hm hn (w ∘ σ) hw' hsum' (σ.symm i)

/-! ## S2.5: Waste-Free SMC preserves target invariance -/

private lemma measurable_iterOp {α : Type*} [MeasurableSpace α]
    {T : (α → ℝ≥0∞) → (α → ℝ≥0∞)} (hTm : ∀ f, Measurable f → Measurable (T f)) :
    ∀ (r : ℕ) (f : α → ℝ≥0∞), Measurable f → Measurable (iterOp T r f)
  | 0, _, hf => hf
  | r + 1, f, hf => hTm _ (measurable_iterOp hTm r f hf)

private lemma isInvariantOp_iterOp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : (α → ℝ≥0∞) → (α → ℝ≥0∞)}
    (hTm : ∀ f, Measurable f → Measurable (T f))
    (hTinv : IsInvariantOp μ T) :
    ∀ r : ℕ, IsInvariantOp μ (iterOp T r)
  | 0 => fun _ _ => rfl
  | r + 1 => fun f hf => by
      change ∫⁻ x, T (iterOp T r f) x ∂μ = ∫⁻ x, f x ∂μ
      rw [hTinv _ (measurable_iterOp hTm r f hf)]
      exact isInvariantOp_iterOp hTm hTinv r f hf

theorem waste_free_preserves_invariant :
    Cascade.Milestone2Spec.waste_free_preserves_invariant := by
  intro α _ μ T hTm hTinv P hP f hf
  unfold wasteFreeOp
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => measurable_iterOp hTm r f hf),
    lintegral_finsetSum _ (fun r _ => measurable_iterOp hTm r f hf)]
  have hterm : ∀ r ∈ Finset.range P, ∫⁻ x, iterOp T r f x ∂μ = ∫⁻ x, f x ∂μ := fun r _ =>
    isInvariantOp_iterOp hTm hTinv r f hf
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : P ≠ 0)) (ENNReal.natCast_ne_top P),
    one_mul]

/-! ## S2.6: One-step Feynman–Kac unbiasedness -/

theorem feynman_kac_step_unbiased :
    Cascade.Milestone2Spec.feynman_kac_step_unbiased := by
  intro α _ γ_prev G hG hG_top M hMm hMinv m _hm Ω _ P W X hPool f hf
  have hpt : ∀ ω : Ω,
      (W ω * ((m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, G (X ω i))) *
        (if ∑ i : Fin m, G (X ω i) = 0 then 0
         else (∑ i : Fin m, G (X ω i))⁻¹ * ∑ i : Fin m, G (X ω i) * M f (X ω i)) =
      W ω * ((m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, G (X ω i) * M f (X ω i)) := by
    intro ω
    set S : ℝ≥0∞ := ∑ i : Fin m, G (X ω i)
    by_cases hS : S = 0
    · simp only [hS, ↓reduceIte, mul_zero]
      have hzero : ∀ i : Fin m, G (X ω i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff.1 hS) i (Finset.mem_univ i)
      simp [hzero]
    · simp only [hS, ↓reduceIte]
      have hS_top : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => hG_top (X ω i)
      calc (W ω * ((m : ℝ≥0∞)⁻¹ * S)) * (S⁻¹ * ∑ i : Fin m, G (X ω i) * M f (X ω i))
          = W ω * ((m : ℝ≥0∞)⁻¹ * ((S * S⁻¹) * ∑ i : Fin m, G (X ω i) * M f (X ω i))) := by
            simp only [mul_assoc]
        _ = W ω * ((m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, G (X ω i) * M f (X ω i)) := by
            rw [ENNReal.mul_inv_cancel hS hS_top, one_mul]
  simp_rw [hpt]
  rw [hPool (fun x => G x * M f x) (hG.mul (hMm f hf))]
  rw [← hMinv f hf, lintegral_withDensity_eq_lintegral_mul γ_prev hG (hMm f hf)]
  rfl

/-! ## S2.7: Multi-stage Tempered SMC evidence telescoping lemma -/

theorem tempered_smc_zhat_telescoping :
    Cascade.Milestone2Spec.tempered_smc_zhat_telescoping := by
  intro d K charts hmix γ hγ _hγ_nonneg T β _hβ0 hβT _hβmono γ_t G_step hG_eq hγ_step
    Ω _ P m hm W X hPool0 hstep
  have hq0_cont : Continuous (q0 charts) := (DefensiveIS.q0_density d K charts hmix).1
  have hG_meas : ∀ t < T, Measurable (G_step t) := by
    intro t ht
    rw [hG_eq t ht]
    unfold smcIncrWeight
    exact ENNReal.measurable_ofReal.comp
      ((hγ.div hq0_cont.measurable).pow_const (β (t + 1) - β t))
  have hPool : ∀ t ≤ T, PoolUnbiased P (γ_t t) (m t) (W t) (X t) := by
    intro t
    induction t with
    | zero => intro _; exact hPool0
    | succ t ih =>
      intro ht
      have ht_lt : t < T := by omega
      intro f hf
      rw [hstep t ht_lt f hf]
      rw [ih (by omega) (fun z => G_step t z * f z) ((hG_meas t ht_lt).mul hf)]
      rw [hγ_step t ht_lt, lintegral_withDensity_eq_lintegral_mul (γ_t t) (hG_meas t ht_lt) hf]
      rfl
  have hT := hPool T le_rfl (fun _ => (1 : ℝ≥0∞)) measurable_const
  have hmT : 1 ≤ m T := hm T le_rfl
  have hlhs :
      (∫⁻ ω, W T ω * ((m T : ℝ≥0∞)⁻¹ * ∑ _i : Fin (m T), (1 : ℝ≥0∞)) ∂P) =
      ∫⁻ ω, W T ω ∂P := by
    congr 1
    funext ω
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : m T ≠ 0))
      (ENNReal.natCast_ne_top (m T)), mul_one]
  have hrhs : ∫⁻ _z, (1 : ℝ≥0∞) ∂(γ_t T) = ∫⁻ z, ENNReal.ofReal (γ z) := by
    have hdens : (fun z => ENNReal.ofReal (temperedDensity charts γ (β T) z)) =
        fun z => ENNReal.ofReal (γ z) := by
      funext z
      simp [temperedDensity, hβT]
    change ∫⁻ _z, (1 : ℝ≥0∞) ∂(volume.withDensity fun z =>
      ENNReal.ofReal (temperedDensity charts γ (β T) z)) = _
    rw [hdens, lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hlhs, hT, hrhs]

end Cascade.TemperedSmc
