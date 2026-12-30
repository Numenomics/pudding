import Foundations.AtlasSotaSpec
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — Atlas SOTA Polish & Stratified Readout (Proofs)

Proofs of the 5 frozen `Prop` targets in `Phase3AtlasSotaSpec`:
- `stratified_mixture_is_unbiased`
- `stratified_variance_domination`
- `systematic_stratum_offspring_bounds`
- `hamilton_apportionment_exact_sum_and_bound`
- `shrinkage_and_quantile_laws_monotone`
-/

noncomputable section

open scoped BigOperators
open Cascade.Phase3AtlasSotaSpec

namespace Cascade.Phase3AtlasSota

theorem stratified_mixture_is_unbiased_proof :
    Phase3AtlasSotaSpec.stratified_mixture_is_unbiased := by
  intro X K _ _ pi q q_k N_k N hN hsum hq hqne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  calc
    (1 / (N : ℝ)) * ∑ k : K, (N_k k : ℝ) * ∑ x : X, q_k k x * (pi x / q x)
        = ∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * ∑ x : X, q_k k x * (pi x / q x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    _ = ∑ k : K, ∑ x : X, ((N_k k : ℝ) / (N : ℝ)) * (q_k k x * (pi x / q x)) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum]
    _ = ∑ x : X, ∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * (q_k k x * (pi x / q x)) := by
          rw [Finset.sum_comm]
    _ = ∑ x : X, (∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * q_k k x) * (pi x / q x) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    _ = ∑ x : X, q x * (pi x / q x) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [← hq x]
    _ = ∑ x : X, pi x := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact mul_div_cancel₀ (pi x) (hqne x)

theorem stratified_variance_domination_proof :
    Phase3AtlasSotaSpec.stratified_variance_domination := by
  intro K _ p μ σ2 Z N hN hp _ _ var_strat var_mult
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgap_nonneg : 0 ≤ ∑ k : K, p k * (μ k - Z) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro k _
    exact mul_nonneg (hp k) (sq_nonneg _)
  have hinv_nonneg : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hdiff : var_mult - var_strat = (1 / (N : ℝ)) * ∑ k : K, p k * (μ k - Z) ^ 2 := by
    dsimp [var_mult, var_strat]
    ring
  refine ⟨?_, hdiff⟩
  have hdiff_nonneg : 0 ≤ var_mult - var_strat := by
    rw [hdiff]
    exact mul_nonneg hinv_nonneg hgap_nonneg
  linarith

theorem systematic_stratum_offspring_bounds_proof :
    Phase3AtlasSotaSpec.systematic_stratum_offspring_bounds := by
  intro M u a b hM hu0 hu1 ha0 hab hb1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Rewrite the filter predicate in terms of `j` bounds: `M * a - u ≤ j < M * b - u`.
  let lo : ℤ := Int.ceil ((M : ℝ) * a - u)
  let hi : ℤ := Int.ceil ((M : ℝ) * b - u)
  have hlo_nonneg : 0 ≤ lo := by
    have h1 : ((-1 : ℤ) : ℝ) < (M : ℝ) * a - u := by
      have : 0 ≤ (M : ℝ) * a := mul_nonneg hMpos.le ha0
      push_cast
      linarith
    have hlt : (-1 : ℤ) < lo := Int.lt_ceil.mpr h1
    omega
  have hhi_le_M : hi ≤ (M : ℤ) := by
    refine Int.ceil_le.mpr ?_
    have h1 : (M : ℝ) * b ≤ (M : ℝ) := mul_le_of_le_one_right hMpos.le hb1
    push_cast
    linarith
  have hlo_le_hi : lo ≤ hi := by
    refine Int.ceil_mono ?_
    nlinarith
  -- Equivalence: j ∈ range M satisfies `a ≤ (u + j)/M < b` iff `lo ≤ j < hi`.
  let S := Finset.filter (fun j : ℕ =>
    let t := (u + (j : ℝ)) / (M : ℝ)
    a ≤ t ∧ t < b) (Finset.range M)
  have hS_eq : S = (Finset.Ico lo.toNat hi.toNat) := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hpred : (a ≤ (u + (j : ℝ)) / (M : ℝ) ∧ (u + (j : ℝ)) / (M : ℝ) < b) ↔
        (lo ≤ (j : ℤ) ∧ (j : ℤ) < hi) := by
      rw [le_div_iff₀ hMpos, div_lt_iff₀ hMpos]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨Int.ceil_le.mpr ?_, Int.lt_ceil.mpr ?_⟩
        · exact_mod_cast (by linarith : (M : ℝ) * a - u ≤ (j : ℝ))
        · exact_mod_cast (by linarith : (j : ℝ) < (M : ℝ) * b - u)
      · rintro ⟨h1, h2⟩
        have h1' : (M : ℝ) * a - u ≤ (j : ℝ) :=
          (Int.le_ceil _).trans (by exact_mod_cast h1)
        have h2' : (j : ℝ) < (M : ℝ) * b - u :=
          (Int.lt_ceil.mp h2)
        refine ⟨by linarith, by linarith⟩
    constructor
    · rintro ⟨hjM, hab'⟩
      obtain ⟨h1, h2⟩ := hpred.mp hab'
      omega
    · rintro ⟨h1, h2⟩
      have h1' : lo ≤ (j : ℤ) := by omega
      have h2' : (j : ℤ) < hi := by omega
      have hjM : j < M := by omega
      exact ⟨hjM, hpred.mpr ⟨h1', h2'⟩⟩
  have hcard : (S.card : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    rw [hS_eq, Nat.card_Ico]
    have : hi.toNat - lo.toNat = (hi - lo).toNat := by omega
    rw [this]
    have hnn : 0 ≤ hi - lo := sub_nonneg.mpr hlo_le_hi
    have hcast : ((hi - lo).toNat : ℝ) = ((hi - lo : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast, Int.cast_sub]
  change (M : ℝ) * (b - a) - 1 < (S.card : ℝ) ∧ (S.card : ℝ) < (M : ℝ) * (b - a) + 1
  rw [hcard]
  have hlo_ge : (M : ℝ) * a - u ≤ (lo : ℝ) := Int.le_ceil _
  have hlo_lt : (lo : ℝ) < (M : ℝ) * a - u + 1 := Int.ceil_lt_add_one _
  have hhi_ge : (M : ℝ) * b - u ≤ (hi : ℝ) := Int.le_ceil _
  have hhi_lt : (hi : ℝ) < (M : ℝ) * b - u + 1 := Int.ceil_lt_add_one _
  constructor <;> linarith

private lemma exists_top_card_subset {K : ℕ} (r : Fin K → ℝ) :
    ∀ m ≤ K, ∃ T : Finset (Fin K), T.card = m ∧ ∀ k ∈ T, ∀ j ∉ T, r j ≤ r k := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅, rfl, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨T, hcard, htop⟩ := ih (Nat.le_of_succ_le hm)
    have hcomp_ne : (Finset.univ \ T).Nonempty := by
      have hcard_lt : T.card < (Finset.univ : Finset (Fin K)).card := by
        rw [hcard, Finset.card_univ, Fintype.card_fin]
        omega
      exact Finset.sdiff_nonempty.mpr fun hsub =>
        not_le_of_gt hcard_lt (Finset.card_le_card hsub)
    obtain ⟨j0, hj0_mem, hj0_max⟩ := Finset.exists_max_image (Finset.univ \ T) r hcomp_ne
    have hj0_not : j0 ∉ T := (Finset.mem_sdiff.mp hj0_mem).2
    refine ⟨insert j0 T, by rw [Finset.card_insert_of_notMem hj0_not, hcard], ?_⟩
    intro k hk j hj
    have hj_notT : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
    have hj_sdiff : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notT⟩
    rcases Finset.mem_insert.mp hk with rfl | hkT
    · exact hj0_max j hj_sdiff
    · exact htop k hkT j hj_notT

theorem hamilton_apportionment_exact_sum_and_bound_proof :
    Phase3AtlasSotaSpec.hamilton_apportionment_exact_sum_and_bound := by
  intro K N w hw hSpos S q f r R
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k => by
    dsimp [q]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hw k)) hSpos.le
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => sub_nonneg.mpr (Nat.floor_le (hq_nonneg k))
  have hr_lt_one : ∀ k, r k < 1 := fun k => by
    dsimp [r, f]
    linarith [Nat.lt_floor_add_one (q k)]
  have hq_sum : ∑ k : Fin K, q k = (N : ℝ) := by
    dsimp [q]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change (N : ℝ) * S / S = (N : ℝ)
    exact mul_div_cancel_right₀ (N : ℝ) hSpos.ne'
  have hf_sum_le : ∑ k : Fin K, f k ≤ N := by
    have hreal : ((∑ k : Fin K, f k : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_sum, ← hq_sum]
      exact Finset.sum_le_sum fun k _ => Nat.floor_le (hq_nonneg k)
    exact_mod_cast hreal
  have hR_real : (R : ℝ) = ∑ k : Fin K, r k := by
    dsimp [R, r]
    rw [Nat.cast_sub hf_sum_le, Finset.sum_sub_distrib, hq_sum, Nat.cast_sum]
  have hR_le_K : R ≤ K := by
    have hreal : (R : ℝ) ≤ (K : ℝ) := by
      rw [hR_real]
      calc ∑ k : Fin K, r k
          ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hr_lt_one k).le
        _ = (K : ℝ) := by simp
    exact_mod_cast hreal
  refine ⟨exists_top_card_subset r R hR_le_K, ?_⟩
  intro T hTcard hTtop c
  refine ⟨?_, ?_⟩
  · dsimp [c]
    rw [Finset.sum_add_distrib]
    have hsum_ite : (∑ k : Fin K, if k ∈ T then (1 : ℕ) else 0) = T.card := by
      simp
    rw [hsum_ite, hTcard]
    dsimp [R]
    omega
  · intro k
    by_cases hk : k ∈ T
    · have hr_pos : 0 < r k := by
        by_contra hle
        push Not at hle
        have hrk0 : r k = 0 := le_antisymm hle (hr_nonneg k)
        have hout0 : ∀ j ∉ T, r j = 0 := fun j hj =>
          le_antisymm ((hTtop k hk j hj).trans_eq hrk0) (hr_nonneg j)
        have hsum_eq : ∑ i : Fin K, r i = ∑ i ∈ T.erase k, r i := by
          rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hout0 j hj)]
          rw [← Finset.add_sum_erase T r hk, hrk0, zero_add]
        have hsum_le : ∑ i ∈ T.erase k, r i ≤ ((T.erase k).card : ℝ) := by
          calc ∑ i ∈ T.erase k, r i
              ≤ ∑ _i ∈ T.erase k, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hr_lt_one i).le
            _ = ((T.erase k).card : ℝ) := by simp
        have hcard_erase : (T.erase k).card = R - 1 := by
          rw [Finset.card_erase_of_mem hk, hTcard]
        have hR_pos : 1 ≤ R := by
          have : 0 < T.card := Finset.card_pos.mpr ⟨k, hk⟩
          omega
        have hR_le : (R : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by
          rw [hR_real, hsum_eq, ← hcard_erase]
          exact hsum_le
        rw [Nat.cast_sub hR_pos, Nat.cast_one] at hR_le
        linarith
      dsimp [c]
      simp only [hk, ↓reduceIte]
      rw [Nat.cast_add, Nat.cast_one, abs_lt]
      have hlt := hr_lt_one k
      dsimp [r] at hr_pos hlt
      constructor <;> linarith
    · dsimp [c]
      simp only [hk, ↓reduceIte, add_zero]
      rw [abs_lt]
      have hnn := hr_nonneg k
      have hlt := hr_lt_one k
      dsimp [r] at hnn hlt
      constructor <;> linarith

theorem shrinkage_and_quantile_laws_monotone_proof :
    Phase3AtlasSotaSpec.shrinkage_and_quantile_laws_monotone := by
  refine ⟨?_, ?_⟩
  · intro d n₁ n₂ hd hn₁ hn₁₂ lam
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hden1 : (0 : ℝ) < ((n₁ + d + 1 : ℕ) : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((n₂ + d + 1 : ℕ) : ℝ) := by positivity
    have hlt_den : ((n₁ + d + 1 : ℕ) : ℝ) < ((n₂ + d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n₁ + d + 1 < n₂ + d + 1)
    have hlt1 : (d : ℝ) + 1 < ((n₁ + d + 1 : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
      linarith
    refine ⟨div_pos hd1 hden2, ?_, ?_⟩
    · exact div_lt_div_of_pos_left hd1 hden1 hlt_den
    · exact (div_lt_one hden1).mpr hlt1
  · intro c_q ε₁ ε₂ hc hε₁ hε₁₂
    have hε₂ : 0 < ε₂ := lt_trans hε₁ hε₁₂
    have hsq₁ : 0 < ε₁ ^ 2 := sq_pos_of_pos hε₁
    have hsq₂ : 0 < ε₂ ^ 2 := sq_pos_of_pos hε₂
    have hsq_lt : ε₁ ^ 2 < ε₂ ^ 2 := by nlinarith
    exact ⟨div_pos hc hsq₂, div_lt_div_of_pos_left hc hsq₁ hsq_lt⟩

end Cascade.Phase3AtlasSota
