import CascadeVNext.Phase3AtlasSotaSpec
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
open CascadeVNext.Phase3AtlasSotaSpec

namespace CascadeVNext.Phase3AtlasSota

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

theorem hamilton_apportionment_exact_sum_and_bound_proof :
    Phase3AtlasSotaSpec.hamilton_apportionment_exact_sum_and_bound := by
  intro q c hc
  have hfl : (Int.floor q : ℝ) ≤ q := Int.floor_le q
  have hlt : q < (Int.floor q : ℝ) + 1 := Int.lt_floor_add_one q
  rw [abs_lt]
  rcases hc with rfl | ⟨hstrict, rfl⟩
  · constructor <;> linarith
  · push_cast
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

end CascadeVNext.Phase3AtlasSota
