import CascadeVNext.Phase3RqmcPolishSpec
import Mathlib.Tactic

/-!
# Cascade vNext Phase 3 — RQMC Polish, Diagonal Shrinkage & Adaptive Tail (Proofs)
-/

noncomputable section

open scoped BigOperators
open CascadeVNext.Phase3RqmcPolishSpec

namespace CascadeVNext.Phase3RqmcPolish

theorem cranley_patterson_fract_bijection_proof :
    Phase3RqmcPolishSpec.cranley_patterson_fract_bijection := by
  intro x u hu0 hu1
  refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have hsub : Int.fract (x + u) - x = u + (-(⌊x + u⌋ : ℤ) : ℝ) := by
    change x + u - (⌊x + u⌋ : ℝ) - x = _
    ring
  rw [hsub]
  change u + (-(⌊x + u⌋ : ℤ) : ℝ) - (⌊u + (-(⌊x + u⌋ : ℤ) : ℝ)⌋ : ℝ) = u
  rw [← Int.cast_neg, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hu0, hu1⟩, zero_add]
  push_cast
  ring

theorem rqmc_mixture_is_unbiased_proof :
    Phase3RqmcPolishSpec.rqmc_mixture_is_unbiased := by
  intro X K _ _ pi q q_k N_k N hN hsum hq hqne
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    (1 / (N : ℝ)) * ∑ k : K, ∑ _i ∈ Finset.range (N_k k), ∑ x : X, q_k k x * (pi x / q x)
        = (1 / (N : ℝ)) * ∑ k : K, (N_k k : ℝ) * ∑ x : X, q_k k x * (pi x / q x) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * ∑ x : X, q_k k x * (pi x / q x) := by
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

theorem diagonal_shrinkage_pd_and_trace_proof :
    Phase3RqmcPolishSpec.diagonal_shrinkage_pd_and_trace := by
  intro d S lam hlam0 hlam1 hPD S_reg
  refine ⟨?_, ?_⟩
  · intro v hv
    have hSv : 0 < ∑ i : Fin d, ∑ j : Fin d, v i * S i j * v j := hPD v hv
    have hdiag_pos : ∀ i : Fin d, 0 < S i i := by
      intro i
      let e : Fin d → ℝ := fun j => if j = i then 1 else 0
      have he : ∃ j, e j ≠ 0 := ⟨i, by simp [e]⟩
      have hpe := hPD e he
      simpa [e] using hpe
    have hdiag_sum : 0 < ∑ i : Fin d, v i * S i i * v i := by
      rcases hv with ⟨i₀, hi₀⟩
      refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · intro i _
        have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
        have h1 : v i * S i i * v i = S i i * (v i * v i) := by ring
        rw [h1]
        exact mul_nonneg (hdiag_pos i).le hsq
      · have hsq : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
        have h1 : v i₀ * S i₀ i₀ * v i₀ = S i₀ i₀ * (v i₀ * v i₀) := by ring
        rw [h1]
        exact mul_pos (hdiag_pos i₀) hsq
    have hsplit :
        ∑ i : Fin d, ∑ j : Fin d, v i * S_reg i j * v j =
          (1 - lam) * (∑ i : Fin d, ∑ j : Fin d, v i * S i j * v j) +
          lam * (∑ i : Fin d, v i * S i i * v i) := by
      dsimp [S_reg]
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hrow :
            ∑ j : Fin d, v i * (lam * (if i = j then S i j else 0)) * v j =
              lam * (v i * S i i * v i) := by
          trans ∑ j : Fin d, (if i = j then lam * (v i * S i i * v i) else 0)
          · refine Finset.sum_congr rfl ?_
            intro j _
            split_ifs with hij
            · subst hij; ring
            · ring
          · simp
        exact hrow
    rw [hsplit]
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · simpa using hSv
    · have h1 : 0 ≤ (1 - lam) * (∑ i : Fin d, ∑ j : Fin d, v i * S i j * v j) :=
        mul_nonneg (sub_nonneg.mpr hlam1) hSv.le
      have h2 : 0 < lam * (∑ i : Fin d, v i * S i i * v i) :=
        mul_pos hlam_pos hdiag_sum
      linarith
  · refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [S_reg]
    simp
    ring

theorem student_t_tail_domination_proof :
    Phase3RqmcPolishSpec.student_t_tail_domination := by
  intro ν₁ ν₂ d q hν₁ hν₁₂ hd hq
  have hν₂ : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₁₂
  have h1qν₁_nonneg : 0 ≤ 1 + q / ν₁ := by positivity
  have h1qν₂_ge1 : 1 ≤ 1 + q / ν₂ := by
    have : 0 ≤ q / ν₂ := div_nonneg hq hν₂.le
    linarith
  have h_base : 1 + q / ν₁ ≤ (ν₂ / ν₁) * (1 + q / ν₂) := by
    have hratio : 1 ≤ ν₂ / ν₁ := (one_le_div hν₁).mpr hν₁₂
    have hmul : (ν₂ / ν₁) * (q / ν₂) = q / ν₁ := by
      field_simp [hν₁.ne', hν₂.ne']
    nlinarith
  have h_pow1 :
      (1 + q / ν₁) ^ (ν₁ + d) ≤ ((ν₂ / ν₁) * (1 + q / ν₂)) ^ (ν₁ + d) := by
    exact Real.rpow_le_rpow h1qν₁_nonneg h_base (by linarith)
  have h_mul_rpow :
      ((ν₂ / ν₁) * (1 + q / ν₂)) ^ (ν₁ + d) =
        (ν₂ / ν₁) ^ (ν₁ + d) * (1 + q / ν₂) ^ (ν₁ + d) := by
    exact Real.mul_rpow (div_nonneg hν₂.le hν₁.le) (by linarith)
  have h_pow2 : (1 + q / ν₂) ^ (ν₁ + d) ≤ (1 + q / ν₂) ^ (ν₂ + d) := by
    exact Real.rpow_le_rpow_of_exponent_le h1qν₂_ge1 (by linarith)
  have h_fac_nonneg : 0 ≤ (ν₂ / ν₁) ^ (ν₁ + d) := by positivity
  calc
    (1 + q / ν₁) ^ (ν₁ + d)
        ≤ (ν₂ / ν₁) ^ (ν₁ + d) * (1 + q / ν₂) ^ (ν₁ + d) := by
          rw [← h_mul_rpow]; exact h_pow1
    _ ≤ (ν₂ / ν₁) ^ (ν₁ + d) * (1 + q / ν₂) ^ (ν₂ + d) :=
          mul_le_mul_of_nonneg_left h_pow2 h_fac_nonneg

end CascadeVNext.Phase3RqmcPolish
