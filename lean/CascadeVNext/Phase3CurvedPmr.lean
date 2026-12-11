import CascadeVNext.Phase3CurvedPmrSpec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Curved PMR, Unimodal Fast-Path & Tail Coverage Proofs

Machine-checked proofs of the six frozen `Prop` targets in
`CascadeVNext.Phase3CurvedPmrSpec`.
-/

noncomputable section

open Real
open scoped BigOperators

namespace CascadeVNext
namespace Phase3CurvedPmr

theorem pmr_gaussian_momentum_preservation :
    CascadeVNext.Phase3CurvedPmrSpec.pmr_gaussian_momentum_preservation := by
  intro c s v cov_px hcs hcov
  subst hcov
  calc
    c ^ 2 * v + 2 * c * s * 0 + s ^ 2 * v
        = (c ^ 2 + s ^ 2) * v := by ring
    _ = 1 * v := by rw [hcs]
    _ = v := one_mul v

theorem pmr_generalized_detailed_balance :
    CascadeVNext.Phase3CurvedPmrSpec.pmr_generalized_detailed_balance := by
  intro S _ _ pi_dens L rev hpos hrev hpi hL a s'
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h1 := congrArg (fun z => rev (L (rev z))) hxy
    simpa only [hL, hrev] using h1
  have hL_inv_s' : L (rev (L (rev s'))) = s' := by
    rw [hL (rev s'), hrev s']
  have hrev_inj : Function.Injective rev := by
    intro x y hxy
    have h := congrArg rev hxy
    simpa [hrev] using h
  -- Split the sum into the accepted (`L s = s'`) and rejected (`rev s = s'`) parts
  have h_split :
      (∑ s : S, pi_dens s * ((if L s = s' then a s else 0) + (if rev s = s' then 1 - a s else 0))) =
      (∑ s : S, if L s = s' then pi_dens s * a s else 0) +
      (∑ s : S, if rev s = s' then pi_dens s * (1 - a s) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [h_split]
  have h_acc_sum :
      (∑ s : S, if L s = s' then pi_dens s * a s else 0) =
      pi_dens (rev (L (rev s'))) * a (rev (L (rev s'))) := by
    refine (Finset.sum_eq_single (rev (L (rev s'))) ?_ ?_).trans (by simp [hL_inv_s'])
    · intro s _ hs
      have hne : L s ≠ s' := by
        intro hEq
        apply hs
        apply hL_inj
        rw [hEq, hL_inv_s']
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h_rej_sum :
      (∑ s : S, if rev s = s' then pi_dens s * (1 - a s) else 0) =
      pi_dens (rev s') * (1 - a (rev s')) := by
    refine (Finset.sum_eq_single (rev s') ?_ ?_).trans (by simp [hrev s'])
    · intro s _ hs
      have hne : rev s ≠ s' := by
        intro hEq
        apply hs
        apply hrev_inj
        rw [hEq, hrev s']
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h_acc_sum, h_rej_sum]
  -- Detailed balance on the accepted leg
  have h_db :
      pi_dens (rev (L (rev s'))) * a (rev (L (rev s'))) = pi_dens (rev s') * a (rev s') := by
    dsimp only [a]
    have h1 : pi_dens (rev (L (rev s'))) = pi_dens (L (rev s')) := hpi (L (rev s'))
    have h2 : L (rev (L (rev s'))) = s' := hL_inv_s'
    have h3 : pi_dens s' = pi_dens (rev s') := (hpi s').symm
    have hm1 : ∀ x y : ℝ, 0 < x → x * min 1 (y / x) = min x y := by
      intro x y hx
      rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
    rw [hm1 _ _ (hpos _), hm1 _ _ (hpos _), h1, h2, h3, min_comm]
  rw [h_db]
  calc
    pi_dens (rev s') * a (rev s') + pi_dens (rev s') * (1 - a (rev s'))
        = pi_dens (rev s') := by ring
    _ = pi_dens s' := hpi s'

theorem pmr_ar1_autocorr_time_monotone :
    CascadeVNext.Phase3CurvedPmrSpec.pmr_ar1_autocorr_time_monotone := by
  refine ⟨?_, ?_⟩
  · intro ρ₁ ρ₂ h0 h12 h21
    have d1 : 0 < 1 - ρ₁ := by linarith
    have d2 : 0 < 1 - ρ₂ := by linarith
    rw [div_lt_div_iff₀ d1 d2]
    nlinarith
  · intro ρ hm1 h0
    have d : 0 < 1 - ρ := by linarith
    rw [div_lt_one d]
    linarith

theorem unimodal_fast_path_f11_unbiased :
    CascadeVNext.Phase3CurvedPmrSpec.unimodal_fast_path_f11_unbiased := by
  intro Ω₁ Ω₂ _ _ p q stopFast _ Z_fast Z_smc Z hp hq hf hs
  have h_inner : ∀ ω₁ : Ω₁,
      (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * (if stopFast ω₁ then Z_fast ω₂ else Z_smc ω₂)) =
      p ω₁ * Z := by
    intro ω₁
    by_cases h : stopFast ω₁
    · simp only [h, ↓reduceIte]
      calc
        (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * Z_fast ω₂)
            = p ω₁ * (∑ ω₂ : Ω₂, q ω₂ * Z_fast ω₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω₂ _ => by ring
        _ = p ω₁ * Z := by rw [hf]
    · simp only [h, ↓reduceIte]
      calc
        (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * Z_smc ω₂)
            = p ω₁ * (∑ ω₂ : Ω₂, q ω₂ * Z_smc ω₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω₂ _ => by ring
        _ = p ω₁ * Z := by rw [hs]
  simp_rw [h_inner]
  rw [← Finset.sum_mul, hp, one_mul]

theorem pareto_k_finite_variance_threshold :
    CascadeVNext.Phase3CurvedPmrSpec.pareto_k_finite_variance_threshold := by
  intro L hL
  have hLpos : 0 < L := by linarith
  have hinv : 1 / L ≤ 0.5 := by
    rw [div_le_iff₀ hLpos]
    linarith
  have hsub : 0.5 ≤ 1 - 1 / L := by linarith
  have hmin : min (0.5 : ℝ) (1 - 1 / L) = 0.5 := min_eq_left hsub
  rw [hmin]
  norm_num

theorem laplace_box_tail_domination :
    CascadeVNext.Phase3CurvedPmrSpec.laplace_box_tail_domination := by
  intro w M r lam _ _ _ _
  ring

end Phase3CurvedPmr
end CascadeVNext
