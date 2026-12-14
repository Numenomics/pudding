import Cascade.Specs.Milestone2Spec
import Cascade.Specs.PilotSanity
import Cascade.Bridges.DefensiveIS

/-!
# Milestone 2 anti-vacuity witnesses

Concrete non-trivial witnesses satisfying the Milestone 2 preconditions (`SuwaTodoWeights` in both
the rejection-free `w_max ≤ 1/2` and positive-self-flow `w_max > 1/2` regimes, `PoolUnbiased` for
`N = 2` i.i.d. draws from a `K = 2` mixture in arbitrary dimension `d`, and a non-trivial
monotone temperature ladder `0 = β_0 < β_1 < β_2 = 1`).
-/

noncomputable section

namespace Cascade.Milestone2Sanity

open Cascade MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Rejection-free `p = 3` Suwa–Todo weights `(0.45, 0.35, 0.20)` (`w_max ≤ 1/2`). -/
def wRejFree : Fin 3 → ℝ := ![9 / 20, 7 / 20, 4 / 20]

theorem suwa_weights_rej_free : SuwaTodoWeights 3 wRejFree where
  hp := by decide
  nonneg := by intro i; fin_cases i <;> norm_num [wRejFree]
  sum_one := by simp [wRejFree, Fin.sum_univ_three]; norm_num
  antitone := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [wRejFree] <;> norm_num

theorem suwa_weights_rej_free_le_half : wRejFree ⟨0, by decide⟩ ≤ 1 / 2 := by
  norm_num [wRejFree]

/-- Heavy-mode `p = 3` Suwa–Todo weights `(0.70, 0.20, 0.10)` (`w_max > 1/2`, self-flow `0.40`). -/
def wHeavy : Fin 3 → ℝ := ![7 / 10, 2 / 10, 1 / 10]

theorem suwa_weights_heavy : SuwaTodoWeights 3 wHeavy where
  hp := by decide
  nonneg := by intro i; fin_cases i <;> norm_num [wHeavy]
  sum_one := by simp [wHeavy, Fin.sum_univ_three]; norm_num
  antitone := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [wHeavy] <;> norm_num

/-- Non-trivial `N = 2` i.i.d. particle pool drawn from `q0Measure (Sanity.charts d)` satisfies
`PoolUnbiased` in every dimension `d`. -/
theorem pool_unbiased_nontrivial (d : ℕ) :
    let qm := q0Measure (Sanity.charts d)
    PoolUnbiased (Measure.pi fun _ : Fin 2 => qm) qm 2
      (fun _ => 1) (fun ω i => ω i) := by
  intro qm f hf
  have hprob : IsProbabilityMeasure qm := by
    refine ⟨?_⟩
    have h := Cascade.DefensiveIS.q0_density d 2 (Sanity.charts d) (Sanity.charts_valid d)
    change (volume.withDensity fun z => ENNReal.ofReal (q0 (Sanity.charts d) z)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h.2.2
  have h_one : ∀ i : Fin 2,
      ∫⁻ ω : Fin 2 → Vec d, f (ω i) ∂(Measure.pi fun _ : Fin 2 => qm) = ∫⁻ x, f x ∂qm := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin 2 => qm) i
    rw [← lintegral_map hf (measurable_pi_apply i), hmp.map_eq]
  simp only [one_mul]
  have h_i : ∀ i : Fin 2, Measurable fun ω : Fin 2 → Vec d => f (ω i) :=
    fun i => hf.comp (measurable_pi_apply i)
  have hsum_m : Measurable fun ω : Fin 2 → Vec d => ∑ i : Fin 2, f (ω i) :=
    Finset.measurable_sum Finset.univ fun i _ => h_i i
  rw [lintegral_const_mul _ hsum_m, lintegral_finsetSum Finset.univ (fun i _ => h_i i)]
  simp only [h_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Non-trivial 2-stage monotone temperature ladder `β(0) = 0, β(1) = 1/2, β(2) = 1`. -/
def ladder2 : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | _ => 1

theorem ladder2_valid : ladder2 0 = 0 ∧ ladder2 2 = 1 ∧ ∀ t < 2, ladder2 t ≤ ladder2 (t + 1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro t ht
  interval_cases t <;> norm_num [ladder2]

end Cascade.Milestone2Sanity
