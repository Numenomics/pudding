import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Evidence from a window that the draws themselves chose

Before Cascade weighs a basin, it cuts off the early draws of a chain by a rule that looks at the
draws (`numenomics-cascade/src/cascade/v06/basin_evidence.rs`). The tests of `BasinEvidence` are for a
window that is fixed in advance. Testing each window that could be left at a level of its own repairs
that (`selected_window_evidence`). The levels fall by a factor with each cut, so that they add up to
the one asked for (`geometric_levels_le`). How the choice was made does not matter.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cascade.Transforms.SelectedWindow

/-- If each window `k` has an e-value and a threshold `c k` of its own, the chosen one passes with
probability at most the sum of `1 / c k`. -/
theorem selected_window_evidence {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
    {E : ι → Ω → ℝ≥0∞} (hm : ∀ k, AEMeasurable (E k) μ) (hE : ∀ k, ∫⁻ ω, E k ω ∂μ ≤ 1)
    (chosen : Ω → ι) {c : ι → ℝ≥0∞} (hc : ∀ k, c k ≠ 0) (hc' : ∀ k, c k ≠ ∞) :
    μ {ω | c (chosen ω) ≤ E (chosen ω) ω} ≤ ∑' k, (c k)⁻¹ := by
  have hsub : {ω | c (chosen ω) ≤ E (chosen ω) ω} ⊆ ⋃ k, {ω | c k ≤ E k ω} := fun ω hω =>
    mem_iUnion.2 ⟨chosen ω, hω⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_))
  refine (meas_ge_le_lintegral_div (hm k) (hc k) (hc' k)).trans ?_
  rw [← one_div]
  exact ENNReal.div_le_div_right (hE k) _

/-- Levels that fall by the factor `q` with every cut add up to at most `δ`, however many cuts there
could be. -/
theorem geometric_levels_le {q δ : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ k : Fin n, δ * ((1 - q) * q ^ (k : ℕ)) ≤ δ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => δ * ((1 - q) * q ^ k)), ← Finset.mul_sum,
    ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]
  exact mul_le_of_le_one_right hδ (sub_le_self _ (pow_nonneg hq.1 n))

end Cascade.Transforms.SelectedWindow
