import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
Statement-only comparator challenge for `Cascade.Transforms.SelectedWindow`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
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
  sorry

/-- Levels that fall by the factor `q` with every cut add up to at most `δ`, however many cuts there
could be. -/
theorem geometric_levels_le {q δ : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ k : Fin n, δ * ((1 - q) * q ^ (k : ℕ)) ≤ δ := by
  sorry

end Cascade.Transforms.SelectedWindow
