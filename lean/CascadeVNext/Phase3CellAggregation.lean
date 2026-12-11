import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

import CascadeVNext.Phase3CellAggregationSpec

/-!
# Cascade vNext Phase 3 — Stan-MIR categorical/ordinal/hmetad lifting, stable
# log-CDF primitives, and the exact cell-aggregation hoist

Proofs of the six frozen `Prop` targets of
`CascadeVNext.Phase3CellAggregationSpec`:

* **C1** is `Finset.sum_const` over each cell (`∑ _ : Fin n, l = n • l`).
* **C2** is `HasDerivAt.const_mul`.
* **C3** factors `e^a - e^b = e^a (1 - e^{b-a})` and splits the logarithm.
* **C4** is monotonicity of `log` applied to `e^a - e^b`.
* **C5** substitutes `t ↦ -t` in `∫_{Ioi x} φ` (the integrand is even) and
  identifies `Iio`/`Iic` integrals a.e.; the complement split gives `1 - Φ(x)`.
* **C6** rewrites `1 - Φ(x)` by C5 inside `log`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open CascadeVNext.Phase3CellAggregationSpec
open scoped BigOperators

namespace CascadeVNext

/-! ## C1. Exact cell-aggregation identity -/

theorem cell_aggregation_identity :
    CascadeVNext.Phase3CellAggregationSpec.cell_aggregation_identity := by
  intro K η counts
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## C2. Exact gradient scaling under aggregation -/

theorem cell_aggregation_gradient :
    CascadeVNext.Phase3CellAggregationSpec.cell_aggregation_gradient := by
  intro f x d n hf
  exact hf.const_mul (n : ℝ)

/-! ## C3. `log_diff_exp` algebraic identity -/

theorem log_diff_exp_identity :
    CascadeVNext.Phase3CellAggregationSpec.log_diff_exp_identity := by
  intro a b hb
  have hpos : 0 < Real.exp a - Real.exp b := by
    have h := Real.exp_lt_exp.mpr hb
    linarith
  have h1 : (0 : ℝ) < 1 - Real.exp (b - a) := by
    have h : Real.exp (b - a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hfactor : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show a + (b - a) = b by ring]
  unfold logDiffExp
  rw [hfactor, Real.log_mul (Real.exp_pos a).ne' h1.ne', Real.log_exp]

/-! ## C4. `log_diff_exp` monotonicity and bound -/

theorem log_diff_exp_monotone :
    CascadeVNext.Phase3CellAggregationSpec.log_diff_exp_monotone := by
  intro a₁ a₂ b hb hle
  have hpos₁ : 0 < Real.exp a₁ - Real.exp b := by
    have h := Real.exp_lt_exp.mpr hb
    linarith
  have hmono : Real.exp a₁ - Real.exp b ≤ Real.exp a₂ - Real.exp b := by
    have h := Real.exp_le_exp.mpr hle
    linarith
  constructor
  · exact Real.log_le_log hpos₁ hmono
  · have hle2 : Real.exp a₁ - Real.exp b ≤ Real.exp a₁ := by
      have h := Real.exp_pos b
      linarith
    calc logDiffExp a₁ b ≤ Real.log (Real.exp a₁) := Real.log_le_log hpos₁ hle2
      _ = a₁ := Real.log_exp a₁

/-! ## C5/C6. Normal CDF symmetry -/

/-- The standard normal density is even. -/
lemma normalPdf_neg (t : ℝ) : normalPdf (-t) = normalPdf t := by
  unfold normalPdf gaussianPDFReal
  congr 2
  ring_nf

/-- `∫_{Ioi x} φ = ∫_{Iic (-x)} φ` by the substitution `t ↦ -t`. -/
lemma integral_Ioi_normalPdf (x : ℝ) :
    (∫ t in Set.Ioi x, normalPdf t) = ∫ t in Set.Iic (-x), normalPdf t := by
  have heven : (∫ t in Set.Ioi x, normalPdf t) = ∫ t in Set.Ioi x, normalPdf (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [normalPdf_neg]
  rw [heven, integral_comp_neg_Ioi]

/-- `gaussianPDFReal 0 1` is integrable against volume. -/
lemma integrable_normalPdf : Integrable normalPdf := by
  unfold normalPdf
  exact integrable_gaussianPDFReal 0 1

theorem normal_cdf_symmetry :
    CascadeVNext.Phase3CellAggregationSpec.normal_cdf_symmetry := by
  intro x
  have htotal : (∫ t, normalPdf t) = 1 := by
    unfold normalPdf
    exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  have hsplit := integral_add_compl measurableSet_Iic integrable_normalPdf (μ := volume)
    (s := Set.Iic x) (f := normalPdf)
  rw [Set.compl_Iic] at hsplit
  have htail := integral_Ioi_normalPdf x
  unfold normalCdf
  linarith [hsplit, htotal, htail]

theorem normal_lccdf_symmetry :
    CascadeVNext.Phase3CellAggregationSpec.normal_lccdf_symmetry := by
  intro x _
  unfold normalLccdf normalLcdf
  rw [normal_cdf_symmetry x]

end CascadeVNext
