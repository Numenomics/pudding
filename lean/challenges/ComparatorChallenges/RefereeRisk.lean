module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration

/-!
Statement-only comparator challenge for `Cascade.Certificates.RefereeRisk`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cascade.RefereeRisk

theorem split_ref_cross_algebra (q a b p : ℝ) :
    (q - a) * (q - b) =
      (q - p) ^ 2 - (q - p) * (a - p) - (q - p) * (b - p) + (a - p) * (b - p) := by
  sorry

theorem single_ref_sq_algebra (q a p : ℝ) :
    (q - a) ^ 2 = (q - p) ^ 2 - 2 * (q - p) * (a - p) + (a - p) ^ 2 := by
  sorry

theorem cross_replicate_algebra (q₁ q₂ a b p : ℝ) :
    (q₁ - a) * (q₂ - b) =
      (q₁ - p) * (q₂ - p) - (q₁ - p) * (b - p) - (a - p) * (q₂ - p) + (a - p) * (b - p) := by
  sorry

section ExpectationIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem split_ref_cross_unbiased {Q A B : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun Q A μ) (hQB : IndepFun Q B μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q ω - A ω) * (Q ω - B ω) ∂μ = ∫ ω, (Q ω - p) ^ 2 ∂μ := by
  sorry

theorem single_ref_sq_biased {Q A : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ)
    (hQA : IndepFun Q A μ) (hEA : ∫ ω, A ω ∂μ = p) :
    ∫ ω, (Q ω - A ω) ^ 2 ∂μ =
      (∫ ω, (Q ω - p) ^ 2 ∂μ) + (∫ ω, (A ω - p) ^ 2 ∂μ) := by
  sorry

theorem single_vs_split_ref_bias_gap {Q A B : Ω → ℝ} {p : ℝ}
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun Q A μ) (hQB : IndepFun Q B μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    (∫ ω, (Q ω - A ω) ^ 2 ∂μ) - (∫ ω, (Q ω - A ω) * (Q ω - B ω) ∂μ) =
        ∫ ω, (A ω - p) ^ 2 ∂μ ∧
      ∫ ω, (Q ω - p) ^ 2 ∂μ ≤ ∫ ω, (Q ω - A ω) ^ 2 ∂μ ∧
      (0 < ∫ ω, (A ω - p) ^ 2 ∂μ → ∫ ω, (Q ω - p) ^ 2 ∂μ < ∫ ω, (Q ω - A ω) ^ 2 ∂μ) := by
  sorry

theorem cross_replicate_ustat_eq_sq_bias {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1B : IndepFun Q₁ B μ)
    (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 := by
  sorry

theorem cross_replicate_ustat_of_identDistrib {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hId : IdentDistrib Q₁ Q₂ μ μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1B : IndepFun Q₁ B μ)
    (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ = ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 := by
  sorry

theorem mse_eq_bias_sq_add_var {Q : Ω → ℝ} {p : ℝ} (hQ : MemLp Q 2 μ) :
    ∫ ω, (Q ω - p) ^ 2 ∂μ =
      ((∫ ω, Q ω ∂μ) - p) ^ 2 + ∫ ω, (Q ω - ∫ ω', Q ω' ∂μ) ^ 2 ∂μ := by
  sorry

theorem within_run_variance_isolation {Q₁ Q₂ A B : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQ1A : IndepFun Q₁ A μ) (hQ1B : IndepFun Q₁ B μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hAQ2 : IndepFun A Q₂ μ) (hAB : IndepFun A B μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    (∫ ω, (Q₁ ω - A ω) * (Q₁ ω - B ω) ∂μ) - (∫ ω, (Q₁ ω - A ω) * (Q₂ ω - B ω) ∂μ) =
      ∫ ω, (Q₁ ω - ∫ ω', Q₁ ω' ∂μ) ^ 2 ∂μ := by
  sorry

theorem shared_ref_cross_replicate_biased {Q₁ Q₂ A : Ω → ℝ} {p : ℝ}
    (hQ₁ : MemLp Q₁ 2 μ) (hQ₂ : MemLp Q₂ 2 μ) (hA : MemLp A 2 μ)
    (hQ12 : IndepFun Q₁ Q₂ μ) (hQ1A : IndepFun Q₁ A μ) (hAQ2 : IndepFun A Q₂ μ)
    (hEq : ∫ ω, Q₁ ω ∂μ = ∫ ω, Q₂ ω ∂μ) (hEA : ∫ ω, A ω ∂μ = p) :
    ∫ ω, (Q₁ ω - A ω) * (Q₂ ω - A ω) ∂μ =
      ((∫ ω, Q₁ ω ∂μ) - p) ^ 2 + ∫ ω, (A ω - p) ^ 2 ∂μ := by
  sorry

end ExpectationIdentities

end Cascade.RefereeRisk
