/-
  Cascade vNext — Phase 3 Wave 6 Batch P proofs (P1–P8).
  Proves every Prop in `CascadeVNext.Phase3BayesInferenceSpec`.
-/

import CascadeVNext.Phase3BayesInferenceSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3BayesInference

open scoped BigOperators
open CascadeVNext.Phase3BayesInferenceSpec

/-- P1 -/
theorem laplace_rule_of_succession : LaplaceRuleOfSuccessionProp := by
  intro k n hk
  dsimp only
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨by positivity, ?_⟩, fun hn => ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- P2 -/
theorem normal_normal_sequential_invariance : NormalNormalSequentialInvarianceProp := by
  intro μ₀ τ₀ x₁ τ₁ x₂ τ₂ h0 h1 h2
  dsimp only
  have a : τ₀ + τ₁ ≠ 0 := by positivity
  have b : τ₀ + τ₂ ≠ 0 := by positivity
  have c : τ₀ + τ₁ + τ₂ ≠ 0 := by positivity
  have d : τ₀ + τ₂ + τ₁ ≠ 0 := by positivity
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- P3 -/
theorem bma_law_of_total_variance : BmaLawOfTotalVarianceProp := by
  intro K w μ v hw hs hv
  dsimp only
  have hB : 0 ≤ ∑ k, w k * (μ k - ∑ k, w k * μ k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  refine ⟨hB, by linarith, ?_⟩
  have key : ∀ m : ℝ, ∑ k, w k * (μ k - m) ^ 2 =
      ∑ k, w k * μ k ^ 2 - 2 * m * ∑ k, w k * μ k + m ^ 2 * ∑ k, w k := by
    intro m
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h : ∑ k, w k * (v k + μ k ^ 2) = ∑ k, w k * v k + ∑ k, w k * μ k ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key, hs, h]
  ring

/-- P4 -/
theorem normal_normal_empirical_bayes_risk_dominance :
    NormalNormalEmpiricalBayesRiskDominanceProp := by
  intro σ2 τ2 hs ht
  dsimp only
  have h : τ2 + σ2 ≠ 0 := by positivity
  have e : (τ2 / (τ2 + σ2)) ^ 2 * σ2 + (1 - τ2 / (τ2 + σ2)) ^ 2 * τ2
      = σ2 * τ2 / (τ2 + σ2) := by
    field_simp
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [e, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hs hs]
  · rw [e, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ht ht]

/-- P5 -/
theorem dirichlet_categorical_posterior_predictive :
    DirichletCategoricalPosteriorPredictiveProp := by
  intro K α c hK hα hc
  dsimp only
  have hS : 0 < ∑ k, α k :=
    Finset.sum_pos (fun k _ => hα k) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
  have hN : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc k
  have hSN : (∑ k, α k) + ∑ k, c k ≠ 0 := by linarith
  refine ⟨fun k => div_pos (add_pos_of_pos_of_nonneg (hα k) (hc k)) (by linarith), ?_,
    fun hN' k => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, div_self hSN]
  · have hS0 : (∑ k, α k) ≠ 0 := hS.ne'
    have hN0 : (∑ k, c k) ≠ 0 := hN'.ne'
    field_simp

/-- P6 -/
theorem predictive_cross_entropy_kl_decomposition :
    PredictiveCrossEntropyKLDecompositionProp := by
  intro n p q hp hq hsp hsq
  have first : ∑ i, p i * (-Real.log (q i)) =
      (∑ i, p i * (-Real.log (p i))) + ∑ i, p i * Real.log (p i / q i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hp i).ne' (hq i).ne']
    ring
  refine ⟨first, ?_⟩
  have pt : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at h1
    rw [Real.log_div (hp i).ne' (hq i).ne']
    have hp0 := (hp i).ne'
    have e : p i * (q i / p i - 1) = q i - p i := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (hp i).le]
  have : 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
    calc (0 : ℝ) = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, hsp, hsq]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => pt i
  linarith

/-- P7 -/
theorem likelihood_ratio_evalue_and_markov : LikelihoodRatioEValueAndMarkovProp := by
  intro n p0 p1 α h0 h1 hs0 hs1 hα
  dsimp only
  have first : ∑ i, p0 i * (p1 i / p0 i) = 1 := by
    rw [← hs1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (h0 i).ne'
    field_simp
  refine ⟨first, ?_⟩
  calc ∑ i ∈ Finset.univ.filter (fun i => 1 / α ≤ p1 i / p0 i), p0 i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => 1 / α ≤ p1 i / p0 i),
          α * (p0 i * (p1 i / p0 i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := (Finset.mem_filter.mp hi).2
        have h' := (div_le_iff₀ hα).mp h
        nlinarith [mul_le_mul_of_nonneg_left h' (h0 i).le]
    _ = α * ∑ i ∈ Finset.univ.filter (fun i => 1 / α ≤ p1 i / p0 i),
          p0 i * (p1 i / p0 i) := by rw [Finset.mul_sum]
    _ ≤ α * ∑ i, p0 i * (p1 i / p0 i) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => mul_nonneg (h0 i).le (div_nonneg (h1 i) (h0 i).le))) hα.le
    _ = α := by rw [first, mul_one]

/-- P8 -/
theorem evalue_convex_and_product_closure : EValueConvexAndProductClosureProp := by
  refine ⟨?_, ?_⟩
  · intro K n p w E hw hs hE
    calc ∑ i, p i * (∑ k, w k * E k i) = ∑ k, w k * ∑ i, p i * E k i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ k, w k * 1 := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE k) (hw k)
      _ = 1 := by simp [hs]
  · intro m n p q E1 E2 hp hq h1 h2 hs1 hs2
    have e : ∑ i, ∑ j, (p i * q j) * (E1 i * E2 j) =
        (∑ i, p i * E1 i) * (∑ j, q j * E2 j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hb : 0 ≤ ∑ j, q j * E2 j := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (h2 j)
    rw [e]
    simpa using mul_le_mul hs1 hs2 hb zero_le_one

end CascadeVNext.Phase3BayesInference

#print axioms CascadeVNext.Phase3BayesInference.laplace_rule_of_succession
#print axioms CascadeVNext.Phase3BayesInference.normal_normal_sequential_invariance
#print axioms CascadeVNext.Phase3BayesInference.bma_law_of_total_variance
#print axioms CascadeVNext.Phase3BayesInference.normal_normal_empirical_bayes_risk_dominance
#print axioms CascadeVNext.Phase3BayesInference.dirichlet_categorical_posterior_predictive
#print axioms CascadeVNext.Phase3BayesInference.predictive_cross_entropy_kl_decomposition
#print axioms CascadeVNext.Phase3BayesInference.likelihood_ratio_evalue_and_markov
#print axioms CascadeVNext.Phase3BayesInference.evalue_convex_and_product_closure
