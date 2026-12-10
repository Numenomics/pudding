/-
  Cascade vNext — Phase 3 Wave 7 Batch S proofs (S1–S8).
  Proves every Prop in `CascadeVNext.Phase3SMCAndResamplingSpec`.
-/

import CascadeVNext.Phase3SMCAndResamplingSpec
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CascadeVNext.Phase3SMCAndResampling

open MeasureTheory
open scoped BigOperators
open CascadeVNext.Phase3SMCAndResamplingSpec

/-- S1 -/
theorem resampling_unbiased_expectation : ResamplingUnbiasedExpectationProp := by
  unfold ResamplingUnbiasedExpectationProp
  intro Ω n p N w f M hM h
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h i
  calc ∑ ω, p ω * (1 / M * (N ω i * f i))
      = (1 / M) * (∑ ω, p ω * N ω i) * f i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ = w i * f i := by
        rw [hi]
        field_simp

/-- S2 -/
theorem ess_weight_tempering_max_at_zero : EssWeightTemperingMaxAtZeroProp := by
  unfold EssWeightTemperingMaxAtZeroProp
  intro n u β hn
  dsimp only
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : ∀ b : ℝ, 0 < ∑ i, (Real.exp (b * u i)) ^ 2 :=
    fun b => Finset.sum_pos (fun i _ => by positivity) hne
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : (∑ i : Fin n, Real.exp (0 * u i)) ^ 2 / (∑ i : Fin n, (Real.exp (0 * u i)) ^ 2)
      = (n : ℝ) := by
    simp only [zero_mul, Real.exp_zero, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sq, mul_div_assoc, div_self hn0, mul_one]
  refine ⟨h0, ?_⟩
  rw [h0, div_le_iff₀ (hpos β)]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.exp (β * u i))

/-- S3 -/
theorem smc_ess_threshold_max_weight_bound : SmcEssThresholdMaxWeightBoundProp := by
  unfold SmcEssThresholdMaxWeightBoundProp
  intro n w τ hn hτ hw hs hess i
  rw [hs, one_pow] at hess
  have hτn : 0 < τ * (n : ℝ) := mul_pos hτ (by exact_mod_cast hn)
  have hS0 : 0 ≤ ∑ j, (w j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSpos : 0 < ∑ j, (w j) ^ 2 := by
    rcases hS0.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hess; linarith
  rw [le_div_iff₀ hSpos] at hess
  have hwi : w i ^ 2 ≤ ∑ j, (w j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (w j) ^ 2) (fun j _ => sq_nonneg (w j))
      (Finset.mem_univ i)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hτn)]
  calc w i * Real.sqrt (τ * n) = Real.sqrt (w i ^ 2 * (τ * n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw i)]
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_right hwi hτn.le
        linarith)
    _ = 1 := Real.sqrt_one

/-- S4 -/
theorem particle_weight_degeneracy_product : ParticleWeightDegeneracyProductProp := by
  unfold ParticleWeightDegeneracyProductProp
  intro c d hc
  have h0 : 0 < 1 / c := by positivity
  have h1 : 1 / c < 1 := by rw [div_lt_one (by linarith)]; exact hc
  refine ⟨pow_pos h0 d, ?_, fun hd => pow_lt_one₀ h0.le h1 (by omega)⟩
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos h0 d) h1

/-- S5 -/
theorem mis_balance_heuristic_unbiased : MisBalanceHeuristicUnbiasedProp := by
  unfold MisBalanceHeuristicUnbiasedProp
  intro α _ μ K c q p f hc hcs hq
  dsimp only
  intro hint
  have hmix : ∀ x, 0 < ∑ k, c k * q k x := by
    intro x
    apply Finset.sum_pos (fun k _ => mul_pos (hc k) (hq k x))
    rcases K with _ | K
    · simp at hcs
    · exact Finset.univ_nonempty
  have hw : ∀ x, ∑ k, c k * q k x / ∑ j, c j * q j x = 1 := by
    intro x
    rw [← Finset.sum_div]
    exact div_self (hmix x).ne'
  refine ⟨hw, ?_⟩
  rw [← integral_finsetSum _ (fun k _ => hint k)]
  congr 1
  funext x
  have hterm : ∀ k, (c k * q k x / (∑ j, c j * q j x)) * (p x / q k x) * f x * q k x
      = (c k * q k x / (∑ j, c j * q j x)) * (f x * p x) := by
    intro k
    have hqk := (hq k x).ne'
    have h1 : q k x * (p x / q k x) = p x := mul_div_cancel₀ _ hqk
    calc (c k * q k x / (∑ j, c j * q j x)) * (p x / q k x) * f x * q k x
        = (c k / (∑ j, c j * q j x)) * (q k x * (p x / q k x)) * f x * q k x := by ring
      _ = (c k * q k x / (∑ j, c j * q j x)) * (f x * p x) := by rw [h1]; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_mul, hw x, one_mul]

/-- S6 -/
theorem rao_blackwellized_is_variance_reduction :
    RaoBlackwellizedIsVarianceReductionProp := by
  unfold RaoBlackwellizedIsVarianceReductionProp
  intro m n p q w hp hps hq hqs
  dsimp only
  refine ⟨?_, ?_⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · set μ := ∑ i, ∑ j, p i * q i j * w i j with hμ
    apply Finset.sum_le_sum
    intro i _
    have e : ∑ j, q i j * w i j - μ = ∑ j, q i j * (w i j - μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqs i, one_mul]
    have key : (∑ j, q i j * w i j - μ) ^ 2 ≤ ∑ j, q i j * (w i j - μ) ^ 2 := by
      rw [e]
      have := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le (t := Finset.univ)
        (w := fun j => q i j) (p := fun j => w i j - μ) (fun j _ => hq i j) (hqs i)
        (fun j _ => Set.mem_univ _)
      simpa [smul_eq_mul] using this
    calc p i * (∑ j, q i j * w i j - μ) ^ 2
        ≤ p i * ∑ j, q i j * (w i j - μ) ^ 2 := mul_le_mul_of_nonneg_left key (hp i)
      _ = ∑ j, p i * q i j * (w i j - μ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- S7 -/
theorem split_rhat_within_between_bounds : SplitRhatWithinBetweenBoundsProp := by
  unfold SplitRhatWithinBetweenBoundsProp
  intro W B n hW hB hn
  dsimp only
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnW : 0 < (n : ℝ) * W := mul_pos hn' hW
  have e : ((((n : ℝ) - 1) / (n : ℝ)) * W + (1 / (n : ℝ)) * B) / W
      = 1 - 1 / (n : ℝ) + B / ((n : ℝ) * W) := by
    field_simp
  have h1n : 1 / (n : ℝ) < 1 := by
    rw [div_lt_one hn']; exact_mod_cast (by omega : 1 < n)
  have hBn : 0 ≤ B / ((n : ℝ) * W) := div_nonneg hB hnW.le
  refine ⟨e, ?_, ?_⟩
  · rw [e]; linarith
  · rw [e]
    constructor
    · intro h
      have h2 : 1 / (n : ℝ) ≤ B / ((n : ℝ) * W) := by linarith
      rw [div_le_div_iff₀ hn' hnW] at h2
      have h3 : (n : ℝ) * W ≤ n * B := by linarith
      exact le_of_mul_le_mul_left h3 hn'
    · intro h
      have h2 : 1 / (n : ℝ) ≤ B / ((n : ℝ) * W) := by
        rw [div_le_div_iff₀ hn' hnW]
        nlinarith
      linarith

/-- S8 -/
theorem mcse_ess_scaling_bound : McseEssScalingBoundProp := by
  unfold McseEssScalingBoundProp
  intro σ e1 e2 hσ h1 h12
  have hs1 : 0 < Real.sqrt e1 := Real.sqrt_pos.mpr (by linarith)
  refine ⟨div_le_div_of_nonneg_left hσ.le hs1 (Real.sqrt_le_sqrt h12), ?_⟩
  have h1' : 1 ≤ Real.sqrt e1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt h1
  rw [div_le_iff₀ hs1]
  exact le_mul_of_one_le_right hσ.le h1'

end CascadeVNext.Phase3SMCAndResampling

#print axioms CascadeVNext.Phase3SMCAndResampling.resampling_unbiased_expectation
#print axioms CascadeVNext.Phase3SMCAndResampling.ess_weight_tempering_max_at_zero
#print axioms CascadeVNext.Phase3SMCAndResampling.smc_ess_threshold_max_weight_bound
#print axioms CascadeVNext.Phase3SMCAndResampling.particle_weight_degeneracy_product
#print axioms CascadeVNext.Phase3SMCAndResampling.mis_balance_heuristic_unbiased
#print axioms CascadeVNext.Phase3SMCAndResampling.rao_blackwellized_is_variance_reduction
#print axioms CascadeVNext.Phase3SMCAndResampling.split_rhat_within_between_bounds
#print axioms CascadeVNext.Phase3SMCAndResampling.mcse_ess_scaling_bound
