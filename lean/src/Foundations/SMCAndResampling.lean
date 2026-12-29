/-
  Cascade vNext — Phase 3 Wave 7 Batch S proofs (S1–S8).
  Proves every Prop in `Cascade.Phase3SMCAndResamplingSpec`.
-/

import Foundations.SMCAndResamplingSpec
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Cascade.Phase3SMCAndResampling

open MeasureTheory
open scoped BigOperators
open Cascade.Phase3SMCAndResamplingSpec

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

/-! ## Geometric Tempering Kish ESS Strict Monotonicity (Motivated by Han & Gelman 2025, arXiv:2501.07685) -/

/-- Kish effective sample size for a finite weight vector `w : Fin R → ℝ`. -/
noncomputable def kishEss {R : ℕ} (w : Fin R → ℝ) : ℝ :=
  (∑ i, w i) ^ 2 / (∑ i, (w i) ^ 2)

/-- At `β = 0`, geometric tempering weights are uniform and Kish ESS equals `R`. -/
theorem ess_tempering_zero {R : ℕ} (ℓ : Fin R → ℝ) (hR : 0 < R) :
    kishEss (fun i => Real.exp (-(0 : ℝ) * ℓ i)) = (R : ℝ) := by
  simpa [kishEss] using (ess_weight_tempering_max_at_zero (fun i => -ℓ i) 0 hR).1

/-- For any nonempty particle ensemble `R > 0`, geometric tempering Kish ESS is strictly positive. -/
theorem ess_tempering_pos {R : ℕ} (ℓ : Fin R → ℝ) (hR : 0 < R) (β : ℝ) :
    0 < kishEss (fun i => Real.exp (-β * ℓ i)) := by
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  exact div_pos (sq_pos_of_pos (Finset.sum_pos (fun i _ => Real.exp_pos _) hne))
    (Finset.sum_pos (fun i _ => sq_pos_of_pos (Real.exp_pos _)) hne)

/-- Geometric tempering Kish ESS is continuous in the inverse temperature `β`. -/
theorem ess_tempering_continuous {R : ℕ} (ℓ : Fin R → ℝ) (hR : 0 < R) :
    Continuous (fun β : ℝ => kishEss (fun i => Real.exp (-β * ℓ i))) := by
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  have hsum : ∀ c : ℝ, Continuous (fun β : ℝ => ∑ i : Fin R, Real.exp (c * β * ℓ i)) := fun c =>
    Differentiable.continuous fun β => (HasDerivAt.fun_sum fun i _ =>
      (by simpa [mul_assoc] using ((hasDerivAt_id β).const_mul c).mul_const (ℓ i) :
        HasDerivAt (fun s => c * s * ℓ i) (c * ℓ i) β).exp).differentiableAt
  have hnum : Continuous (fun β : ℝ => ∑ i : Fin R, Real.exp (-β * ℓ i)) :=
    (hsum (-1)).congr fun β => Finset.sum_congr rfl fun i _ => by congr 1; ring
  have hden : Continuous (fun β : ℝ => ∑ i : Fin R, (Real.exp (-β * ℓ i)) ^ 2) :=
    (hsum (-2)).congr fun β => Finset.sum_congr rfl fun i _ => by rw [sq, ← Real.exp_add]; congr 1; ring
  exact (hnum.pow 2).div hden fun β =>
    (Finset.sum_pos (fun i _ => sq_pos_of_pos (Real.exp_pos _)) hne).ne'

/-- **Strict monotonicity of Kish ESS along geometric tempering.**
For non-constant losses `ℓ : Fin R → ℝ` (`∃ i j, ℓ i ≠ ℓ j`) and `0 ≤ β₁ < β₂`,
`kishEss (fun i => exp (-β₂ * ℓ i)) < kishEss (fun i => exp (-β₁ * ℓ i))`. -/
theorem ess_tempering_strict_anti {R : ℕ} (ℓ : Fin R → ℝ) (hnc : ∃ i j, ℓ i ≠ ℓ j)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂) :
    kishEss (fun i => Real.exp (-β₂ * ℓ i)) < kishEss (fun i => Real.exp (-β₁ * ℓ i)) := by
  rcases hnc with ⟨i₀, j₀, hne_ij⟩
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let Z : ℝ → ℝ := fun t => ∑ i : Fin R, Real.exp (-t * ℓ i)
  let N : ℝ → ℝ := fun t => ∑ i : Fin R, ℓ i * Real.exp (-t * ℓ i)
  let E : ℝ → ℝ := fun t => N t / Z t
  let g : ℝ → ℝ := fun β => 2 * Real.log (Z β) - Real.log (Z (2 * β))
  have hZpos : ∀ t, 0 < Z t := fun t => Finset.sum_pos (fun i _ => Real.exp_pos _) hne
  have hlin : ∀ (t : ℝ) (i : Fin R), HasDerivAt (fun s => Real.exp (-s * ℓ i))
      (Real.exp (-t * ℓ i) * (-ℓ i)) t := fun t i =>
    (by simpa using (hasDerivAt_id t).neg.mul_const (ℓ i) :
      HasDerivAt (fun s => -s * ℓ i) (-ℓ i) t).exp
  have hZderiv : ∀ t, HasDerivAt Z (-N t) t := fun t => by
    refine (HasDerivAt.fun_sum fun i _ => hlin t i).congr_deriv ?_
    simp only [N, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hNderiv : ∀ t, HasDerivAt N (-(∑ i : Fin R, (ℓ i) ^ 2 * Real.exp (-t * ℓ i))) t := fun t => by
    refine (HasDerivAt.fun_sum fun i _ => (hlin t i).const_mul (ℓ i)).congr_deriv ?_
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hEderiv : ∀ t, HasDerivAt E
      ((-(∑ i : Fin R, (ℓ i) ^ 2 * Real.exp (-t * ℓ i)) * Z t - N t * (-N t)) / (Z t) ^ 2) t :=
    fun t => (hNderiv t).div (hZderiv t) (hZpos t).ne'
  have hEanti : StrictAnti E := strictAnti_of_deriv_neg fun t => by
    rw [(hEderiv t).deriv]
    let w : Fin R → ℝ := fun i => Real.exp (-t * ℓ i)
    have hvar_id : 2 * ((∑ i, (ℓ i) ^ 2 * w i) * (∑ j, w j) - (∑ i, ℓ i * w i) ^ 2) =
        ∑ i, ∑ j, w i * w j * (ℓ i - ℓ j) ^ 2 := by
      have hexp : ∀ i j : Fin R, w i * w j * (ℓ i - ℓ j) ^ 2 =
          ((ℓ i) ^ 2 * w i) * w j - 2 * ((ℓ i * w i) * (ℓ j * w j)) +
          w i * ((ℓ j) ^ 2 * w j) := fun i j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hdouble_pos : 0 < ∑ i, ∑ j, w i * w j * (ℓ i - ℓ j) ^ 2 :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => by positivity)
        ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => by positivity)
          ⟨j₀, Finset.mem_univ _, mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
            (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_ij))⟩⟩
    exact div_neg_of_neg_of_pos (by dsimp only [Z, N, w] at *; nlinarith)
      (sq_pos_of_pos (hZpos t))
  have hgderiv : ∀ β, HasDerivAt g (2 * (E (2 * β) - E β)) β := fun β => by
    have h1 : HasDerivAt (fun b => Real.log (Z b)) (-E β) β :=
      ((hZderiv β).log (hZpos β).ne').congr_deriv (by dsimp only [E]; ring)
    have h2 : HasDerivAt (fun b => Real.log (Z (2 * b))) (-2 * E (2 * β)) β := by
      have hcomp : HasDerivAt (fun b => Z (2 * b)) ((-N (2 * β)) * 2) β :=
        (hZderiv (2 * β)).comp β (by simpa using (hasDerivAt_id β).const_mul (2 : ℝ))
      exact (hcomp.log (hZpos (2 * β)).ne').congr_deriv (by dsimp only [E]; ring)
    exact ((h1.const_mul 2).sub h2).congr_deriv (by ring)
  have hganti : StrictAntiOn g (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun β _ => (hgderiv β).continuousAt.continuousWithinAt) fun β hβ => by
        rw [interior_Ici] at hβ
        have hβpos : 0 < β := Set.mem_Ioi.mp hβ
        rw [(hgderiv β).deriv]
        linarith [hEanti (by linarith : β < 2 * β)]
  have hess_eq : ∀ β, kishEss (fun i => Real.exp (-β * ℓ i)) = Real.exp (g β) := fun β => by
    have hden : ∑ i : Fin R, (Real.exp (-β * ℓ i)) ^ 2 = Z (2 * β) :=
      Finset.sum_congr rfl fun i _ => by rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp only [kishEss, g]
    rw [hden, Real.exp_sub,
      show (2 : ℝ) * Real.log (Z β) = Real.log (Z β) + Real.log (Z β) by ring,
      Real.exp_add, Real.exp_log (hZpos β), Real.exp_log (hZpos (2 * β)), ← sq]
  rw [hess_eq β₂, hess_eq β₁]
  exact Real.exp_lt_exp.mpr (hganti hβ₁ (le_trans hβ₁ hβ.le) hβ)

/-- Exact bisection / Brent root-finding justification: for non-constant losses and any target
ESS in `[ESS(β_hi), R]`, there is a unique tempering inverse temperature `β ∈ [0, β_hi]`. -/
theorem ess_tempering_bisection_unique_root {R : ℕ} (ℓ : Fin R → ℝ) (hnc : ∃ i j, ℓ i ≠ ℓ j)
    {β_hi target : ℝ} (hβ_hi : 0 ≤ β_hi)
    (hlo : kishEss (fun i => Real.exp (-β_hi * ℓ i)) ≤ target) (hhi : target ≤ (R : ℝ)) :
    ∃! β, β ∈ Set.Icc 0 β_hi ∧ kishEss (fun i => Real.exp (-β * ℓ i)) = target := by
  have hR : 0 < R := by rcases hnc with ⟨i, _, _⟩; exact Fin.pos i
  have hmem : target ∈ Set.Icc (kishEss (fun i => Real.exp (-β_hi * ℓ i)))
      (kishEss (fun i => Real.exp (-(0 : ℝ) * ℓ i))) := by
    rw [ess_tempering_zero ℓ hR]; exact ⟨hlo, hhi⟩
  obtain ⟨β, hβ_mem, hβ_eq⟩ :=
    intermediate_value_Icc' hβ_hi (ess_tempering_continuous ℓ hR).continuousOn hmem
  refine ⟨β, ⟨hβ_mem, hβ_eq⟩, fun β' ⟨hβ'_mem, hβ'_eq⟩ => ?_⟩
  rcases lt_trichotomy β' β with hlt | heq | hgt
  · exact absurd (hβ'_eq.trans hβ_eq.symm)
      (ne_of_gt (ess_tempering_strict_anti ℓ hnc hβ'_mem.1 hlt))
  · exact heq
  · exact absurd (hβ_eq.trans hβ'_eq.symm)
      (ne_of_gt (ess_tempering_strict_anti ℓ hnc hβ_mem.1 hgt))

end Cascade.Phase3SMCAndResampling

#print axioms Cascade.Phase3SMCAndResampling.resampling_unbiased_expectation
#print axioms Cascade.Phase3SMCAndResampling.ess_weight_tempering_max_at_zero
#print axioms Cascade.Phase3SMCAndResampling.smc_ess_threshold_max_weight_bound
#print axioms Cascade.Phase3SMCAndResampling.particle_weight_degeneracy_product
#print axioms Cascade.Phase3SMCAndResampling.mis_balance_heuristic_unbiased
#print axioms Cascade.Phase3SMCAndResampling.rao_blackwellized_is_variance_reduction
#print axioms Cascade.Phase3SMCAndResampling.split_rhat_within_between_bounds
#print axioms Cascade.Phase3SMCAndResampling.mcse_ess_scaling_bound
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_zero
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_pos
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_continuous
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_strict_anti
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_bisection_unique_root
