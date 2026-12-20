/-
  Cascade vNext — Phase 3 Wave 5 Batch M proofs (M1–M8).
  Proves every `Prop` of `Phase3CascadeDeepV2Spec` with its exact frozen type.
-/

import Foundations.CascadeDeepV2Spec
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace CascadeVNext.Phase3CascadeDeepV2

open MeasureTheory
open scoped BigOperators
open CascadeVNext.Phase3CascadeDeepV2Spec

/-- M1 -/
theorem poe_gaussian_k_experts_precision_and_mean :
    PoeGaussianKExpertsPrecisionAndMeanProp := by
  intro K τ μ hτ hpos τTot μTot
  have hT : τTot = ∑ k, τ k := rfl
  have hM : μTot = (∑ k, τ k * μ k) / τTot := rfl
  clear_value τTot μTot
  rw [← hT] at hpos
  have hS : τTot * μTot = ∑ k, τ k * μ k := by
    rw [hM]; exact mul_div_cancel₀ _ hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have e1 : ∑ k, τ k * (x - μ k) ^ 2
        = ∑ k, (x ^ 2 * τ k - 2 * x * (τ k * μ k) + τ k * μ k ^ 2) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : ∑ k, τ k * (μ k - μTot) ^ 2
        = ∑ k, (τ k * μ k ^ 2 - 2 * μTot * (τ k * μ k) + μTot ^ 2 * τ k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hT]
    linear_combination (2 * x - 2 * μTot) * hS
  · intro k
    rw [hT]
    exact Finset.single_le_sum (fun i _ => (hτ i).le) (Finset.mem_univ k)
  · intro hK k
    obtain ⟨j, hj⟩ : ∃ j, j ≠ k := by
      by_contra h
      push Not at h
      have : Fintype.card (Fin K) ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      simp at this
      omega
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k, j})
      (fun i _ _ => (hτ i).le)
    rw [Finset.sum_pair (Ne.symm hj)] at h
    rw [hT]
    linarith [hτ j]

/-- M2 -/
theorem harmonic_mean_posterior_identity_and_am_hm :
    HarmonicMeanPosteriorIdentityAndAmHmProp := by
  refine ⟨?_, ?_⟩
  · intro α _ μ π₀ L Z _ hL hπ
    have : (fun x => (1 / L x) * (L x * π₀ x / Z)) = fun x => π₀ x / Z := by
      funext x
      rw [one_div, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (hL x).ne', one_mul]
    rw [this, integral_div, hπ]
  · intro n L hn hL
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hA : 0 < ∑ i, (L i)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.2 (hL i)) hne
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : (∑ i, Real.sqrt (L i) * Real.sqrt ((L i)⁻¹)) ^ 2 ≤
        (∑ i, Real.sqrt (L i) ^ 2) * ∑ i, Real.sqrt ((L i)⁻¹) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 : ∀ i, Real.sqrt (L i) * Real.sqrt ((L i)⁻¹) = 1 := fun i => by
      rw [← Real.sqrt_mul (hL i).le, mul_inv_cancel₀ (hL i).ne', Real.sqrt_one]
    have e1 : ∑ i, Real.sqrt (L i) * Real.sqrt ((L i)⁻¹) = n := by
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]; simp
    have e2 : ∑ i, Real.sqrt (L i) ^ 2 = ∑ i, L i :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hL i).le)
    have e3 : ∑ i, Real.sqrt ((L i)⁻¹) ^ 2 = ∑ i, (L i)⁻¹ :=
      Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (inv_pos.2 (hL i)).le)
    rw [e1, e2, e3] at hc
    rw [div_le_div_iff₀ hA hnpos]
    nlinarith [hc]

/-- M3 -/
theorem thermodynamic_integration_log_z : ThermodynamicIntegrationLogZProp := by
  intro n π₀ L hn hπ _ Z E
  have hZdef : ∀ β, Z β = ∑ i, π₀ i * Real.exp (β * Real.log (L i)) := fun _ => rfl
  have hEdef : ∀ β, E β =
      ∑ i, (π₀ i * Real.exp (β * Real.log (L i)) / Z β) * Real.log (L i) := fun _ => rfl
  clear_value E
  have hZpos : ∀ β, 0 < Z β := fun β => by
    rw [hZdef]
    exact Finset.sum_pos (fun i _ => mul_pos (hπ i) (Real.exp_pos _))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hZd : ∀ β, HasDerivAt Z
      (∑ i, π₀ i * Real.exp (β * Real.log (L i)) * Real.log (L i)) β := by
    intro β
    have h := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((hasDerivAt_id β).mul_const (Real.log (L i))).exp).const_mul (π₀ i))
    convert h using 1
    · funext t; rw [hZdef, Finset.sum_apply]; simp only [id]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [id, one_mul]; ring
  have hd : ∀ β, HasDerivAt (fun t => Real.log (Z t)) (E β) β := by
    intro β
    have := (hZd β).log (hZpos β).ne'
    convert this using 1
    rw [hEdef, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  clear_value Z
  have hZc : Continuous Z :=
    continuous_iff_continuousAt.2 fun β => (hZd β).continuousAt
  have hEc : Continuous E := by
    have : E = fun β =>
        ∑ i, (π₀ i * Real.exp (β * Real.log (L i)) / Z β) * Real.log (L i) :=
      funext hEdef
    rw [this]
    have hi : ∀ i, Continuous fun β =>
        (π₀ i * Real.exp (β * Real.log (L i)) / Z β) * Real.log (L i) := fun i =>
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).div hZc fun x => (hZpos x).ne').mul
        continuous_const
    exact continuous_finsetSum _ fun i _ => hi i
  refine ⟨hd, ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hEc.intervalIntegrable 0 1)).symm

/-- M4 -/
theorem metropolis_hastings_detailed_balance : MetropolisHastingsDetailedBalanceProp := by
  intro n π Q hπ hQ hQ1 α K
  have hα : ∀ i j, α i j =
      if Q i j = 0 then 0 else min 1 ((π j * Q j i) / (π i * Q i j)) := fun _ _ => rfl
  have hK : ∀ i j, K i j =
      if i = j then 1 - ∑ k ∈ Finset.univ.erase i, Q i k * α i k
      else Q i j * α i j := fun _ _ => rfl
  clear_value K α
  have hα0 : ∀ i j, 0 ≤ α i j := by
    intro i j; rw [hα]; split_ifs
    · exact le_refl _
    · exact le_min zero_le_one (div_nonneg (mul_nonneg (hπ j).le (hQ j i))
        (mul_nonneg (hπ i).le (hQ i j)))
  have hα1 : ∀ i j, α i j ≤ 1 := by
    intro i j; rw [hα]; split_ifs
    · exact zero_le_one
    · exact min_le_left _ _
  have hsym : ∀ i j, π i * (Q i j * α i j) = π j * (Q j i * α j i) := by
    intro i j
    rw [hα, hα]
    by_cases h1 : Q i j = 0 <;> by_cases h2 : Q j i = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have hb : 0 < π i * Q i j := mul_pos (hπ i) (lt_of_le_of_ne (hQ i j) (Ne.symm h1))
      have ha : 0 < π j * Q j i := mul_pos (hπ j) (lt_of_le_of_ne (hQ j i) (Ne.symm h2))
      have e1 : π i * Q i j * (π j * Q j i / (π i * Q i j)) = π j * Q j i := by
        rw [mul_comm]; exact div_mul_cancel₀ _ hb.ne'
      have e2 : π j * Q j i * (π i * Q i j / (π j * Q j i)) = π i * Q i j := by
        rw [mul_comm]; exact div_mul_cancel₀ _ ha.ne'
      simp only [h1, h2, ite_false]
      rw [← mul_assoc, ← mul_assoc, mul_min_of_nonneg _ _ hb.le,
        mul_min_of_nonneg _ _ ha.le, mul_one, mul_one, e1, e2, min_comm]
  have hS : ∀ i, ∑ k ∈ Finset.univ.erase i, Q i k * α i k ≤ 1 := fun i =>
    calc ∑ k ∈ Finset.univ.erase i, Q i k * α i k
        ≤ ∑ k ∈ Finset.univ.erase i, Q i k :=
          Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hQ i k) (hα1 i k)
      _ ≤ ∑ k, Q i k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun k _ _ => hQ i k)
      _ = 1 := hQ1 i
  have hrow : ∀ i, ∑ j, K i j = 1 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl (fun j hj => (show K i j = Q i j * α i j by
        rw [hK, ite_eq_right (Finset.ne_of_mem_erase hj).symm])), hK, ite_eq_left rfl]
    ring
  have hDB : ∀ i j, π i * K i j = π j * K j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · rw [hK, hK, ite_eq_right h, ite_eq_right (Ne.symm h)]
      exact hsym i j
  refine ⟨?_, hrow, hDB, ?_⟩
  · intro i j; rw [hK]; split_ifs
    · linarith [hS i]
    · exact mul_nonneg (hQ i j) (hα0 i j)
  · intro j
    rw [Finset.sum_congr rfl fun i _ => hDB i j, ← Finset.mul_sum, hrow j, mul_one]

/-- M5 -/
theorem peskun_dirichlet_form_dominance : PeskunDirichletFormDominanceProp := by
  intro n π K₁ K₂ f hπ h1 h2 r1 r2 hle
  have hsymD : ∀ i j, π i * (K₁ i j - K₂ i j) = π j * (K₁ j i - K₂ j i) := by
    intro i j; rw [mul_sub, mul_sub, r1, r2]
  have hD0 : ∀ i, ∑ j, (K₁ i j - K₂ i j) = 0 := by
    intro i; rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hnn : 0 ≤ ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      by_cases h : i = j
      · subst h; simp
      · exact mul_nonneg (mul_nonneg (hπ i) (sub_nonneg.2 (hle i j h))) (sq_nonneg _)
  have hB : ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hD0, mul_zero, zero_mul]
  have hC : ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f j ^ 2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∀ i, π i * (K₁ i j - K₂ i j) * f j ^ 2 = π j * (K₁ j i - K₂ j i) * f j ^ 2 :=
      fun i => by rw [hsymD]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, ← Finset.mul_sum, hD0,
      mul_zero, zero_mul]
  have hexp : ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * (f i - f j) ^ 2 =
      ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f i ^ 2
        - 2 * ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f i * f j
        + ∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hgoal : ∑ i, π i * f i * (f i - ∑ j, K₁ i j * f j)
      - ∑ i, π i * f i * (f i - ∑ j, K₂ i j * f j)
      = -∑ i, ∑ j, π i * (K₁ i j - K₂ i j) * f i * f j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, π i * (K₁ i j - K₂ i j) * f i * f j
        = π i * f i * (∑ j, K₁ i j * f j - ∑ j, K₂ i j * f j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  linarith

/-- M6 -/
theorem antithetic_variates_variance_reduction :
    AntitheticVariatesVarianceReductionProp := by
  intro n p X Y μ v _ _ hX hY
  have e : ∑ i, p i * ((X i + Y i) / 2 - μ) ^ 2
      = v / 4 + v / 4 + (∑ i, p i * (X i - μ) * (Y i - μ)) / 2 := by
    have : ∑ i, p i * ((X i + Y i) / 2 - μ) ^ 2 = ∑ i, (p i * (X i - μ) ^ 2 / 4
        + p i * (Y i - μ) ^ 2 / 4 + p i * (X i - μ) * (Y i - μ) / 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div, hX, hY]
  exact ⟨by rw [e]; ring, fun h => by rw [e]; linarith⟩

/-- M7 -/
theorem control_variates_optimal_reduction : ControlVariatesOptimalReductionProp := by
  intro n p X Y _ _ μX μY vX vY covXY hv cStar
  have hvX : vX = ∑ i, p i * (X i - μX) ^ 2 := rfl
  have hvY : vY = ∑ i, p i * (Y i - μY) ^ 2 := rfl
  have hcov : covXY = ∑ i, p i * (X i - μX) * (Y i - μY) := rfl
  have hcs : cStar = covXY / vY := rfl
  clear_value cStar covXY vY vX μY μX
  have key : ∀ c : ℝ, ∑ i, p i * ((X i - c * (Y i - μY)) - μX) ^ 2
      = vX - 2 * c * covXY + c ^ 2 * vY := by
    intro c
    rw [hvX, hvY, hcov, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have p1 : ∀ c : ℝ, ∑ i, p i * ((X i - c * (Y i - μY)) - μX) ^ 2 =
      vX - covXY ^ 2 / vY + vY * (c - cStar) ^ 2 := by
    intro c
    rw [key, hcs]
    field_simp
    ring
  refine ⟨p1, ?_, ?_⟩
  · rw [p1 cStar, sub_self]; ring
  · have := div_nonneg (sq_nonneg covXY) hv.le
    linarith

/-- M8 -/
theorem kish_ess_bounds : KishEssBoundsProp := by
  intro n w _ hw hpos ess
  have hess : ess = (∑ i, w i) ^ 2 / (∑ i, (w i) ^ 2) := rfl
  clear_value ess
  have hsq_pos : 0 < ∑ i, (w i) ^ 2 := by
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
    by_contra h
    push Not at h
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => by
      nlinarith [hw i, h i (Finset.mem_univ i)]
    linarith
  have h1 : ∑ i, (w i) ^ 2 ≤ (∑ i, w i) ^ 2 := by
    rw [pow_two (∑ i, w i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)) (hw i)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := w)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  refine ⟨?_, ?_⟩
  · rw [hess, le_div_iff₀ hsq_pos, one_mul]; exact h1
  · rw [hess, div_le_iff₀ hsq_pos]; exact h2

end CascadeVNext.Phase3CascadeDeepV2

#print axioms CascadeVNext.Phase3CascadeDeepV2.poe_gaussian_k_experts_precision_and_mean
#print axioms CascadeVNext.Phase3CascadeDeepV2.harmonic_mean_posterior_identity_and_am_hm
#print axioms CascadeVNext.Phase3CascadeDeepV2.thermodynamic_integration_log_z
#print axioms CascadeVNext.Phase3CascadeDeepV2.metropolis_hastings_detailed_balance
#print axioms CascadeVNext.Phase3CascadeDeepV2.peskun_dirichlet_form_dominance
#print axioms CascadeVNext.Phase3CascadeDeepV2.antithetic_variates_variance_reduction
#print axioms CascadeVNext.Phase3CascadeDeepV2.control_variates_optimal_reduction
#print axioms CascadeVNext.Phase3CascadeDeepV2.kish_ess_bounds
