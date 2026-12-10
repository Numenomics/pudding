/-
  Cascade vNext — Phase 3 Wave 8 Batch V proofs (V1–V8).
-/

import CascadeVNext.Phase3SequentialBayesSpec
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CascadeVNext.Phase3SequentialBayes

open scoped BigOperators
open CascadeVNext.Phase3SequentialBayesSpec

theorem optional_stopping_two_step_finite : OptionalStoppingTwoStepFiniteProp := by
  intro m n p q M₀ M₁ M₂ A _ hM hM₀
  rw [← hM₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [hM i]

theorem doob_maximal_two_step_submartingale : DoobMaximalTwoStepSubmartingaleProp := by
  intro m n p q X₁ X₂ t ht hp hq hq1 hX₁ hX₂ hsub
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have key : t * (∑ j, if t ≤ max (X₁ i) (X₂ i j) then q i j else 0) ≤
      ∑ j, q i j * X₂ i j := by
    by_cases h1 : t ≤ X₁ i
    · calc t * (∑ j, if t ≤ max (X₁ i) (X₂ i j) then q i j else 0)
          ≤ t * ∑ j, q i j := by
            gcongr with j
            split_ifs
            · exact le_rfl
            · exact hq i j
        _ = t := by rw [hq1 i, mul_one]
        _ ≤ X₁ i := h1
        _ ≤ _ := hsub i
    · replace h1 := not_le.1 h1
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h2
      · have : t ≤ X₂ i j := by
          rcases le_max_iff.1 h2 with h | h
          · exact absurd h (not_le.2 h1)
          · exact h
        nlinarith [hq i j]
      · simpa using mul_nonneg (hq i j) (hX₂ i j)
  have e1 : (∑ j, if t ≤ max (X₁ i) (X₂ i j) then p i * q i j else 0) =
      p i * ∑ j, if t ≤ max (X₁ i) (X₂ i j) then q i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have e2 : (∑ j, p i * q i j * X₂ i j) = p i * ∑ j, q i j * X₂ i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, e2]
  calc t * (p i * ∑ j, if t ≤ max (X₁ i) (X₂ i j) then q i j else 0)
      = p i * (t * ∑ j, if t ≤ max (X₁ i) (X₂ i j) then q i j else 0) := by ring
    _ ≤ p i * ∑ j, q i j * X₂ i j := mul_le_mul_of_nonneg_left key (hp i)

theorem bandit_simple_regret_optimality : BanditSimpleRegretOptimalityProp := by
  intro K μ π aStar hμ hπ
  have hnn : ∀ a ∈ (Finset.univ : Finset (Fin K)), 0 ≤ π a * (μ aStar - μ a) :=
    fun a _ => mul_nonneg (hπ a) (sub_nonneg.2 (hμ a))
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h a ha
    have := h a (Finset.mem_univ a)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (ne_of_gt ha)
    · linarith
  · intro h a _
    rcases (hπ a).lt_or_eq with ha | ha
    · rw [h a ha, sub_self, mul_zero]
    · rw [← ha, zero_mul]

theorem ucb_hoeffding_radius_monotonicity : UcbHoeffdingRadiusMonotonicityProp := by
  intro t μHat μ n₁ n₂ ht hn₁ hn₂
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hn₁' : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have hn₂' : (n₁ : ℝ) < n₂ := by exact_mod_cast hn₂
  have hpos : 0 < Real.sqrt (2 * Real.log t / (n₁ : ℝ)) :=
    Real.sqrt_pos.2 (div_pos (by linarith) hn₁')
  refine ⟨hpos, ?_, ?_⟩
  · apply Real.sqrt_lt_sqrt
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_lt_div_of_pos_left (by linarith) hn₁' hn₂'
  · intro h
    rcases abs_le.1 h with ⟨h1, h2⟩
    constructor <;> linarith

theorem hedge_exponential_weights_potential : HedgeExponentialWeightsPotentialProp := by
  intro n w ℓ η hη hw hw1 hℓ
  set c := 1 - Real.exp (-η)
  have hpt : ∀ i, Real.exp (-η * ℓ i) ≤ 1 - c * ℓ i := by
    intro i
    have h := (convexOn_exp).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
      (sub_nonneg.2 (hℓ i).2) (hℓ i).1 (by ring : (1 - ℓ i) + ℓ i = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    calc Real.exp (-η * ℓ i) = Real.exp (ℓ i * -η) := by ring_nf
      _ ≤ 1 - ℓ i + ℓ i * Real.exp (-η) := h
      _ = 1 - c * ℓ i := by simp only [c]; ring
  have hsum : ∑ i, w i * Real.exp (-η * ℓ i) ≤ 1 - c * ∑ i, w i * ℓ i := by
    calc ∑ i, w i * Real.exp (-η * ℓ i) ≤ ∑ i, w i * (1 - c * ℓ i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw i)
      _ = ∑ i, w i - c * ∑ i, w i * ℓ i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 1 - c * ∑ i, w i * ℓ i := by rw [hw1]
  have hposS : 0 < ∑ i, w i * Real.exp (-η * ℓ i) := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra hcon
      replace hcon : ∀ i, w i ≤ 0 := fun i => not_lt.1 fun h => hcon ⟨i, h⟩
      have : ∑ i, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hcon i) (hw i)
      linarith
    calc 0 < w i * Real.exp (-η * ℓ i) := mul_pos hi (Real.exp_pos _)
      _ ≤ ∑ j, w j * Real.exp (-η * ℓ j) :=
          Finset.single_le_sum (f := fun j => w j * Real.exp (-η * ℓ j))
            (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le) (Finset.mem_univ i)
  calc Real.log (∑ i, w i * Real.exp (-η * ℓ i))
      ≤ Real.log (1 - c * ∑ i, w i * ℓ i) := Real.log_le_log hposS hsum
    _ ≤ (1 - c * ∑ i, w i * ℓ i) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    _ = -c * ∑ i, w i * ℓ i := by ring

theorem conformal_prediction_finite_coverage : ConformalPredictionFiniteCoverageProp := by
  intro n k s t hk hcard
  have hsub : (Finset.univ : Finset (Fin (n + 1))) ⊆
      Finset.univ.filter (fun i => s i ≤ t) ∪ Finset.univ.filter (fun i => t < s i) := by
    intro i _
    rcases le_or_gt (s i) t with h | h <;> simp [h]
  have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hle : k ≤ (Finset.univ.filter (fun i => s i ≤ t)).card := by omega
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hle

theorem ece_squared_le_brier_calibration : EceSquaredLeBrierCalibrationProp := by
  intro B w q p hw hw1
  set E := ∑ b, w b * |q b - p b|
  have hnn : 0 ≤ ∑ b, w b * (|q b - p b| - E) ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (sq_nonneg _)
  have hexp : ∑ b, w b * (|q b - p b| - E) ^ 2 =
      ∑ b, w b * (q b - p b) ^ 2 - 2 * E * E + E ^ 2 * ∑ b, w b := by
    have : ∀ b, w b * (|q b - p b| - E) ^ 2 =
        w b * (q b - p b) ^ 2 - 2 * E * (w b * |q b - p b|) + E ^ 2 * w b := by
      intro b
      rw [← sq_abs (q b - p b)]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hw1] at hnn
  nlinarith [hnn]

theorem normal_normal_bayes_factor_occam : NormalNormalBayesFactorOccamProp := by
  intro σ2 τ2 x₁ x₂ hσ hτ
  refine ⟨?_, ?_⟩
  · have hr0 : 0 < σ2 / (σ2 + τ2) := div_pos hσ (by linarith)
    have hr1 : σ2 / (σ2 + τ2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := Real.log_neg hr0 hr1
    simp only
    rw [show (0:ℝ) ^ 2 / σ2 = 0 by simp]
    linarith
  · intro hx
    simp only
    have hc : 0 < τ2 / (σ2 + τ2) := div_pos hτ (by linarith)
    have hd : x₁ ^ 2 / σ2 < x₂ ^ 2 / σ2 := div_lt_div_of_pos_right hx hσ
    have := mul_lt_mul_of_pos_right hd hc
    linarith

#print axioms optional_stopping_two_step_finite
#print axioms doob_maximal_two_step_submartingale
#print axioms bandit_simple_regret_optimality
#print axioms ucb_hoeffding_radius_monotonicity
#print axioms hedge_exponential_weights_potential
#print axioms conformal_prediction_finite_coverage
#print axioms ece_squared_le_brier_calibration
#print axioms normal_normal_bayes_factor_occam

end CascadeVNext.Phase3SequentialBayes
