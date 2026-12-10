import CascadeVNext.Phase3DecisionTheorySpec

/-!
# Cascade vNext Phase 3 Wave 3 — Batch H: proofs

Proofs of the eight frozen targets in `CascadeVNext.Phase3DecisionTheorySpec`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3DecisionTheory

open CascadeVNext.Phase3DecisionTheorySpec

/-! ## H1 -/

theorem brier_score_strictly_proper :
    CascadeVNext.Phase3DecisionTheorySpec.brier_score_strictly_proper := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.brier_score_strictly_proper
  intro p q
  dsimp only
  refine ⟨by ring, by nlinarith [sq_nonneg (q - p)], ?_⟩
  constructor
  · intro h
    have h2 : (q - p) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linarith
  · rintro rfl
    rfl

/-! ## H2 -/

theorem log_score_strictly_proper :
    CascadeVNext.Phase3DecisionTheorySpec.log_score_strictly_proper := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.log_score_strictly_proper
  intro n p q hp hq hp1 hq1
  have hterm : ∀ i, p i * -Real.log (p i) ≤ p i * -Real.log (q i) + (q i - p i) := by
    intro i
    have h := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h (hp i).le
    have h3 : p i * (q i / p i) = q i := mul_div_cancel₀ _ (hp i).ne'
    nlinarith
  have hsum : (∑ i, (p i * -Real.log (q i) + (q i - p i))) = ∑ i, p i * -Real.log (q i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, hp1]
    ring
  refine ⟨?_, ?_⟩
  · calc (∑ i, p i * -Real.log (p i))
        ≤ ∑ i, (p i * -Real.log (q i) + (q i - p i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := hsum
  · constructor
    · intro heq
      by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := hne
      have hstrict : p j * -Real.log (p j) < p j * -Real.log (q j) + (q j - p j) := by
        have hne1 : q j / p j ≠ 1 := by
          intro h1
          apply hj
          have := (div_eq_one_iff_eq (hp j).ne').mp h1
          exact this
        have h := Real.log_lt_sub_one_of_pos (div_pos (hq j) (hp j)) hne1
        rw [Real.log_div (hq j).ne' (hp j).ne'] at h
        have h2 := mul_lt_mul_of_pos_left h (hp j)
        have h3 : p j * (q j / p j) = q j := mul_div_cancel₀ _ (hp j).ne'
        nlinarith
      have hlt : (∑ i, p i * -Real.log (p i)) < ∑ i, (p i * -Real.log (q i) + (q i - p i)) :=
        Finset.sum_lt_sum (fun i _ => hterm i) ⟨j, Finset.mem_univ _, hstrict⟩
      rw [hsum] at hlt
      linarith
    · intro h
      simp [h]

/-! ## H3 -/

theorem bayes_risk_optimal_action_finite :
    CascadeVNext.Phase3DecisionTheorySpec.bayes_risk_optimal_action_finite := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.bayes_risk_optimal_action_finite
  intro Θ X A _ _ joint L δStar δ _ h
  calc (∑ θ, ∑ x, joint θ x * L θ (δStar x))
      = ∑ x, ∑ θ, joint θ x * L θ (δStar x) := Finset.sum_comm
    _ ≤ ∑ x, ∑ θ, joint θ x * L θ (δ x) := Finset.sum_le_sum fun x _ => h x (δ x)
    _ = ∑ θ, ∑ x, joint θ x * L θ (δ x) := Finset.sum_comm

/-! ## H4 -/

theorem minimax_le_bayes_risk :
    CascadeVNext.Phase3DecisionTheorySpec.minimax_le_bayes_risk := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.minimax_le_bayes_risk
  intro Θ _ prior R M hp h1 hR
  calc (∑ θ, prior θ * R θ) ≤ ∑ θ, prior θ * M :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hR θ) (hp θ)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

/-! ## H5 -/

private lemma pinball_eq (τ u : ℝ) : pinballLoss τ u = τ * u - min u 0 := by
  unfold pinballLoss
  split_ifs with h
  · rw [min_eq_right h]; ring
  · rw [min_eq_left (by linarith)]; ring

private lemma pinball_pw_up (τ u q c : ℝ) (_h0 : 0 < τ) (_h1 : τ < 1) (hqc : q ≤ c) :
    pinballLoss τ (u - q) + (q - c) * (τ - if u ≤ q then 1 else 0) ≤
      pinballLoss τ (u - c) := by
  unfold pinballLoss
  split_ifs <;> nlinarith

private lemma pinball_pw_down (τ u q c : ℝ) (_h0 : 0 < τ) (_h1 : τ < 1) (hcq : c ≤ q) :
    pinballLoss τ (u - q) + (q - c) * (τ - 1 + if q ≤ u then 1 else 0) ≤
      pinballLoss τ (u - c) := by
  unfold pinballLoss
  split_ifs <;> nlinarith

theorem quantile_loss_pinball_optimal :
    CascadeVNext.Phase3DecisionTheorySpec.quantile_loss_pinball_optimal := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.quantile_loss_pinball_optimal
  intro Ω _ μ _ X τ q c h0 h1 hX hInt hlow hup
  have hint : ∀ c : ℝ, Integrable (fun x => pinballLoss τ (X x - c)) μ := by
    intro c
    refine Integrable.mono' ((hInt.sub (integrable_const c)).norm) ?_ ?_
    · have : (fun x => pinballLoss τ (X x - c)) = fun x => τ * (X x - c) - min (X x - c) 0 :=
        funext fun x => pinball_eq _ _
      rw [this]
      exact ((measurable_const.mul (hX.sub measurable_const)).sub
        ((hX.sub measurable_const).min measurable_const)).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      simp only [Real.norm_eq_abs, Pi.sub_apply]
      unfold pinballLoss
      split_ifs with h
      · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonneg (by nlinarith), abs_of_neg (by linarith)]; nlinarith
  have hind : ∀ (S : Set Ω), MeasurableSet S →
      Integrable (S.indicator fun _ => (1 : ℝ)) μ ∧
      ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
    intro S hS
    refine ⟨(integrable_const (1 : ℝ)).indicator hS, ?_⟩
    rw [integral_indicator hS]
    simp
  rcases le_total q c with hqc | hcq
  · set S : Set Ω := {x | X x ≤ q} with hSdef
    have hS : MeasurableSet S := measurableSet_le hX measurable_const
    obtain ⟨hSi, hSint⟩ := hind S hS
    have hgx : ∀ x, (if X x ≤ q then (1 : ℝ) else 0) = S.indicator (fun _ => (1 : ℝ)) x := by
      intro x; simp [Set.indicator, hSdef]
    have hI2 : Integrable (fun x => (q - c) * (τ - S.indicator (fun _ => (1 : ℝ)) x)) μ :=
      ((integrable_const τ).sub hSi).const_mul (q - c)
    have hcalc : ∫ x, (pinballLoss τ (X x - q) + (q - c) * (τ - S.indicator (fun _ => (1 : ℝ)) x)) ∂μ
        = (∫ x, pinballLoss τ (X x - q) ∂μ) + (q - c) * (τ - μ.real S) := by
      rw [integral_add (hint q) hI2, integral_const_mul,
        integral_sub (integrable_const τ) hSi, hSint]
      simp
    have hprod : 0 ≤ (q - c) * (τ - μ.real S) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    calc (∫ x, pinballLoss τ (X x - q) ∂μ)
        ≤ (∫ x, pinballLoss τ (X x - q) ∂μ) + (q - c) * (τ - μ.real S) := by linarith
      _ = _ := hcalc.symm
      _ ≤ ∫ x, pinballLoss τ (X x - c) ∂μ :=
          integral_mono ((hint q).add hI2) (hint c)
            fun x => by have := pinball_pw_up τ (X x) q c h0 h1 hqc; rwa [hgx] at this
  · set S : Set Ω := {x | q ≤ X x} with hSdef
    have hS : MeasurableSet S := measurableSet_le measurable_const hX
    obtain ⟨hSi, hSint⟩ := hind S hS
    have hgx : ∀ x, (if q ≤ X x then (1 : ℝ) else 0) = S.indicator (fun _ => (1 : ℝ)) x := by
      intro x; simp [Set.indicator, hSdef]
    have hI2 : Integrable (fun x => (q - c) * (τ - 1 + S.indicator (fun _ => (1 : ℝ)) x)) μ :=
      ((integrable_const (τ - 1)).add hSi).const_mul (q - c)
    have hcalc : ∫ x, (pinballLoss τ (X x - q) + (q - c) * (τ - 1 + S.indicator (fun _ => (1 : ℝ)) x)) ∂μ
        = (∫ x, pinballLoss τ (X x - q) ∂μ) + (q - c) * (τ - 1 + μ.real S) := by
      rw [integral_add (hint q) hI2, integral_const_mul,
        integral_add (integrable_const (τ - 1)) hSi, hSint]
      simp
    have hprod : 0 ≤ (q - c) * (τ - 1 + μ.real S) :=
      mul_nonneg (by linarith) (by linarith)
    calc (∫ x, pinballLoss τ (X x - q) ∂μ)
        ≤ (∫ x, pinballLoss τ (X x - q) ∂μ) + (q - c) * (τ - 1 + μ.real S) := by linarith
      _ = _ := hcalc.symm
      _ ≤ ∫ x, pinballLoss τ (X x - c) ∂μ :=
          integral_mono ((hint q).add hI2) (hint c)
            fun x => by have := pinball_pw_down τ (X x) q c h0 h1 hcq; rwa [hgx] at this

/-! ## H6 -/

theorem quadratic_loss_vector_mean :
    CascadeVNext.Phase3DecisionTheorySpec.quadratic_loss_vector_mean := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.quadratic_loss_vector_mean
  intro Ω _ μ _ d X c hX m
  have hi : ∀ j, Integrable (fun x => X x j) μ := fun j => (hX j).integrable one_le_two
  have hsq : ∀ (j : Fin d) (a : ℝ), Integrable (fun x => (X x j - a) ^ 2) μ :=
    fun j a => ((hX j).sub (memLp_const a)).integrable_sq
  have hcoord : ∀ j, (∫ x, (X x j - c j) ^ 2 ∂μ) =
      (∫ x, (X x j - m j) ^ 2 ∂μ) + (m j - c j) ^ 2 := by
    intro j
    have hlin : Integrable (fun x => 2 * (m j - c j) * (X x j - m j) + (m j - c j) ^ 2) μ :=
      (((hi j).sub (integrable_const (m j))).const_mul (2 * (m j - c j))).add
        (integrable_const _)
    have hmean : ∫ x, X x j ∂μ = m j := rfl
    have hl1 : Integrable (fun x => 2 * (m j - c j) * (X x j - m j)) μ :=
      ((hi j).sub (integrable_const (m j))).const_mul (2 * (m j - c j))
    calc (∫ x, (X x j - c j) ^ 2 ∂μ)
        = ∫ x, ((X x j - m j) ^ 2 + (2 * (m j - c j) * (X x j - m j) + (m j - c j) ^ 2)) ∂μ := by
          congr 1; funext x; ring
      _ = (∫ x, (X x j - m j) ^ 2 ∂μ) + (m j - c j) ^ 2 := by
          rw [integral_add (hsq j (m j)) hlin,
            integral_add hl1 (integrable_const _),
            integral_const_mul, integral_sub (hi j) (integrable_const _), hmean]
          simp
  have hsum : ∀ a : Fin d → ℝ, (∫ x, ∑ j, (X x j - a j) ^ 2 ∂μ) = ∑ j, ∫ x, (X x j - a j) ^ 2 ∂μ :=
    fun a => integral_finsetSum _ fun j _ => hsq j (a j)
  have heq : (∫ x, ∑ j, (X x j - c j) ^ 2 ∂μ) =
      (∫ x, ∑ j, (X x j - m j) ^ 2 ∂μ) + (∑ j, (m j - c j) ^ 2) := by
    rw [hsum, hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hcoord j
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 0 ≤ ∑ j, (m j - c j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-! ## H7 -/

theorem brier_calibration_refinement_finite :
    CascadeVNext.Phase3DecisionTheorySpec.brier_calibration_refinement_finite := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.brier_calibration_refinement_finite
  intro K w f ybar _ _
  dsimp only
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## H8 -/

theorem rao_blackwell_convex_loss_finite :
    CascadeVNext.Phase3DecisionTheorySpec.rao_blackwell_convex_loss_finite := by
  unfold CascadeVNext.Phase3DecisionTheorySpec.rao_blackwell_convex_loss_finite
  intro n m p δ L hL hp
  dsimp only
  intro hpX
  refine Finset.sum_le_sum fun i _ => ?_
  have hpos := hpX i
  have hw0 : ∀ j ∈ Finset.univ, 0 ≤ p i j / ∑ j, p i j := fun j _ => div_nonneg (hp i j) hpos.le
  have hw1 : ∑ j ∈ Finset.univ, p i j / ∑ j, p i j = 1 := by
    rw [← Finset.sum_div, div_self hpos.ne']
  have hJ := hL.map_sum_le hw0 hw1 (fun j _ => Set.mem_univ (δ i j))
  simp only [smul_eq_mul] at hJ
  have hhat : (∑ j, p i j * δ i j) / ∑ j, p i j = ∑ j, p i j / (∑ j, p i j) * δ i j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hhat]
  calc (∑ j, p i j) * L (∑ j, p i j / (∑ j, p i j) * δ i j)
      ≤ (∑ j, p i j) * ∑ j, p i j / (∑ j, p i j) * L (δ i j) :=
        mul_le_mul_of_nonneg_left hJ hpos.le
    _ = ∑ j, p i j * L (δ i j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp

end CascadeVNext.Phase3DecisionTheory

#print axioms CascadeVNext.Phase3DecisionTheory.brier_score_strictly_proper
#print axioms CascadeVNext.Phase3DecisionTheory.log_score_strictly_proper
#print axioms CascadeVNext.Phase3DecisionTheory.bayes_risk_optimal_action_finite
#print axioms CascadeVNext.Phase3DecisionTheory.minimax_le_bayes_risk
#print axioms CascadeVNext.Phase3DecisionTheory.quantile_loss_pinball_optimal
#print axioms CascadeVNext.Phase3DecisionTheory.quadratic_loss_vector_mean
#print axioms CascadeVNext.Phase3DecisionTheory.brier_calibration_refinement_finite
#print axioms CascadeVNext.Phase3DecisionTheory.rao_blackwell_convex_loss_finite
