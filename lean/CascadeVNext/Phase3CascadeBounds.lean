import CascadeVNext.Phase3CascadeBoundsSpec

/-!
# Cascade vNext Phase 3 Wave 4 — Batch J proofs

Proofs of the eight frozen targets in `CascadeVNext.Phase3CascadeBoundsSpec`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3CascadeBounds

/-! ## J1 -/

theorem snis_ratio_error_envelope :
    CascadeVNext.Phase3CascadeBoundsSpec.snis_ratio_error_envelope := by
  intro n w wStar f a b ha hab hws hf hw hsum
  simp only
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set S := ∑ i, wStar i
  set A := ∑ i, wStar i * f i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hws i).le (hf i)
  have hW1 : a * S ≤ ∑ i, w i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hw i).1
  have hW2 : ∑ i, w i ≤ b * S := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hw i).2
  have hF1 : a * A ≤ ∑ i, w i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw i).1 (hf i)
  have hF2 : ∑ i, w i * f i ≤ b * A := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw i).2 (hf i)
  have hWpos : 0 < ∑ i, w i := lt_of_lt_of_le (mul_pos ha hsum) hW1
  constructor
  · rw [le_div_iff₀ hWpos]
    calc a / b * (A / S) * ∑ i, w i ≤ a / b * (A / S) * (b * S) := by
          apply mul_le_mul_of_nonneg_left hW2
          exact mul_nonneg (div_nonneg ha.le hb.le) (div_nonneg hA hsum.le)
      _ = a * A := by field_simp
      _ ≤ _ := hF1
  · rw [div_le_iff₀ hWpos]
    calc ∑ i, w i * f i ≤ b * A := hF2
      _ = b / a * (A / S) * (a * S) := by field_simp
      _ ≤ b / a * (A / S) * ∑ i, w i := by
          apply mul_le_mul_of_nonneg_left hW1
          exact mul_nonneg (div_nonneg hb.le ha.le) (div_nonneg hA hsum.le)

/-! ## J2 -/

theorem harmonic_mean_estimator_upward_bias :
    CascadeVNext.Phase3CascadeBoundsSpec.harmonic_mean_estimator_upward_bias := by
  intro Ω _ μ _ Zhat Z hZ hpos hint hinv heq
  -- tangent-line bound: 1/z ≥ 2/Z - z/Z²
  have hpt : ∀ x, 2 / Z - Zhat x / Z ^ 2 ≤ (Zhat x)⁻¹ := by
    intro x
    have hx := hpos x
    have key : (Zhat x)⁻¹ - (2 / Z - Zhat x / Z ^ 2) = (Zhat x - Z) ^ 2 / (Zhat x * Z ^ 2) := by
      field_simp; ring
    have : 0 ≤ (Zhat x - Z) ^ 2 / (Zhat x * Z ^ 2) := by positivity
    linarith
  have hlin : Integrable (fun x => 2 / Z - Zhat x / Z ^ 2) μ :=
    (integrable_const _).sub (hint.div_const _)
  have hmono := integral_mono hlin hinv hpt
  rw [integral_sub (integrable_const _) (hint.div_const _), integral_const, integral_div,
    heq] at hmono
  have hu : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [hu, one_smul] at hmono
  set E := ∫ x, Zhat x ∂μ
  have h1 : 2 / Z - Z⁻¹ ≤ E / Z ^ 2 := by linarith
  have h2 : 2 / Z - Z⁻¹ = Z / Z ^ 2 := by field_simp; ring
  rw [h2] at h1
  exact (div_le_div_iff_of_pos_right (by positivity)).1 h1

/-! ## J3 -/

theorem gelman_rubin_anova_identity :
    CascadeVNext.Phase3CascadeBoundsSpec.gelman_rubin_anova_identity := by
  intro M N x hM hN
  simp only
  set c : Fin M → ℝ := fun m => (∑ i, x m i) / (N : ℝ)
  set g : ℝ := (∑ m, c m) / (M : ℝ)
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcross : ∀ m, ∑ i, (x m i - c m) = 0 := by
    intro m
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [c]; field_simp; ring
  have hrow : ∀ m, ∑ i, (x m i - g) ^ 2 =
      ∑ i, (x m i - c m) ^ 2 + (N : ℝ) * (c m - g) ^ 2 := by
    intro m
    have : ∀ i, (x m i - g) ^ 2 =
        (x m i - c m) ^ 2 + 2 * (c m - g) * (x m i - c m) + (c m - g) ^ 2 := by
      intro i; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcross m, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-! ## J4 -/

theorem mixture_chi2_convex_in_alpha :
    CascadeVNext.Phase3CascadeBoundsSpec.mixture_chi2_convex_in_alpha := by
  intro Ω _ μ p q₁ q₂ α h0 h1 hp hq1 hq2 hi1 hi2 hi
  have hpt : ∀ x, p x ^ 2 / ((1 - α) * q₁ x + α * q₂ x) ≤
      (1 - α) * (p x ^ 2 / q₁ x) + α * (p x ^ 2 / q₂ x) := by
    intro x
    have a := hq1 x
    have b := hq2 x
    have hs : 0 < (1 - α) * q₁ x + α * q₂ x := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using a
      · nlinarith
    have key : (1 - α) * (p x ^ 2 / q₁ x) + α * (p x ^ 2 / q₂ x) -
        p x ^ 2 / ((1 - α) * q₁ x + α * q₂ x) =
        p x ^ 2 * (α * (1 - α) * (q₁ x - q₂ x) ^ 2) /
          (q₁ x * q₂ x * ((1 - α) * q₁ x + α * q₂ x)) := by
      field_simp; ring
    have : 0 ≤ p x ^ 2 * (α * (1 - α) * (q₁ x - q₂ x) ^ 2) /
        (q₁ x * q₂ x * ((1 - α) * q₁ x + α * q₂ x)) := by
      apply div_nonneg
      · apply mul_nonneg (sq_nonneg _)
        exact mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
      · positivity
    linarith
  have hR : Integrable (fun x => (1 - α) * (p x ^ 2 / q₁ x) + α * (p x ^ 2 / q₂ x)) μ :=
    (hi1.const_mul _).add (hi2.const_mul _)
  calc _ ≤ ∫ x, (1 - α) * (p x ^ 2 / q₁ x) + α * (p x ^ 2 / q₂ x) ∂μ :=
        integral_mono hi hR hpt
    _ = _ := by
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
          integral_const_mul]

/-! ## J5 -/

theorem involutive_hmc_detailed_balance :
    CascadeVNext.Phase3CascadeBoundsSpec.involutive_hmc_detailed_balance := by
  intro Z Ψ H hΨ z
  simp only
  rw [hΨ z]
  refine ⟨by ring, ?_⟩
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, mul_one, mul_one]
  have e1 : -H z + -(H (Ψ z) - H z) = -H (Ψ z) := by ring
  have e2 : -H (Ψ z) + -(H z - H (Ψ z)) = -H z := by ring
  rw [e1, e2, min_comm]

/-! ## J6 -/

theorem smc_log_evidence_telescoping :
    CascadeVNext.Phase3CascadeBoundsSpec.smc_log_evidence_telescoping := by
  intro T Z hZ
  have hprod : ∀ k ≤ T, (∏ t ∈ Finset.range k, Z (t + 1) / Z t) = Z k / Z 0 := by
    intro k
    induction k with
    | zero => intro _; simp [div_self (hZ 0 (Nat.zero_le _)).ne']
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, ih (by omega)]
      have h1 := (hZ k (by omega)).ne'
      have h0 := (hZ 0 (Nat.zero_le _)).ne'
      field_simp
  refine ⟨hprod T le_rfl, ?_⟩
  have : ∀ t ∈ Finset.range T, Real.log (Z (t + 1) / Z t) =
      Real.log (Z (t + 1)) - Real.log (Z t) := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    exact Real.log_div (hZ (t + 1) (by omega)).ne' (hZ t (by omega)).ne'
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun t => Real.log (Z t))]

/-! ## J7 -/

theorem poe_precision_pd_loewner :
    CascadeVNext.Phase3CascadeBoundsSpec.poe_precision_pd_loewner := by
  intro K d w P hK hw hP
  simp only
  have hsum : ∀ x : Fin d → ℝ,
      x ⬝ᵥ ((∑ k, w k • P k) *ᵥ x) = ∑ k, w k * (x ⬝ᵥ (P k *ᵥ x)) := by
    intro x
    have key : ∀ s : Finset (Fin K), x ⬝ᵥ ((∑ k ∈ s, w k • P k) *ᵥ x) =
        ∑ k ∈ s, w k * (x ⬝ᵥ (P k *ᵥ x)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact key Finset.univ
  have hnn : ∀ k (x : Fin d → ℝ), 0 ≤ w k * (x ⬝ᵥ (P k *ᵥ x)) := by
    intro k x
    by_cases hx : x = 0
    · subst hx; simp
    · exact (mul_pos (hw k) (hP k x hx)).le
  refine ⟨fun x hx => ?_, fun k x => ?_⟩
  · rw [hsum]
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Finset.sum_pos (fun k _ => mul_pos (hw k) (hP k x hx)) Finset.univ_nonempty
  · rw [hsum]
    have := Finset.single_le_sum (s := Finset.univ) (f := fun k => w k * (x ⬝ᵥ (P k *ᵥ x)))
      (fun k _ => hnn k x) (Finset.mem_univ k)
    simpa using this

/-! ## J8 -/

theorem wasserstein1_le_diam_mul_tv :
    CascadeVNext.Phase3CascadeBoundsSpec.wasserstein1_le_diam_mul_tv := by
  intro n p q f D hD hp hq hf
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp at hp
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ f hne
  obtain ⟨i2, -, hi2⟩ := Finset.exists_min_image Finset.univ f hne
  set c := (f i1 + f i2) / 2
  have hdiff : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hshift : ∑ i, f i * (p i - q i) = ∑ i, (f i - c) * (p i - q i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff, mul_zero, sub_zero]
  have hb : ∀ i, |f i - c| ≤ D / 2 := by
    intro i
    have a1 := hi1 i (Finset.mem_univ _)
    have a2 := hi2 i (Finset.mem_univ _)
    have a3 := (abs_le.1 (hf i1 i2)).2
    rw [abs_le]; constructor <;> simp only [c] <;> linarith
  rw [hshift]
  calc |∑ i, (f i - c) * (p i - q i)| ≤ ∑ i, |(f i - c) * (p i - q i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, D / 2 * |p i - q i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
    _ = D * ((1 / 2 : ℝ) * ∑ i, |p i - q i|) := by
        rw [← Finset.mul_sum]; ring

end CascadeVNext.Phase3CascadeBounds

#print axioms CascadeVNext.Phase3CascadeBounds.snis_ratio_error_envelope
#print axioms CascadeVNext.Phase3CascadeBounds.harmonic_mean_estimator_upward_bias
#print axioms CascadeVNext.Phase3CascadeBounds.gelman_rubin_anova_identity
#print axioms CascadeVNext.Phase3CascadeBounds.mixture_chi2_convex_in_alpha
#print axioms CascadeVNext.Phase3CascadeBounds.involutive_hmc_detailed_balance
#print axioms CascadeVNext.Phase3CascadeBounds.smc_log_evidence_telescoping
#print axioms CascadeVNext.Phase3CascadeBounds.poe_precision_pd_loewner
#print axioms CascadeVNext.Phase3CascadeBounds.wasserstein1_le_diam_mul_tv
