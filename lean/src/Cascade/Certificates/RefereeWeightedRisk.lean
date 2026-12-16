import Cascade.Certificates.RefereeRisk

/-!
# Shared and importance-weighted split references

Paired differences cancel the reference product exactly. For a single estimator,
the product of centered reference errors contributes a variance term that persists as the
replicate count grows. Raw importance sums preserve the risk identities up to a common factor
`Z²`. We also quantify contamination by correlated, biased halves and give an exact
four-outcome counterexample for the capped Bias-ESS score.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cascade.RefereeWeightedRisk

/-- Pairing on both reference halves removes the entire `A * B` term pathwise. -/
theorem paired_split_ref_diff_eq {R : ℕ} (Q P : Fin R → ℝ) (A B : ℝ) :
    (1 / (R : ℝ)) * ∑ r, (Q r - A) * (Q r - B) -
      (1 / (R : ℝ)) * ∑ r, (P r - A) * (P r - B) =
    (1 / (R : ℝ)) * ∑ r, (Q r ^ 2 - P r ^ 2) -
      (A + B) * ((1 / (R : ℝ)) * ∑ r, (Q r - P r)) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

section ExpectationIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Variance with shared reference halves -/

omit [IsProbabilityMeasure μ] in
private lemma indep_mul_memLp_two {V C : Ω → ℝ} (hV : MemLp V 2 μ) (hC : MemLp C 2 μ)
    (h : IndepFun V C μ) : MemLp (fun ω => V ω * C ω) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (hV.aestronglyMeasurable.mul hC.aestronglyMeasurable)).2
  have hsq : IndepFun (fun ω => V ω ^ 2) (fun ω => C ω ^ 2) μ :=
    h.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  simp only [Pi.mul_apply, mul_pow]
  exact hsq.integrable_mul hV.integrable_sq hC.integrable_sq

/-- A centered independent perturbation with random coefficient adds a second moment
times its variance. No independence between the intercept and coefficient is needed. -/
private lemma variance_sub_noise {U V C : Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hC : MemLp C 2 μ)
    (h : IndepFun (fun ω => (U ω, V ω)) C μ) (h0 : ∫ ω, C ω ∂μ = 0) :
    Var[fun ω => U ω - V ω * C ω; μ] =
      Var[U; μ] + (∫ ω, V ω ^ 2 ∂μ) * Var[C; μ] := by
  have hVC : IndepFun V C μ := h.comp measurable_snd measurable_id
  have hprod := indep_mul_memLp_two hV hC hVC
  have hmean : ∫ ω, V ω * C ω ∂μ = 0 := by
    rw [hVC.integral_fun_mul_eq_mul_integral hV.aestronglyMeasurable hC.aestronglyMeasurable,
      h0, mul_zero]
  have hUV : IndepFun (fun ω => U ω * V ω) C μ :=
    h.comp (measurable_fst.mul measurable_snd) measurable_id
  have hcross : ∫ ω, U ω * (V ω * C ω) ∂μ = 0 := by
    simp only [← mul_assoc]
    rw [hUV.integral_fun_mul_eq_mul_integral
      (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable) hC.aestronglyMeasurable, h0, mul_zero]
  have hsq : IndepFun (fun ω => V ω ^ 2) (fun ω => C ω ^ 2) μ :=
    hVC.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [variance_fun_sub hU hprod, covariance_eq_sub hU hprod,
    variance_of_integral_eq_zero hprod.aemeasurable hmean,
    variance_of_integral_eq_zero hC.aemeasurable h0]
  simp only [Pi.mul_apply, mul_pow, hcross, hmean, mul_zero, sub_zero]
  rw [hsq.integral_fun_mul_eq_mul_integral hV.integrable_sq.1 hC.integrable_sq.1]

private lemma replicate_moments {R : ℕ} (i : Fin R) {X : Fin R → Ω → ℝ}
    (hX : MemLp (X i) 2 μ) (hId : ∀ r, IdentDistrib (X r) (X i) μ μ)
    (hind : Pairwise fun r s => IndepFun (X r) (X s) μ) :
    let M := fun ω => (1 / (R : ℝ)) * ∑ r, X r ω
    MemLp M 2 μ ∧ (∫ ω, M ω ∂μ) = (∫ ω, X i ω ∂μ) ∧
      Var[M; μ] = Var[X i; μ] / R := by
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hs : ∀ r ∈ Finset.univ, MemLp (X r) 2 μ := fun r _ => (hId r).memLp_iff.mpr hX
  refine ⟨(memLp_finsetSum _ hs).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_finsetSum _ (fun r hr => (hs r hr).integrable (by norm_num))]
    simp only [fun r => (hId r).integral_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [variance_const_mul, show (fun ω => ∑ r, X r ω) = ∑ r, X r from
      funext fun ω => (Finset.sum_apply ω _ X).symm,
      IndepFun.variance_sum hs (fun r _ s _ hrs => hind hrs)]
    simp only [fun r => (hId r).variance_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

private lemma variance_shared_noise {D L A B : Ω → ℝ}
    (hD : MemLp D 2 μ) (hL : MemLp L 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hDA : IndepFun (fun ω => (D ω, L ω)) A μ)
    (hDB : IndepFun (fun ω => ((D ω, L ω), A ω)) B μ)
    (hEA : ∫ ω, A ω ∂μ = 0) (hEB : ∫ ω, B ω ∂μ = 0) :
    Var[fun ω => D ω - L ω * A ω - (L ω - A ω) * B ω; μ] =
      Var[D; μ] + (Var[A; μ] + Var[B; μ]) * ((∫ ω, L ω ∂μ) ^ 2 + Var[L; μ]) +
        Var[A; μ] * Var[B; μ] := by
  have hLA : IndepFun L A μ := hDA.comp measurable_snd measurable_id
  have hU : MemLp (fun ω => D ω - L ω * A ω) 2 μ :=
    hD.sub (indep_mul_memLp_two hL hA hLA)
  have hV : MemLp (fun ω => L ω - A ω) 2 μ := hL.sub hA
  have hUV : IndepFun (fun ω => (D ω - L ω * A ω, L ω - A ω)) B μ :=
    hDB.comp (φ := fun x => (x.1.1 - x.1.2 * x.2, x.1.2 - x.2)) (by fun_prop) measurable_id
  have hV2 := RefereeRisk.single_ref_sq_biased hL hA hLA hEA
  simp only [sub_zero] at hV2
  rw [variance_sub_noise hU hV hB hUV hEB, variance_sub_noise hD hL hA hDA hEA, hV2,
    variance_of_integral_eq_zero hA.aemeasurable hEA, variance_eq_sub hL]
  simp only [Pi.pow_apply]
  ring

section Replicates

variable {R : ℕ} {Q : Fin R → Ω → ℝ} {A B : Ω → ℝ} {p : ℝ}

/-- Exact variance of the replicate average with two shared unbiased halves.
The index `i` selects any representative of the common law and witnesses `R > 0`.
The two joint independence hypotheses allow the halves to be integrated out in turn. -/
theorem split_ref_mse_variance_exact (i : Fin R)
    (hQ : MemLp (Q i) 4 μ) (hId : ∀ r, IdentDistrib (Q r) (Q i) μ μ)
    (hind : Pairwise fun r s => IndepFun (Q r) (Q s) μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun (fun ω r => Q r ω) A μ)
    (hQAB : IndepFun (fun ω => (fun r => Q r ω, A ω)) B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    Var[fun ω => (1 / (R : ℝ)) * ∑ r, (Q r ω - A ω) * (Q r ω - B ω); μ] =
      Var[fun ω => (Q i ω - p) ^ 2; μ] / R +
      (Var[A; μ] + Var[B; μ]) * ((∫ ω, (Q i ω - p) ∂μ) ^ 2 +
        Var[fun ω => Q i ω - p; μ] / R) + Var[A; μ] * Var[B; μ] := by
  let L := fun x : Fin R → ℝ => (1 / (R : ℝ)) * ∑ r, (x r - p)
  let D := fun x : Fin R → ℝ => (1 / (R : ℝ)) * ∑ r, (x r - p) ^ 2
  let X := fun ω r => Q r ω
  have h4 : MemLp (fun ω => Q i ω - p) 4 μ := hQ.sub (memLp_const p)
  have h2 : MemLp (fun ω => (Q i ω - p) ^ 2) 2 μ := by
    have he : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    simpa [he, Real.rpow_two, sq_abs] using
      h4.norm_rpow_div (q := 2) (by norm_num) (by norm_num)
  have hm : Measurable (fun x : ℝ => x - p) := by fun_prop
  have hs := hm.pow_const 2
  obtain ⟨hL, hEL, hVL⟩ := replicate_moments i (X := fun r ω => Q r ω - p)
    (h4.mono_exponent (by norm_num)) (fun r => (hId r).comp hm)
    (fun _ _ hrs => (hind hrs).comp hm hm)
  obtain ⟨hD, _, hVD⟩ := replicate_moments i (X := fun r ω => (Q r ω - p) ^ 2)
    h2 (fun r => (hId r).comp hs) (fun _ _ hrs => (hind hrs).comp hs hs)
  have hAp : MemLp (fun ω => A ω - p) 2 μ := hA.sub (memLp_const p)
  have hBp : MemLp (fun ω => B ω - p) 2 μ := hB.sub (memLp_const p)
  have hA0 : ∫ ω, (A ω - p) ∂μ = 0 := by
    rw [integral_sub (hA.integrable (by norm_num)) (integrable_const p), hEA]
    simp
  have hB0 : ∫ ω, (B ω - p) ∂μ = 0 := by
    rw [integral_sub (hB.integrable (by norm_num)) (integrable_const p), hEB]
    simp
  have hDL : Measurable (fun x => (D x, L x)) := by unfold D L; fun_prop
  have hvar := variance_shared_noise hD hL hAp hBp (hQA.comp hDL hm)
    (hQAB.comp ((hDL.comp measurable_fst).prodMk (hm.comp measurable_snd)) hm) hA0 hB0
  have hpw : (fun ω => (1 / (R : ℝ)) * ∑ r, (Q r ω - A ω) * (Q r ω - B ω)) =
      fun ω => D (X ω) - L (X ω) * (A ω - p) - (L (X ω) - (A ω - p)) * (B ω - p) := by
    funext ω
    have hR : (R : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    simp only [D, L, X, fun q => RefereeRisk.split_ref_cross_algebra q (A ω) (B ω) p,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hEL, hVL, hVD, variance_sub_const hA.aestronglyMeasurable,
    variance_sub_const hB.aestronglyMeasurable] at hvar
  rw [hpw]
  exact hvar

/-- Replication alone cannot eliminate the variance of the centered reference product. -/
theorem split_ref_variance_floor (i : Fin R)
    (hQ : MemLp (Q i) 4 μ) (hId : ∀ r, IdentDistrib (Q r) (Q i) μ μ)
    (hind : Pairwise fun r s => IndepFun (Q r) (Q s) μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun (fun ω r => Q r ω) A μ)
    (hQAB : IndepFun (fun ω => (fun r => Q r ω, A ω)) B μ)
    (hEA : ∫ ω, A ω ∂μ = p) (hEB : ∫ ω, B ω ∂μ = p) :
    Var[A; μ] * Var[B; μ] ≤
      Var[fun ω => (1 / (R : ℝ)) * ∑ r, (Q r ω - A ω) * (Q r ω - B ω); μ] := by
  rw [split_ref_mse_variance_exact i hQ hId hind hA hB hQA hQAB hEA hEB]
  apply le_add_of_nonneg_left
  exact add_nonneg (div_nonneg (variance_nonneg _ _) (by positivity))
    (mul_nonneg (add_nonneg (variance_nonneg _ _) (variance_nonneg _ _))
      (add_nonneg (sq_nonneg _) (div_nonneg (variance_nonneg _ _) (by positivity))))

end Replicates

/-! ## Raw importance-weighted reference batches -/

variable {Q P Z₁ Z₂ S₁ S₂ T₁ T₂ : Ω → ℝ} {Z p m₂ : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma product_moment {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (h : IndepFun X Y μ) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) :=
  ⟨h.integrable_mul hX hY, h.integral_fun_mul_eq_mul_integral hX.1 hY.1⟩

/-- Factor the estimator block from the two raw batches before using independence
between batches. This works even if the two estimators are the same random variable. -/
private lemma weighted_cross_moment
    (hQ : Integrable Q μ) (hP : Integrable P μ) (hQP : Integrable (fun ω => Q ω * P ω) μ)
    (hZ₁ : Integrable Z₁ μ) (hZ₂ : Integrable Z₂ μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ)
    (h12 : IndepFun (fun ω => (Z₁ ω, S₁ ω)) (fun ω => (Z₂ ω, S₂ ω)) μ)
    (hind : IndepFun (fun ω => (Q ω, P ω)) (fun ω => ((Z₁ ω, S₁ ω), (Z₂ ω, S₂ ω))) μ)
    (hEZ₁ : ∫ ω, Z₁ ω ∂μ = Z) (hEZ₂ : ∫ ω, Z₂ ω ∂μ = Z)
    (hES₁ : ∫ ω, S₁ ω ∂μ = Z * p) (hES₂ : ∫ ω, S₂ ω ∂μ = Z * p) :
    ∫ ω, (Q ω * Z₁ ω - S₁ ω) * (P ω * Z₂ ω - S₂ ω) ∂μ =
      Z ^ 2 * ∫ ω, (Q ω - p) * (P ω - p) ∂μ := by
  obtain ⟨hZZ, eZZ⟩ := product_moment hZ₁ hZ₂ (h12.comp measurable_fst measurable_fst)
  obtain ⟨hZS, eZS⟩ := product_moment hZ₁ hS₂ (h12.comp measurable_fst measurable_snd)
  obtain ⟨hSZ, eSZ⟩ := product_moment hS₁ hZ₂ (h12.comp measurable_snd measurable_fst)
  obtain ⟨hSS, eSS⟩ := product_moment hS₁ hS₂ (h12.comp measurable_snd measurable_snd)
  obtain ⟨h1, e1⟩ := product_moment hQP hZZ (hind.comp (measurable_fst.mul measurable_snd)
    (measurable_fst.fst.mul measurable_snd.fst))
  obtain ⟨h2, e2⟩ := product_moment hQ hZS
    (hind.comp measurable_fst (measurable_fst.fst.mul measurable_snd.snd))
  obtain ⟨h3, e3⟩ := product_moment hP hSZ
    (hind.comp measurable_snd (measurable_fst.snd.mul measurable_snd.fst))
  have hexp : (fun ω => (Q ω * Z₁ ω - S₁ ω) * (P ω * Z₂ ω - S₂ ω)) =
      fun ω => Q ω * P ω * (Z₁ ω * Z₂ ω) - Q ω * (Z₁ ω * S₂ ω) -
        P ω * (S₁ ω * Z₂ ω) + S₁ ω * S₂ ω := funext fun ω => by ring
  have href : (fun ω => (Q ω - p) * (P ω - p)) =
      fun ω => Q ω * P ω - Q ω * p - P ω * p + p ^ 2 := funext fun ω => by ring
  rw [hexp, integral_add ((h1.sub' h2).sub' h3) hSS, integral_sub (h1.sub' h2) h3,
    integral_sub h1 h2, e1, e2, e3, eZZ, eZS, eSZ, eSS, hEZ₁, hEZ₂, hES₁, hES₂,
    href, integral_add ((hQP.sub' (hQ.mul_const p)).sub' (hP.mul_const p)) (integrable_const _),
    integral_sub (hQP.sub' (hQ.mul_const p)) (hP.mul_const p), integral_sub hQP (hQ.mul_const p),
    integral_mul_const, integral_mul_const, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- A common estimator against independent raw reference batches estimates `Z²` times MSE. -/
theorem unnormalized_is_split_ref_mse
    (hQ : MemLp Q 2 μ) (hZ₁ : Integrable Z₁ μ) (hZ₂ : Integrable Z₂ μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ)
    (h12 : IndepFun (fun ω => (Z₁ ω, S₁ ω)) (fun ω => (Z₂ ω, S₂ ω)) μ)
    (hind : IndepFun Q (fun ω => ((Z₁ ω, S₁ ω), (Z₂ ω, S₂ ω))) μ)
    (hEZ₁ : ∫ ω, Z₁ ω ∂μ = Z) (hEZ₂ : ∫ ω, Z₂ ω ∂μ = Z)
    (hES₁ : ∫ ω, S₁ ω ∂μ = Z * p) (hES₂ : ∫ ω, S₂ ω ∂μ = Z * p) :
    ∫ ω, (Q ω * Z₁ ω - S₁ ω) * (Q ω * Z₂ ω - S₂ ω) ∂μ =
      Z ^ 2 * ∫ ω, (Q ω - p) ^ 2 ∂μ := by
  have h := hQ.integrable (by norm_num)
  rw [weighted_cross_moment h h (hQ.integrable_mul hQ) hZ₁ hZ₂ hS₁ hS₂ h12
    (hind.comp (measurable_id.prodMk measurable_id) measurable_id) hEZ₁ hEZ₂ hES₁ hES₂]
  simp only [sq]

/-- Independent replicates with equal means isolate squared bias on the same `Z²` scale. -/
theorem unnormalized_is_split_ref_bias_sq
    (hQ : Integrable Q μ) (hP : Integrable P μ) (hQP : IndepFun Q P μ)
    (heq : ∫ ω, Q ω ∂μ = ∫ ω, P ω ∂μ)
    (hZ₁ : Integrable Z₁ μ) (hZ₂ : Integrable Z₂ μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ)
    (h12 : IndepFun (fun ω => (Z₁ ω, S₁ ω)) (fun ω => (Z₂ ω, S₂ ω)) μ)
    (hind : IndepFun (fun ω => (Q ω, P ω)) (fun ω => ((Z₁ ω, S₁ ω), (Z₂ ω, S₂ ω))) μ)
    (hEZ₁ : ∫ ω, Z₁ ω ∂μ = Z) (hEZ₂ : ∫ ω, Z₂ ω ∂μ = Z)
    (hES₁ : ∫ ω, S₁ ω ∂μ = Z * p) (hES₂ : ∫ ω, S₂ ω ∂μ = Z * p) :
    ∫ ω, (Q ω * Z₁ ω - S₁ ω) * (P ω * Z₂ ω - S₂ ω) ∂μ =
      Z ^ 2 * ((∫ ω, Q ω ∂μ) - p) ^ 2 := by
  have hm : Measurable (fun x : ℝ => x - p) := by fun_prop
  have h : IndepFun (fun ω => Q ω - p) (fun ω => P ω - p) μ := hQP.comp hm hm
  rw [weighted_cross_moment hQ hP (hQP.integrable_mul hQ hP) hZ₁ hZ₂ hS₁ hS₂ h12 hind
    hEZ₁ hEZ₂ hES₁ hES₂, h.integral_fun_mul_eq_mul_integral
      (hQ.1.sub aestronglyMeasurable_const) (hP.1.sub aestronglyMeasurable_const),
    integral_sub hQ (integrable_const p), integral_sub hP (integrable_const p), ← heq, sq (_ - p)]
  simp

omit [IsProbabilityMeasure μ] in
/-- Cross-batch products recover the unnormalized target variance without dividing by
a noisy normalization estimate. Within each batch all three sums may be dependent. -/
theorem unnormalized_is_split_ref_target_var
    (hZ₁ : Integrable Z₁ μ) (hZ₂ : Integrable Z₂ μ)
    (hS₁ : Integrable S₁ μ) (hS₂ : Integrable S₂ μ)
    (hT₁ : Integrable T₁ μ) (hT₂ : Integrable T₂ μ)
    (h12 : IndepFun (fun ω => (Z₁ ω, S₁ ω, T₁ ω)) (fun ω => (Z₂ ω, S₂ ω, T₂ ω)) μ)
    (hEZ₁ : ∫ ω, Z₁ ω ∂μ = Z) (hEZ₂ : ∫ ω, Z₂ ω ∂μ = Z)
    (hES₁ : ∫ ω, S₁ ω ∂μ = Z * p) (hES₂ : ∫ ω, S₂ ω ∂μ = Z * p)
    (hET₁ : ∫ ω, T₁ ω ∂μ = Z * m₂) (hET₂ : ∫ ω, T₂ ω ∂μ = Z * m₂) :
    ∫ ω, (T₁ ω * Z₂ ω + T₂ ω * Z₁ ω) / 2 - S₁ ω * S₂ ω ∂μ = Z ^ 2 * (m₂ - p ^ 2) := by
  obtain ⟨h1, e1⟩ := product_moment hT₁ hZ₂ (h12.comp measurable_snd.snd measurable_fst)
  obtain ⟨h2, e2⟩ := product_moment hT₂ hZ₁ (h12.symm.comp measurable_snd.snd measurable_fst)
  obtain ⟨h3, e3⟩ := product_moment hS₁ hS₂ (h12.comp measurable_snd.fst measurable_snd.fst)
  rw [integral_sub ((h1.fun_add h2).div_const 2) h3, integral_div, integral_add h1 h2,
    e1, e2, e3, hEZ₁, hEZ₂, hES₁, hES₂, hET₁, hET₂]
  ring

/-! ## Contamination by biased or correlated references -/

/-- The biases are the two reference means minus `p`. The halves may be arbitrarily
correlated with each other, and only separate independence from `Q` is required. -/
theorem correlated_biased_ref_mse_error {A B : Ω → ℝ} (p : ℝ)
    (hQ : MemLp Q 2 μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hQA : IndepFun Q A μ) (hQB : IndepFun Q B μ) :
    (∫ ω, (Q ω - A ω) * (Q ω - B ω) ∂μ) - (∫ ω, (Q ω - p) ^ 2 ∂μ) =
      cov[A, B; μ] + ((∫ ω, A ω ∂μ) - p) * ((∫ ω, B ω ∂μ) - p) -
        ((∫ ω, Q ω ∂μ) - p) * (((∫ ω, A ω ∂μ) - p) + ((∫ ω, B ω ∂μ) - p)) := by
  have hc := covariance_sub_sub hQ hA hQ hB
  have hQ' := hQ.integrable (by norm_num)
  rw [covariance_eq_sub (hQ.sub hA) (hQ.sub hB), covariance_self hQ.aemeasurable,
    hQB.covariance_eq_zero hQ hB, hQA.symm.covariance_eq_zero hA hQ] at hc
  simp only [Pi.mul_apply, Pi.sub_apply] at hc
  rw [integral_sub hQ' (hA.integrable (by norm_num)),
    integral_sub hQ' (hB.integrable (by norm_num))] at hc
  rw [RefereeRisk.mse_eq_bias_sq_add_var hQ, ← variance_eq_integral hQ.aemeasurable]
  linarith

end ExpectationIdentities

/-! ## Capped Bias-ESS on a finite uniform space -/

/-- With `N = 2` and `v = 1`, each independent fair bit gives an unbiased MSE
estimate in `{0, 1}`. The oracle scores both equal the cap, but only one of the
four equally likely pairs attains it after taking the minimum. -/
theorem min_capped_reciprocal_bias_ess_biased :
    let N : ℝ := 2
    let v : ℝ := 1
    let score := fun m : ℝ => min N (v / max m (v / N))
    let mse := fun b : Bool => if b then (1 : ℝ) else 0
    let avg := fun f : Bool × Bool → ℝ => (∑ x, f x) / 4
    let m₁ := avg (fun x => mse x.1)
    let m₂ := avg (fun x => mse x.2)
    let estimate := avg (fun x => min (score (mse x.1)) (score (mse x.2)))
    m₁ = v / N ∧ m₂ = v / N ∧ min (score m₁) (score m₂) = N ∧
      estimate = 5 / 4 ∧ estimate < N := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [min_def, max_def]

end Cascade.RefereeWeightedRisk
