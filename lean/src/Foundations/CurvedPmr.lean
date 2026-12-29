import Foundations.CurvedPmrSpec
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Curved PMR, Unimodal Fast-Path & Tail Coverage Proofs

Machine-checked proofs of the six `Prop` targets in
`Cascade.Phase3CurvedPmrSpec`.
-/

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators ENNReal

namespace Cascade
namespace Phase3CurvedPmr

theorem pmr_orthogonal_variance_algebra :
    Cascade.Phase3CurvedPmrSpec.pmr_orthogonal_variance_algebra := by
  intro c s v cov_px hcs hcov
  subst hcov
  calc
    c ^ 2 * v + 2 * c * s * 0 + s ^ 2 * v
        = (c ^ 2 + s ^ 2) * v := by ring
    _ = 1 * v := by rw [hcs]
    _ = v := one_mul v

theorem pmr_generalized_detailed_balance :
    Cascade.Phase3CurvedPmrSpec.pmr_generalized_detailed_balance := by
  intro S _ _ pi_dens L rev hpos hrev hpi hL a s'
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h1 := congrArg (fun z => rev (L (rev z))) hxy
    simpa only [hL, hrev] using h1
  have hL_inv_s' : L (rev (L (rev s'))) = s' := by
    rw [hL (rev s'), hrev s']
  have hrev_inj : Function.Injective rev := by
    intro x y hxy
    have h := congrArg rev hxy
    simpa [hrev] using h
  -- Split the sum into the accepted (`L s = s'`) and rejected (`rev s = s'`) parts
  have h_split :
      (∑ s : S, pi_dens s * ((if L s = s' then a s else 0) + (if rev s = s' then 1 - a s else 0))) =
      (∑ s : S, if L s = s' then pi_dens s * a s else 0) +
      (∑ s : S, if rev s = s' then pi_dens s * (1 - a s) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [h_split]
  have h_acc_sum :
      (∑ s : S, if L s = s' then pi_dens s * a s else 0) =
      pi_dens (rev (L (rev s'))) * a (rev (L (rev s'))) := by
    refine (Finset.sum_eq_single (rev (L (rev s'))) ?_ ?_).trans (by simp [hL_inv_s'])
    · intro s _ hs
      have hne : L s ≠ s' := by
        intro hEq
        apply hs
        apply hL_inj
        rw [hEq, hL_inv_s']
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h_rej_sum :
      (∑ s : S, if rev s = s' then pi_dens s * (1 - a s) else 0) =
      pi_dens (rev s') * (1 - a (rev s')) := by
    refine (Finset.sum_eq_single (rev s') ?_ ?_).trans (by simp [hrev s'])
    · intro s _ hs
      have hne : rev s ≠ s' := by
        intro hEq
        apply hs
        apply hrev_inj
        rw [hEq, hrev s']
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h_acc_sum, h_rej_sum]
  -- Detailed balance on the accepted leg
  have h_db :
      pi_dens (rev (L (rev s'))) * a (rev (L (rev s'))) = pi_dens (rev s') * a (rev s') := by
    dsimp only [a]
    have h1 : pi_dens (rev (L (rev s'))) = pi_dens (L (rev s')) := hpi (L (rev s'))
    have h2 : L (rev (L (rev s'))) = s' := hL_inv_s'
    have h3 : pi_dens s' = pi_dens (rev s') := (hpi s').symm
    have hm1 : ∀ x y : ℝ, 0 < x → x * min 1 (y / x) = min x y := by
      intro x y hx
      rw [mul_min_of_nonneg _ _ hx.le, mul_one, mul_div_cancel₀ _ hx.ne']
    rw [hm1 _ _ (hpos _), hm1 _ _ (hpos _), h1, h2, h3, min_comm]
  rw [h_db]
  calc
    pi_dens (rev s') * a (rev s') + pi_dens (rev s') * (1 - a (rev s'))
        = pi_dens (rev s') := by ring
    _ = pi_dens s' := hpi s'

theorem pmr_ar1_autocorr_time_monotone :
    Cascade.Phase3CurvedPmrSpec.pmr_ar1_autocorr_time_monotone := by
  refine ⟨?_, ?_⟩
  · intro ρ₁ ρ₂ h0 h12 h21
    have d1 : 0 < 1 - ρ₁ := by linarith
    have d2 : 0 < 1 - ρ₂ := by linarith
    rw [div_lt_div_iff₀ d1 d2]
    nlinarith
  · intro ρ hm1 h0
    have d : 0 < 1 - ρ := by linarith
    rw [div_lt_one d]
    linarith

theorem unimodal_fast_path_f11_unbiased :
    Cascade.Phase3CurvedPmrSpec.unimodal_fast_path_f11_unbiased := by
  intro Ω₁ Ω₂ _ _ p q stopFast _ Z_fast Z_smc Z hp hq hf hs
  have h_inner : ∀ ω₁ : Ω₁,
      (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * (if stopFast ω₁ then Z_fast ω₂ else Z_smc ω₂)) =
      p ω₁ * Z := by
    intro ω₁
    by_cases h : stopFast ω₁
    · simp only [h, ↓reduceIte]
      calc
        (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * Z_fast ω₂)
            = p ω₁ * (∑ ω₂ : Ω₂, q ω₂ * Z_fast ω₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω₂ _ => by ring
        _ = p ω₁ * Z := by rw [hf]
    · simp only [h, ↓reduceIte]
      calc
        (∑ ω₂ : Ω₂, p ω₁ * q ω₂ * Z_smc ω₂)
            = p ω₁ * (∑ ω₂ : Ω₂, q ω₂ * Z_smc ω₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω₂ _ => by ring
        _ = p ω₁ * Z := by rw [hs]
  simp_rw [h_inner]
  rw [← Finset.sum_mul, hp, one_mul]

theorem psis_k_gate_formula_bounds :
    Cascade.Phase3CurvedPmrSpec.psis_k_gate_formula_bounds := by
  intro L hL
  have hLpos : 0 < L := by linarith
  have hinv_lt : 1 / L < 1 := by
    rw [div_lt_one hLpos]
    exact hL
  have hsub_pos : 0 < 1 - 1 / L := by linarith
  refine ⟨lt_min (by norm_num) hsub_pos, min_le_left _ _,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro hL2
  have hinv : 1 / L ≤ 0.5 := by
    rw [div_le_iff₀ hLpos]
    linarith
  exact min_eq_left (by linarith)

private lemma lintegral_exp_neg_mul_Ioi {lam r : ℝ} (hlam : 0 < lam) :
    ∫⁻ x in Ioi r, ENNReal.ofReal (Real.exp (-lam * x)) =
      ENNReal.ofReal (Real.exp (-lam * r) / lam) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(Real.exp (-lam * t) / lam)) (Real.exp (-lam * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (Real.exp (-lam * x) * (-lam)) x :=
      h1.exp
    have h3 := (h2.div_const lam).neg
    refine h3.congr_deriv ?_
    field_simp [hlam.ne']
  have htend : Filter.Tendsto (fun t : ℝ => -(Real.exp (-lam * t) / lam)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ => -lam * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-lam * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using (hexp.div_const lam).neg
  have hnonneg : ∀ x ∈ Ioi r, 0 ≤ Real.exp (-lam * x) := fun x _ => (Real.exp_pos _).le
  have hcont : ContinuousOn (fun t : ℝ => -(Real.exp (-lam * t) / lam)) (Ici r) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const lam).neg).continuousOn
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-lam * x)) (Ioi r) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hcont r self_mem_Ici) (fun x _ => hderiv x) hnonneg htend
  have hval : ∫ x in Ioi r, Real.exp (-lam * x) = Real.exp (-lam * r) / lam := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hderiv x) hnonneg htend
    simpa using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hval]

theorem laplace_box_tail_domination :
    Cascade.Phase3CurvedPmrSpec.laplace_box_tail_domination := by
  intro c r M lam f hr hM hlam hdom
  have hset : {x : ℝ | r ≤ |x - c|} = Iic (c - r) ∪ Ici (c + r) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hmono :
      ∫⁻ x in {x : ℝ | r ≤ |x - c|}, ENNReal.ofReal (f x) ≤
      ∫⁻ x in {x : ℝ | r ≤ |x - c|}, ENNReal.ofReal (M * Real.exp (-lam * |x - c|)) := by
    refine setLIntegral_mono' (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable) fun x hx => ?_
    exact ENNReal.ofReal_le_ofReal (hdom x hx)
  refine hmono.trans ?_
  rw [hset]
  refine (lintegral_union_le
    (fun x : ℝ => ENNReal.ofReal (M * Real.exp (-lam * |x - c|))) (Iic (c - r)) (Ici (c + r))).trans ?_
  have hright :
      ∫⁻ x in Ici (c + r), ENNReal.ofReal (M * Real.exp (-lam * |x - c|)) =
      ENNReal.ofReal (M * Real.exp (-lam * r) / lam) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hcongr :
        ∫⁻ x in Ioi (c + r), ENNReal.ofReal (M * Real.exp (-lam * |x - c|)) =
        ∫⁻ x in Ioi (c + r), ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-lam * (x - c))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hpos : 0 ≤ x - c := by linarith [mem_Ioi.mp hx]
      rw [abs_of_nonneg hpos, ENNReal.ofReal_mul hM]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift :
        ∫⁻ x in Ioi (c + r), ENNReal.ofReal (Real.exp (-lam * (x - c))) =
        ∫⁻ u in Ioi r, ENNReal.ofReal (Real.exp (-lam * u)) := by
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) c
      have hpre : (fun x : ℝ => x - c) ⁻¹' Ioi r = Ioi (c + r) := by
        ext x; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight c)
        (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u))) (Ioi r)
    rw [hshift, lintegral_exp_neg_mul_Ioi hlam, ← ENNReal.ofReal_mul hM]
    congr 1; ring
  have hleft :
      ∫⁻ x in Iic (c - r), ENNReal.ofReal (M * Real.exp (-lam * |x - c|)) =
      ENNReal.ofReal (M * Real.exp (-lam * r) / lam) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    have hcongr :
        ∫⁻ x in Iio (c - r), ENNReal.ofReal (M * Real.exp (-lam * |x - c|)) =
        ∫⁻ x in Iio (c - r), ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-lam * (c - x))) := by
      refine setLIntegral_congr_fun measurableSet_Iio fun x hx => ?_
      have hneg : x - c ≤ 0 := by linarith [mem_Iio.mp hx]
      rw [abs_of_nonpos hneg, neg_sub, ENNReal.ofReal_mul hM]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift :
        ∫⁻ x in Iio (c - r), ENNReal.ofReal (Real.exp (-lam * (c - x))) =
        ∫⁻ u in Ioi r, ENNReal.ofReal (Real.exp (-lam * u)) := by
      have hmp : MeasurePreserving (fun x : ℝ => c - x) volume volume := by
        have h := (measurePreserving_add_left (volume : Measure ℝ) c).comp
          (Measure.measurePreserving_neg (volume : Measure ℝ))
        simpa [Function.comp_def, sub_eq_add_neg] using h
      have hemb : MeasurableEmbedding (fun x : ℝ => c - x) := by
        have h := (measurableEmbedding_addLeft c).comp measurableEmbedding_neg
        simpa [Function.comp_def, sub_eq_add_neg] using h
      have hpre : (fun x : ℝ => c - x) ⁻¹' Ioi r = Iio (c - r) := by
        ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb hemb
        (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u))) (Ioi r)
    rw [hshift, lintegral_exp_neg_mul_Ioi hlam, ← ENNReal.ofReal_mul hM]
    congr 1; ring
  rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

end Phase3CurvedPmr
end Cascade
