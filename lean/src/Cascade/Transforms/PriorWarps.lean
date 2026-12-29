import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact changes of variables for the mixing proportion and the hierarchical scale.
The test functions can include the remaining likelihood or an event indicator. -/

noncomputable section
namespace Cascade.Transforms.PriorWarps
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem halfCauchy_tangent_pushforward_uniform (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo 0 (π / 2), ENNReal.ofReal (2 / π) * f (s * tan u)) =
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (2 / (π * s * (1 + (τ / s) ^ 2))) * f τ := by
  let T := fun u => s * tan u
  have hm (x : ℝ) (hx : x ∈ Ioo 0 (π / 2)) : x ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨lt_trans (by linarith [pi_pos]) hx.1, hx.2⟩
  have hi : InjOn T (Ioo 0 (π / 2)) := fun x hx y hy h =>
    strictMonoOn_tan.injOn (hm x hx) (hm y hy) (mul_left_cancel₀ hs.ne' h)
  have he : T '' Ioo 0 (π / 2) = Ioi 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_pos hs (tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)
    · intro τ hτ
      refine ⟨arctan (τ / s), ⟨arctan_pos.mpr (div_pos hτ hs), arctan_lt_pi_div_two _⟩, ?_⟩
      unfold T
      rw [tan_arctan, mul_div_cancel₀ _ hs.ne']
  have hd : ∀ x ∈ Ioo 0 (π / 2),
      HasDerivWithinAt T (s * (1 + tan x ^ 2)) (Ioo 0 (π / 2)) x := by
    intro x hx
    have hc := (cos_pos_of_mem_Ioo (hm x hx)).ne'
    simpa only [one_div, ← inv_one_add_tan_sq hc, inv_inv] using
      ((hasDerivAt_tan hc).const_mul s).hasDerivWithinAt (s := Ioo 0 (π / 2))
  rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  unfold T
  rw [abs_of_pos (by positivity : 0 < s * (1 + tan u ^ 2)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_div_cancel_left₀ _ hs.ne']
  congr 2
  field_simp

def normalCDF (u : ℝ) := ∫ x in Iic u, gaussianPDFReal 0 1 x

def betaHalfWarp (u : ℝ) := sin (π / 2 * normalCDF u) ^ 2

def betaHalfDensity (x : ℝ) := 1 / (π * √(x * (1 - x)))

private theorem normalCDF_compl (u : ℝ) :
    normalCDF u + (∫ x in Ioi u, gaussianPDFReal 0 1 x) = 1 := by
  simpa only [normalCDF, compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero] using
    integral_add_compl (measurableSet_Iic (a := u)) (integrable_gaussianPDFReal 0 1)

theorem normalCDF_spec (u : ℝ) :
    normalCDF u ∈ Ioo (0 : ℝ) 1 ∧ HasDerivAt normalCDF (gaussianPDFReal 0 1 u) u := by
  have hi := integrable_gaussianPDFReal 0 1
  have hpos (S : Set ℝ) (hs : 0 < volume S) : 0 < ∫ x in S, gaussianPDFReal 0 1 x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) hi.integrableOn).mpr
    have he : Function.support (gaussianPDFReal 0 1) = univ :=
      eq_univ_of_forall fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    rwa [he, univ_inter]
  refine ⟨⟨hpos (Iic u) (by simp), ?_⟩, ?_⟩
  · linarith [normalCDF_compl u, hpos (Ioi u) (by simp)]
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have he : normalCDF = fun y => (∫ x in u..y, gaussianPDFReal 0 1 x) + normalCDF u := by
    ext y
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (a := u) (b := y) hi.integrableOn hi.integrableOn))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable u u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

theorem betaHalfWarp_jacobian (u : ℝ) :
    betaHalfWarp u ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv betaHalfWarp u ∧
    deriv betaHalfWarp u * betaHalfDensity (betaHalfWarp u) = gaussianPDFReal 0 1 u := by
  obtain ⟨⟨hl, hh⟩, hd⟩ := normalCDF_spec u
  let x := π / 2 * normalCDF u
  have hx : 0 < x := by unfold x; positivity
  have hy : x < π / 2 := mul_lt_of_lt_one_right (by positivity) hh
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hy⟩
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have he : 1 - betaHalfWarp u = cos x ^ 2 := by
    change 1 - sin x ^ 2 = _
    linarith [sin_sq_add_cos_sq x]
  have h : deriv betaHalfWarp u =
      2 * sin x * (cos x * (π / 2 * gaussianPDFReal 0 1 u)) := by
    unfold betaHalfWarp
    simpa only [x, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((hd.const_mul (π / 2)).sin).fun_pow 2).deriv
  have hp := gaussianPDFReal_pos 0 1 u one_ne_zero
  rw [h]
  refine ⟨⟨pow_pos hs _, by linarith [pow_pos hc 2]⟩, by positivity, ?_⟩
  rw [betaHalfDensity, he, show betaHalfWarp u = sin x ^ 2 from rfl, sqrt_mul (sq_nonneg _), sqrt_sq hs.le, sqrt_sq hc.le]
  field_simp

theorem betaHalfWarp_logJacobian (u : ℝ) :
    log |deriv betaHalfWarp u| + log (betaHalfDensity (betaHalfWarp u)) =
      log (gaussianPDFReal 0 1 u) := by
  obtain ⟨_, hp, he⟩ := betaHalfWarp_jacobian u
  have hn := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  rw [← he] at hn ⊢
  rw [log_abs, log_mul hp.ne' (right_ne_zero_of_mul hn)]

theorem betaHalfWarp_pushforward (f : ℝ → ℝ≥0∞) :
    (∫⁻ u, ENNReal.ofReal (gaussianPDFReal 0 1 u) * f (betaHalfWarp u)) =
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (betaHalfDensity x) * f x := by
  have hd (u : ℝ) := (betaHalfWarp_jacobian u).2.1
  have hdiff (u : ℝ) := differentiableAt_of_deriv_ne_zero (hd u).ne'
  have hl : Tendsto normalCDF atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (f := gaussianPDFReal 0 1) tendsto_id
  have hr : Tendsto normalCDF atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℝ => ∫ x in Ioi u, gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at ht
    exact ht.congr fun u => (eq_sub_of_add_eq (normalCDF_compl u)).symm
  have hc : Continuous (fun x : ℝ => sin (π / 2 * x) ^ 2) := by fun_prop
  have hleft : Tendsto betaHalfWarp atBot (𝓝 0) := by
    unfold betaHalfWarp
    simpa [Function.comp_def] using (hc.tendsto 0).comp hl
  have hright : Tendsto betaHalfWarp atTop (𝓝 1) := by
    unfold betaHalfWarp
    simpa [Function.comp_def] using (hc.tendsto 1).comp hr
  have he : betaHalfWarp '' univ = Ioo (0 : ℝ) 1 := by
    rw [image_univ]
    refine Subset.antisymm (range_subset_iff.mpr fun u => (betaHalfWarp_jacobian u).1) ?_
    intro x hx
    exact mem_range_of_exists_le_of_exists_ge (continuous_iff_continuousAt.mpr
      fun u => (hdiff u).continuousAt) (hleft.eventually (ge_mem_nhds hx.1)).exists
      (hright.eventually (le_mem_nhds hx.2)).exists
  rw [← he, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ => (hdiff u).hasDerivAt.hasDerivWithinAt)
    (strictMono_of_deriv_pos hd).injective.injOn, setLIntegral_univ]
  refine lintegral_congr fun u => ?_
  rw [abs_of_pos (hd u), ← mul_assoc, ← ENNReal.ofReal_mul (hd u).le,
    (betaHalfWarp_jacobian u).2.2]

end Cascade.Transforms.PriorWarps
