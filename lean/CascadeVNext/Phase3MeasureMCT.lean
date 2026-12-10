/-
  Cascade vNext — Phase 3 Wave 5 Batch N proofs (N1–N8).
  Proves the frozen specs in `CascadeVNext.Phase3MeasureMCTSpec`.
-/

import CascadeVNext.Phase3MeasureMCTSpec
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CascadeVNext.Phase3MeasureMCT

open MeasureTheory
open scoped BigOperators
open CascadeVNext.Phase3MeasureMCTSpec

section Helpers

variable {α : Type*} [MeasurableSpace α]

lemma integrable_sub_mul_sub (ν : Measure α) [IsFiniteMeasure ν] {X Y : α → ℝ}
    (hX : Integrable X ν) (hY : Integrable Y ν)
    (hXY : Integrable (fun x => X x * Y x) ν) (a b : ℝ) :
    Integrable (fun x => (X x - a) * (Y x - b)) ν := by
  have e : (fun x => (X x - a) * (Y x - b)) =
      fun x => ((X x * Y x - b * X x) - a * Y x) + a * b := by
    funext x; ring
  rw [e]
  exact ((hXY.sub (hX.const_mul b)).sub (hY.const_mul a)).add (integrable_const _)

lemma integrable_sq_sub (ν : Measure α) [IsFiniteMeasure ν] {X : α → ℝ}
    (hX : Integrable X ν) (hX2 : Integrable (fun x => (X x) ^ 2) ν) (a : ℝ) :
    Integrable (fun x => (X x - a) ^ 2) ν := by
  have e : (fun x => (X x - a) ^ 2) = fun x => ((X x) ^ 2 - (2 * a) * X x) + a ^ 2 := by
    funext x; ring
  rw [e]
  exact (hX2.sub (hX.const_mul _)).add (integrable_const _)

/-- Variance decomposition around an arbitrary center `m` for a finite measure. -/
lemma sq_dev_decomp (ν : Measure α) [IsFiniteMeasure ν] {X : α → ℝ}
    (hX : Integrable X ν) (hX2 : Integrable (fun x => (X x) ^ 2) ν) (m : ℝ)
    (hpos : 0 < ν.real Set.univ) :
    ∫ x, (X x - m) ^ 2 ∂ν =
      ∫ x, (X x - (∫ y, X y ∂ν) / ν.real Set.univ) ^ 2 ∂ν +
        ν.real Set.univ * ((∫ y, X y ∂ν) / ν.real Set.univ - m) ^ 2 := by
  have hc : ν.real Set.univ * ((∫ y, X y ∂ν) / ν.real Set.univ) = ∫ y, X y ∂ν := by
    field_simp
  have h0 : ∫ x, (X x - (∫ y, X y ∂ν) / ν.real Set.univ) ∂ν = 0 := by
    rw [integral_sub hX (integrable_const _), integral_const, smul_eq_mul, hc, sub_self]
  have hA := integrable_sq_sub ν hX hX2 ((∫ y, X y ∂ν) / ν.real Set.univ)
  generalize (∫ y, X y ∂ν) / ν.real Set.univ = c at h0 hA ⊢
  have hB : Integrable (fun x => X x - c) ν := hX.sub (integrable_const c)
  have e : (fun x => (X x - m) ^ 2) =
      fun x => ((X x - c) ^ 2 + (2 * (c - m)) * (X x - c)) + (c - m) ^ 2 := by
    funext x; ring
  have hAB : Integrable (fun x => (X x - c) ^ 2 + (2 * (c - m)) * (X x - c)) ν :=
    hA.add (hB.const_mul _)
  rw [e, integral_add hAB (integrable_const _),
    integral_add hA (hB.const_mul _), integral_const_mul, h0, integral_const, smul_eq_mul]
  ring

end Helpers

/-- N1 -/
theorem measure_variance_nonneg_and_affine : MeasureVarianceNonnegAndAffineProp := by
  intro α _ μ _ X hX hX2
  dsimp only
  refine ⟨?_, integral_nonneg (fun x => sq_nonneg _), ?_⟩
  · have e : (fun x => (X x - ∫ y, X y ∂μ) ^ 2) =
        fun x => ((X x) ^ 2 - (2 * ∫ y, X y ∂μ) * X x) + (∫ y, X y ∂μ) ^ 2 := by
      funext x; ring
    have h1 : Integrable (fun x => (X x) ^ 2 - (2 * ∫ y, X y ∂μ) * X x) μ :=
      hX2.sub (hX.const_mul _)
    rw [e, integral_add h1 (integrable_const _),
      integral_sub hX2 (hX.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
    simp only [probReal_univ, one_mul]
    ring
  · intro a b
    have e : (fun x => ((a * X x + b) - (a * (∫ y, X y ∂μ) + b)) ^ 2) =
        fun x => a ^ 2 * (X x - ∫ y, X y ∂μ) ^ 2 := by
      funext x; ring
    rw [e, integral_const_mul]

/-- N2 -/
theorem measure_chebyshev_inequality : MeasureChebyshevInequalityProp := by
  intro α _ μ _ X ε _ hX hX2 hε
  dsimp only
  have hint := integrable_sq_sub μ hX hX2 (∫ y, X y ∂μ)
  have key := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => sq_nonneg (X x - ∫ y, X y ∂μ)) hint (ε ^ 2)
  have hsub : {x | ε ≤ |X x - ∫ y, X y ∂μ|} ⊆ {x | ε ^ 2 ≤ (X x - ∫ y, X y ∂μ) ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    nlinarith [abs_nonneg (X x - ∫ y, X y ∂μ), sq_abs (X x - ∫ y, X y ∂μ)]
  have hmono := measureReal_mono (μ := μ) hsub
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)]

/-- N3 -/
theorem measure_covariance_cauchy_schwarz : MeasureCovarianceCauchySchwarzProp := by
  intro α _ μ _ X Y hX hY hX2 hY2 hXY
  dsimp only
  have hU2 := integrable_sq_sub μ hX hX2 (∫ y, X y ∂μ)
  have hV2 := integrable_sq_sub μ hY hY2 (∫ y, Y y ∂μ)
  have hUV := integrable_sub_mul_sub μ hX hY hXY (∫ y, X y ∂μ) (∫ y, Y y ∂μ)
  generalize ∫ y, X y ∂μ = a at hU2 hUV ⊢
  generalize ∫ y, Y y ∂μ = b at hV2 hUV ⊢
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, (X x - a) ^ 2 ∂μ) * (t * t) +
      (2 * ∫ x, (X x - a) * (Y x - b) ∂μ) * t + ∫ x, (Y x - b) ^ 2 ∂μ := by
    intro t
    have e : (fun x => (t * (X x - a) + (Y x - b)) ^ 2) =
        fun x => (t ^ 2 * (X x - a) ^ 2 + (2 * t) * ((X x - a) * (Y x - b))) +
          (Y x - b) ^ 2 := by
      funext x; ring
    have h0 : 0 ≤ ∫ x, (t * (X x - a) + (Y x - b)) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have h1 : Integrable (fun x => t ^ 2 * (X x - a) ^ 2 +
        (2 * t) * ((X x - a) * (Y x - b))) μ := (hU2.const_mul _).add (hUV.const_mul _)
    rw [e, integral_add h1 hV2,
      integral_add (hU2.const_mul _) (hUV.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    nlinarith [h0]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

/-- N4 -/
theorem measure_law_of_total_variance : MeasureLawOfTotalVarianceProp := by
  intro α _ μ _ K S X hS hpos hdisj hcov hX hX2
  dsimp only
  have hsum : ∀ g : α → ℝ, Integrable g μ → ∫ x, g x ∂μ = ∑ k, ∫ x in S k, g x ∂μ := by
    intro g hg
    rw [← integral_biUnion_finset Finset.univ (fun k _ => hS k)
      (by rw [Finset.coe_univ]; exact hdisj) (fun k _ => hg.integrableOn)]
    simp [hcov]
  rw [hsum _ (integrable_sq_sub μ hX hX2 _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hr : (μ.restrict (S k)).real Set.univ = μ.real (S k) := by
    simp [Measure.real]
  have h := sq_dev_decomp (μ.restrict (S k)) hX.integrableOn hX2.integrableOn
    (∫ x, X x ∂μ) (by rw [hr]; exact hpos k)
  rw [hr] at h
  exact h

/-- N5 -/
theorem measure_is_unbiased_and_variance : MeasureIsUnbiasedAndVarianceProp := by
  intro α _ μ p q f _ hq hq1 hqi hfp hpf2
  have e1 : ∀ x, (p x / q x * f x) * q x = f x * p x := by
    intro x
    have := (hq x).ne'
    field_simp
  refine ⟨integral_congr_ae (Filter.Eventually.of_forall e1), ?_⟩
  dsimp only
  generalize hm : ∫ x, f x * p x ∂μ = m
  have e2 : (fun x => (p x / q x * f x - m) ^ 2 * q x) =
      fun x => (p x ^ 2 / q x * (f x) ^ 2 - (2 * m) * (f x * p x)) + m ^ 2 * q x := by
    funext x
    have := (hq x).ne'
    field_simp
    ring
  have h1 : Integrable (fun x => p x ^ 2 / q x * (f x) ^ 2 - (2 * m) * (f x * p x)) μ :=
    hpf2.sub (hfp.const_mul _)
  rw [e2, integral_add h1 (hqi.const_mul _),
    integral_sub hpf2 (hfp.const_mul _), integral_const_mul, integral_const_mul, hq1, hm]
  ring

/-- N6 -/
theorem measure_involutive_hmc_invariance : MeasureInvolutiveHmcInvarianceProp := by
  intro α _ μ T π f hT hinv hπ
  let e : α ≃ᵐ α :=
    { toFun := T, invFun := T, left_inv := hinv, right_inv := hinv,
      measurable_toFun := hT.measurable, measurable_invFun := hT.measurable }
  have he : MeasurePreserving e μ μ := hT
  have h := he.integral_comp' (fun x => f x * π x)
  calc ∫ x, f (T x) * π x ∂μ = ∫ x, f (T x) * π (T x) ∂μ := by simp only [hπ]
    _ = ∫ x, f x * π x ∂μ := h

/-- N7 -/
theorem measure_defensive_mixture_kl_bound : MeasureDefensiveMixtureKLBoundProp := by
  intro α _ μ p h a ha0 ha1 hp hh hpi hp1 q hint
  have hpt : ∀ x, p x * Real.log (p x / q x) ≤ p x * (-Real.log (1 - a)) := by
    intro x
    have hpx := hp x
    have hah : 0 ≤ a * h x := mul_nonneg ha0.le (hh x)
    have h1a : 0 < 1 - a := by linarith
    have hqx : (1 - a) * p x ≤ q x := by
      show (1 - a) * p x ≤ (1 - a) * p x + a * h x
      linarith
    have hqpos : 0 < q x := lt_of_lt_of_le (mul_pos h1a hpx) hqx
    have hle : p x / q x ≤ 1 / (1 - a) := by
      rw [div_le_div_iff₀ hqpos h1a]
      linarith
    have hlog : Real.log (p x / q x) ≤ -Real.log (1 - a) := by
      calc Real.log (p x / q x) ≤ Real.log (1 / (1 - a)) :=
            Real.log_le_log (div_pos hpx hqpos) hle
        _ = -Real.log (1 - a) := by rw [one_div, Real.log_inv]
    exact mul_le_mul_of_nonneg_left hlog hpx.le
  calc ∫ x, p x * Real.log (p x / q x) ∂μ ≤ ∫ x, p x * (-Real.log (1 - a)) ∂μ :=
        integral_mono hint (hpi.mul_const _) hpt
    _ = -Real.log (1 - a) := by rw [integral_mul_const, hp1, one_mul]

/-- N8 -/
theorem measure_kantorovich_rubinstein_weak_duality :
    MeasureKantorovichRubinsteinWeakDualityProp := by
  intro α _ _ γ _ f L _ hlip h1 h2 hd
  rw [← integral_sub h1 h2]
  calc |∫ p, (f p.1 - f p.2) ∂γ| ≤ ∫ p, |f p.1 - f p.2| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ p, L * dist p.1 p.2 ∂γ :=
        integral_mono (h1.sub h2).abs (hd.const_mul L) (fun p => hlip p.1 p.2)
    _ = L * ∫ p, dist p.1 p.2 ∂γ := integral_const_mul _ _

end CascadeVNext.Phase3MeasureMCT

#print axioms CascadeVNext.Phase3MeasureMCT.measure_variance_nonneg_and_affine
#print axioms CascadeVNext.Phase3MeasureMCT.measure_chebyshev_inequality
#print axioms CascadeVNext.Phase3MeasureMCT.measure_covariance_cauchy_schwarz
#print axioms CascadeVNext.Phase3MeasureMCT.measure_law_of_total_variance
#print axioms CascadeVNext.Phase3MeasureMCT.measure_is_unbiased_and_variance
#print axioms CascadeVNext.Phase3MeasureMCT.measure_involutive_hmc_invariance
#print axioms CascadeVNext.Phase3MeasureMCT.measure_defensive_mixture_kl_bound
#print axioms CascadeVNext.Phase3MeasureMCT.measure_kantorovich_rubinstein_weak_duality
