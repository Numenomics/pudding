import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic
import NumenomicsPPL.PassCerts
import NumenomicsPPL.SoundRewrite

/-!
Statement-only comparator challenge for `NumenomicsPPL.TruncCensSoundness`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: General Truncated Measure & Support-Aware Clamping -/

def truncatedMeasure (μ : Measure ℝ) (S : Set ℝ) : Measure ℝ :=
  (μ S)⁻¹ • μ.restrict S

theorem truncatedMeasure_univ {μ : Measure ℝ} {S : Set ℝ}
    (h0 : μ S ≠ 0) (htop : μ S ≠ ∞) :
    truncatedMeasure μ S Set.univ = 1 := by
  sorry

theorem isProbabilityMeasure_truncatedMeasure {μ : Measure ℝ} {S : Set ℝ}
    (h0 : μ S ≠ 0) (htop : μ S ≠ ∞) :
    IsProbabilityMeasure (truncatedMeasure μ S) := by
  sorry

theorem truncatedMeasure_Icc_univ {μ : Measure ℝ} {L U : ℝ}
    (h0 : μ (Set.Icc L U) ≠ 0) (htop : μ (Set.Icc L U) ≠ ∞) :
    truncatedMeasure μ (Set.Icc L U) Set.univ = 1 := by
  sorry

theorem truncatedMeasure_Ici_univ {μ : Measure ℝ} {L : ℝ}
    (h0 : μ (Set.Ici L) ≠ 0) (htop : μ (Set.Ici L) ≠ ∞) :
    truncatedMeasure μ (Set.Ici L) Set.univ = 1 := by
  sorry

theorem truncatedMeasure_Iic_univ {μ : Measure ℝ} {U : ℝ}
    (h0 : μ (Set.Iic U) ≠ 0) (htop : μ (Set.Iic U) ≠ ∞) :
    truncatedMeasure μ (Set.Iic U) Set.univ = 1 := by
  sorry

theorem truncatedMeasure_withDensity {p : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hp : Measurable p) (hS : MeasurableSet S) :
    let μ := (volume : Measure ℝ).withDensity p
    truncatedMeasure μ S =
      (volume : Measure ℝ).withDensity (fun x => S.indicator (fun y => p y / μ S) x) := by
  sorry

theorem measure_eq_inter_of_compl_zero {μ : Measure ℝ} {supp : Set ℝ}
    (hsupp : μ suppᶜ = 0) (S : Set ℝ) :
    μ S = μ (S ∩ supp) := by
  sorry

theorem truncatedMeasure_eq_inter_support {μ : Measure ℝ} {supp : Set ℝ}
    (hsupp : μ suppᶜ = 0) (S : Set ℝ) :
    truncatedMeasure μ S = truncatedMeasure μ (S ∩ supp) := by
  sorry

theorem brms_lower_truncation_logDensity_shift {k : ℕ} (logp : ℝ → ℝ) (y : Fin k → ℝ)
    {S_L : ℝ} (hS : 0 < S_L) :
    ∑ i : Fin k, (logp (y i) - Real.log S_L) =
      (∑ i : Fin k, logp (y i)) - (k : ℝ) * Real.log S_L := by
  sorry

theorem brms_lower_truncation_iid_density_eq {k : ℕ} (logp : ℝ → ℝ) (y : Fin k → ℝ)
    {S_L : ℝ} (hS : 0 < S_L) :
    ∏ i : Fin k, (Real.exp (logp (y i)) / S_L) =
      Real.exp ((∑ i : Fin k, logp (y i)) - (k : ℝ) * Real.log S_L) := by
  sorry

theorem brms_lower_truncation_pi_univ {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L : ℝ} (h0 : μ (Set.Ici L) ≠ 0) :
    Measure.pi (fun _ : Fin k => truncatedMeasure μ (Set.Ici L)) Set.univ = 1 := by
  sorry

theorem hasDerivAt_truncated_logDensity {p : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {y θ p' Z' : ℝ}
    (hp_pos : 0 < p θ y) (hZ_pos : 0 < Z θ)
    (hp : HasDerivAt (fun t => p t y) p' θ)
    (hZ : HasDerivAt Z Z' θ) :
    HasDerivAt (fun t => Real.log (p t y) - Real.log (Z t)) (p' / p θ y - Z' / Z θ) θ := by
  sorry

/-! ## Section 2: `ExactNorm` vs `UpToConstant` Provenance Interaction -/

theorem truncated_normalized_density_lintegral_eq_one {p : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hp : Measurable p) (hS : MeasurableSet S)
    (h0 : ∫⁻ x in S, p x ∂(volume : Measure ℝ) ≠ 0)
    (htop : ∫⁻ x in S, p x ∂(volume : Measure ℝ) ≠ ∞) :
    let Z := ∫⁻ x in S, p x ∂(volume : Measure ℝ)
    ∫⁻ x : ℝ, S.indicator (fun y => p y / Z) x ∂(volume : Measure ℝ) = 1 := by
  sorry

theorem truncated_normalized_real_density_lintegral_eq_one {logp : ℝ → ℝ} {S : Set ℝ} {Z : ℝ}
    (hZ : 0 < Z)
    (hnorm : ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp x)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal Z) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp x - Real.log Z)) ∂(volume : Measure ℝ) = 1 := by
  sorry

theorem unnormalized_stdNormal_Ici_zero_mass_eq_half :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x ∂(volume : Measure ℝ) = 1 / 2 := by
  sorry

theorem unnormalized_stdNormal_Ici_zero_mass_ne_one :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x ∂(volume : Measure ℝ) ≠ 1 := by
  sorry

theorem param_dependent_truncation_ratio_biased {Θ : Type*} {p : Θ → ℝ → ℝ} {Z : Θ → ℝ}
    {θ₁ θ₂ : Θ} {y : ℝ}
    (hp₁ : 0 < p θ₁ y) (hp₂ : 0 < p θ₂ y)
    (hZ₁ : 0 < Z θ₁) (hZ₂ : 0 < Z θ₂)
    (hne : Z θ₁ ≠ Z θ₂) :
    (p θ₁ y / Z θ₁) / (p θ₂ y / Z θ₂) ≠ p θ₁ y / p θ₂ y := by
  sorry

theorem normalized_stdNormal_Ici_zero_mass_eq_one :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x / (1 / 2 : ℝ≥0∞) ∂(volume : Measure ℝ) = 1 := by
  sorry

/-! ## Section 3: Right / Left / Interval Censoring & `SoundRewrite` Marginalization -/

def measureCdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ (Set.Iic x)).toReal

theorem measureCdf_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ measureCdf μ x := by
  sorry

theorem measureCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    measureCdf μ x ≤ 1 := by
  sorry

theorem measureCdf_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {l u : ℝ} (hlu : l ≤ u) :
    measureCdf μ l ≤ measureCdf μ u := by
  sorry

theorem leftCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    μ (Set.Iic c) = ENNReal.ofReal (measureCdf μ c) := by
  sorry

theorem rightCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    μ (Set.Ioi c) = ENNReal.ofReal (1 - measureCdf μ c) := by
  sorry

theorem intervalCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] {l u : ℝ} (hlu : l ≤ u) :
    μ (Set.Ioc l u) = ENNReal.ofReal (measureCdf μ u - measureCdf μ l) := by
  sorry

def censoredCondKernel {Θ : Type*} [MeasurableSpace Θ]
    (obsKernel : Kernel Θ ℝ) (C : Set ℝ) (y₀ : ℝ) (hC : MeasurableSet C) :
    Kernel Θ ℝ where
  toFun θ :=
    let := Classical.dec (obsKernel θ C = 0)
    if obsKernel θ C = 0 then Measure.dirac y₀
    else truncatedMeasure (obsKernel θ) C
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hmeasC : Measurable (fun θ : Θ => obsKernel θ C) := obsKernel.measurable_coe hC
    have hmeasAC : Measurable (fun θ : Θ => obsKernel θ (A ∩ C)) :=
      obsKernel.measurable_coe (hA.inter hC)
    have hzero_set : MeasurableSet {θ : Θ | obsKernel θ C = 0} :=
      hmeasC (measurableSet_singleton 0)
    have heq :
        (fun θ : Θ =>
          (let := Classical.dec (obsKernel θ C = 0)
           if obsKernel θ C = 0 then Measure.dirac y₀
           else truncatedMeasure (obsKernel θ) C) A) =
        fun θ : Θ =>
          let := Classical.dec (θ ∈ {θ : Θ | obsKernel θ C = 0})
          if θ ∈ {θ : Θ | obsKernel θ C = 0} then Measure.dirac y₀ A
          else (obsKernel θ C)⁻¹ * obsKernel θ (A ∩ C) := by
      funext θ
      by_cases h0 : obsKernel θ C = 0
      · simp [h0]
      · simp [h0, truncatedMeasure, Measure.restrict_apply hA]
    rw [heq]
    exact Measurable.ite hzero_set measurable_const (hmeasC.inv.mul hmeasAC)

theorem isMarkovKernel_censoredCondKernel {Θ : Type*} [MeasurableSpace Θ]
    (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (C : Set ℝ) (y₀ : ℝ) (hC : MeasurableSet C) :
    IsMarkovKernel (censoredCondKernel obsKernel C y₀ hC) := by
  sorry

theorem censored_marginalization_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (C : Set ℝ) (y₀ : ℝ) (hC : MeasurableSet C) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ C))
      (prior.withDensity (fun θ => obsKernel θ C))
      (Kernel.id ×ₖ censoredCondKernel obsKernel C y₀ hC) := by
  sorry

theorem rightCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (c y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Ioi c))
      (prior.withDensity (fun θ => ENNReal.ofReal (1 - measureCdf (obsKernel θ) c)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Ioi c) y₀ measurableSet_Ioi) := by
  sorry

theorem leftCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (c y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Iic c))
      (prior.withDensity (fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) c)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Iic c) y₀ measurableSet_Iic) := by
  sorry

theorem intervalCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    {l u : ℝ} (hlu : l ≤ u) (y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Ioc l u))
      (prior.withDensity
        (fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) u - measureCdf (obsKernel θ) l)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Ioc l u) y₀ measurableSet_Ioc) := by
  sorry

/-! ## Section 4: Special-Function CDF Complement & Reflection Identities -/

def gammaP (a x : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 x, t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a

def gammaQ (a x : ℝ) : ℝ :=
  (∫ t in Set.Ioi x, t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a

theorem gammaP_add_gammaQ {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaP a x + gammaQ a x = 1 := by
  sorry

theorem gammaP_nonneg {a x : ℝ} (ha : 0 < a) :
    0 ≤ gammaP a x := by
  sorry

theorem gammaQ_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ gammaQ a x := by
  sorry

theorem gammaP_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaP a x ≤ 1 := by
  sorry

theorem gammaQ_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaQ a x ≤ 1 := by
  sorry

def betaKernel (a b t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (b - 1)

def incBeta (a b x : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 x, betaKernel a b t) / (∫ t in Set.Ioc 0 1, betaKernel a b t)

theorem betaKernel_integrableOn_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaKernel a b) (Set.Ioc 0 1) volume := by
  sorry

theorem betaKernel_integral_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ∫ t in Set.Ioc 0 1, betaKernel a b t := by
  sorry

theorem incBeta_reflection {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    incBeta a b x + incBeta b a (1 - x) = 1 := by
  sorry

theorem incBeta_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx1 : x ≤ 1) :
    0 ≤ incBeta a b x := by
  sorry

theorem incBeta_le_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    incBeta a b x ≤ 1 := by
  sorry

end NumenomicsPPL
