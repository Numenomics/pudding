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
# `NumenomicsPPL.TruncCensSoundness` — Tier 1 v0.10.0 Truncation & Censoring Soundness (`T1.3`)

Formalizes exact measure-theoretic soundness for truncation, support clamping, provenance
normalization, right/left/interval censoring marginalization, and special-function CDF
complement/reflection identities:

## Section 1 — General Truncated Measure & Support-Aware Clamping
* `truncatedMeasure μ S := (μ S)⁻¹ • μ.restrict S` — exact probability normalization
  `truncatedMeasure_univ` (and specializations `truncatedMeasure_Icc_univ`,
  `truncatedMeasure_Ici_univ`, `truncatedMeasure_Iic_univ`).
* `truncatedMeasure_withDensity` — exact density representation
  `S.indicator (fun y => p y / μ S)` under Lebesgue `withDensity`.
* `measure_eq_inter_of_compl_zero`, `truncatedMeasure_eq_inter_support` — support-aware
  clamping: whenever `μ suppᶜ = 0`, restricting to `S` equals restricting to `S ∩ supp`.
* `brms_lower_truncation_logDensity_shift`, `brms_lower_truncation_iid_density_eq`,
  `brms_lower_truncation_pi_univ` — exact `brms` lower-truncation product shift
  `- (k : ℝ) * log S_L` for `k` i.i.d. observations with positive survival probability `0 < S_L`.
* `hasDerivAt_truncated_logDensity` — exact `HasDerivAt` of `θ ↦ log (p θ y) - log (Z θ)`
  assuming `0 < p θ y`, `0 < Z θ`, and `HasDerivAt` for `p · y` and `Z`.

## Section 2 — `ExactNorm` vs `UpToConstant` Provenance Interaction
* `truncated_normalized_density_lintegral_eq_one` and
  `truncated_normalized_real_density_lintegral_eq_one` — explicitly normalized truncated
  densities integrate to exactly `1` (preserving `ExactNorm`).
* `unnormalized_stdNormal_Ici_zero_mass_eq_half`, `unnormalized_stdNormal_Ici_zero_mass_ne_one`,
  and `normalized_stdNormal_Ici_zero_mass_eq_one` — explicit counterexample showing that
  restricting `N(0, 1)` to `[0, ∞)` without subtracting `log(1/2)` gives total mass `1/2 ≠ 1`,
  refuting unconditional `ExactNorm` preservation for unnormalized truncation.
* `param_dependent_truncation_ratio_biased` — explicit negative-control theorem showing that
  downgrading to `UpToConstant` is ONLY sound when the omitted truncation normalizer `Z` is
  parameter-independent (constant in `θ`): whenever `Z θ₁ ≠ Z θ₂`, omitting `-log Z(θ)` biases
  even the relative posterior ratio `(p θ₁ y / Z θ₁) / (p θ₂ y / Z θ₂) ≠ p θ₁ y / p θ₂ y`.

## Section 3 — Right / Left / Interval Censoring & `SoundRewrite` Marginalization
* `measureCdf`, `measureCdf_nonneg`, `measureCdf_le_one`, `measureCdf_mono`.
* `leftCensored_prob`, `rightCensored_prob`, `intervalCensored_prob`.
* `censoredCondKernel`, `isMarkovKernel_censoredCondKernel`,
  `censored_marginalization_fiberwise`, `rightCensored_marginalization_sound`,
  `leftCensored_marginalization_sound`, `intervalCensored_marginalization_sound`.

## Section 4 — Special-Function CDF Complement & Reflection Identities
* Regularized incomplete gamma `gammaP`, `gammaQ`:
  `gammaP_add_gammaQ`, `gammaP_nonneg`, `gammaQ_nonneg`, `gammaP_le_one`, `gammaQ_le_one`.
* Regularized incomplete beta `betaKernel`, `incBeta`:
  `betaKernel_integrableOn_Ioc`, `betaKernel_integral_pos`, `incBeta_reflection`,
  `incBeta_nonneg`, `incBeta_le_one`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: General Truncated Measure & Support-Aware Clamping -/

/-- Truncated measure of `μ` conditioned on `S`: `(μ S)⁻¹ • μ.restrict S`. -/
def truncatedMeasure (μ : Measure ℝ) (S : Set ℝ) : Measure ℝ :=
  (μ S)⁻¹ • μ.restrict S

/-- Whenever `0 < μ S < ∞`, `truncatedMeasure μ S` is a probability measure (`Set.univ` has
mass `1`). -/
theorem truncatedMeasure_univ {μ : Measure ℝ} {S : Set ℝ}
    (h0 : μ S ≠ 0) (htop : μ S ≠ ∞) :
    truncatedMeasure μ S Set.univ = 1 := by
  simp only [truncatedMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel h0 htop

theorem isProbabilityMeasure_truncatedMeasure {μ : Measure ℝ} {S : Set ℝ}
    (h0 : μ S ≠ 0) (htop : μ S ≠ ∞) :
    IsProbabilityMeasure (truncatedMeasure μ S) :=
  ⟨truncatedMeasure_univ h0 htop⟩

theorem truncatedMeasure_Icc_univ {μ : Measure ℝ} {L U : ℝ}
    (h0 : μ (Set.Icc L U) ≠ 0) (htop : μ (Set.Icc L U) ≠ ∞) :
    truncatedMeasure μ (Set.Icc L U) Set.univ = 1 :=
  truncatedMeasure_univ h0 htop

theorem truncatedMeasure_Ici_univ {μ : Measure ℝ} {L : ℝ}
    (h0 : μ (Set.Ici L) ≠ 0) (htop : μ (Set.Ici L) ≠ ∞) :
    truncatedMeasure μ (Set.Ici L) Set.univ = 1 :=
  truncatedMeasure_univ h0 htop

theorem truncatedMeasure_Iic_univ {μ : Measure ℝ} {U : ℝ}
    (h0 : μ (Set.Iic U) ≠ 0) (htop : μ (Set.Iic U) ≠ ∞) :
    truncatedMeasure μ (Set.Iic U) Set.univ = 1 :=
  truncatedMeasure_univ h0 htop

/-- Exact density representation of a truncated Lebesgue-density measure:
if `μ = volume.withDensity p` with `Measurable p` and `MeasurableSet S`, then
`truncatedMeasure μ S = volume.withDensity (S.indicator (fun y => p y / μ S))`. -/
theorem truncatedMeasure_withDensity {p : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hp : Measurable p) (hS : MeasurableSet S) :
    let μ := (volume : Measure ℝ).withDensity p
    truncatedMeasure μ S =
      (volume : Measure ℝ).withDensity (fun x => S.indicator (fun y => p y / μ S) x) := by
  intro μ
  ext A hA
  rw [truncatedMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter hS), withDensity_apply _ hA,
    lintegral_indicator hS, Measure.restrict_restrict hS]
  have hdiv : ∀ y : ℝ, p y / μ S = (μ S)⁻¹ * p y := fun y => by
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [hdiv]
  rw [lintegral_const_mul _ hp, Set.inter_comm]

/-- Support-aware measure clamping: if `μ suppᶜ = 0`, then `μ S = μ (S ∩ supp)` for every
set `S`. -/
theorem measure_eq_inter_of_compl_zero {μ : Measure ℝ} {supp : Set ℝ}
    (hsupp : μ suppᶜ = 0) (S : Set ℝ) :
    μ S = μ (S ∩ supp) := by
  apply le_antisymm
  · calc
      μ S = μ ((S ∩ supp) ∪ (S ∩ suppᶜ)) := by
        congr 1; exact (Set.inter_union_compl S supp).symm
      _ ≤ μ (S ∩ supp) + μ (S ∩ suppᶜ) := measure_union_le _ _
      _ ≤ μ (S ∩ supp) + μ suppᶜ := by
        gcongr
        exact Set.inter_subset_right
      _ = μ (S ∩ supp) := by rw [hsupp, add_zero]
  · exact measure_mono Set.inter_subset_left

/-- Support-aware truncation clamping: if `μ suppᶜ = 0`, then
`truncatedMeasure μ S = truncatedMeasure μ (S ∩ supp)`. -/
theorem truncatedMeasure_eq_inter_support {μ : Measure ℝ} {supp : Set ℝ}
    (hsupp : μ suppᶜ = 0) (S : Set ℝ) :
    truncatedMeasure μ S = truncatedMeasure μ (S ∩ supp) := by
  unfold truncatedMeasure
  rw [measure_eq_inter_of_compl_zero hsupp S]
  congr 1
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  calc
    μ (A ∩ S) = μ ((A ∩ S) ∩ supp) := measure_eq_inter_of_compl_zero hsupp (A ∩ S)
    _ = μ (A ∩ (S ∩ supp)) := by rw [Set.inter_assoc]

/-- Exact `brms` lower-truncation product log-density shift for `k` i.i.d. observations
with strictly positive survival probability `0 < S_L`:
subtracting `log S_L` from each term shifts the joint log-density by `-k * log S_L`. -/
theorem brms_lower_truncation_logDensity_shift {k : ℕ} (logp : ℝ → ℝ) (y : Fin k → ℝ)
    {S_L : ℝ} (hS : 0 < S_L) :
    ∑ i : Fin k, (logp (y i) - Real.log S_L) =
      (∑ i : Fin k, logp (y i)) - (k : ℝ) * Real.log S_L := by
  have _ := hS
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Product-density form of the `brms` lower-truncation identity for `0 < S_L`. -/
theorem brms_lower_truncation_iid_density_eq {k : ℕ} (logp : ℝ → ℝ) (y : Fin k → ℝ)
    {S_L : ℝ} (hS : 0 < S_L) :
    ∏ i : Fin k, (Real.exp (logp (y i)) / S_L) =
      Real.exp ((∑ i : Fin k, logp (y i)) - (k : ℝ) * Real.log S_L) := by
  rw [← brms_lower_truncation_logDensity_shift logp y hS, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log hS]

/-- A `k`-fold i.i.d. product of lower-truncated probability measures on `[L, ∞)` is a
probability measure on `Fin k → ℝ`. -/
theorem brms_lower_truncation_pi_univ {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L : ℝ} (h0 : μ (Set.Ici L) ≠ 0) :
    Measure.pi (fun _ : Fin k => truncatedMeasure μ (Set.Ici L)) Set.univ = 1 := by
  have : IsProbabilityMeasure (truncatedMeasure μ (Set.Ici L)) :=
    isProbabilityMeasure_truncatedMeasure h0 (measure_ne_top μ _)
  exact measure_univ

/-- Exact `HasDerivAt` of a truncated log-density `θ ↦ log (p θ y) - log (Z θ)` at `θ`,
given positivity `0 < p θ y`, `0 < Z θ` and differentiability of `p · y` and `Z`. -/
theorem hasDerivAt_truncated_logDensity {p : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {y θ p' Z' : ℝ}
    (hp_pos : 0 < p θ y) (hZ_pos : 0 < Z θ)
    (hp : HasDerivAt (fun t => p t y) p' θ)
    (hZ : HasDerivAt Z Z' θ) :
    HasDerivAt (fun t => Real.log (p t y) - Real.log (Z t)) (p' / p θ y - Z' / Z θ) θ :=
  (hp.log hp_pos.ne').sub (hZ.log hZ_pos.ne')

/-! ## Section 2: `ExactNorm` vs `UpToConstant` Provenance Interaction -/

/-- An explicitly normalized truncated density `p(y) / Z_S` on `S` (with `0 < Z_S < ∞`)
integrates to exactly `1`, preserving `ExactNorm`. -/
theorem truncated_normalized_density_lintegral_eq_one {p : ℝ → ℝ≥0∞} {S : Set ℝ}
    (hp : Measurable p) (hS : MeasurableSet S)
    (h0 : ∫⁻ x in S, p x ∂(volume : Measure ℝ) ≠ 0)
    (htop : ∫⁻ x in S, p x ∂(volume : Measure ℝ) ≠ ∞) :
    let Z := ∫⁻ x in S, p x ∂(volume : Measure ℝ)
    ∫⁻ x : ℝ, S.indicator (fun y => p y / Z) x ∂(volume : Measure ℝ) = 1 := by
  intro Z
  rw [lintegral_indicator hS]
  have hdiv : ∀ y : ℝ, p y / Z = Z⁻¹ * p y := fun y => by
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [hdiv]
  rw [lintegral_const_mul _ hp]
  exact ENNReal.inv_mul_cancel h0 htop

/-- Real-valued log-density form of `ExactNorm` preservation under normalized truncation:
if `∫⁻ x in S, exp(logp x) = Z` with `0 < Z`, then subtracting `Real.log Z` yields total
mass `1`. -/
theorem truncated_normalized_real_density_lintegral_eq_one {logp : ℝ → ℝ} {S : Set ℝ} {Z : ℝ}
    (hZ : 0 < Z)
    (hnorm : ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp x)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal Z) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (logp x - Real.log Z)) ∂(volume : Measure ℝ) = 1 := by
  have heq : ∀ x : ℝ, ENNReal.ofReal (Real.exp (logp x - Real.log Z)) =
      ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (Real.exp (logp x)) := fun x => by
    rw [Real.exp_sub, Real.exp_log hZ, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hnorm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-! ### Explicit Counterexample: Unnormalized Truncation of `N(0, 1)` to `[0, ∞)` -/

/-- Counterexample: restricting `N(0, 1)` (`gaussianPDF 0 1`) to `[0, ∞)` without subtracting
`log(1/2)` gives total mass `1/2`. -/
theorem unnormalized_stdNormal_Ici_zero_mass_eq_half :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x ∂(volume : Measure ℝ) = 1 / 2 := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact truncated_normal_positive_mass_eq_half

/-- Counterexample: unnormalized truncation of `N(0, 1)` to `[0, ∞)` has mass `1/2 ≠ 1`,
refuting unconditional `ExactNorm` preservation under unnormalized truncation.
Note: downgrading provenance to `UpToConstant` is only valid when the omitted truncation
normalizing mass `Z` is independent of model parameters `θ`; when `Z(θ)` depends on `θ`,
omitting `-log Z(θ)` biases even relative posterior ratios
(see `param_dependent_truncation_ratio_biased`). -/
theorem unnormalized_stdNormal_Ici_zero_mass_ne_one :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x ∂(volume : Measure ℝ) ≠ 1 := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact truncated_normal_positive_mass_ne_one

/-- Negative-control theorem for parameter-dependent truncation:
if the truncation normalizing mass `Z(θ)` varies across parameters (`Z θ₁ ≠ Z θ₂`, with
`0 < Z θ₁`, `0 < Z θ₂`, `0 < p θ₁ y`, `0 < p θ₂ y`), then omitting `1 / Z(θ)` strictly biases
the relative density ratio `(p θ₁ y / Z θ₁) / (p θ₂ y / Z θ₂) ≠ p θ₁ y / p θ₂ y`.
Hence downgrading to `UpToConstant` is only valid when `Z` is parameter-independent;
parameter-dependent truncation MUST subtract `log Z(θ)`. -/
theorem param_dependent_truncation_ratio_biased {Θ : Type*} {p : Θ → ℝ → ℝ} {Z : Θ → ℝ}
    {θ₁ θ₂ : Θ} {y : ℝ}
    (hp₁ : 0 < p θ₁ y) (hp₂ : 0 < p θ₂ y)
    (hZ₁ : 0 < Z θ₁) (hZ₂ : 0 < Z θ₂)
    (hne : Z θ₁ ≠ Z θ₂) :
    (p θ₁ y / Z θ₁) / (p θ₂ y / Z θ₂) ≠ p θ₁ y / p θ₂ y := by
  intro heq
  have h1 : (p θ₁ y / Z θ₁) / (p θ₂ y / Z θ₂) = (p θ₁ y / p θ₂ y) * (Z θ₂ / Z θ₁) := by
    field_simp [hp₂.ne', hZ₁.ne', hZ₂.ne']
  rw [h1] at heq
  have hratio : p θ₁ y / p θ₂ y ≠ 0 := (div_pos hp₁ hp₂).ne'
  have hZeq : Z θ₂ / Z θ₁ = 1 := by
    have hmul : (p θ₁ y / p θ₂ y) * (Z θ₂ / Z θ₁) = (p θ₁ y / p θ₂ y) * 1 := by
      simpa using heq
    exact mul_left_cancel₀ hratio hmul
  exact hne ((div_eq_one_iff_eq hZ₁.ne').mp hZeq).symm

/-- Dividing the `[0, ∞)`-restricted `N(0, 1)` density by its normalizing mass `1/2`
(equivalently subtracting `log(1/2)` in log-space) restores total mass `1`. -/
theorem normalized_stdNormal_Ici_zero_mass_eq_one :
    ∫⁻ x in Set.Ici (0 : ℝ), gaussianPDF 0 1 x / (1 / 2 : ℝ≥0∞) ∂(volume : Measure ℝ) = 1 := by
  have hdiv : ∀ x : ℝ, gaussianPDF 0 1 x / (1 / 2 : ℝ≥0∞) =
      (1 / 2 : ℝ≥0∞)⁻¹ * gaussianPDF 0 1 x := fun x => by
    rw [div_eq_mul_inv, mul_comm]
  simp_rw [hdiv]
  rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1),
    unnormalized_stdNormal_Ici_zero_mass_eq_half,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-! ## Section 3: Right / Left / Interval Censoring & `SoundRewrite` Marginalization -/

/-- Cumulative distribution function `F(x) = (μ (-∞, x]).toReal` of a measure `μ` on `ℝ`. -/
def measureCdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ (Set.Iic x)).toReal

theorem measureCdf_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ measureCdf μ x :=
  ENNReal.toReal_nonneg

theorem measureCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    measureCdf μ x ≤ 1 := by
  unfold measureCdf
  have hle : μ (Set.Iic x) ≤ 1 := by
    calc
      μ (Set.Iic x) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

theorem measureCdf_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {l u : ℝ} (hlu : l ≤ u) :
    measureCdf μ l ≤ measureCdf μ u :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hlu))

/-- Left-censored event probability `P(Y ≤ c) = F(c)`. -/
theorem leftCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    μ (Set.Iic c) = ENNReal.ofReal (measureCdf μ c) :=
  (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

/-- Right-censored event probability `P(Y > c) = 1 - F(c)`. -/
theorem rightCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    μ (Set.Ioi c) = ENNReal.ofReal (1 - measureCdf μ c) := by
  have hcompl : Set.Ioi c = (Set.Iic c)ᶜ := by
    ext x; simp
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ]
  rw [leftCensored_prob μ c]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (measureCdf_nonneg μ c)]

/-- Interval-censored event probability `P(l < Y ≤ u) = F(u) - F(l)` for `l ≤ u`. -/
theorem intervalCensored_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] {l u : ℝ} (hlu : l ≤ u) :
    μ (Set.Ioc l u) = ENNReal.ofReal (measureCdf μ u - measureCdf μ l) := by
  have hdiff : Set.Ioc l u = Set.Iic u \ Set.Iic l := by
    ext x; simp [Set.mem_Ioc]
  have hsub : Set.Iic l ⊆ Set.Iic u := Set.Iic_subset_Iic.mpr hlu
  rw [hdiff, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top μ _)]
  rw [leftCensored_prob μ u, leftCensored_prob μ l,
    ← ENNReal.ofReal_sub _ (measureCdf_nonneg μ l)]

/-- Conditional latent-observation kernel given censoring event `C`: returns the truncated
conditional measure `truncatedMeasure (obsKernel θ) C` whenever `obsKernel θ C ≠ 0`, and
falls back to `Measure.dirac y₀` on zero-probability fibers to ensure `IsMarkovKernel`
everywhere. -/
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
  refine ⟨fun θ => ⟨?_⟩⟩
  change (let := Classical.dec (obsKernel θ C = 0);
    if obsKernel θ C = 0 then Measure.dirac y₀
    else truncatedMeasure (obsKernel θ) C) Set.univ = 1
  by_cases h0 : obsKernel θ C = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact truncatedMeasure_univ h0 (measure_ne_top (obsKernel θ) C)

/-- **General Latent Censoring Marginalization (`FiberwiseSoundRewrite`):**
integrating out a latent observation `y*` constrained to any measurable censoring event `C`
in a kernel model `prior ⊗ obsKernel` yields the exact weighted target
`prior.withDensity (fun θ => obsKernel θ C)`, reconstructed fiberwise by
`Kernel.id ×ₖ censoredCondKernel obsKernel C y₀ hC`. -/
theorem censored_marginalization_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (C : Set ℝ) (y₀ : ℝ) (hC : MeasurableSet C) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ C))
      (prior.withDensity (fun θ => obsKernel θ C))
      (Kernel.id ×ₖ censoredCondKernel obsKernel C y₀ hC) := by
  have : IsMarkovKernel (censoredCondKernel obsKernel C y₀ hC) :=
    isMarkovKernel_censoredCondKernel obsKernel C y₀ hC
  refine ⟨⟨inferInstance, ?_⟩, isFiberwiseKernel_id_prod _⟩
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.restrict_apply hA,
    Measure.bind_apply (hA.inter (MeasurableSet.univ.prod hC)) (Kernel.aemeasurable _)]
  rw [lintegral_withDensity_eq_lintegral_mul _ (obsKernel.measurable_coe hC)
    ((Kernel.id ×ₖ censoredCondKernel obsKernel C y₀ hC).measurable_coe hA)]
  refine lintegral_congr fun θ => ?_
  simp only [Pi.mul_apply]
  rw [Kernel.id_prod_apply' _ θ hA,
    Kernel.id_prod_apply' _ θ (hA.inter (MeasurableSet.univ.prod hC))]
  have hslice : Prod.mk θ ⁻¹' (A ∩ (Set.univ ×ˢ C)) = (Prod.mk θ ⁻¹' A) ∩ C := by
    ext y; simp
  rw [hslice]
  have hAθ : MeasurableSet (Prod.mk θ ⁻¹' A) := hA.preimage measurable_prodMk_left
  change obsKernel θ C *
      ((let := Classical.dec (obsKernel θ C = 0);
        if obsKernel θ C = 0 then Measure.dirac y₀
        else truncatedMeasure (obsKernel θ) C) (Prod.mk θ ⁻¹' A)) =
      obsKernel θ ((Prod.mk θ ⁻¹' A) ∩ C)
  by_cases h0 : obsKernel θ C = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hle : obsKernel θ ((Prod.mk θ ⁻¹' A) ∩ C) ≤ obsKernel θ C :=
      measure_mono Set.inter_subset_right
    rw [h0] at hle
    exact (nonpos_iff_eq_zero.mp hle).symm
  · simp only [h0, ↓reduceIte, truncatedMeasure, smul_apply, smul_eq_mul,
      Measure.restrict_apply hAθ]
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top (obsKernel θ) C), one_mul]

/-- Right-censored latent marginalization `SoundRewrite`: integrating out `y* > c` yields
the survival factor `ENNReal.ofReal (1 - measureCdf (obsKernel θ) c)`. -/
theorem rightCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (c y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Ioi c))
      (prior.withDensity (fun θ => ENNReal.ofReal (1 - measureCdf (obsKernel θ) c)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Ioi c) y₀ measurableSet_Ioi) := by
  have h := censored_marginalization_fiberwise prior obsKernel (Set.Ioi c) y₀ measurableSet_Ioi
  have hfun : (fun θ => obsKernel θ (Set.Ioi c)) =
      fun θ => ENNReal.ofReal (1 - measureCdf (obsKernel θ) c) := by
    funext θ
    exact rightCensored_prob (obsKernel θ) c
  rwa [hfun] at h

/-- Left-censored latent marginalization `SoundRewrite`: integrating out `y* ≤ c` yields
the CDF factor `ENNReal.ofReal (measureCdf (obsKernel θ) c)`. -/
theorem leftCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    (c y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Iic c))
      (prior.withDensity (fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) c)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Iic c) y₀ measurableSet_Iic) := by
  have h := censored_marginalization_fiberwise prior obsKernel (Set.Iic c) y₀ measurableSet_Iic
  have hfun : (fun θ => obsKernel θ (Set.Iic c)) =
      fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) c) := by
    funext θ
    exact leftCensored_prob (obsKernel θ) c
  rwa [hfun] at h

/-- Interval-censored latent marginalization `SoundRewrite`: integrating out `l < y* ≤ u`
(`l ≤ u`) yields the interval factor `ENNReal.ofReal (measureCdf (obsKernel θ) u - measureCdf (obsKernel θ) l)`. -/
theorem intervalCensored_marginalization_sound {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (obsKernel : Kernel Θ ℝ) [IsMarkovKernel obsKernel]
    {l u : ℝ} (hlu : l ≤ u) (y₀ : ℝ) :
    FiberwiseSoundRewrite
      ((prior.bind (Kernel.id ×ₖ obsKernel)).restrict (Set.univ ×ˢ Set.Ioc l u))
      (prior.withDensity
        (fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) u - measureCdf (obsKernel θ) l)))
      (Kernel.id ×ₖ censoredCondKernel obsKernel (Set.Ioc l u) y₀ measurableSet_Ioc) := by
  have h := censored_marginalization_fiberwise prior obsKernel (Set.Ioc l u) y₀ measurableSet_Ioc
  have hfun : (fun θ => obsKernel θ (Set.Ioc l u)) =
      fun θ => ENNReal.ofReal (measureCdf (obsKernel θ) u - measureCdf (obsKernel θ) l) := by
    funext θ
    exact intervalCensored_prob (obsKernel θ) hlu
  rwa [hfun] at h

/-! ## Section 4: Special-Function CDF Complement & Reflection Identities -/

/-! ### 4A. Regularized Incomplete Gamma (`gammaP` & `gammaQ`) -/

/-- Regularized lower incomplete gamma function
`P(a, x) = (∫ t in (0, x], t^(a-1) exp(-t)) / Γ(a)`. -/
def gammaP (a x : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 x, t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a

/-- Regularized upper incomplete gamma function
`Q(a, x) = (∫ t in (x, ∞), t^(a-1) exp(-t)) / Γ(a)`. -/
def gammaQ (a x : ℝ) : ℝ :=
  (∫ t in Set.Ioi x, t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a

private theorem gammaIntegrand_integrableOn_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-t)) (Set.Ioi 0) volume := by
  have h := Real.GammaIntegral_convergent ha
  simpa [mul_comm] using h

/-- **Exact Regularized Incomplete Gamma Complement Identity:**
for `a > 0` and `x ≥ 0`, `gammaP a x + gammaQ a x = 1`. -/
theorem gammaP_add_gammaQ {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaP a x + gammaQ a x = 1 := by
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-t)) (Set.Ioi 0) volume :=
    gammaIntegrand_integrableOn_Ioi ha
  have hsub1 : Set.Ioc 0 x ⊆ Set.Ioi 0 := fun _ ht => ht.1
  have hsub2 : Set.Ioi x ⊆ Set.Ioi 0 := fun _ ht => lt_of_le_of_lt hx ht
  have hunion : Set.Ioc 0 x ∪ Set.Ioi x = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hx
  have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt.mpr ht1.2 ht2
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set hsub1) (hint.mono_set hsub2)
  rw [hunion] at hsplit
  have hgamma : ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) = Real.Gamma a := by
    rw [Real.Gamma_eq_integral ha]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  unfold gammaP gammaQ
  rw [← add_div, ← hsplit, hgamma, div_self hG.ne']

theorem gammaP_nonneg {a x : ℝ} (ha : 0 < a) :
    0 ≤ gammaP a x := by
  unfold gammaP
  refine div_nonneg ?_ (Real.Gamma_pos_of_pos ha).le
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le

theorem gammaQ_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ gammaQ a x := by
  unfold gammaQ
  refine div_nonneg ?_ (Real.Gamma_pos_of_pos ha).le
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact mul_nonneg (Real.rpow_nonneg (le_trans hx ht.le) _) (Real.exp_pos _).le

theorem gammaP_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaP a x ≤ 1 := by
  linarith [gammaP_add_gammaQ ha hx, gammaQ_nonneg ha hx]

theorem gammaQ_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    gammaQ a x ≤ 1 := by
  linarith [gammaP_add_gammaQ ha hx, gammaP_nonneg (x := x) ha]

/-! ### 4B. Regularized Incomplete Beta (`incBeta`) & Exact Reflection Identity -/

/-- Unnormalized Beta kernel `t^(a-1) * (1 - t)^(b-1)`. -/
def betaKernel (a b t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Regularized incomplete beta function
`I_x(a, b) = (∫ t in (0, x], t^(a-1) (1 - t)^(b-1)) / (∫ t in (0, 1], t^(a-1) (1 - t)^(b-1))`. -/
def incBeta (a b x : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 x, betaKernel a b t) / (∫ t in Set.Ioc 0 1, betaKernel a b t)

private theorem betaKernel_integrableOn_left {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (betaKernel a b) (Set.Ioc 0 (1 / 2 : ℝ)) volume := by
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Set.Ioc 0 (1 / 2 : ℝ)) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (r := a - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
  have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ (b - 1)) (Set.Icc 0 (1 / 2 : ℝ)) := by
    refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn ?_
    intro t ht
    left
    linarith [ht.2]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmul : IntegrableOn (fun t : ℝ => (1 - t) ^ (b - 1) * t ^ (a - 1))
      (Set.Ioc 0 (1 / 2 : ℝ)) volume := by
    refine hrpow.bdd_mul (c := C) ?_ ?_
    · exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      exact hC t (Set.Ioc_subset_Icc_self ht)
  exact hmul.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioc

/-- For `a > 0, b > 0`, `t^(a-1) * (1 - t)^(b-1)` is integrable on `(0, 1]`. -/
theorem betaKernel_integrableOn_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (betaKernel a b) (Set.Ioc 0 1) volume := by
  have h1 : IntegrableOn (betaKernel a b) (Set.Ioc 0 (1 / 2 : ℝ)) volume :=
    betaKernel_integrableOn_left ha
  have h2_ref : IntegrableOn (betaKernel b a) (Set.Ioc 0 (1 / 2 : ℝ)) volume :=
    betaKernel_integrableOn_left hb
  have h2_oo : IntegrableOn (betaKernel b a) (Set.Ioo 0 (1 / 2 : ℝ)) volume :=
    h2_ref.mono_set Set.Ioo_subset_Ioc_self
  have h2_right_oo : IntegrableOn (betaKernel a b) (Set.Ioo (1 / 2 : ℝ) 1) volume := by
    have hcomp :
        IntegrableOn (betaKernel b a ∘ fun t : ℝ => 1 - t)
          ((fun t : ℝ => 1 - t) ⁻¹' Set.Ioo 0 (1 / 2 : ℝ)) volume :=
      (MeasurePreserving.integrableOn_comp_preimage
        (Measure.measurePreserving_sub_left volume (1 : ℝ))
        (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr h2_oo
    have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Ioo 0 (1 / 2 : ℝ) = Set.Ioo (1 / 2 : ℝ) 1 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ioo
    simp only [Function.comp_apply, betaKernel, sub_sub_cancel]
    ring
  have h2 : IntegrableOn (betaKernel a b) (Set.Ioc (1 / 2 : ℝ) 1) volume :=
    h2_right_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hunion : Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2) 1 = Set.Ioc 0 1 :=
    Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [← hunion]
  exact h1.union h2

/-- For `a > 0, b > 0`, the Beta normalizing integral `B(a, b) = ∫ t in (0, 1], t^(a-1)(1-t)^(b-1)`
is strictly positive. -/
theorem betaKernel_integral_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ∫ t in Set.Ioc 0 1, betaKernel a b t := by
  have hint : IntegrableOn (betaKernel a b) (Set.Ioc 0 1) volume :=
    betaKernel_integrableOn_Ioc ha hb
  have hsub : Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ) ⊆ Set.Ioc 0 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ betaKernel a b t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  let c : ℝ := min ((1 / 4 : ℝ) ^ (a - 1)) ((3 / 4 : ℝ) ^ (a - 1)) *
    min ((1 / 4 : ℝ) ^ (b - 1)) ((3 / 4 : ℝ) ^ (b - 1))
  have hc_pos : 0 < c := by
    refine mul_pos (lt_min ?_ ?_) (lt_min ?_ ?_) <;> exact Real.rpow_pos_of_pos (by norm_num) _
  have hlow : ∀ t ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ), c ≤ betaKernel a b t := fun t ht => by
    have ht1 : (1 / 4 : ℝ) ≤ t := ht.1.le
    have ht2 : t ≤ (3 / 4 : ℝ) := ht.2
    have h1t1 : (1 / 4 : ℝ) ≤ 1 - t := by linarith
    have h1t2 : 1 - t ≤ (3 / 4 : ℝ) := by linarith
    have hpow_a : min ((1 / 4 : ℝ) ^ (a - 1)) ((3 / 4 : ℝ) ^ (a - 1)) ≤ t ^ (a - 1) := by
      rcases le_total 0 (a - 1) with h0 | h0
      · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow (by norm_num) ht1 h0)
      · exact le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_nonpos (by linarith) ht2 h0)
    have hpow_b : min ((1 / 4 : ℝ) ^ (b - 1)) ((3 / 4 : ℝ) ^ (b - 1)) ≤ (1 - t) ^ (b - 1) := by
      rcases le_total 0 (b - 1) with h0 | h0
      · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow (by norm_num) h1t1 h0)
      · exact le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_nonpos (by linarith) h1t2 h0)
    exact mul_le_mul hpow_a hpow_b
      (le_min (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos (by norm_num) _).le)
      (Real.rpow_nonneg (by linarith) _)
  have hint_sub : IntegrableOn (betaKernel a b) (Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ)) volume :=
    hint.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ => c) (Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ)) volume :=
    integrableOn_const (by simp)
  have hle1 : ∫ _ in Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ), c ≤
      ∫ t in Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ), betaKernel a b t :=
    setIntegral_mono_on hconst_int hint_sub measurableSet_Ioc hlow
  have hle2 : ∫ t in Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ), betaKernel a b t ≤
      ∫ t in Set.Ioc 0 1, betaKernel a b t :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall hnn)) (Filter.Eventually.of_forall fun _ h => hsub h)
  have hconst_val : (0 : ℝ) < ∫ _ in Set.Ioc (1 / 4 : ℝ) (3 / 4 : ℝ), c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul]
    have hvol : (0 : ℝ) < (ENNReal.ofReal ((3 / 4 : ℝ) - 1 / 4)).toReal := by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    exact mul_pos hvol hc_pos
  linarith

/-- **Exact Regularized Incomplete Beta Reflection Identity:**
for `a > 0`, `b > 0`, `x ∈ [0, 1]`, `incBeta a b x + incBeta b a (1 - x) = 1`
via the exact `t ↦ 1 - t` change of variables. -/
theorem incBeta_reflection {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    incBeta a b x + incBeta b a (1 - x) = 1 := by
  have hB_pos : 0 < ∫ t in Set.Ioc 0 1, betaKernel a b t := betaKernel_integral_pos ha hb
  have hint_ab : IntegrableOn (betaKernel a b) (Set.Ioc 0 1) volume :=
    betaKernel_integrableOn_Ioc ha hb
  have hsub_sym : ∀ u v : ℝ,
      ∫ t in u..v, betaKernel b a t = ∫ t in (1 - v)..(1 - u), betaKernel a b t := fun u v => by
    have h := intervalIntegral.integral_comp_sub_left (fun t => betaKernel a b t) (1 : ℝ)
      (a := u) (b := v)
    have hfun : (fun t : ℝ => betaKernel a b (1 - t)) = betaKernel b a := by
      funext t
      simp only [betaKernel, sub_sub_cancel]
      ring
    rw [hfun] at h
    exact h
  have hB_sym : ∫ t in Set.Ioc 0 1, betaKernel b a t = ∫ t in Set.Ioc 0 1, betaKernel a b t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hsub_sym 0 1
  have hnum_ref : ∫ t in Set.Ioc 0 (1 - x), betaKernel b a t =
      ∫ t in Set.Ioc x 1, betaKernel a b t := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hx1),
      ← intervalIntegral.integral_of_le hx1]
    simpa [sub_sub_cancel] using hsub_sym 0 (1 - x)
  have hsplit : (∫ t in Set.Ioc 0 x, betaKernel a b t) +
      (∫ t in Set.Ioc x 1, betaKernel a b t) = ∫ t in Set.Ioc 0 1, betaKernel a b t := by
    have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioc x 1) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt.mpr ht1.2 ht2.1
    have hunion : Set.Ioc 0 x ∪ Set.Ioc x 1 = Set.Ioc 0 1 :=
      Set.Ioc_union_Ioc_eq_Ioc hx0 hx1
    rw [← setIntegral_union hdisj measurableSet_Ioc
      (hint_ab.mono_set (Set.Ioc_subset_Ioc_right hx1))
      (hint_ab.mono_set (Set.Ioc_subset_Ioc_left hx0)), hunion]
  unfold incBeta
  rw [hB_sym, hnum_ref, ← add_div, hsplit, div_self hB_pos.ne']

theorem incBeta_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx1 : x ≤ 1) :
    0 ≤ incBeta a b x := by
  unfold incBeta
  refine div_nonneg ?_ (betaKernel_integral_pos ha hb).le
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr (le_trans ht.2 hx1)) _)

theorem incBeta_le_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    incBeta a b x ≤ 1 := by
  linarith [incBeta_reflection ha hb hx0 hx1, incBeta_nonneg hb ha (by linarith : 1 - x ≤ 1)]

end NumenomicsPPL
