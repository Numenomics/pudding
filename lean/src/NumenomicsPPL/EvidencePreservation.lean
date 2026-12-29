import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import NumenomicsPPL.SoundRewrite
import NumenomicsPPL.IR
import NumenomicsPPL.PassCerts
import NumenomicsPPL.ResidualComposition

/-!
# Exact Normalizing-Constant Preservation Under Certified Compiler Passes

Establishes that every certified `SoundRewrite` compiler pass — and every finite sequential
pipeline composed exclusively of `SoundRewrite` passes — preserves total measure (normalizing
constant / model evidence `Z`), `log Z`, unnormalized density integrals, and
`AdmittedExactNormalization` (`NormalizationProvenance::Exact`).

* `soundRewrite_totalMass_eq` — `ν Set.univ = μ Set.univ` for any `SoundRewrite μ ν K`.
* `soundRewrite_comp_totalMass_eq` — closure under two-step composition.
* `SoundRewritePipeline`, `SoundRewritePipeline.compose`, `soundRewritePipeline_totalMass_eq` —
  arbitrary-length heterogeneous pass pipelines preserve `Set.univ` identically.
* `soundRewrite_logEvidence_ennreal_eq` / `soundRewrite_logEvidence_real_eq` /
  `soundRewritePipeline_logEvidence_ennreal_eq` / `soundRewritePipeline_logEvidence_real_eq` —
  exact `log Z` preservation (with `*_ennreal_eq` distinguishing `0`, `1`, and `⊤`).
* `soundRewrite_density_lintegral_eq` / `soundRewrite_density_integral_eq` /
  `soundRewrite_densitySpec_totalMass_eq` — exact preservation for `exp(logp)` densities and
  `DensitySpec` denotations.
* `soundRewrite_preserves_admitted_exact_normalization` /
  `soundRewritePipeline_preserves_admitted_exact_normalization` — `AdmittedExactNormalization`
  (`NormalizationProvenance::Exact`, total mass `1`) is preserved across any `SoundRewrite`
  pipeline.
* `residualComposition_totalMass_eq` — exact total-mass preservation for sequential residual
  elimination (`residualComposition_sound`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NumenomicsPPL

universe u

/-! ## Single-pass and two-pass total-mass preservation -/

/-- Any certified `SoundRewrite μ ν K` (where `ν.bind K = μ` with Markov kernel `K`) preserves
total measure / normalizing constant identically: `ν Set.univ = μ Set.univ`. -/
theorem soundRewrite_totalMass_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : Kernel Y X} (r : SoundRewrite μ ν K) :
    ν Set.univ = μ Set.univ :=
  r.preserves_univ

/-- Sequential composition of two certified `SoundRewrite` passes preserves total measure /
normalizing constant identically. -/
theorem soundRewrite_comp_totalMass_eq {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {K₁ : Kernel Y X} {K₂ : Kernel Z Y}
    (r₁ : SoundRewrite μ ν K₁) (r₂ : SoundRewrite ν ξ K₂) :
    ξ Set.univ = μ Set.univ :=
  (r₁.comp r₂).preserves_univ

/-- Exact log-evidence preservation in `EReal` (`ENNReal.log`) for any `SoundRewrite`,
distinguishing `0` (`⊥`), `1` (`0`), and `⊤` (`⊤`). -/
theorem soundRewrite_logEvidence_ennreal_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : Kernel Y X} (r : SoundRewrite μ ν K) :
    ENNReal.log (ν Set.univ) = ENNReal.log (μ Set.univ) :=
  congrArg ENNReal.log (soundRewrite_totalMass_eq r)

/-- Exact real-valued `log Z` preservation for any `SoundRewrite`.
Note: `Real.log (Z.toReal)` is meaningful only when `0 < Z < ⊤`, since
`Real.log 0 = Real.log (⊤ : ℝ≥0∞).toReal = 0`; use `soundRewrite_totalMass_eq` or
`soundRewrite_logEvidence_ennreal_eq` to distinguish `0`, `1`, and `⊤`. -/
theorem soundRewrite_logEvidence_real_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {K : Kernel Y X} (r : SoundRewrite μ ν K) :
    Real.log (ν Set.univ).toReal = Real.log (μ Set.univ).toReal :=
  congrArg (fun m : ℝ≥0∞ => Real.log m.toReal) (soundRewrite_totalMass_eq r)

/-! ## Arbitrary-length certified compiler pass pipelines -/

/-- A finite sequential pipeline composed exclusively of certified `SoundRewrite` passes
transforming an initial measure `μ` on `X` to a reduced measure `ν` on `Y`. -/
inductive SoundRewritePipeline :
    {X Y : Type u} → [MeasurableSpace X] → [MeasurableSpace Y] →
    Measure X → Measure Y → Type (u + 1)
  | nil {X : Type u} [MeasurableSpace X] (μ : Measure X) :
      SoundRewritePipeline μ μ
  | cons {X Y Z : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      {μ : Measure X} {ν : Measure Y} {ξ : Measure Z} {K : Kernel Y X}
      (step : SoundRewrite μ ν K)
      (rest : SoundRewritePipeline ν ξ) :
      SoundRewritePipeline μ ξ

/-- Collapse any finite `SoundRewritePipeline` into a single certified reconstruction kernel `K`
with `SoundRewrite μ ν K`. -/
def SoundRewritePipeline.compose {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (p : SoundRewritePipeline μ ν) :
    { K : Kernel Y X // SoundRewrite μ ν K } := by
  induction p with
  | nil μ => exact ⟨Kernel.id, SoundRewrite.refl μ⟩
  | @cons _ _ _ _ _ _ _ _ _ K step _ ih => exact ⟨K ∘ₖ ih.1, step.comp ih.2⟩

/-- Any finite pipeline composed exclusively of certified `SoundRewrite` passes preserves
total measure / normalizing constant identically: `ν Set.univ = μ Set.univ`. -/
theorem soundRewritePipeline_totalMass_eq {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (p : SoundRewritePipeline μ ν) :
    ν Set.univ = μ Set.univ := by
  obtain ⟨_, hr⟩ := p.compose
  exact soundRewrite_totalMass_eq hr

/-- Any finite `SoundRewritePipeline` preserves log-evidence in `EReal` (`ENNReal.log`),
cleanly distinguishing `0` (`⊥`), `1` (`0`), and `⊤` (`⊤`). -/
theorem soundRewritePipeline_logEvidence_ennreal_eq {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (p : SoundRewritePipeline μ ν) :
    ENNReal.log (ν Set.univ) = ENNReal.log (μ Set.univ) :=
  congrArg ENNReal.log (soundRewritePipeline_totalMass_eq p)

/-- Any finite `SoundRewritePipeline` preserves `Real.log Z` identically.
Note: `Real.log (Z.toReal)` is meaningful only when `0 < Z < ⊤`, since
`Real.log 0 = Real.log (⊤ : ℝ≥0∞).toReal = 0`; use `soundRewritePipeline_totalMass_eq` or
`soundRewritePipeline_logEvidence_ennreal_eq` to distinguish `0`, `1`, and `⊤`. -/
theorem soundRewritePipeline_logEvidence_real_eq {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (p : SoundRewritePipeline μ ν) :
    Real.log (ν Set.univ).toReal = Real.log (μ Set.univ).toReal :=
  congrArg (fun m : ℝ≥0∞ => Real.log m.toReal) (soundRewritePipeline_totalMass_eq p)

/-! ## Density and `DensitySpec` integral preservation -/

/-- Lebesgue (`∫⁻`) density form of normalizing-constant preservation: if `r` is a
`SoundRewrite` from `baseX.withDensity (exp ∘ logp_orig)` to
`baseY.withDensity (exp ∘ logp_reduced)`, then the two unnormalized density integrals agree
identically. -/
theorem soundRewrite_density_lintegral_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (baseX : Measure X) (baseY : Measure Y)
    (logp_orig : X → ℝ) (logp_reduced : Y → ℝ)
    {K : Kernel Y X}
    (r : SoundRewrite
      (baseX.withDensity fun x => ENNReal.ofReal (Real.exp (logp_orig x)))
      (baseY.withDensity fun y => ENNReal.ofReal (Real.exp (logp_reduced y))) K) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (logp_reduced y)) ∂baseY) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (logp_orig x)) ∂baseX := by
  have hmass := soundRewrite_totalMass_eq r
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_univ] at hmass
  exact hmass

/-- Bochner (`∫`) density form of normalizing-constant preservation: when the original density
`exp(logp_orig)` is integrable with respect to `baseX` and `logp_reduced` is measurable, then
`exp(logp_reduced)` is automatically integrable with respect to `baseY`, the two real integrals
are equal, and their logarithms `Real.log (∫ exp(logp_reduced))` and
`Real.log (∫ exp(logp_orig))` agree identically. -/
theorem soundRewrite_density_integral_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (baseX : Measure X) (baseY : Measure Y)
    (logp_orig : X → ℝ) (logp_reduced : Y → ℝ)
    (hmeas_red : Measurable logp_reduced)
    (hint_orig : Integrable (fun x => Real.exp (logp_orig x)) baseX)
    {K : Kernel Y X}
    (r : SoundRewrite
      (baseX.withDensity fun x => ENNReal.ofReal (Real.exp (logp_orig x)))
      (baseY.withDensity fun y => ENNReal.ofReal (Real.exp (logp_reduced y))) K) :
    Integrable (fun y => Real.exp (logp_reduced y)) baseY ∧
    (∫ y, Real.exp (logp_reduced y) ∂baseY) = (∫ x, Real.exp (logp_orig x) ∂baseX) ∧
    Real.log (∫ y, Real.exp (logp_reduced y) ∂baseY) =
      Real.log (∫ x, Real.exp (logp_orig x) ∂baseX) := by
  have hlint := soundRewrite_density_lintegral_eq baseX baseY logp_orig logp_reduced r
  have hfin_orig : (∫⁻ x, ENNReal.ofReal (Real.exp (logp_orig x)) ∂baseX) < ∞ := by
    have hlt := hint_orig.hasFiniteIntegral
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hlt
  have hint_red : Integrable (fun y => Real.exp (logp_reduced y)) baseY := by
    refine ⟨(Real.continuous_exp.measurable.comp hmeas_red).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    rwa [hlint]
  have h_eq : (∫ y, Real.exp (logp_reduced y) ∂baseY) = (∫ x, Real.exp (logp_orig x) ∂baseX) := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => (Real.exp_pos (logp_reduced y)).le)
      hint_red.aestronglyMeasurable
    have h2 := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (Real.exp_pos (logp_orig x)).le)
      hint_orig.aestronglyMeasurable
    rw [h1, h2, hlint]
  exact ⟨hint_red, h_eq, congrArg Real.log h_eq⟩

/-- `DensitySpec` form of normalizing-constant preservation under a `SoundRewrite`. -/
theorem soundRewrite_densitySpec_totalMass_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (spec_orig : DensitySpec X) (spec_reduced : DensitySpec Y)
    {K : Kernel Y X} (r : SoundRewrite spec_orig.denote spec_reduced.denote K) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (spec_reduced.totalLogDensity y)) ∂spec_reduced.base) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (spec_orig.totalLogDensity x)) ∂spec_orig.base :=
  soundRewrite_density_lintegral_eq spec_orig.base spec_reduced.base
    spec_orig.totalLogDensity spec_reduced.totalLogDensity r

/-! ## Preservation of `NormalizationProvenance::Exact` and residual composition -/

/-- If a prior model satisfies `AdmittedExactNormalization` (`NormalizationProvenance::Exact`,
total mass `1`), then any certified `SoundRewrite` preserves exact normalization `ν Set.univ = 1`. -/
theorem soundRewrite_preserves_admitted_exact_normalization {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    {ν : Measure Y} {K : Kernel Y (Fin n → ℝ)}
    (r : SoundRewrite M.factorProductMeasure ν K) :
    ν Set.univ = 1 := by
  rw [soundRewrite_totalMass_eq r, exact_normalization_of_admitted_model M hadmit]

/-- Any finite `SoundRewritePipeline` applied to an `AdmittedExactNormalization` model preserves
exact normalization (`ν Set.univ = 1`), justifying `NormalizationProvenance::Exact` across
arbitrary compositions of certified compiler passes. -/
theorem soundRewritePipeline_preserves_admitted_exact_normalization {n : ℕ}
    {Y : Type} [MeasurableSpace Y]
    (M : PriorModel n) (hadmit : AdmittedExactNormalization M)
    {ν : Measure Y} (p : SoundRewritePipeline M.factorProductMeasure ν) :
    ν Set.univ = 1 := by
  rw [soundRewritePipeline_totalMass_eq p, exact_normalization_of_admitted_model M hadmit]

/-- Sequential residual elimination (`residualComposition_sound`) preserves total measure
identically from the full joint measure `μ` on `(Θ × U) × V` to the reduced measure `ν₂`
on `Θ`. -/
theorem residualComposition_totalMass_eq {Θ U V : Type*}
    [MeasurableSpace Θ] [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure ((Θ × U) × V)}
    {ν₁ : Measure (Θ × U)} {K₁ : Kernel (Θ × U) ((Θ × U) × V)}
    {ν₂ : Measure Θ} {K₂ : Kernel Θ (Θ × U)}
    (first : SoundRewrite μ ν₁ K₁)
    (second : SoundRewrite ν₁ ν₂ K₂) :
    ν₂ Set.univ = μ Set.univ :=
  soundRewrite_comp_totalMass_eq first second

end NumenomicsPPL
