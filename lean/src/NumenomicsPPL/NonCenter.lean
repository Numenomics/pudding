import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.LogQuad
import NumenomicsPPL.SoundRewrite

/-!
# Gaussian non-centering and grouped observation factors

* `grouped_observation_sum` — partition observations by their shared predictor for the
  Bernoulli, Poisson and normal likelihood identities.
* `nonCenter_logDensity_jacobian` — exact 1D log-density cancellation under `θ = μ + σ * z`
  with Jacobian term `+ log σ` (`σ > 0`).
* `nonCenter_pushforward_normal` — pushing forward `N(0, 1)` along `z ↦ μ + σ * z` yields
  `N(μ, σ²)`.
* `nonCenter_pushforward_normal_plate` — product plate version on `Fin G → ℝ`.
* `nonCenter_sound_1d` / `nonCenter_plate_sound` — `SoundRewrite` witnesses for 1D and
  independent plate Gaussian non-centering.
* `nonCenter_sound` — full hierarchical `SoundRewrite` on `Θ × (Fin G → ℝ)` for any parent
  measure `μΘ`, measurable `(μ, σ)`, and arbitrary measurable (possibly non-conjugate)
  likelihood density `lik : Θ × (Fin G → ℝ) → ℝ≥0∞`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NumenomicsPPL

/-! ## Grouped observation factors -/

/-- Partition a sum by group membership, including groups with no observations.
The observation type can carry additional data such as a log-factorial. -/
theorem grouped_observation_sum {N G : ℕ} {Y : Type*} (g : Fin N → Fin G)
    (y : Fin N → Y) (f : Fin G → Y → ℝ) :
    ∑ i, f (g i) (y i) =
      ∑ j, ∑ i ∈ Finset.univ.filter (fun i => g i = j), f j (y i) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin G)))]
  simp

/-- A Bernoulli group shares a single logit and log-normalizer. -/
theorem grouped_bernoulli_logit_sum (n : ℕ) (y : Fin n → ℝ) (η : ℝ) :
    ∑ i, (y i * η - Real.log (1 + Real.exp η)) =
      (∑ i, y i) * η - (n : ℝ) * Real.log (1 + Real.exp η) := by
  simp [Finset.sum_sub_distrib, Finset.sum_mul]

/-- A Poisson group retains the sum of its observation-specific log-factorials. -/
theorem grouped_poisson_log_sum (n : ℕ) (y logFact : Fin n → ℝ) (η : ℝ) :
    ∑ i, (y i * η - Real.exp η - logFact i) =
      (∑ i, y i) * η - (n : ℝ) * Real.exp η - ∑ i, logFact i := by
  simp [Finset.sum_sub_distrib, Finset.sum_mul]

/-- A normal group needs only the count, mean and centered sum of squares. -/
theorem grouped_normal_centered_sum (n : ℕ) (hn : 1 ≤ n) (y : Fin n → ℝ)
    (η σ : ℝ) (hσ : 0 < σ) :
    let ybar := (∑ i, y i) / (n : ℝ)
    let SS := ∑ i, (y i - ybar) ^ 2
    ∑ i, (-(y i - η) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) =
      -(SS + (n : ℝ) * (ybar - η) ^ 2) / (2 * σ ^ 2) - (n : ℝ) * Real.log σ -
        (n : ℝ) / 2 * Real.log (2 * Real.pi) := by
  intro ybar SS
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hm : ∑ i, y i = (n : ℝ) * ybar := (mul_div_cancel₀ _ hn').symm
  have hSS : ∑ i, (y i) ^ 2 = SS + (n : ℝ) * ybar ^ 2 := by
    simpa [SS] using weighted_scatter_shift (fun _ => 1) y ybar 0 (by simpa using hm)
  rw [sufficient_stats_normal_sum n y η σ hσ]
  simp only [LogQuad.eval, hm, hSS]
  ring

/-! ## Log-density Jacobian identity -/

/-- Under the affine diffeomorphism `θ = μ + σ * z` with `σ > 0`, adding the log-Jacobian
`log σ` cancels the centered Gaussian scale normalizer `-log σ`, yielding the standard normal
log-density `N(0, 1)`. -/
theorem nonCenter_logDensity_jacobian (μ σ z : ℝ) (hσ : 0 < σ) :
    (-((μ + σ * z - μ) ^ 2) / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)) +
        Real.log σ =
      -(z ^ 2) / 2 - (1 / 2) * Real.log (2 * Real.pi) := by
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Pushforward measure identities -/

/-- Pushing forward the standard Gaussian `N(0, 1)` along `z ↦ μ + σ * z` equals `N(μ, σ²)`. -/
theorem nonCenter_pushforward_normal (μ σ : ℝ) (hσ : 0 < σ) :
    (gaussianReal 0 1).map (fun z => μ + σ * z) =
      gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let _ := hσ
  have hcomp :
      (fun z : ℝ => μ + σ * z) = (fun x : ℝ => μ + x) ∘ (fun z : ℝ => σ * z) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul σ),
    gaussianReal_map_const_mul σ, gaussianReal_map_const_add μ]
  simp only [mul_zero, zero_add, mul_one]
  congr 1

/-- Plate version: pushing forward `G` independent `N(0, 1)` coordinates along
`z g ↦ μ g + σ g * z g` (`∀ g, 0 < σ g`) equals the product of `N(μ g, (σ g)²)`. -/
theorem nonCenter_pushforward_normal_plate (G : ℕ) (μ σ : Fin G → ℝ)
    (hσ : ∀ g, 0 < σ g) :
    (Measure.pi fun _ : Fin G => gaussianReal 0 1).map (fun z g => μ g + σ g * z g) =
      Measure.pi (fun g => gaussianReal (μ g) ⟨(σ g) ^ 2, sq_nonneg (σ g)⟩) := by
  have hf : ∀ g : Fin G, AEMeasurable (fun z : ℝ => μ g + σ g * z) (gaussianReal 0 1) :=
    fun g => ((measurable_const_add (μ g)).comp (measurable_const_mul (σ g))).aemeasurable
  have : ∀ g : Fin G,
      SigmaFinite ((gaussianReal 0 1).map (fun z : ℝ => μ g + σ g * z)) := fun g =>
    have : IsFiniteMeasure ((gaussianReal 0 1).map (fun z : ℝ => μ g + σ g * z)) :=
      Measure.isFiniteMeasure_map (gaussianReal 0 1) _
    inferInstance
  rw [Measure.pi_map_pi hf]
  congr 1
  funext g
  exact nonCenter_pushforward_normal (μ g) (σ g) (hσ g)

/-! ## Soundness of Gaussian non-centering -/

/-- `SoundRewrite` witnessing 1D Gaussian non-centering (`z ↦ μ + σ * z`, `σ > 0`). -/
theorem nonCenter_sound_1d (μ σ : ℝ) (hσ : 0 < σ) :
    SoundRewrite (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal 0 1)
      (Kernel.deterministic (fun z => μ + σ * z)
        ((measurable_const_add μ).comp (measurable_const_mul σ))) :=
  SoundRewrite.ofDeterministic
    (fun z => μ + σ * z)
    ((measurable_const_add μ).comp (measurable_const_mul σ))
    (nonCenter_pushforward_normal μ σ hσ)

/-- Measurability of the plate affine non-centering map `z ↦ fun g => μ g + σ g * z g`. -/
lemma measurable_nonCenterPlateMap (G : ℕ) (μ σ : Fin G → ℝ) :
    Measurable (fun (z : Fin G → ℝ) (g : Fin G) => μ g + σ g * z g) :=
  measurable_pi_iff.mpr fun g =>
    ((measurable_const_add (μ g)).comp (measurable_const_mul (σ g))).comp
      (measurable_pi_apply g)

/-- `SoundRewrite` witnessing plate Gaussian non-centering on `Fin G → ℝ`. -/
theorem nonCenter_plate_sound (G : ℕ) (μ σ : Fin G → ℝ) (hσ : ∀ g, 0 < σ g) :
    SoundRewrite
      (Measure.pi fun g => gaussianReal (μ g) ⟨(σ g) ^ 2, sq_nonneg (σ g)⟩)
      (Measure.pi fun _ : Fin G => gaussianReal 0 1)
      (Kernel.deterministic (fun z g => μ g + σ g * z g)
        (measurable_nonCenterPlateMap G μ σ)) := by
  refine SoundRewrite.ofDeterministic (X := Fin G → ℝ) (Y := Fin G → ℝ)
    (μ := Measure.pi fun g => gaussianReal (μ g) ⟨(σ g) ^ 2, sq_nonneg (σ g)⟩)
    (ν := Measure.pi fun _ : Fin G => gaussianReal 0 1)
    (fun z g => μ g + σ g * z g)
    (measurable_nonCenterPlateMap G μ σ)
    (nonCenter_pushforward_normal_plate G μ σ hσ)

/-- Nonnegative variance `σ^2` as an `ℝ≥0` is measurable whenever `σ` is measurable. -/
private lemma measurable_sq_nnreal {Θ : Type*} [MeasurableSpace Θ] {σ : Θ → ℝ}
    (hσ : Measurable σ) : Measurable (fun θ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0)) := by
  have heq : (fun θ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0)) =
      fun θ => Real.toNNReal ((σ θ) ^ 2) := by
    funext θ
    ext
    exact (Real.coe_toNNReal _ (sq_nonneg (σ θ))).symm
  rw [heq]
  exact measurable_real_toNNReal.comp (hσ.pow_const 2)

/-- Measurability of the hierarchical non-centering map `(p, z) ↦ (p, fun g => μ p + σ p * z g)`. -/
lemma measurable_nonCenterMap {Θ : Type*} [MeasurableSpace Θ] (G : ℕ) (μ σ : Θ → ℝ)
    (hμ : Measurable μ) (hσ : Measurable σ) :
    Measurable (fun p : Θ × (Fin G → ℝ) => (p.1, fun g => μ p.1 + σ p.1 * p.2 g)) :=
  measurable_fst.prodMk
    (measurable_pi_iff.mpr fun g =>
      (hμ.comp measurable_fst).add
        ((hσ.comp measurable_fst).mul ((measurable_pi_apply g).comp measurable_snd)))

/-- Soundness of hierarchical non-centering.

For any parent space `Θ` with `SFinite` measure `μΘ`, measurable location and strictly positive
scale functions `μ σ : Θ → ℝ`, and ANY measurable likelihood density
`lik : Θ × (Fin G → ℝ) → ℝ≥0∞` (including non-conjugate hierarchical GLMs such as
`bernoulli_logit` or `poisson_log`), replacing the centered hierarchical block
`θ[g] ~ N(μ, σ²)` with `z[g] ~ N(0, 1)` and deterministic reconstruction
`(p, z) ↦ (p, fun g => μ p + σ p * z g)` is a `SoundRewrite`. -/
theorem nonCenter_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ) [SFinite μΘ]
    (G : ℕ) (μ σ : Θ → ℝ) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσpos : ∀ θ, 0 < σ θ)
    (lik : Θ × (Fin G → ℝ) → ℝ≥0∞) (hlik : Measurable lik) :
    SoundRewrite
      ((μΘ ⊗ₘ gaussBlockKernel G
        (fun _ θ => μ θ)
        (fun _ θ => (⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩ : ℝ≥0))
        (fun _ => hμ)
        (fun _ => measurable_sq_nnreal hσ)).withDensity lik)
      ((μΘ.prod (Measure.pi fun _ : Fin G => gaussianReal 0 1)).withDensity
        (fun p => lik (p.1, fun g => μ p.1 + σ p.1 * p.2 g)))
      (Kernel.deterministic
        (fun p : Θ × (Fin G → ℝ) => (p.1, fun g => μ p.1 + σ p.1 * p.2 g))
        (measurable_nonCenterMap G μ σ hμ hσ)) := by
  let v : Θ → ℝ≥0 := fun θ => ⟨(σ θ) ^ 2, sq_nonneg (σ θ)⟩
  have hv : Measurable v := measurable_sq_nnreal hσ
  let kCentered := gaussBlockKernel G (fun _ => μ) (fun _ => v) (fun _ => hμ) (fun _ => hv)
  let f : Θ × (Fin G → ℝ) → Θ × (Fin G → ℝ) :=
    fun p => (p.1, fun g => μ p.1 + σ p.1 * p.2 g)
  have hf : Measurable f := measurable_nonCenterMap G μ σ hμ hσ
  let ν₀ : Measure (Fin G → ℝ) := Measure.pi fun _ : Fin G => gaussianReal 0 1
  have hmap_prior : (μΘ.prod ν₀).map f = μΘ ⊗ₘ kCentered := by
    ext s hs
    have hind : Measurable ((f ⁻¹' s).indicator (1 : Θ × (Fin G → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator (hf hs)
    rw [Measure.map_apply hf hs,
      ← lintegral_indicator_one (hf hs),
      MeasureTheory.lintegral_prod _ hind.aemeasurable,
      Measure.compProd_apply hs]
    refine lintegral_congr fun θ => ?_
    rw [gaussBlockKernel_apply]
    let gθ : (Fin G → ℝ) → (Fin G → ℝ) := fun z g => μ θ + σ θ * z g
    have hgθ : Measurable gθ :=
      measurable_pi_iff.mpr fun g =>
        ((measurable_const_add (μ θ)).comp (measurable_const_mul (σ θ))).comp
          (measurable_pi_apply g)
    have hpre : MeasurableSet (Prod.mk θ ⁻¹' s) := measurable_prodMk_left hs
    rw [← nonCenter_pushforward_normal_plate G (fun _ => μ θ) (fun _ => σ θ)
        (fun _ => hσpos θ),
      Measure.map_apply hgθ hpre,
      ← lintegral_indicator_one (hgθ hpre)]
    refine lintegral_congr fun z => ?_
    by_cases hz : (θ, gθ z) ∈ s <;> simp [f, gθ, hz]
  refine SoundRewrite.ofDeterministic f hf ?_
  ext s hs
  rw [Measure.map_apply hf hs,
    withDensity_apply _ (hf hs),
    ← lintegral_indicator (hf hs),
    withDensity_apply _ hs,
    ← lintegral_indicator hs,
    ← hmap_prior,
    lintegral_map (hlik.indicator hs) hf]
  refine lintegral_congr fun p => ?_
  by_cases hp : f p ∈ s <;> simp [hp, f]

end NumenomicsPPL
