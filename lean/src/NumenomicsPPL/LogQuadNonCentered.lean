import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.LogQuad
import NumenomicsPPL.LogQuadMv
import NumenomicsPPL.NonCenter
import NumenomicsPPL.SoundRewrite

/-!
# Non-Centered `LogQuad` Gaussian Elimination (1D and Multivariate `BlockDiag(k)`)

Formalizes exact Pass 4 marginalization and conditional reconstruction for hierarchical Gaussian
models written directly in non-centered coordinates (`z[g] ~ N(0, 1)` or `z[g] ~ N(0, I_K)` with
affine predictor `μ + τ * z[g]` or `X[i] ⬝ᵥ (μ + L₀ *ᵥ z[g])`).

Integrating directly in standardized `z`-space avoids any division by `τ` or inversion of `L₀`:
the posterior precision `1 + τ² W` (1D) or `I_K + L₀ᵀ A L₀` (multivariate) is strictly positive
definite for every real scale `τ ∈ ℝ` or scale matrix `L₀ ∈ ℝ^{K×K}`, including the funnel neck
`τ = 0` or rank-deficient `L₀`.

* `nonCentered_normal_logQuad_eq` — exact 1D pointwise quadratic form in `z`-space.
* `nonCentered_precision_pos` — `1 ≤ P_z` and `0 < P_z` for all `τ ∈ ℝ`.
* `nonCentered_marginalLogZ_centered_eq` — exact agreement with the centered sufficient-statistics
  marginal log-density for all `τ ∈ ℝ` (no Jacobian shift).
* `nonCentered_marginalLogZ_eq_centered` — exact equality with centered `LogQuad` marginal when
  `τ > 0`.
* `nonCentered_conditional_mean_eq`, `nonCentered_conditional_var_eq`,
  `nonCentered_conditional_pushforward_eq` — exact conditional posterior of `z | y` and its
  pushforward `α = μ + τ * z` matching the centered conditional posterior (and `δ_μ` at `τ = 0`).
* `logQuad_nonCentered_blockDiag_sound` — `SoundRewrite` eliminating an independent 1D plate of
  non-centered standard-normal latents `Fin G → ℝ` coupled to `N` heteroscedastic observations via
  `grp : Fin N → Fin G`.
* `nonCentered_mv_logQuad_eq` — exact `K`-dimensional pointwise quadratic form in `z`-space.
* `nonCentered_mv_prec_symm`, `nonCentered_mv_prec_posDef` — symmetry and `‖v‖² ≤ vᵀ P_z v` for
  arbitrary `L₀ ∈ ℝ^{K×K}`.
* `nonCentered_mv_residual_marginal` — cancellation-free residual form matching the augmented QR
  factorization `Uᵀ U = I_K + Bᵀ B`, `‖r - B m‖² + ‖m‖²`.
* `nonCentered_mv_conditional_mean_equiv`, `nonCentered_mv_conditional_cov_equiv` — exact
  pushforward equivalence `m_β = μ + L₀ m_z` and `L₀ P_z⁻¹ L₀ᵀ = (P₀ + A)⁻¹` when `L₀` is
  invertible.
* `logQuad_nonCentered_blockDiag_mv_sound` — `SoundRewrite` eliminating an independent plate of
  `K`-dimensional non-centered standard-normal blocks `Fin G → Fin K → ℝ` (covering e.g.
  non-centered varying-intercept/varying-slope models with `K` coupled latent blocks).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators

namespace NumenomicsPPL

/-! ## Part 1: 1D Non-Centered Gaussian Elimination -/

/-- Exact 1D `LogQuad` in standardized coordinates `z ~ N(0, 1)` for `n` heteroscedastic Gaussian
observations `y_i ~ N(μ + τ * z, s_i)`. Holds for every `τ : ℝ` without dividing by `τ`. -/
def nonCenteredNormalLogQuad {n : ℕ} (y s : Fin n → ℝ) (μ τ : ℝ) : LogQuad :=
  ⟨1 + τ ^ 2 * ∑ i, 1 / (s i) ^ 2,
   τ * ∑ i, 1 / (s i) ^ 2 * (y i - μ),
   -(1 / 2) * (∑ i, 1 / (s i) ^ 2 * (y i - μ) ^ 2) - ∑ i, Real.log (s i) -
     ((n : ℝ) + 1) / 2 * Real.log (2 * Real.pi)⟩

/-- Pointwise identity: the standard normal prior on `z` plus `n` heteroscedastic Gaussian
likelihood terms with affine mean `μ + τ * z` equals `(nonCenteredNormalLogQuad y s μ τ).eval z`
for all `μ, τ, z : ℝ`. -/
theorem nonCentered_normal_logQuad_eq (n : ℕ) (y s : Fin n → ℝ) (μ τ z : ℝ)
    (hs : ∀ i, 0 < s i) :
    (-(z ^ 2) / 2 - (1 / 2) * Real.log (2 * Real.pi)) +
      ∑ i : Fin n, (-(y i - (μ + τ * z)) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
      (nonCenteredNormalLogQuad y s μ τ).eval z := by
  have hterm : ∀ i : Fin n,
      -(y i - (μ + τ * z)) ^ 2 / (2 * (s i) ^ 2) =
        -(1 / 2) * (τ ^ 2 * (1 / (s i) ^ 2)) * z ^ 2 +
          (τ * (1 / (s i) ^ 2 * (y i - μ))) * z -
          (1 / 2) * (1 / (s i) ^ 2 * (y i - μ) ^ 2) := by
    intro i
    have hsi : s i ≠ 0 := (hs i).ne'
    field_simp
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    LogQuad.eval, nonCenteredNormalLogQuad]
  ring

/-- Posterior precision in `z`-space is always at least `1` (strictly positive for every `τ : ℝ`,
including `τ = 0` and negative `τ`). -/
theorem nonCentered_precision_ge_one (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ)
    (hs : ∀ i, 0 < s i) :
    1 ≤ (nonCenteredNormalLogQuad y s μ τ).P := by
  unfold nonCenteredNormalLogQuad
  have hW : 0 ≤ ∑ i : Fin n, 1 / (s i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hs i; positivity
  have hmul : 0 ≤ τ ^ 2 * ∑ i : Fin n, 1 / (s i) ^ 2 := mul_nonneg (sq_nonneg τ) hW
  linarith

theorem nonCentered_precision_pos (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ)
    (hs : ∀ i, 0 < s i) :
    0 < (nonCenteredNormalLogQuad y s μ τ).P := by
  linarith [nonCentered_precision_ge_one n y s μ τ hs]

/-- Exact marginal log-normalizer of `nonCenteredNormalLogQuad` in centered sufficient-statistics
form. Valid for every `τ : ℝ`, with zero division by `τ` and zero Jacobian offset. -/
theorem nonCentered_marginalLogZ_centered_eq (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ)
    (hs : ∀ i, 0 < s i) :
    let w := fun i => 1 / (s i) ^ 2
    let W := ∑ i, w i
    let ybar := (∑ i, w i * y i) / W
    let S := ∑ i, w i * (y i - ybar) ^ 2
    let D := ∑ i, Real.log (s i)
    (nonCenteredNormalLogQuad y s μ τ).marginalLogZ =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - D - (1 / 2) * Real.log (1 + τ ^ 2 * W) -
        (1 / 2) * (S + W * (ybar - μ) ^ 2 / (1 + τ ^ 2 * W)) := by
  intro w W ybar S D
  have hw : ∀ i, 0 < w i := fun i => one_div_pos.mpr (pow_pos (hs i) 2)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => (hw i).le
  have hpos : 0 < 1 + τ ^ 2 * W := by nlinarith [sq_nonneg τ]
  have hm : ∑ i, w i * y i = W * ybar := weighted_mean_moment w y hw
  have hlin : ∑ i, w i * (y i - μ) = W * (ybar - μ) := by
    have h1 : ∀ i, w i * (y i - μ) = w i * y i - w i * μ := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    ring
  have hS : ∑ i, w i * (y i - μ) ^ 2 = S + W * (ybar - μ) ^ 2 := by
    have hshift := weighted_scatter_shift w y ybar μ hm
    simpa only [S, W] using hshift
  unfold LogQuad.marginalLogZ nonCenteredNormalLogQuad
  dsimp only
  change (τ * ∑ i, w i * (y i - μ)) ^ 2 / (2 * (1 + τ ^ 2 * W)) +
      (1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (1 + τ ^ 2 * W) +
      (-(1 / 2) * (∑ i, w i * (y i - μ) ^ 2) - D - ((n : ℝ) + 1) / 2 * Real.log (2 * Real.pi)) = _
  rw [hlin, hS]
  have hne : 1 + τ ^ 2 * W ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- Exact marginal equivalence: for any `τ > 0`, integrating out `z ~ N(0, 1)` in non-centered
coordinates produces the exact same marginal log-density as integrating out `α ~ N(μ, τ)` in
centered coordinates. -/
theorem nonCentered_marginalLogZ_eq_centered (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ)
    (hs : ∀ i, 0 < s i) (hτ : 0 < τ) :
    (nonCenteredNormalLogQuad y s μ τ).marginalLogZ =
      ((normal_logQuad μ τ).combine (weightedNormalLogQuad y s)).marginalLogZ := by
  rw [nonCentered_marginalLogZ_centered_eq n y s μ τ hs,
    sufficient_stats_normal_weighted_centered n y s μ τ hs hτ]

/-- Closed-form conditional posterior mean of `z | y` in centered sufficient statistics. -/
theorem nonCentered_conditional_mean_eq (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ)
    (hs : ∀ i, 0 < s i) :
    let w := fun i => 1 / (s i) ^ 2
    let W := ∑ i, w i
    let ybar := (∑ i, w i * y i) / W
    (nonCenteredNormalLogQuad y s μ τ).b / (nonCenteredNormalLogQuad y s μ τ).P =
      τ * W * (ybar - μ) / (1 + τ ^ 2 * W) := by
  intro w W ybar
  have hw : ∀ i, 0 < w i := fun i => one_div_pos.mpr (pow_pos (hs i) 2)
  have hm : ∑ i, w i * y i = W * ybar := weighted_mean_moment w y hw
  have hlin : ∑ i, w i * (y i - μ) = W * (ybar - μ) := by
    have h1 : ∀ i, w i * (y i - μ) = w i * y i - w i * μ := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    ring
  unfold nonCenteredNormalLogQuad
  change τ * (∑ i, w i * (y i - μ)) / (1 + τ ^ 2 * W) = _
  rw [hlin]
  ring

/-- Closed-form conditional posterior variance of `z | y`. -/
theorem nonCentered_conditional_var_eq (n : ℕ) (y s : Fin n → ℝ) (μ τ : ℝ) :
    let W := ∑ i, 1 / (s i) ^ 2
    1 / (nonCenteredNormalLogQuad y s μ τ).P = 1 / (1 + τ ^ 2 * W) := by
  rfl

/-- Exact conditional pushforward equivalence: pushing the non-centered conditional posterior
`z | y ~ N(τ W (ybar - μ) / (1 + τ² W), 1 / (1 + τ² W))` forward along `z ↦ μ + τ * z` yields
`N(μ + (τ² W / (1 + τ² W)) * (ybar - μ), τ² / (1 + τ² W))`, matching the centered conditional
posterior of `α | y` for all `τ : ℝ` (and collapsing to `δ_μ` at `τ = 0`). -/
theorem nonCentered_conditional_pushforward_eq (μ τ W ybar : ℝ) (hW : 0 ≤ W) :
    have hpos : 0 < 1 + τ ^ 2 * W := by nlinarith [sq_nonneg τ]
    (gaussianReal (τ * W * (ybar - μ) / (1 + τ ^ 2 * W))
        ⟨1 / (1 + τ ^ 2 * W), by positivity⟩).map (fun z => μ + τ * z) =
      gaussianReal (μ + (τ ^ 2 * W / (1 + τ ^ 2 * W)) * (ybar - μ))
        ⟨τ ^ 2 / (1 + τ ^ 2 * W), by positivity⟩ := by
  intro hpos
  have hcomp :
      (fun z : ℝ => μ + τ * z) = (fun x : ℝ => μ + x) ∘ (fun z : ℝ => τ * z) := rfl
  let m₁ : ℝ := τ * W * (ybar - μ) / (1 + τ ^ 2 * W)
  let v₁ : ℝ≥0 := ⟨1 / (1 + τ ^ 2 * W), by positivity⟩
  change (gaussianReal m₁ v₁).map (fun z => μ + τ * z) = _
  rw [hcomp, ← Measure.map_map (measurable_const_add μ) (measurable_const_mul τ)]
  rw [gaussianReal_map_const_mul (μ := m₁) (v := v₁) τ, gaussianReal_map_const_add μ]
  congr 1
  · dsimp only [m₁]
    field_simp [hpos.ne']
    ring
  · ext
    change τ ^ 2 * (1 / (1 + τ ^ 2 * W)) = τ ^ 2 / (1 + τ ^ 2 * W)
    ring

/-- Per-group 1D non-centered `LogQuad` over the subset of observations `i` assigned to group `g`
by `grp : Fin N → Fin G`. -/
def nonCenteredGroupLogQuad {N G : ℕ} (grp : Fin N → Fin G)
    (y s : Fin N → ℝ) (μ τ : ℝ) (g : Fin G) : LogQuad :=
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  ⟨1 + τ ^ 2 * ∑ i ∈ I, 1 / (s i) ^ 2,
   τ * ∑ i ∈ I, 1 / (s i) ^ 2 * (y i - μ),
   -(1 / 2) * (∑ i ∈ I, 1 / (s i) ^ 2 * (y i - μ) ^ 2) - ∑ i ∈ I, Real.log (s i) -
     ((I.card : ℝ) + 1) / 2 * Real.log (2 * Real.pi)⟩

lemma nonCenteredGroupLogQuad_precision_pos {N G : ℕ} (grp : Fin N → Fin G)
    (y s : Fin N → ℝ) (μ τ : ℝ) (hs : ∀ i, 0 < s i) (g : Fin G) :
    0 < (nonCenteredGroupLogQuad grp y s μ τ g).P := by
  unfold nonCenteredGroupLogQuad
  have hW : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => grp i = g), 1 / (s i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hs i; positivity
  nlinarith [sq_nonneg τ]

/-- Grouped pointwise identity: summing `G` standard-normal priors on `z : Fin G → ℝ` and `N`
heteroscedastic observations `y_i ~ N(μ + τ * z_{grp i}, s_i)` equals the sum over `g : Fin G`
of `(nonCenteredGroupLogQuad grp y s μ τ g).eval (z g)`. -/
theorem nonCentered_grouped_logQuad_eq {N G : ℕ} (grp : Fin N → Fin G)
    (y s : Fin N → ℝ) (μ τ : ℝ) (z : Fin G → ℝ) (hs : ∀ i, 0 < s i) :
    (∑ g : Fin G, (-(z g) ^ 2 / 2 - (1 / 2) * Real.log (2 * Real.pi))) +
      ∑ i : Fin N, (-(y i - (μ + τ * z (grp i))) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
      ∑ g : Fin G, (nonCenteredGroupLogQuad grp y s μ τ g).eval (z g) := by
  have hobs :
      ∑ i : Fin N, (-(y i - (μ + τ * z (grp i))) ^ 2 / (2 * (s i) ^ 2) -
          Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
        ∑ g : Fin G, ∑ i ∈ Finset.univ.filter (fun i : Fin N => grp i = g),
          (-(y i - (μ + τ * z g)) ^ 2 / (2 * (s i) ^ 2) -
            Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) := by
    simpa only using grouped_observation_sum grp (fun i => (y i, s i))
      (fun g p => -(p.1 - (μ + τ * z g)) ^ 2 / (2 * p.2 ^ 2) -
        Real.log p.2 - (1 / 2) * Real.log (2 * Real.pi))
  rw [hobs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  have hterm : ∀ i ∈ I,
      -(y i - (μ + τ * z g)) ^ 2 / (2 * (s i) ^ 2) =
        -(1 / 2) * (τ ^ 2 * (1 / (s i) ^ 2)) * (z g) ^ 2 +
          (τ * (1 / (s i) ^ 2 * (y i - μ))) * (z g) -
          (1 / 2) * (1 / (s i) ^ 2 * (y i - μ) ^ 2) := by
    intro i _
    have hsi : s i ≠ 0 := (hs i).ne'
    field_simp
    ring
  have hsum :
      ∑ i ∈ I, (-(y i - (μ + τ * z g)) ^ 2 / (2 * (s i) ^ 2) -
          Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
        -(1 / 2) * (τ ^ 2 * ∑ i ∈ I, 1 / (s i) ^ 2) * (z g) ^ 2 +
          (τ * ∑ i ∈ I, 1 / (s i) ^ 2 * (y i - μ)) * (z g) -
          (1 / 2) * (∑ i ∈ I, 1 / (s i) ^ 2 * (y i - μ) ^ 2) -
          ∑ i ∈ I, Real.log (s i) -
          (I.card : ℝ) * ((1 / 2) * Real.log (2 * Real.pi)) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hterm i hi]]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  change (-(z g) ^ 2 / 2 - (1 / 2) * Real.log (2 * Real.pi)) +
      ∑ i ∈ I, (-(y i - (μ + τ * z g)) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) = _
  rw [hsum]
  unfold LogQuad.eval nonCenteredGroupLogQuad
  simp only [I]
  ring

/-- Soundness of Pass 4 1D non-centered Gaussian block-diagonal elimination.

Eliminates an independent plate `z : Fin G → ℝ` of standard-normal latents (`z[g] ~ N(0, 1)`)
coupled to `N` heteroscedastic observations `y[i] ~ N(μ(θ) + τ(θ) * z[grp i], s(i, θ))`
(for ANY measurable `μ, τ : Θ → ℝ` and strictly positive `s : Fin N → Θ → ℝ`, without requiring
`τ > 0`), yielding the marginalized measure on `Θ` together with the exact conditional Gaussian
Markov kernel for `z`. -/
lemma measurable_nonCenteredGroup_P {Θ : Type*} [MeasurableSpace Θ] {N G : ℕ}
    (grp : Fin N → Fin G) (y : Fin N → ℝ) (μ τ : Θ → ℝ) (s : Fin N → Θ → ℝ)
    (hτ : Measurable τ) (hs : ∀ i, Measurable (s i)) (g : Fin G) :
    Measurable (fun θ => (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P) := by
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  change Measurable (fun θ => 1 + (τ θ) ^ 2 * ∑ i ∈ I, 1 / (s i θ) ^ 2)
  refine measurable_const.add ((hτ.pow_const 2).mul ?_)
  exact Finset.measurable_sum I fun i _ => measurable_const.div ((hs i).pow_const 2)

lemma measurable_nonCenteredGroup_b {Θ : Type*} [MeasurableSpace Θ] {N G : ℕ}
    (grp : Fin N → Fin G) (y : Fin N → ℝ) (μ τ : Θ → ℝ) (s : Fin N → Θ → ℝ)
    (hμ : Measurable μ) (hτ : Measurable τ) (hs : ∀ i, Measurable (s i)) (g : Fin G) :
    Measurable (fun θ => (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).b) := by
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  change Measurable (fun θ => τ θ * ∑ i ∈ I, 1 / (s i θ) ^ 2 * (y i - μ θ))
  refine hτ.mul ?_
  exact Finset.measurable_sum I fun i _ =>
    (measurable_const.div ((hs i).pow_const 2)).mul (measurable_const.sub hμ)

/-- Soundness of Pass 4 1D non-centered `BlockDiag` Gaussian elimination. -/
theorem logQuad_nonCentered_blockDiag_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (N G : ℕ) (grp : Fin N → Fin G) (y : Fin N → ℝ)
    (μ τ : Θ → ℝ) (s : Fin N → Θ → ℝ)
    (hμ : Measurable μ) (hτ : Measurable τ) (hs : ∀ i, Measurable (s i))
    (hspos : ∀ i θ, 0 < s i θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ : Fin G => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, (-(p.2 g) ^ 2 / 2 - (1 / 2) * Real.log (2 * Real.pi))) +
            ∑ i : Fin N, (-(y i - (μ p.1 + τ p.1 * p.2 (grp i))) ^ 2 / (2 * (s i p.1) ^ 2) -
              Real.log (s i p.1) - (1 / 2) * Real.log (2 * Real.pi))))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp
        (∑ g : Fin G, (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).marginalLogZ)))
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ =>
          (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).b /
            (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P)
        (fun g θ =>
          invPrec (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P)
        (fun g =>
          (measurable_nonCenteredGroup_b grp y μ τ s hμ hτ hs g).div
            (measurable_nonCenteredGroup_P grp y μ τ s hτ hs g))
        (fun g =>
          measurable_invPrec (measurable_nonCenteredGroup_P grp y μ τ s hτ hs g))) := by
  let P : Fin G → Θ → ℝ := fun g θ =>
    (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P
  let b : Fin G → Θ → ℝ := fun g θ =>
    (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).b
  let c : Fin G → Θ → ℝ := fun g θ =>
    (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).c
  have hP : ∀ g, Measurable (P g) := measurable_nonCenteredGroup_P grp y μ τ s hτ hs
  have hb : ∀ g, Measurable (b g) := measurable_nonCenteredGroup_b grp y μ τ s hμ hτ hs
  have hc : ∀ g, Measurable (c g) := fun g => by
    let I := Finset.univ.filter (fun i : Fin N => grp i = g)
    change Measurable (fun θ =>
      -(1 / 2) * (∑ i ∈ I, 1 / (s i θ) ^ 2 * (y i - μ θ) ^ 2) -
        (∑ i ∈ I, Real.log (s i θ)) -
        ((I.card : ℝ) + 1) / 2 * Real.log (2 * Real.pi))
    refine ((measurable_const.mul ?_).sub ?_).sub measurable_const
    · exact Finset.measurable_sum I fun i _ =>
        (measurable_const.div ((hs i).pow_const 2)).mul ((measurable_const.sub hμ).pow_const 2)
    · exact Finset.measurable_sum I fun i _ => Real.measurable_log.comp (hs i)
  have hPpos : ∀ g θ, 0 < P g θ := fun g θ =>
    nonCenteredGroupLogQuad_precision_pos grp y (fun i => s i θ) (μ θ) (τ θ)
      (fun i => hspos i θ) g
  have hbase := logQuad_blockDiag_sound μΘ G P b c hP hb hc hPpos
  have heq :
      (fun p : Θ × (Fin G → ℝ) => ENNReal.ofReal (Real.exp
        (∑ g : Fin G, (LogQuad.mk (P g p.1) (b g p.1) (c g p.1)).eval (p.2 g)))) =
      (fun p : Θ × (Fin G → ℝ) => ENNReal.ofReal (Real.exp
        ((∑ g : Fin G, (-(p.2 g) ^ 2 / 2 - (1 / 2) * Real.log (2 * Real.pi))) +
          ∑ i : Fin N, (-(y i - (μ p.1 + τ p.1 * p.2 (grp i))) ^ 2 / (2 * (s i p.1) ^ 2) -
            Real.log (s i p.1) - (1 / 2) * Real.log (2 * Real.pi))))) := by
    funext p
    congr 2
    exact (nonCentered_grouped_logQuad_eq grp y (fun i => s i p.1) (μ p.1) (τ p.1) p.2
      (fun i => hspos i p.1)).symm
  rw [← heq]
  exact hbase

/-- Fiberwise preservation (`IsFiberwiseKernel`) for 1D non-centered `BlockDiag` elimination. -/
theorem logQuad_nonCentered_blockDiag_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (N G : ℕ) (grp : Fin N → Fin G) (y : Fin N → ℝ)
    (μ τ : Θ → ℝ) (s : Fin N → Θ → ℝ)
    (hμ : Measurable μ) (hτ : Measurable τ) (hs : ∀ i, Measurable (s i)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ =>
          (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).b /
            (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P)
        (fun g θ =>
          invPrec (nonCenteredGroupLogQuad grp y (fun i => s i θ) (μ θ) (τ θ) g).P)
        (fun g =>
          (measurable_nonCenteredGroup_b grp y μ τ s hμ hτ hs g).div
            (measurable_nonCenteredGroup_P grp y μ τ s hτ hs g))
        (fun g =>
          measurable_invPrec (measurable_nonCenteredGroup_P grp y μ τ s hτ hs g))) :=
  logQuad_blockDiag_fiberwise G _ _
    (measurable_nonCenteredGroup_P grp y μ τ s hτ hs)
    (measurable_nonCenteredGroup_b grp y μ τ s hμ hτ hs)

/-! ## Part 2: Multivariate `K`-Dimensional Non-Centered Gaussian Elimination -/

/-- Exact `K`-dimensional `LogQuadMv K` in standardized coordinates `z ~ N(0, I_K)` for `n`
heteroscedastic observations `y_i ~ N(X_i ⬝ᵥ (μ + L₀ *ᵥ z), s_i)`. Holds for every
`L₀ : Matrix (Fin K) (Fin K) ℝ` (including diagonal, lower-triangular, or rank-deficient `L₀`). -/
def nonCenteredMvLogQuad {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) : LogQuadMv K :=
  let w : Fin n → ℝ := fun i => 1 / (s i) ^ 2
  let A : Matrix (Fin K) (Fin K) ℝ := ∑ i, w i • Matrix.vecMulVec (X i) (X i)
  ⟨1 + L₀ᵀ * A * L₀,
   L₀ᵀ.mulVec (∑ i, (w i * (y i - X i ⬝ᵥ μ)) • X i),
   -(1 / 2) * (∑ i, w i * (y i - X i ⬝ᵥ μ) ^ 2) - ∑ i, Real.log (s i) -
     ((n + K : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)⟩

private lemma vecMulVec_mulVec_dot {K : ℕ} (x v : Fin K → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec x x).mulVec v = (x ⬝ᵥ v) ^ 2 := by
  have h1 : (Matrix.vecMulVec x x).mulVec v = (x ⬝ᵥ v) • x := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, dotProduct_smul, smul_eq_mul, dotProduct_comm v x]
  ring

private lemma quadForm_L0_sum {n K : ℕ} (w : Fin n → ℝ) (X : Fin n → Fin K → ℝ)
    (L₀ : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    v ⬝ᵥ (L₀ᵀ * (∑ i, w i • Matrix.vecMulVec (X i) (X i)) * L₀).mulVec v =
      ∑ i, w i * (X i ⬝ᵥ L₀.mulVec v) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, Matrix.vecMul_transpose]
  set u := L₀.mulVec v
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_dot]

/-- Pointwise identity: the standard multivariate normal prior `N(0, I_K)` on `z` plus `n`
heteroscedastic observations `y_i ~ N(X_i ⬝ᵥ (μ + L₀ *ᵥ z), s_i)` equals
`(nonCenteredMvLogQuad X y s μ L₀).eval z` for every `μ, z : Fin K → ℝ` and every `L₀`. -/
theorem nonCentered_mv_logQuad_eq {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) (z : Fin K → ℝ)
    (hs : ∀ i, 0 < s i) :
    (-(1 / 2) * (z ⬝ᵥ z) - (K : ℝ) / 2 * Real.log (2 * Real.pi)) +
      ∑ i : Fin n, (-(y i - X i ⬝ᵥ (μ + L₀.mulVec z)) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
      (nonCenteredMvLogQuad X y s μ L₀).eval z := by
  let w : Fin n → ℝ := fun i => 1 / (s i) ^ 2
  have hterm : ∀ i : Fin n,
      -(y i - X i ⬝ᵥ (μ + L₀.mulVec z)) ^ 2 / (2 * (s i) ^ 2) =
        -(1 / 2) * (w i * (X i ⬝ᵥ L₀.mulVec z) ^ 2) +
          (w i * (y i - X i ⬝ᵥ μ)) * (X i ⬝ᵥ L₀.mulVec z) -
          (1 / 2) * (w i * (y i - X i ⬝ᵥ μ) ^ 2) := by
    intro i
    rw [dotProduct_add]
    have hsi : s i ≠ 0 := (hs i).ne'
    dsimp only [w]
    field_simp
    ring
  have hlin :
      ∑ i : Fin n, (w i * (y i - X i ⬝ᵥ μ)) * (X i ⬝ᵥ L₀.mulVec z) =
        (L₀ᵀ.mulVec (∑ i : Fin n, (w i * (y i - X i ⬝ᵥ μ)) • X i)) ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hquad := quadForm_L0_sum w X L₀ z
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hlin, ← hquad]
  unfold LogQuadMv.eval nonCenteredMvLogQuad
  dsimp only [w]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  push_cast
  ring

/-- The standardized posterior precision `P_z = I_K + L₀ᵀ A L₀` is always symmetric. -/
theorem nonCentered_mv_prec_symm {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) :
    (nonCenteredMvLogQuad X y s μ L₀).Pᵀ = (nonCenteredMvLogQuad X y s μ L₀).P := by
  unfold nonCenteredMvLogQuad
  dsimp only
  have hA : (∑ i : Fin n, (1 / (s i) ^ 2) • Matrix.vecMulVec (X i) (X i))ᵀ =
      ∑ i : Fin n, (1 / (s i) ^ 2) • Matrix.vecMulVec (X i) (X i) := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul]
    congr 1
    ext a b
    simp [Matrix.vecMulVec, mul_comm]
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA, Matrix.mul_assoc]

/-- The standardized posterior precision `P_z = I_K + L₀ᵀ A L₀` satisfies `‖v‖² ≤ vᵀ P_z v`
for every `v : Fin K → ℝ` and every scale matrix `L₀` (even `L₀ = 0` or rank-deficient). -/
theorem nonCentered_mv_prec_posDef {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) (hs : ∀ i, 0 < s i) (v : Fin K → ℝ) :
    v ⬝ᵥ v ≤ v ⬝ᵥ (nonCenteredMvLogQuad X y s μ L₀).P.mulVec v := by
  unfold nonCenteredMvLogQuad
  dsimp only
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, quadForm_L0_sum]
  have hnn : 0 ≤ ∑ i : Fin n, 1 / (s i) ^ 2 * (X i ⬝ᵥ L₀.mulVec v) ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hs i; positivity
  linarith

/-- Cancellation-free residual form of the multivariate non-centered marginal log-density.
Matches the augmented QR identity `Uᵀ U = I_K + Bᵀ B`, `(I_K + Bᵀ B) m = Bᵀ r`, where
`B i j = (X i ⬝ᵥ L₀.col j) / s i` and `r i = (y i - X i ⬝ᵥ μ) / s i`:
the quadratic energy equals the sum of squares `‖r - B m‖² + ‖m‖²` with zero subtraction of
large precision terms and zero inversion of `L₀`. -/
theorem nonCentered_mv_residual_marginal {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ)
    (U : Matrix (Fin K) (Fin K) ℝ) (m : Fin K → ℝ)
    (hs : ∀ i, 0 < s i)
    (hP : (nonCenteredMvLogQuad X y s μ L₀).P = Uᵀ * U)
    (hm : (nonCenteredMvLogQuad X y s μ L₀).P.mulVec m = (nonCenteredMvLogQuad X y s μ L₀).b) :
    let B : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun i j => ((X i ᵥ* L₀) j) / s i
    let r : Fin n → ℝ := fun i => (y i - X i ⬝ᵥ μ) / s i
    (nonCenteredMvLogQuad X y s μ L₀).marginalLogZOf Uᵀ m =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi) - ∑ i, Real.log (s i) - Real.log |U.det| -
        (1 / 2) * ((r - B.mulVec m) ⬝ᵥ (r - B.mulVec m) + m ⬝ᵥ m) := by
  intro B r
  let q := nonCenteredMvLogQuad X y s μ L₀
  have hBm : ∀ i : Fin n, B.mulVec m i = (X i ⬝ᵥ L₀.mulVec m) / s i := by
    intro i
    change ∑ j : Fin K, (((X i ᵥ* L₀) j) / s i) * m j = _
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    change (X i ᵥ* L₀) ⬝ᵥ m = X i ⬝ᵥ L₀.mulVec m
    exact (Matrix.dotProduct_mulVec (X i) L₀ m).symm
  have hr_sq : r ⬝ᵥ r = ∑ i : Fin n, 1 / (s i) ^ 2 * (y i - X i ⬝ᵥ μ) ^ 2 := by
    change ∑ i : Fin n, r i * r i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi : s i ≠ 0 := (hs i).ne'
    dsimp only [r]
    field_simp
  have hcross : r ⬝ᵥ B.mulVec m = q.b ⬝ᵥ m := by
    change ∑ i : Fin n, r i * B.mulVec m i = _
    simp_rw [hBm]
    have hterm : ∀ i : Fin n,
        r i * ((X i ⬝ᵥ L₀.mulVec m) / s i) =
          (1 / (s i) ^ 2 * (y i - X i ⬝ᵥ μ)) * (X i ⬝ᵥ L₀.mulVec m) := by
      intro i
      have hsi : s i ≠ 0 := (hs i).ne'
      dsimp only [r]
      field_simp
    simp_rw [hterm]
    unfold q nonCenteredMvLogQuad
    dsimp only
    rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hquad_Bm : B.mulVec m ⬝ᵥ B.mulVec m + m ⬝ᵥ m = q.b ⬝ᵥ m := by
    have h1 : B.mulVec m ⬝ᵥ B.mulVec m =
        ∑ i : Fin n, 1 / (s i) ^ 2 * (X i ⬝ᵥ L₀.mulVec m) ^ 2 := by
      change ∑ i : Fin n, B.mulVec m i * B.mulVec m i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBm i]
      have hsi : s i ≠ 0 := (hs i).ne'
      field_simp
    have h2 : m ⬝ᵥ q.P.mulVec m = m ⬝ᵥ m + B.mulVec m ⬝ᵥ B.mulVec m := by
      rw [h1]
      unfold q nonCenteredMvLogQuad
      dsimp only
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, quadForm_L0_sum]
    rw [add_comm, ← h2, hm, dotProduct_comm]
  have henergy :
      (r - B.mulVec m) ⬝ᵥ (r - B.mulVec m) + m ⬝ᵥ m = r ⬝ᵥ r - q.b ⬝ᵥ m := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (B.mulVec m) r, hcross]
    linarith [hquad_Bm]
  have _ := hP
  unfold LogQuadMv.marginalLogZOf
  rw [Matrix.det_transpose]
  change (1 / 2) * (q.b ⬝ᵥ m) + (K : ℝ) / 2 * Real.log (2 * Real.pi) -
      Real.log |U.det| + q.c = _
  rw [henergy, hr_sq]
  unfold q nonCenteredMvLogQuad
  dsimp only
  push_cast
  ring

/-- When `L₀` is invertible (`L₀inv * L₀ = 1`, `L₀ * L₀inv = 1`), pushing the standardized
conditional mean `m_z` forward to `m_β = μ + L₀ *ᵥ m_z` solves the exact centered normal
equations `(P₀ + A) *ᵥ m_β = P₀ *ᵥ μ + b_data` with `P₀ = L₀invᵀ * L₀inv`. -/
theorem nonCentered_mv_conditional_mean_equiv {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ L₀inv : Matrix (Fin K) (Fin K) ℝ)
    (hleft : L₀inv * L₀ = 1) (hright : L₀ * L₀inv = 1)
    (m_z : Fin K → ℝ)
    (hm : (nonCenteredMvLogQuad X y s μ L₀).P.mulVec m_z = (nonCenteredMvLogQuad X y s μ L₀).b) :
    let w : Fin n → ℝ := fun i => 1 / (s i) ^ 2
    let A : Matrix (Fin K) (Fin K) ℝ := ∑ i, w i • Matrix.vecMulVec (X i) (X i)
    let P₀ : Matrix (Fin K) (Fin K) ℝ := L₀invᵀ * L₀inv
    (P₀ + A).mulVec (μ + L₀.mulVec m_z) = P₀.mulVec μ + ∑ i, (w i * y i) • X i := by
  intro w A P₀
  have hAμ : A.mulVec μ = ∑ i, (w i * (X i ⬝ᵥ μ)) • X i := by
    dsimp only [A]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec]
    ext j
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hb_split :
      (∑ i : Fin n, (w i * (y i - X i ⬝ᵥ μ)) • X i) =
        (∑ i : Fin n, (w i * y i) • X i) - A.mulVec μ := by
    rw [hAμ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hL0T_inv : L₀invᵀ * L₀ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
  have hmul : L₀invᵀ.mulVec ((nonCenteredMvLogQuad X y s μ L₀).P.mulVec m_z) =
      L₀invᵀ.mulVec ((nonCenteredMvLogQuad X y s μ L₀).b) := congrArg L₀invᵀ.mulVec hm
  unfold nonCenteredMvLogQuad at hmul
  dsimp only at hmul
  change L₀invᵀ.mulVec ((1 + L₀ᵀ * A * L₀).mulVec m_z) =
    L₀invᵀ.mulVec (L₀ᵀ.mulVec (∑ i, (w i * (y i - X i ⬝ᵥ μ)) • X i)) at hmul
  rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc L₀ᵀ A L₀,
    ← Matrix.mul_assoc L₀invᵀ L₀ᵀ, hL0T_inv, Matrix.one_mul,
    Matrix.mulVec_mulVec, hL0T_inv, Matrix.one_mulVec, hb_split] at hmul
  have hP0L0 : P₀ * L₀ = L₀invᵀ := by
    dsimp only [P₀]
    rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  rw [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP0L0]
  have hrearr : L₀invᵀ.mulVec m_z + (A * L₀).mulVec m_z =
      (∑ i : Fin n, (w i * y i) • X i) - A.mulVec μ := by
    simpa only [Matrix.add_mulVec] using hmul
  ext j
  have hj := congrFun hrearr j
  simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
  linarith

/-- When `L₀` is invertible, the pushed-forward conditional covariance `L₀ * P_z⁻¹ * L₀ᵀ` is the
exact inverse of the centered posterior precision `P₀ + A`. -/
theorem nonCentered_mv_conditional_cov_equiv {n K : ℕ} (X : Fin n → Fin K → ℝ) (y s : Fin n → ℝ)
    (μ : Fin K → ℝ) (L₀ L₀inv PzInv : Matrix (Fin K) (Fin K) ℝ)
    (hleft : L₀inv * L₀ = 1) (hright : L₀ * L₀inv = 1)
    (hPz : (nonCenteredMvLogQuad X y s μ L₀).P * PzInv = 1) :
    let w : Fin n → ℝ := fun i => 1 / (s i) ^ 2
    let A : Matrix (Fin K) (Fin K) ℝ := ∑ i, w i • Matrix.vecMulVec (X i) (X i)
    let P₀ : Matrix (Fin K) (Fin K) ℝ := L₀invᵀ * L₀inv
    (P₀ + A) * (L₀ * PzInv * L₀ᵀ) = 1 := by
  intro w A P₀
  have hL0T_inv : L₀invᵀ * L₀ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
  have hP0L0 : P₀ * L₀ = L₀invᵀ := by
    dsimp only [P₀]
    rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hPz' : (1 + L₀ᵀ * A * L₀) * PzInv = 1 := hPz
  calc (P₀ + A) * (L₀ * PzInv * L₀ᵀ)
      = ((P₀ * L₀ + A * L₀) * PzInv) * L₀ᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = ((L₀invᵀ * (1 + L₀ᵀ * A * L₀)) * PzInv) * L₀ᵀ := by
          rw [hP0L0, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc L₀ᵀ A L₀,
            ← Matrix.mul_assoc L₀invᵀ L₀ᵀ, hL0T_inv, Matrix.one_mul]
    _ = (L₀invᵀ * ((1 + L₀ᵀ * A * L₀) * PzInv)) * L₀ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = L₀invᵀ * L₀ᵀ := by rw [hPz', Matrix.mul_one]
    _ = 1 := hL0T_inv

/-- Per-group `K`-dimensional non-centered `LogQuadMv K` over the subset of observations `i`
assigned to group `g` by `grp : Fin N → Fin G`. -/
def nonCenteredMvGroupLogQuad {N G K : ℕ} (grp : Fin N → Fin G)
    (X : Fin N → Fin K → ℝ) (y s : Fin N → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) (g : Fin G) : LogQuadMv K :=
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  let w : Fin N → ℝ := fun i => 1 / (s i) ^ 2
  let A : Matrix (Fin K) (Fin K) ℝ := ∑ i ∈ I, w i • Matrix.vecMulVec (X i) (X i)
  ⟨1 + L₀ᵀ * A * L₀,
   L₀ᵀ.mulVec (∑ i ∈ I, (w i * (y i - X i ⬝ᵥ μ)) • X i),
   -(1 / 2) * (∑ i ∈ I, w i * (y i - X i ⬝ᵥ μ) ^ 2) - ∑ i ∈ I, Real.log (s i) -
     ((I.card + K : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)⟩

private lemma quadForm_L0_finset {N K : ℕ} (I : Finset (Fin N)) (w : Fin N → ℝ)
    (X : Fin N → Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    v ⬝ᵥ (L₀ᵀ * (∑ i ∈ I, w i • Matrix.vecMulVec (X i) (X i)) * L₀).mulVec v =
      ∑ i ∈ I, w i * (X i ⬝ᵥ L₀.mulVec v) ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec_dot]

/-- Grouped pointwise identity for a plate `z : Fin G → Fin K → ℝ` of `K`-dimensional standard
normal blocks coupled to `N` observations `y_i ~ N(X_i ⬝ᵥ (μ + L₀ *ᵥ z_{grp i}), s_i)`. -/
theorem nonCentered_mv_grouped_logQuad_eq {N G K : ℕ} (grp : Fin N → Fin G)
    (X : Fin N → Fin K → ℝ) (y s : Fin N → ℝ)
    (μ : Fin K → ℝ) (L₀ : Matrix (Fin K) (Fin K) ℝ) (z : Fin G → Fin K → ℝ)
    (hs : ∀ i, 0 < s i) :
    (∑ g : Fin G, (-(1 / 2) * (z g ⬝ᵥ z g) - (K : ℝ) / 2 * Real.log (2 * Real.pi))) +
      ∑ i : Fin N, (-(y i - X i ⬝ᵥ (μ + L₀.mulVec (z (grp i)))) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
      ∑ g : Fin G, (nonCenteredMvGroupLogQuad grp X y s μ L₀ g).eval (z g) := by
  have hobs :
      ∑ i : Fin N, (-(y i - X i ⬝ᵥ (μ + L₀.mulVec (z (grp i)))) ^ 2 / (2 * (s i) ^ 2) -
          Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) =
        ∑ g : Fin G, ∑ i ∈ Finset.univ.filter (fun i : Fin N => grp i = g),
          (-(y i - X i ⬝ᵥ (μ + L₀.mulVec (z g))) ^ 2 / (2 * (s i) ^ 2) -
            Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) := by
    simpa only using grouped_observation_sum grp (fun i => (X i, y i, s i))
      (fun g p => -(p.2.1 - p.1 ⬝ᵥ (μ + L₀.mulVec (z g))) ^ 2 / (2 * p.2.2 ^ 2) -
        Real.log p.2.2 - (1 / 2) * Real.log (2 * Real.pi))
  rw [hobs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  let w : Fin N → ℝ := fun i => 1 / (s i) ^ 2
  have hterm : ∀ i ∈ I,
      -(y i - X i ⬝ᵥ (μ + L₀.mulVec (z g))) ^ 2 / (2 * (s i) ^ 2) =
        -(1 / 2) * (w i * (X i ⬝ᵥ L₀.mulVec (z g)) ^ 2) +
          (w i * (y i - X i ⬝ᵥ μ)) * (X i ⬝ᵥ L₀.mulVec (z g)) -
          (1 / 2) * (w i * (y i - X i ⬝ᵥ μ) ^ 2) := by
    intro i _
    rw [dotProduct_add]
    have hsi : s i ≠ 0 := (hs i).ne'
    dsimp only [w]
    field_simp
    ring
  have hlin :
      ∑ i ∈ I, (w i * (y i - X i ⬝ᵥ μ)) * (X i ⬝ᵥ L₀.mulVec (z g)) =
        (L₀ᵀ.mulVec (∑ i ∈ I, (w i * (y i - X i ⬝ᵥ μ)) • X i)) ⬝ᵥ z g := by
    rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
      sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hquad := quadForm_L0_finset I w X L₀ (z g)
  change (-(1 / 2) * (z g ⬝ᵥ z g) - (K : ℝ) / 2 * Real.log (2 * Real.pi)) +
      ∑ i ∈ I, (-(y i - X i ⬝ᵥ (μ + L₀.mulVec (z g))) ^ 2 / (2 * (s i) ^ 2) -
        Real.log (s i) - (1 / 2) * Real.log (2 * Real.pi)) = _
  rw [Finset.sum_congr rfl fun i hi => by rw [hterm i hi]]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [hlin, ← hquad]
  unfold LogQuadMv.eval nonCenteredMvGroupLogQuad
  dsimp only [I, w]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  push_cast
  ring

lemma measurable_nonCenteredMvGroup_b {Θ : Type*} [MeasurableSpace Θ] {N G K : ℕ}
    (grp : Fin N → Fin G) (X : Fin N → Fin K → ℝ) (y : Fin N → ℝ)
    (μ : Θ → Fin K → ℝ) (L₀ : Θ → Matrix (Fin K) (Fin K) ℝ) (s : Fin N → Θ → ℝ)
    (hμ : Measurable μ) (hL₀ : ∀ i j, Measurable (fun θ => L₀ θ i j))
    (hs : ∀ i, Measurable (s i)) (g : Fin G) :
    Measurable (fun θ =>
      (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b) := by
  have hXμ : ∀ i : Fin N, Measurable (fun θ => X i ⬝ᵥ μ θ) := fun i => by
    change Measurable (fun θ => ∑ j : Fin K, X i j * μ θ j)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp hμ)
  let I := Finset.univ.filter (fun i : Fin N => grp i = g)
  refine measurable_pi_iff.mpr fun j => ?_
  have heq :
      (fun θ => (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b j) =
        fun θ => ∑ r : Fin K, L₀ θ r j *
          ∑ i ∈ I, (1 / (s i θ) ^ 2 * (y i - X i ⬝ᵥ μ θ)) * X i r := by
    funext θ
    simp [nonCenteredMvGroupLogQuad, I, Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun r _ => (hL₀ r j).mul ?_
  refine Finset.measurable_sum I fun i _ => ?_
  exact ((measurable_const.div ((hs i).pow_const 2)).mul
    (measurable_const.sub (hXμ i))).mul measurable_const

/-- Soundness of Pass 4 multivariate `BlockDiag(k)` non-centered Gaussian elimination.

Eliminates an independent plate `z : Fin G → Fin K → ℝ` of standard-normal `K`-dimensional blocks
(`z[g] ~ N(0, I_K)`) coupled to `N` heteroscedastic observations
`y[i] ~ N(X[i] ⬝ᵥ (μ(θ) + L₀(θ) *ᵥ z[grp i]), s(i, θ))` for arbitrary measurable `μ`, arbitrary
measurable `L₀` (not required to be invertible or diagonal), and strictly positive `s`, given
measurable upper-triangular QR/Cholesky factors `U g θ` (`(U g θ)ᵀ * U g θ = P_z(g, θ)`) with
inverses `Uinv g θ`. Yields the exact marginalized measure on `Θ` together with the exact
fiberwise conditional Markov kernel `z_g = m_z(g) + (Uinv g θ) *ᵥ ε`. -/
theorem logQuad_nonCentered_blockDiag_mv_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (N G K : ℕ) (grp : Fin N → Fin G)
    (X : Fin N → Fin K → ℝ) (y : Fin N → ℝ)
    (μ : Θ → Fin K → ℝ) (L₀ : Θ → Matrix (Fin K) (Fin K) ℝ)
    (s : Fin N → Θ → ℝ)
    (U Uinv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
    (hμ : Measurable μ) (hL₀ : ∀ i j, Measurable (fun θ => L₀ θ i j))
    (hs : ∀ i, Measurable (s i))
    (hspos : ∀ i θ, 0 < s i θ)
    (hU : ∀ g i j, Measurable (fun θ => U g θ i j))
    (hUinv : ∀ g i j, Measurable (fun θ => Uinv g θ i j))
    (hUinv_left : ∀ g θ, Uinv g θ * U g θ = 1)
    (hUinv_right : ∀ g θ, U g θ * Uinv g θ = 1)
    (hUtU : ∀ g θ, (U g θ)ᵀ * U g θ =
      (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).P) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ : Fin G =>
          Measure.pi fun _ : Fin K => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, (-(1 / 2) * (p.2 g ⬝ᵥ p.2 g) - (K : ℝ) / 2 * Real.log (2 * Real.pi))) +
            ∑ i : Fin N,
              (-(y i - X i ⬝ᵥ (μ p.1 + (L₀ p.1).mulVec (p.2 (grp i)))) ^ 2 /
                (2 * (s i p.1) ^ 2) -
                Real.log (s i p.1) - (1 / 2) * Real.log (2 * Real.pi))))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp
        (∑ g : Fin G,
          (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).marginalLogZOf
            (U g θ)ᵀ
            (((Uinv g θ)ᵀ)ᵀ.mulVec ((Uinv g θ)ᵀ.mulVec
              (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b)))))
      (Kernel.id ×ₖ mvGaussBlockKernel K G
        (fun g θ =>
          ((Uinv g θ)ᵀ)ᵀ.mulVec ((Uinv g θ)ᵀ.mulVec
            (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b))
        (fun g θ => (Uinv g θ)ᵀ)
        (fun g => measurable_cholesky_mean (fun i j => hUinv g j i)
          (measurable_nonCenteredMvGroup_b grp X y μ L₀ s hμ hL₀ hs g))
        (fun g i j => hUinv g j i)) := by
  let L : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ := fun g θ => (U g θ)ᵀ
  let Linv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ := fun g θ => (Uinv g θ)ᵀ
  let b : Fin G → Θ → Fin K → ℝ := fun g θ =>
    (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b
  let c : Fin G → Θ → ℝ := fun g θ =>
    (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).c
  have hL : ∀ g i j, Measurable (fun θ => L g θ i j) := fun g i j => hU g j i
  have hLinv : ∀ g i j, Measurable (fun θ => Linv g θ i j) := fun g i j => hUinv g j i
  have hXμ : ∀ i : Fin N, Measurable (fun θ => X i ⬝ᵥ μ θ) := fun i => by
    change Measurable (fun θ => ∑ j : Fin K, X i j * μ θ j)
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp hμ)
  have hb : ∀ g, Measurable (b g) :=
    measurable_nonCenteredMvGroup_b grp X y μ L₀ s hμ hL₀ hs
  have hc : ∀ g, Measurable (c g) := fun g => by
    let I := Finset.univ.filter (fun i : Fin N => grp i = g)
    change Measurable (fun θ =>
      -(1 / 2) * (∑ i ∈ I, 1 / (s i θ) ^ 2 * (y i - X i ⬝ᵥ μ θ) ^ 2) -
        (∑ i ∈ I, Real.log (s i θ)) -
        ((I.card + K : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))
    refine ((measurable_const.mul ?_).sub ?_).sub measurable_const
    · exact Finset.measurable_sum I fun i _ =>
        (measurable_const.div ((hs i).pow_const 2)).mul ((measurable_const.sub (hXμ i)).pow_const 2)
    · exact Finset.measurable_sum I fun i _ => Real.measurable_log.comp (hs i)
  have hLinv_left : ∀ g θ, Linv g θ * L g θ = 1 := fun g θ => by
    dsimp only [L, Linv]
    rw [← Matrix.transpose_mul, hUinv_right g θ, Matrix.transpose_one]
  have hLinv_right : ∀ g θ, L g θ * Linv g θ = 1 := fun g θ => by
    dsimp only [L, Linv]
    rw [← Matrix.transpose_mul, hUinv_left g θ, Matrix.transpose_one]
  have hbase := logQuad_blockDiag_mv_sound μΘ G K L Linv b c hL hLinv hb hc hLinv_left hLinv_right
  have hPeq : ∀ (g : Fin G) (θ : Θ),
      LogQuadMv.mk (L g θ * (L g θ)ᵀ) (b g θ) (c g θ) =
        nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g := by
    intro g θ
    dsimp only [L, b, c]
    rw [Matrix.transpose_transpose, hUtU g θ]
  have heq :
      (fun p : Θ × (Fin G → Fin K → ℝ) => ENNReal.ofReal (Real.exp
        (∑ g : Fin G,
          (LogQuadMv.mk (L g p.1 * (L g p.1)ᵀ) (b g p.1) (c g p.1)).eval (p.2 g)))) =
      (fun p : Θ × (Fin G → Fin K → ℝ) => ENNReal.ofReal (Real.exp
        ((∑ g : Fin G, (-(1 / 2) * (p.2 g ⬝ᵥ p.2 g) - (K : ℝ) / 2 * Real.log (2 * Real.pi))) +
          ∑ i : Fin N,
            (-(y i - X i ⬝ᵥ (μ p.1 + (L₀ p.1).mulVec (p.2 (grp i)))) ^ 2 /
              (2 * (s i p.1) ^ 2) -
              Real.log (s i p.1) - (1 / 2) * Real.log (2 * Real.pi))))) := by
    funext p
    congr 2
    simp_rw [hPeq _ p.1]
    exact (nonCentered_mv_grouped_logQuad_eq grp X y (fun i => s i p.1) (μ p.1) (L₀ p.1) p.2
      (fun i => hspos i p.1)).symm
  rw [← heq]
  exact hbase

/-- Fiberwise preservation (`IsFiberwiseKernel`) for multivariate non-centered `BlockDiag(k)`
Gaussian elimination. -/
theorem logQuad_nonCentered_blockDiag_mv_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (N G K : ℕ) (grp : Fin N → Fin G)
    (X : Fin N → Fin K → ℝ) (y : Fin N → ℝ)
    (μ : Θ → Fin K → ℝ) (L₀ : Θ → Matrix (Fin K) (Fin K) ℝ)
    (s : Fin N → Θ → ℝ)
    (Uinv : Fin G → Θ → Matrix (Fin K) (Fin K) ℝ)
    (hμ : Measurable μ) (hL₀ : ∀ i j, Measurable (fun θ => L₀ θ i j))
    (hs : ∀ i, Measurable (s i))
    (hUinv : ∀ g i j, Measurable (fun θ => Uinv g θ i j)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ mvGaussBlockKernel K G
        (fun g θ =>
          ((Uinv g θ)ᵀ)ᵀ.mulVec ((Uinv g θ)ᵀ.mulVec
            (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b))
        (fun g θ => (Uinv g θ)ᵀ)
        (fun g => measurable_cholesky_mean (fun i j => hUinv g j i)
          (measurable_nonCenteredMvGroup_b grp X y μ L₀ s hμ hL₀ hs g))
        (fun g i j => hUinv g j i)) :=
  logQuad_blockDiag_mv_fiberwise G K (fun g θ => (Uinv g θ)ᵀ)
    (fun g θ => (nonCenteredMvGroupLogQuad grp X y (fun i => s i θ) (μ θ) (L₀ θ) g).b)
    (fun g i j => hUinv g j i)
    (measurable_nonCenteredMvGroup_b grp X y μ L₀ s hμ hL₀ hs)

end NumenomicsPPL
