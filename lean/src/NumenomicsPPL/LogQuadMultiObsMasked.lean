import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import NumenomicsPPL.IR
import NumenomicsPPL.LogQuad
import NumenomicsPPL.NonCenter
import NumenomicsPPL.SoundRewrite

/-!
# Multi-Observation Affine-Gaussian + Masked (`| mi(mask)`) `LogQuad` Elimination

Formalizes exact Pass 4 marginalization and conditional reconstruction for 1D Gaussian latent
vectors `α : Fin G → ℝ` with prior `α[g] ~ N(μ_g(θ), τ_g(θ))` (`τ_g > 0`) coupled to `M`
affine-Gaussian observation factors with optional `Stage::Data` missingness masks:

`y_m[i] ~ N(c_{m,i}(θ) + s_{m,i}(θ) * α[grp_m(i)], σ_{m,i}(θ)) | mi(missing_m[i])`

where:
* `missing_m[i] : Bool` depends strictly on data (`Stage::Data`), with indicator weight
  `w_{m,i} = if missing_m[i] then 0 else 1 ∈ {0, 1}`,
* missing observations contribute `0` by branching BEFORE reading `y_m[i]`, guaranteeing
  complete independence of `y_m[i]` when `missing_m[i] = true` (mirroring NaN-safe runtime
  filtering where `0.0 * NaN` is never formed),
* slopes `s_{m,i} ∈ ℝ` and offsets `c_{m,i} ∈ ℝ` are arbitrary reals (including `s_{m,i} = 0`),
* scales `τ_g > 0` and `σ_{m,i} > 0` are strictly positive.

Main theorems:
* `maskedNormalLogPdf_missing` / `maskedNormalLogPdf_eq_weight_mul` — missingness zeroing and
  indicator-weight equivalence.
* `multiObsMasked_logQuad_eq` — exact algebraic completing-the-square `LogQuad` reduction for a
  Gaussian prior plus any finite sum of masked affine-Gaussian observations.
* `multiObsMasked_precision_pos` — strict positivity `0 < Λ` (with `1 / τ² ≤ Λ`), even when
  slopes vanish or all observations are missing.
* `multiObsMasked_missing_indep_of_y` — missing observations never affect `Λ`, `η`, `c`, or
  `marginalLogZ`, regardless of the value of `y`.
* `multiObsMasked_all_missing_marginalLogZ` / `multiObsMasked_all_missing_conditional` — when
  all observations are missing, the marginal log-density is identically `0` (exact prior
  integral = 1) and the conditional distribution equals the exact prior `N(μ, τ²)`.
* `multiObsMasked_complete_square` — explicit completing-the-square identity in `(Λ, η)`.
* `multiObsMasked_density_factorization` / `multiObsMasked_grouped_density_factorization` —
  exact conditional reconstruction identity `post_density * ∏ g, N(α_g | η_g / Λ_g, 1 / Λ_g) = pre_density`.
* `logQuad_multiObsMasked_blockDiag_sound` — measure-theoretic `SoundRewrite` eliminating the
  entire plate `α : Fin G → ℝ` across `M` masked affine-Gaussian observation factors.
* `logQuad_multiObsMasked_blockDiag_marginal_lintegral` — exact Lebesgue integral of the
  joint density over `α ∈ ℝ^G` equals the marginalized post-density.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NumenomicsPPL

/-! ## Masked 1D Normal log-density -/

/-- 1D Normal log-density `log N(y | μ, σ)`. -/
def normalLogPdf (y μ σ : ℝ) : ℝ :=
  -(y - μ) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)

/-- Observation indicator weight `w ∈ {0, 1}` for a `Stage::Data` missingness flag:
`0` when `missing = true`, `1` when `missing = false`. -/
def obsWeight (missing : Bool) : ℝ :=
  if missing then 0 else 1

theorem obsWeight_mem (missing : Bool) : obsWeight missing = 0 ∨ obsWeight missing = 1 := by
  cases missing <;> simp [obsWeight]

theorem obsWeight_nonneg (missing : Bool) : 0 ≤ obsWeight missing := by
  cases missing <;> simp [obsWeight]

/-- Masked affine-Gaussian observation log-density.
Branches on `missing` first so a missing entry evaluates directly to `0` without touching `y`. -/
def maskedNormalLogPdf (missing : Bool) (y c s α σ : ℝ) : ℝ :=
  if missing then 0 else normalLogPdf y (c + s * α) σ

/-- A missing observation contributes `0` regardless of the observation value `y`. -/
theorem maskedNormalLogPdf_missing (y c s α σ : ℝ) :
    maskedNormalLogPdf true y c s α σ = 0 := rfl

/-- Over `ℝ`, branching on `missing` equals multiplying by `obsWeight missing ∈ {0, 1}`. -/
theorem maskedNormalLogPdf_eq_weight_mul (missing : Bool) (y c s α σ : ℝ) :
    maskedNormalLogPdf missing y c s α σ = obsWeight missing * normalLogPdf y (c + s * α) σ := by
  cases missing <;> simp [maskedNormalLogPdf, obsWeight]

/-! ## Single-latent multi-observation masked affine `LogQuad` -/

/-- Single masked affine-Gaussian observation term as a `LogQuad` in `α`.
Returns the zero `LogQuad` when `missing = true` without referencing `y`. -/
def maskedAffineObsLogQuad (missing : Bool) (y c s σ : ℝ) : LogQuad :=
  if missing then
    ⟨0, 0, 0⟩
  else
    ⟨s ^ 2 / σ ^ 2,
     s * (y - c) / σ ^ 2,
     -(y - c) ^ 2 / (2 * σ ^ 2) - Real.log σ - (1 / 2) * Real.log (2 * Real.pi)⟩

/-- Pointwise identity for one masked affine-Gaussian observation factor. -/
theorem maskedAffineObsLogQuad_eval (missing : Bool) (y c s α σ : ℝ) (hσ : 0 < σ) :
    maskedNormalLogPdf missing y c s α σ = (maskedAffineObsLogQuad missing y c s σ).eval α := by
  cases missing with
  | true =>
    simp [maskedNormalLogPdf, maskedAffineObsLogQuad, LogQuad.eval]
  | false =>
    simp only [maskedNormalLogPdf, maskedAffineObsLogQuad, Bool.false_eq_true, ↓reduceIte,
      normalLogPdf, LogQuad.eval]
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Exact `LogQuad` combining a Gaussian prior `α ~ N(μ, τ)` with `K` masked affine-Gaussian
observations `y_k ~ N(c_k + s_k * α, σ_k) | mi(missing_k)`. -/
def multiObsMaskedLogQuad {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) : LogQuad :=
  ⟨1 / τ ^ 2 + ∑ k : Fin K, if missing k then 0 else (s k) ^ 2 / (σ k) ^ 2,
   μ / τ ^ 2 + ∑ k : Fin K, if missing k then 0 else s k * (y k - c k) / (σ k) ^ 2,
   -(μ ^ 2) / (2 * τ ^ 2) - Real.log τ - (1 / 2) * Real.log (2 * Real.pi) +
     ∑ k : Fin K, if missing k then 0 else
       -(y k - c k) ^ 2 / (2 * (σ k) ^ 2) - Real.log (σ k) - (1 / 2) * Real.log (2 * Real.pi)⟩

/-- Equivalent indicator-weight formula for the precision `Λ` and linear natural parameter `η`. -/
theorem multiObsMaskedLogQuad_P_eq_weight {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) :
    (multiObsMaskedLogQuad μ τ missing y c s σ).P =
      1 / τ ^ 2 + ∑ k : Fin K, obsWeight (missing k) * ((s k) ^ 2 / (σ k) ^ 2) := by
  unfold multiObsMaskedLogQuad
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases missing k <;> simp [obsWeight]

theorem multiObsMaskedLogQuad_b_eq_weight {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) :
    (multiObsMaskedLogQuad μ τ missing y c s σ).b =
      μ / τ ^ 2 + ∑ k : Fin K, obsWeight (missing k) * (s k * (y k - c k) / (σ k) ^ 2) := by
  unfold multiObsMaskedLogQuad
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases missing k <;> simp [obsWeight]

/-- Exact algebraic identity: prior log-density plus finite sum of masked affine-Gaussian
observation log-densities equals `(multiObsMaskedLogQuad ...).eval α`.
Holds for arbitrary slopes `s k ∈ ℝ` (including `s k = 0`), offsets `c k ∈ ℝ`, and masks. -/
theorem multiObsMasked_logQuad_eq {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (α : ℝ) (hτ : 0 < τ) (hσ : ∀ k, 0 < σ k) :
    normalLogPdf α μ τ +
      ∑ k : Fin K, maskedNormalLogPdf (missing k) (y k) (c k) (s k) α (σ k) =
      (multiObsMaskedLogQuad μ τ missing y c s σ).eval α := by
  have hprior : normalLogPdf α μ τ = (normal_logQuad μ τ).eval α := by
    simpa only [normalLogPdf, normal_logQuad] using normal_logQuad_eq μ τ α hτ
  have hobs : ∀ k : Fin K,
      maskedNormalLogPdf (missing k) (y k) (c k) (s k) α (σ k) =
        -(1 / 2) * (if missing k then 0 else (s k) ^ 2 / (σ k) ^ 2) * α ^ 2 +
          (if missing k then 0 else s k * (y k - c k) / (σ k) ^ 2) * α +
          (if missing k then 0 else
            -(y k - c k) ^ 2 / (2 * (σ k) ^ 2) - Real.log (σ k) -
              (1 / 2) * Real.log (2 * Real.pi)) := by
    intro k
    rw [maskedAffineObsLogQuad_eval (missing k) (y k) (c k) (s k) α (σ k) (hσ k)]
    cases missing k <;> simp [maskedAffineObsLogQuad, LogQuad.eval]
  rw [hprior, Finset.sum_congr rfl fun k _ => hobs k]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    LogQuad.eval, normal_logQuad, multiObsMaskedLogQuad]
  ring

/-- Posterior precision is bounded below by the prior precision `1 / τ² > 0`, for all slopes
(including `s k = 0`) and all missingness patterns (including all-missing). -/
theorem multiObsMasked_precision_ge_prior {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) :
    1 / τ ^ 2 ≤ (multiObsMaskedLogQuad μ τ missing y c s σ).P := by
  unfold multiObsMaskedLogQuad
  have hnonneg :
      0 ≤ ∑ k : Fin K, if missing k then (0 : ℝ) else (s k) ^ 2 / (σ k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ => ?_
    cases missing k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      positivity
    · simp
  linarith

theorem multiObsMasked_precision_pos {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (hτ : 0 < τ) :
    0 < (multiObsMaskedLogQuad μ τ missing y c s σ).P := by
  have hprior : 0 < 1 / τ ^ 2 := by positivity
  linarith [multiObsMasked_precision_ge_prior μ τ missing y c s σ]

/-- Missing observations never affect `multiObsMaskedLogQuad`: changing `y k` at any index with
`missing k = true` produces the exact same `LogQuad` (hence identical `Λ`, `η`, `marginalLogZ`,
and conditional moments). -/
theorem multiObsMasked_missing_indep_of_y {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y y' c s σ : Fin K → ℝ) (hobs : ∀ k, missing k = false → y k = y' k) :
    multiObsMaskedLogQuad μ τ missing y c s σ = multiObsMaskedLogQuad μ τ missing y' c s σ := by
  unfold multiObsMaskedLogQuad
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hm : missing k
    · simp [hobs k hm]
    · simp
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hm : missing k
    · simp [hobs k hm]
    · simp

/-- When all observations are missing, `multiObsMaskedLogQuad` reduces identically to the prior
`normal_logQuad μ τ`. -/
theorem multiObsMasked_all_missing_eq_prior {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (hall : ∀ k, missing k = true) :
    multiObsMaskedLogQuad μ τ missing y c s σ = normal_logQuad μ τ := by
  unfold multiObsMaskedLogQuad normal_logQuad
  simp [hall]

/-- When all observations are missing, the marginal log-density contribution is identically `0`
(exact prior integral = 1). -/
theorem multiObsMasked_all_missing_marginalLogZ {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (hτ : 0 < τ) (hall : ∀ k, missing k = true) :
    (multiObsMaskedLogQuad μ τ missing y c s σ).marginalLogZ = 0 := by
  rw [multiObsMasked_all_missing_eq_prior μ τ missing y c s σ hall]
  unfold LogQuad.marginalLogZ normal_logQuad
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hlog : Real.log (1 / τ ^ 2) = -(2 * Real.log τ) := by
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hlog]
  field_simp [hτ0]
  ring

/-- When all observations are missing, the conditional mean and variance equal the exact prior
mean `μ` and prior variance `τ²`. -/
theorem multiObsMasked_all_missing_conditional {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (hτ : 0 < τ) (hall : ∀ k, missing k = true) :
    let q := multiObsMaskedLogQuad μ τ missing y c s σ
    q.b / q.P = μ ∧ 1 / q.P = τ ^ 2 := by
  dsimp only
  rw [multiObsMasked_all_missing_eq_prior μ τ missing y c s σ hall]
  unfold normal_logQuad
  have hτ2 : τ ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp [hτ2]

/-- Explicit completing-the-square identity for a Gaussian prior + finite sum of masked
affine-Gaussian observations. -/
theorem multiObsMasked_complete_square {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (α : ℝ) (hτ : 0 < τ) (hσ : ∀ k, 0 < σ k) :
    let q := multiObsMaskedLogQuad μ τ missing y c s σ
    normalLogPdf α μ τ +
      ∑ k : Fin K, maskedNormalLogPdf (missing k) (y k) (c k) (s k) α (σ k) =
      -(1 / 2) * q.P * (α - q.b / q.P) ^ 2 + (q.b ^ 2 / (2 * q.P) + q.c) := by
  intro q
  rw [multiObsMasked_logQuad_eq μ τ missing y c s σ α hτ hσ]
  exact logQuad_complete_square q (multiObsMasked_precision_pos μ τ missing y c s σ hτ) α

/-- Exact 1D conditional reconstruction factorization:
`post_density * N(α | η / Λ, 1 / Λ) = pre_density`. -/
theorem multiObsMasked_density_factorization {K : ℕ} (μ τ : ℝ) (missing : Fin K → Bool)
    (y c s σ : Fin K → ℝ) (α : ℝ) (hτ : 0 < τ) (hσ : ∀ k, 0 < σ k) :
    let q := multiObsMaskedLogQuad μ τ missing y c s σ
    Real.exp q.marginalLogZ *
        gaussianPDFReal (q.b / q.P) (Real.toNNReal (1 / q.P)) α =
      Real.exp (normalLogPdf α μ τ +
        ∑ k : Fin K, maskedNormalLogPdf (missing k) (y k) (c k) (s k) α (σ k)) := by
  intro q
  have hP : 0 < q.P := multiObsMasked_precision_pos μ τ missing y c s σ hτ
  rw [multiObsMasked_logQuad_eq μ τ missing y c s σ α hτ hσ]
  exact (exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal q hP α).symm

/-! ## Multi-factor grouped plate formulation (`Fin M` observation factors, `Fin G` latents) -/

/-- Per-group `LogQuad` for a latent plate `α : Fin G → ℝ` with per-group Gaussian prior
`α[g] ~ N(μ g, τ g)` and `M` masked affine-Gaussian observation factors, where factor `m : Fin M`
has `N m` observations routed to latent groups via `grp m : Fin (N m) → Fin G`. -/
def multiObsMaskedGroupLogQuad {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (g : Fin G) : LogQuad :=
  ⟨1 / (τ g) ^ 2 +
     ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
       if missing m i then 0 else (s m i) ^ 2 / (σ m i) ^ 2,
   μ g / (τ g) ^ 2 +
     ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
       if missing m i then 0 else s m i * (y m i - c m i) / (σ m i) ^ 2,
   -((μ g) ^ 2) / (2 * (τ g) ^ 2) - Real.log (τ g) - (1 / 2) * Real.log (2 * Real.pi) +
     ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
       if missing m i then 0 else
         -(y m i - c m i) ^ 2 / (2 * (σ m i) ^ 2) - Real.log (σ m i) -
           (1 / 2) * Real.log (2 * Real.pi)⟩

/-- Per-group posterior precision is strictly positive whenever `τ g > 0`. -/
theorem multiObsMaskedGroupLogQuad_precision_pos {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (hτ : ∀ g, 0 < τ g) (g : Fin G) :
    0 < (multiObsMaskedGroupLogQuad μ τ grp missing y c s σ g).P := by
  unfold multiObsMaskedGroupLogQuad
  have hprior : 0 < 1 / (τ g) ^ 2 := by have := hτ g; positivity
  have hobs :
      0 ≤ ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
        if missing m i then (0 : ℝ) else (s m i) ^ 2 / (σ m i) ^ 2 := by
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => ?_
    cases missing m i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      positivity
    · simp
  linarith

/-- If every observation routed to group `g` is missing, group `g`'s marginal contribution is `0`
and its conditional distribution equals the exact prior `N(μ g, (τ g)²)`. -/
theorem multiObsMaskedGroupLogQuad_all_missing {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (hτ : ∀ g, 0 < τ g) (g : Fin G)
    (hall : ∀ m i, grp m i = g → missing m i = true) :
    let q := multiObsMaskedGroupLogQuad μ τ grp missing y c s σ g
    q.marginalLogZ = 0 ∧ q.b / q.P = μ g ∧ 1 / q.P = (τ g) ^ 2 := by
  have hq : multiObsMaskedGroupLogQuad μ τ grp missing y c s σ g = normal_logQuad (μ g) (τ g) := by
    unfold multiObsMaskedGroupLogQuad normal_logQuad
    have hzero : ∀ (f : (m : Fin M) → Fin (N m) → ℝ),
        (∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
          if missing m i then (0 : ℝ) else f m i) = 0 := by
      intro f
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i hi => ?_
      have hgrp : grp m i = g := (Finset.mem_filter.mp hi).2
      simp [hall m i hgrp]
    simp only [hzero, add_zero]
  dsimp only
  rw [hq]
  have hτg : 0 < τ g := hτ g
  have hτ2 : (τ g) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold LogQuad.marginalLogZ normal_logQuad
    have hlog : Real.log (1 / (τ g) ^ 2) = -(2 * Real.log (τ g)) := by
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [hlog]
    field_simp [hτg.ne']
    ring
  · unfold normal_logQuad
    field_simp [hτ2]
  · unfold normal_logQuad
    field_simp [hτ2]

/-- Grouped pointwise identity: summing `G` Gaussian priors on `α : Fin G → ℝ` and `M` masked
affine-Gaussian observation factors equals `∑ g, (multiObsMaskedGroupLogQuad ... g).eval (α g)`. -/
theorem multiObsMasked_grouped_logQuad_eq {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (α : Fin G → ℝ)
    (hτ : ∀ g, 0 < τ g) (hσ : ∀ m i, 0 < σ m i) :
    (∑ g : Fin G, normalLogPdf (α g) (μ g) (τ g)) +
      ∑ m : Fin M, ∑ i : Fin (N m),
        maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i) (α (grp m i)) (σ m i) =
      ∑ g : Fin G, (multiObsMaskedGroupLogQuad μ τ grp missing y c s σ g).eval (α g) := by
  have hobs_group : ∀ m : Fin M,
      ∑ i : Fin (N m),
        maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i) (α (grp m i)) (σ m i) =
      ∑ g : Fin G, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
        maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i) (α g) (σ m i) := fun m => by
    simpa only using grouped_observation_sum (grp m)
      (fun i => (missing m i, y m i, c m i, s m i, σ m i))
      (fun g p => maskedNormalLogPdf p.1 p.2.1 p.2.2.1 p.2.2.2.1 (α g) p.2.2.2.2)
  simp_rw [hobs_group]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hprior : normalLogPdf (α g) (μ g) (τ g) = (normal_logQuad (μ g) (τ g)).eval (α g) := by
    simpa only [normalLogPdf, normal_logQuad] using normal_logQuad_eq (μ g) (τ g) (α g) (hτ g)
  have hterm : ∀ (m : Fin M) (i : Fin (N m)),
      maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i) (α g) (σ m i) =
        -(1 / 2) * (if missing m i then 0 else (s m i) ^ 2 / (σ m i) ^ 2) * (α g) ^ 2 +
          (if missing m i then 0 else s m i * (y m i - c m i) / (σ m i) ^ 2) * (α g) +
          (if missing m i then 0 else
            -(y m i - c m i) ^ 2 / (2 * (σ m i) ^ 2) - Real.log (σ m i) -
              (1 / 2) * Real.log (2 * Real.pi)) := fun m i => by
    rw [maskedAffineObsLogQuad_eval (missing m i) (y m i) (c m i) (s m i) (α g) (σ m i) (hσ m i)]
    cases missing m i <;> simp [maskedAffineObsLogQuad, LogQuad.eval]
  rw [hprior]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    LogQuad.eval, normal_logQuad, multiObsMaskedGroupLogQuad]
  ring

/-- Exact plate conditional reconstruction factorization:
`post_density * ∏ g, N(α_g | η_g / Λ_g, 1 / Λ_g) = pre_density`. -/
theorem multiObsMasked_grouped_density_factorization {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (α : Fin G → ℝ)
    (hτ : ∀ g, 0 < τ g) (hσ : ∀ m i, 0 < σ m i) :
    let q := multiObsMaskedGroupLogQuad μ τ grp missing y c s σ
    Real.exp (∑ g : Fin G, (q g).marginalLogZ) *
        ∏ g : Fin G, gaussianPDFReal ((q g).b / (q g).P) (Real.toNNReal (1 / (q g).P)) (α g) =
      Real.exp ((∑ g : Fin G, normalLogPdf (α g) (μ g) (τ g)) +
        ∑ m : Fin M, ∑ i : Fin (N m),
          maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i) (α (grp m i)) (σ m i)) := by
  intro q
  rw [multiObsMasked_grouped_logQuad_eq μ τ grp missing y c s σ α hτ hσ,
    Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hP : 0 < (q g).P := multiObsMaskedGroupLogQuad_precision_pos μ τ grp missing y c s σ hτ g
  exact (exp_logQuad_eval_eq_marginal_mul_gaussianPDFReal (q g) hP (α g)).symm

/-! ## Measure-theoretic `FiberwiseSoundRewrite` and exact marginal integral -/

lemma measurable_multiObsMaskedGroup_P {Θ : Type*} [MeasurableSpace Θ] {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → Θ → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y : ∀ m : Fin M, Fin (N m) → ℝ)
    (c s σ : ∀ m : Fin M, Fin (N m) → Θ → ℝ)
    (hτ : ∀ g, Measurable (τ g))
    (hs : ∀ m i, Measurable (s m i)) (hσ : ∀ m i, Measurable (σ m i)) (g : Fin G) :
    Measurable (fun θ =>
      (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
        (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P) := by
  change Measurable (fun θ =>
    1 / (τ g θ) ^ 2 +
      ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
        if missing m i then 0 else (s m i θ) ^ 2 / (σ m i θ) ^ 2)
  refine (measurable_const.div ((hτ g).pow_const 2)).add ?_
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun i _ => ?_
  cases missing m i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((hs m i).pow_const 2).div ((hσ m i).pow_const 2)
  · simp

lemma measurable_multiObsMaskedGroup_b {Θ : Type*} [MeasurableSpace Θ] {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → Θ → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y : ∀ m : Fin M, Fin (N m) → ℝ)
    (c s σ : ∀ m : Fin M, Fin (N m) → Θ → ℝ)
    (hμ : ∀ g, Measurable (μ g)) (hτ : ∀ g, Measurable (τ g))
    (hc : ∀ m i, Measurable (c m i)) (hs : ∀ m i, Measurable (s m i))
    (hσ : ∀ m i, Measurable (σ m i)) (g : Fin G) :
    Measurable (fun θ =>
      (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
        (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).b) := by
  change Measurable (fun θ =>
    μ g θ / (τ g θ) ^ 2 +
      ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
        if missing m i then 0 else s m i θ * (y m i - c m i θ) / (σ m i θ) ^ 2)
  refine ((hμ g).div ((hτ g).pow_const 2)).add ?_
  refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun i _ => ?_
  cases missing m i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((hs m i).mul (measurable_const.sub (hc m i))).div ((hσ m i).pow_const 2)
  · simp

/-- Soundness of Pass 4 multi-observation affine-Gaussian + `Stage::Data` `| mi(mask)`
block-diagonal elimination.

Eliminates an independent 1D Gaussian latent vector `α : Fin G → ℝ` with prior
`α[g] ~ N(μ g θ, τ g θ)` (`τ g θ > 0`) coupled to `M` observation factors
`y_m[i] ~ N(c m i θ + s m i θ * α[grp m i], σ m i θ) | mi(missing m i)` (`σ m i θ > 0`,
arbitrary slopes `s m i θ ∈ ℝ`, arbitrary offsets `c m i θ ∈ ℝ`, data-only masks `missing m i`).

Exposes in its `FiberwiseSoundRewrite` type the reduced measure `ν` adding
`∑ g, (multiObsMaskedGroupLogQuad ... g).marginalLogZ` and the fiberwise Markov kernel `K`
reconstructing `α[g] | θ ~ N(η_g(θ) / Λ_g(θ), 1 / Λ_g(θ))` independently across `g : Fin G`. -/
theorem logQuad_multiObsMasked_blockDiag_sound {Θ : Type*} [MeasurableSpace Θ] (μΘ : Measure Θ)
    (G M : ℕ) (N : Fin M → ℕ)
    (μ τ : Fin G → Θ → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y : ∀ m : Fin M, Fin (N m) → ℝ)
    (c s σ : ∀ m : Fin M, Fin (N m) → Θ → ℝ)
    (hμ : ∀ g, Measurable (μ g)) (hτ : ∀ g, Measurable (τ g))
    (hc : ∀ m i, Measurable (c m i)) (hs : ∀ m i, Measurable (s m i))
    (hσ : ∀ m i, Measurable (σ m i))
    (hτpos : ∀ g θ, 0 < τ g θ) (hσpos : ∀ m i θ, 0 < σ m i θ) :
    FiberwiseSoundRewrite
      ((μΘ.prod (Measure.pi fun _ : Fin G => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, normalLogPdf (p.2 g) (μ g p.1) (τ g p.1)) +
            ∑ m : Fin M, ∑ i : Fin (N m),
              maskedNormalLogPdf (missing m i) (y m i) (c m i p.1) (s m i p.1)
                (p.2 (grp m i)) (σ m i p.1)))))
      (μΘ.withDensity fun θ => ENNReal.ofReal (Real.exp
        (∑ g : Fin G,
          (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).marginalLogZ)))
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ =>
          (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).b /
          (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P)
        (fun g θ =>
          invPrec (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P)
        (fun g =>
          (measurable_multiObsMaskedGroup_b μ τ grp missing y c s σ hμ hτ hc hs hσ g).div
            (measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ g))
        (fun g =>
          measurable_invPrec
            (measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ g))) := by
  let P : Fin G → Θ → ℝ := fun g θ =>
    (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
      (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P
  let b : Fin G → Θ → ℝ := fun g θ =>
    (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
      (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).b
  let c₀ : Fin G → Θ → ℝ := fun g θ =>
    (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
      (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).c
  have hP : ∀ g, Measurable (P g) :=
    measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ
  have hb : ∀ g, Measurable (b g) :=
    measurable_multiObsMaskedGroup_b μ τ grp missing y c s σ hμ hτ hc hs hσ
  have hc₀ : ∀ g, Measurable (c₀ g) := fun g => by
    change Measurable (fun θ =>
      -((μ g θ) ^ 2) / (2 * (τ g θ) ^ 2) - Real.log (τ g θ) - (1 / 2) * Real.log (2 * Real.pi) +
        ∑ m : Fin M, ∑ i ∈ Finset.univ.filter (fun i : Fin (N m) => grp m i = g),
          if missing m i then 0 else
            -(y m i - c m i θ) ^ 2 / (2 * (σ m i θ) ^ 2) - Real.log (σ m i θ) -
              (1 / 2) * Real.log (2 * Real.pi))
    refine ((((((hμ g).pow_const 2).neg.div (measurable_const.mul ((hτ g).pow_const 2))).sub
      (Real.measurable_log.comp (hτ g))).sub measurable_const)).add ?_
    refine Finset.measurable_sum _ fun m _ => Finset.measurable_sum _ fun i _ => ?_
    cases missing m i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ((((measurable_const.sub (hc m i)).pow_const 2).neg.div
        (measurable_const.mul ((hσ m i).pow_const 2))).sub
        (Real.measurable_log.comp (hσ m i))).sub measurable_const
    · simp
  have hPpos : ∀ g θ, 0 < P g θ := fun g θ =>
    multiObsMaskedGroupLogQuad_precision_pos (fun g' => μ g' θ) (fun g' => τ g' θ)
      grp missing y (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ)
      (fun g' => hτpos g' θ) g
  have hbase := logQuad_blockDiag_sound μΘ G P b c₀ hP hb hc₀ hPpos
  have heq :
      ((μΘ.prod (Measure.pi fun _ : Fin G => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          (∑ g : Fin G, (LogQuad.mk (P g p.1) (b g p.1) (c₀ g p.1)).eval (p.2 g))))) =
      ((μΘ.prod (Measure.pi fun _ : Fin G => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, normalLogPdf (p.2 g) (μ g p.1) (τ g p.1)) +
            ∑ m : Fin M, ∑ i : Fin (N m),
              maskedNormalLogPdf (missing m i) (y m i) (c m i p.1) (s m i p.1)
                (p.2 (grp m i)) (σ m i p.1))))) := by
    congr 1
    funext p
    congr 2
    exact (multiObsMasked_grouped_logQuad_eq (fun g' => μ g' p.1) (fun g' => τ g' p.1)
      grp missing y (fun m i => c m i p.1) (fun m i => s m i p.1) (fun m i => σ m i p.1) p.2
      (fun g' => hτpos g' p.1) (fun m i => hσpos m i p.1)).symm
  rw [← heq]
  exact hbase

/-- Fiberwise preservation (`IsFiberwiseKernel`) for multi-observation masked `BlockDiag`
Gaussian elimination. -/
theorem logQuad_multiObsMasked_blockDiag_fiberwise {Θ : Type*} [MeasurableSpace Θ]
    (G M : ℕ) (N : Fin M → ℕ)
    (μ τ : Fin G → Θ → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y : ∀ m : Fin M, Fin (N m) → ℝ)
    (c s σ : ∀ m : Fin M, Fin (N m) → Θ → ℝ)
    (hμ : ∀ g, Measurable (μ g)) (hτ : ∀ g, Measurable (τ g))
    (hc : ∀ m i, Measurable (c m i)) (hs : ∀ m i, Measurable (s m i))
    (hσ : ∀ m i, Measurable (σ m i)) :
    IsFiberwiseKernel
      (Kernel.id ×ₖ gaussBlockKernel G
        (fun g θ =>
          (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).b /
          (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P)
        (fun g θ =>
          invPrec (multiObsMaskedGroupLogQuad (fun g' => μ g' θ) (fun g' => τ g' θ) grp missing y
            (fun m i => c m i θ) (fun m i => s m i θ) (fun m i => σ m i θ) g).P)
        (fun g =>
          (measurable_multiObsMaskedGroup_b μ τ grp missing y c s σ hμ hτ hc hs hσ g).div
            (measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ g))
        (fun g =>
          measurable_invPrec
            (measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ g))) :=
  logQuad_blockDiag_fiberwise G _ _
    (measurable_multiObsMaskedGroup_P μ τ grp missing y c s σ hτ hs hσ)
    (measurable_multiObsMaskedGroup_b μ τ grp missing y c s σ hμ hτ hc hs hσ)

/-- Exact Lebesgue marginalization integral over `α ∈ ℝ^G`: integrating the pre-density over
`α : Fin G → ℝ` equals the post-density `exp(∑ g, (q g).marginalLogZ)` pointwise in `θ`. -/
theorem logQuad_multiObsMasked_blockDiag_marginal_lintegral {G M : ℕ} {N : Fin M → ℕ}
    (μ τ : Fin G → ℝ)
    (grp : ∀ m : Fin M, Fin (N m) → Fin G)
    (missing : ∀ m : Fin M, Fin (N m) → Bool)
    (y c s σ : ∀ m : Fin M, Fin (N m) → ℝ)
    (hτ : ∀ g, 0 < τ g) (hσ : ∀ m i, 0 < σ m i) :
    ∫⁻ α : Fin G → ℝ,
      ENNReal.ofReal (Real.exp
        ((∑ g : Fin G, normalLogPdf (α g) (μ g) (τ g)) +
          ∑ m : Fin M, ∑ i : Fin (N m),
            maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i)
              (α (grp m i)) (σ m i)))
      ∂(Measure.pi fun _ : Fin G => (volume : Measure ℝ)) =
    ENNReal.ofReal (Real.exp
      (∑ g : Fin G, (multiObsMaskedGroupLogQuad μ τ grp missing y c s σ g).marginalLogZ)) := by
  let q := multiObsMaskedGroupLogQuad μ τ grp missing y c s σ
  have hrew := logQuad_multiObsMasked_blockDiag_sound (Measure.dirac ()) G M N
    (fun g _ => μ g) (fun g _ => τ g) grp missing y
    (fun m i _ => c m i) (fun m i _ => s m i) (fun m i _ => σ m i)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ _ => measurable_const) (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun g _ => hτ g) (fun m i _ => hσ m i)
  have huniv := hrew.preserves_univ
  have hpre :
      ((Measure.dirac ()).prod (Measure.pi fun _ : Fin G => (volume : Measure ℝ))).withDensity
        (fun p => ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, normalLogPdf (p.2 g) (μ g) (τ g)) +
            ∑ m : Fin M, ∑ i : Fin (N m),
              maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i)
                (p.2 (grp m i)) (σ m i)))) Set.univ =
      ∫⁻ α : Fin G → ℝ,
        ENNReal.ofReal (Real.exp
          ((∑ g : Fin G, normalLogPdf (α g) (μ g) (τ g)) +
            ∑ m : Fin M, ∑ i : Fin (N m),
              maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i)
                (α (grp m i)) (σ m i)))
        ∂(Measure.pi fun _ : Fin G => (volume : Measure ℝ)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      MeasureTheory.lintegral_prod]
    · simp only [lintegral_dirac]
    · refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)).aemeasurable
      have heq_fn :
          (fun p : Unit × (Fin G → ℝ) =>
            (∑ g : Fin G, normalLogPdf (p.2 g) (μ g) (τ g)) +
              ∑ m : Fin M, ∑ i : Fin (N m),
                maskedNormalLogPdf (missing m i) (y m i) (c m i) (s m i)
                  (p.2 (grp m i)) (σ m i)) =
          (fun p : Unit × (Fin G → ℝ) => ∑ g : Fin G, (q g).eval (p.2 g)) := by
        funext p
        exact multiObsMasked_grouped_logQuad_eq μ τ grp missing y c s σ p.2 hτ hσ
      rw [heq_fn]
      refine Finset.measurable_sum _ fun g _ => ?_
      unfold LogQuad.eval
      fun_prop
  have hpost :
      ((Measure.dirac ()).withDensity
        (fun _ => ENNReal.ofReal (Real.exp (∑ g : Fin G, (q g).marginalLogZ)))) Set.univ =
      ENNReal.ofReal (Real.exp (∑ g : Fin G, (q g).marginalLogZ)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dirac]
  rw [← hpre, ← huniv, hpost]

end NumenomicsPPL
