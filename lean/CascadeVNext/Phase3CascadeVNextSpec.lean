import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 3 — Batch G: Bridge Sampling, MLMC, Resampling & AIS (Frozen Spec)

Eight frozen `Prop` targets advancing Cascade vNext's theoretical foundations:

* **G1 (`optimal_bridge_sampling_mse`)**: Meng–Wong optimal bridge function `α* = 1 / (s₁ p₁ + s₂ p₂)`.
* **G2 (`multilevel_mc_optimal_allocation`)**: Giles MLMC optimal sample allocation under budget `∑ N_ℓ C_ℓ ≤ B`.
* **G3 (`stein_gaussian_identity_1d`)**: 1D Gaussian Stein identity on finite-support / vanishing-boundary `C¹` functions.
* **G4 (`residual_resampling_variance_le_multinomial`)**: residual resampling variance ≤ multinomial resampling variance for every `f`.
* **G5 (`log_concave_superlevel_convex`)**: superlevel sets of concave log-densities are convex, and global-max characterization.
* **G6 (`laplace_quadratic_sandwich`)**: `m`-strongly-concave / `M`-smooth log-density quadratic sandwich around mode `x*`.
* **G7 (`f_divergence_dpi_finite`)**: general Data Processing Inequality for any finite-state `f`-divergence.
* **G8 (`tempered_ais_jarzynski_unbiased`)**: exact finite-state AIS / Jarzynski unbiasedness `E[W] = Z_T / Z_0`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3CascadeVNextSpec

/-! ## G1. Meng–Wong optimal bridge sampling function -/

def optimal_bridge_sampling_mse : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p₁ p₂ α : Ω → ℝ) (s₁ s₂ : ℝ),
    0 < s₁ → 0 < s₂ →
    (∀ x, 0 < p₁ x) → (∀ x, 0 < p₂ x) → (∀ x, 0 < α x) →
    let denom : Ω → ℝ := fun x => s₁ * p₁ x + s₂ * p₂ x
    Integrable (fun x => α x * p₁ x * p₂ x) μ →
    Integrable (fun x => α x ^ 2 * p₁ x * p₂ x * denom x) μ →
    Integrable (fun x => p₁ x * p₂ x / denom x) μ →
    0 < ∫ x, p₁ x * p₂ x / denom x ∂μ →
    0 < ∫ x, α x * p₁ x * p₂ x ∂μ →
    (1 / ∫ x, p₁ x * p₂ x / denom x ∂μ) ≤
      (∫ x, α x ^ 2 * p₁ x * p₂ x * denom x ∂μ) / (∫ x, α x * p₁ x * p₂ x ∂μ) ^ 2

/-! ## G2. Giles Multilevel Monte Carlo (MLMC) optimal budget allocation -/

def multilevel_mc_optimal_allocation : Prop :=
  ∀ {L : ℕ} (V C N : Fin L → ℝ) (B : ℝ),
    0 < L → 0 < B →
    (∀ l, 0 < V l) → (∀ l, 0 < C l) → (∀ l, 0 < N l) →
    (∑ l, N l * C l) ≤ B →
    let S := ∑ l, Real.sqrt (V l * C l)
    let NStar : Fin L → ℝ := fun l => B * Real.sqrt (V l / C l) / S
    S ^ 2 / B ≤ (∑ l, V l / N l) ∧
    (∑ l, NStar l * C l) = B ∧
    (∑ l, V l / NStar l) = S ^ 2 / B

/-! ## G3. 1D Gaussian Stein identity via integration by parts (compact interval) -/

def stein_gaussian_identity_1d : Prop :=
  ∀ (a b : ℝ) (g g' : ℝ → ℝ),
    a ≤ b →
    (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) →
    ContinuousOn g' (Set.Icc a b) →
    g a = 0 → g b = 0 →
    (∫ x in a..b, (g' x - x * g x) * Real.exp (-(x ^ 2 / 2))) = 0

/-! ## G4. Residual resampling variance ≤ multinomial resampling variance -/

def residual_resampling_variance_le_multinomial : Prop :=
  ∀ {n : ℕ} (w f : Fin n → ℝ) (M : ℝ) (k : Fin n → ℕ),
    0 < M →
    (∀ i, 0 ≤ w i) →
    (∑ i, w i) = 1 →
    (∀ i, (k i : ℝ) ≤ M * w i) →
    let r : Fin n → ℝ := fun i => M * w i - (k i : ℝ)
    let R : ℝ := ∑ i, r i
    0 < R →
    let meanW : ℝ := ∑ i, w i * f i
    let meanR : ℝ := (∑ i, r i * f i) / R
    let varMult : ℝ := (1 / M) * ∑ i, w i * (f i - meanW) ^ 2
    let varRes : ℝ := (1 / M ^ 2) * ∑ i, r i * (f i - meanR) ^ 2
    varRes ≤ varMult

/-! ## G5. Concave log-densities have convex superlevel sets -/

def log_concave_superlevel_convex : Prop :=
  ∀ (ℓ : ℝ → ℝ) (c : ℝ),
    ConcaveOn ℝ Set.univ ℓ →
    Convex ℝ {x : ℝ | c ≤ ℓ x}

/-! ## G6. Quadratic sandwich for m-strongly-concave / M-smooth log-densities -/

def laplace_quadratic_sandwich : Prop :=
  ∀ (ℓ ℓ' : ℝ → ℝ) (xStar x m M : ℝ),
    (∀ t, HasDerivAt ℓ (ℓ' t) t) →
    ℓ' xStar = 0 →
    (∀ t, xStar ≤ t → -M * (t - xStar) ≤ ℓ' t ∧ ℓ' t ≤ -m * (t - xStar)) →
    xStar ≤ x →
    ContinuousOn ℓ' (Set.Icc xStar x) →
    ℓ xStar - (M / 2) * (x - xStar) ^ 2 ≤ ℓ x ∧
    ℓ x ≤ ℓ xStar - (m / 2) * (x - xStar) ^ 2

/-! ## G7. General finite-state f-divergence Data Processing Inequality -/

def f_divergence_dpi_finite : Prop :=
  ∀ {n m : ℕ} (f : ℝ → ℝ) (p q : Fin n → ℝ) (K : Fin n → Fin m → ℝ),
    ConvexOn ℝ (Set.Ioi 0) f →
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    (∀ j, 0 < ∑ i, q i * K i j) →
    (∀ j, 0 < ∑ i, p i * K i j) →
    (∑ j, (∑ i, q i * K i j) * f ((∑ i, p i * K i j) / (∑ i, q i * K i j))) ≤
      (∑ i, q i * f (p i / q i))

/-! ## G8. Exact finite-state 2-step AIS / Jarzynski unbiasedness -/

def tempered_ais_jarzynski_unbiased : Prop :=
  ∀ {n : ℕ} (γ₀ γ₁ γ₂ : Fin n → ℝ) (K₁ : Fin n → Fin n → ℝ),
    (∀ i, 0 < γ₀ i) →
    (∀ i, 0 < γ₁ i) →
    (∀ i, 0 ≤ γ₂ i) →
    (∀ i j, 0 ≤ K₁ i j) →
    (∀ i, ∑ j, K₁ i j = 1) →
    (∀ j, ∑ i, γ₁ i * K₁ i j = γ₁ j) →
    let Z₀ := ∑ i, γ₀ i
    let Z₂ := ∑ i, γ₂ i
    (∑ i, ∑ j, (γ₀ i / Z₀) * K₁ i j * ((γ₁ i / γ₀ i) * (γ₂ j / γ₁ j))) = Z₂ / Z₀

end CascadeVNext.Phase3CascadeVNextSpec
