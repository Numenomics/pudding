import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 4 — Batch K: Bayesian Asymptotics, DPI & Variance Bounds (Frozen Spec)

Eight frozen `Prop` targets covering Normal–Normal posterior contraction &
frequentist MSE, finite KL/TV Data Processing Inequalities, correlation bounds,
uncorrelated sum variance, Popoviciu's bound, and Dirichlet marginal variance:

* **K1 (`bernstein_von_mises_normal_variance`)**: exact `1/(nτ)` posterior variance contraction in Normal–Normal model.
* **K2 (`posterior_consistency_normal_mse`)**: exact frequentist bias² + variance MSE of Normal–Normal Bayes estimator.
* **K3 (`kl_data_processing_finite`)**: Data Processing Inequality for finite-state KL divergence.
* **K4 (`tv_data_processing_finite`)**: Data Processing Inequality for finite-state TV distance.
* **K5 (`cauchy_schwarz_cov_bound`)**: `Cov(X, Y)² ≤ Var(X) · Var(Y)` for `X, Y ∈ L²(μ)`.
* **K6 (`variance_sum_uncorrelated`)**: `Var(∑ X_i) = ∑ Var(X_i)` for pairwise uncorrelated `L²` variables.
* **K7 (`popoviciu_variance_bound`)**: `Var(X) ≤ (b - a)² / 4` for `X ∈ [a, b]` on a probability space.
* **K8 (`dirichlet_marginal_variance_sum`)**: Dirichlet marginal variance bounds and sum identity.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3AsymptoticsSpec

/-! ## K1. Normal–Normal posterior variance contraction -/

def bernstein_von_mises_normal_variance : Prop :=
  ∀ (τ₀ τ : ℝ) (n : ℕ),
    0 < τ₀ → 0 < τ → 0 < n →
    let σnSq := 1 / (τ₀ + (n : ℝ) * τ)
    0 < σnSq ∧
    σnSq < 1 / ((n : ℝ) * τ) ∧
    1 / τ - (n : ℝ) * σnSq = τ₀ / (τ * (τ₀ + (n : ℝ) * τ))

/-! ## K2. Exact frequentist MSE of Normal–Normal Bayes estimator -/

def posterior_consistency_normal_mse : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ybar : Ω → ℝ) (θ μ₀ τ₀ τ : ℝ) (n : ℕ),
    0 < τ₀ → 0 < τ → 0 < n →
    MemLp ybar 2 μ →
    (∫ x, ybar x ∂μ) = θ →
    (∫ x, (ybar x - θ) ^ 2 ∂μ) = 1 / ((n : ℝ) * τ) →
    let τn := τ₀ + (n : ℝ) * τ
    let θHat : Ω → ℝ := fun x => (τ₀ * μ₀ + (n : ℝ) * τ * ybar x) / τn
    (∫ x, (θHat x - θ) ^ 2 ∂μ) = (τ₀ ^ 2 * (μ₀ - θ) ^ 2 + (n : ℝ) * τ) / τn ^ 2

/-! ## K3. Finite-state KL Data Processing Inequality -/

def kl_data_processing_finite : Prop :=
  ∀ {n m : ℕ} (p q : Fin n → ℝ) (K : Fin n → Fin m → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    (∀ j, 0 < ∑ i, p i * K i j) →
    (∀ j, 0 < ∑ i, q i * K i j) →
    (∑ j, (∑ i, p i * K i j) * Real.log ((∑ i, p i * K i j) / (∑ i, q i * K i j))) ≤
      (∑ i, p i * Real.log (p i / q i))

/-! ## K4. Finite-state TV Data Processing Inequality -/

def tv_data_processing_finite : Prop :=
  ∀ {n m : ℕ} (p q : Fin n → ℝ) (K : Fin n → Fin m → ℝ),
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    ((1 / 2 : ℝ) * ∑ j, |(∑ i, p i * K i j) - (∑ i, q i * K i j)|) ≤
      ((1 / 2 : ℝ) * ∑ i, |p i - q i|)

/-! ## K5. Covariance Cauchy–Schwarz inequality in L²(μ) -/

def cauchy_schwarz_cov_bound : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    MemLp X 2 μ → MemLp Y 2 μ →
    let mX := ∫ x, X x ∂μ
    let mY := ∫ x, Y x ∂μ
    (∫ x, (X x - mX) * (Y x - mY) ∂μ) ^ 2 ≤
      (∫ x, (X x - mX) ^ 2 ∂μ) * (∫ x, (Y x - mY) ^ 2 ∂μ)

/-! ## K6. Variance of a sum of pairwise uncorrelated L² random variables -/

def variance_sum_uncorrelated : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → ℝ),
    (∀ i, MemLp (X i) 2 μ) →
    let m : Fin n → ℝ := fun i => ∫ x, X i x ∂μ
    (∀ i j, i ≠ j → (∫ x, (X i x - m i) * (X j x - m j) ∂μ) = 0) →
    (∫ x, ((∑ i, X i x) - (∑ i, m i)) ^ 2 ∂μ) = ∑ i, ∫ x, (X i x - m i) ^ 2 ∂μ

/-! ## K7. Popoviciu's variance bound Var(X) ≤ (b - a)² / 4 -/

def popoviciu_variance_bound : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b : ℝ),
    a ≤ b →
    Measurable X →
    (∀ x, a ≤ X x ∧ X x ≤ b) →
    let m := ∫ x, X x ∂μ
    (∫ x, (X x - m) ^ 2 ∂μ) ≤ (b - a) ^ 2 / 4

/-! ## K8. Dirichlet marginal variance bounds and sum identity -/

def dirichlet_marginal_variance_sum : Prop :=
  ∀ {K : ℕ} (α : Fin K → ℝ),
    0 < K →
    (∀ k, 0 < α k) →
    let α₀ : ℝ := ∑ k, α k
    let p : Fin K → ℝ := fun k => α k / α₀
    let v : Fin K → ℝ := fun k => p k * (1 - p k) / (α₀ + 1)
    (∀ k, 0 ≤ v k ∧ v k ≤ 1 / (4 * (α₀ + 1))) ∧
    (∑ k, v k) = (1 - ∑ k, p k ^ 2) / (α₀ + 1) ∧
    (∑ k, v k) ≤ (1 - 1 / (K : ℝ)) / (α₀ + 1)

end CascadeVNext.Phase3AsymptoticsSpec
