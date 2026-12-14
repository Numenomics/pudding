import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 — Batch C: Bayesian Statistics Theory Stack (Frozen Spec)

Eight frozen `Prop` targets building out the foundational Bayesian statistics
theory library in `pudding`:

* **C1 (`normal_normal_conjugate_update`)**: Normal–Normal conjugate posterior precision, mean & marginal completion.
* **C2 (`beta_binomial_conjugate_mean`)**: Beta–Binomial posterior mean convex-combination & variance bound.
* **C3 (`gamma_poisson_conjugate_update`)**: Gamma–Poisson conjugate density identity, mean & variance.
* **C4 (`hellinger_tv_sandwich`)**: Hellinger–TV sandwich inequality `H² ≤ TV ≤ √2 · H`.
* **C5 (`log_zhat_jensen_bias`)**: exact Jensen negative-bias of `log Ẑ` (`E[log Ẑ] ≤ log E[Ẑ]`).
* **C6 (`gaussian_1d_kl_closed_form`)**: 1D Gaussian KL non-negativity and zero-iff-equal characterization.
* **C7 (`mutual_info_nonneg_finite`)**: finite-space mutual information non-negativity.
* **C8 (`bayes_rule_finite_normalization`)**: finite Bayes' rule normalization and prior = expected posterior.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3BayesTheorySpec

/-! ## C1. Normal–Normal conjugate posterior update -/

def normal_normal_conjugate_update : Prop :=
  ∀ {n : ℕ} (μ₀ τ₀ τ θ : ℝ) (y : Fin n → ℝ),
    0 < τ₀ → 0 < τ →
    let τn := τ₀ + (n : ℝ) * τ
    let μn := (τ₀ * μ₀ + τ * ∑ i, y i) / τn
    0 < τn ∧
    τ₀ * (θ - μ₀) ^ 2 + τ * ∑ i, (y i - θ) ^ 2 =
      τn * (θ - μn) ^ 2 + (τ₀ * μ₀ ^ 2 + τ * ∑ i, y i ^ 2 - τn * μn ^ 2)

/-! ## C2. Beta–Binomial conjugate posterior mean & variance shrinkage -/

def beta_binomial_conjugate_mean : Prop :=
  ∀ (α β : ℝ) (n k : ℕ),
    0 < α → 0 < β → 0 < n → k ≤ n →
    let priorMean := α / (α + β)
    let mle := (k : ℝ) / (n : ℝ)
    let postMean := (α + (k : ℝ)) / (α + β + (n : ℝ))
    let w := (α + β) / (α + β + (n : ℝ))
    let postVar := (α + (k : ℝ)) * (β + ((n - k : ℕ) : ℝ)) /
      ((α + β + (n : ℝ)) ^ 2 * (α + β + (n : ℝ) + 1))
    0 < w ∧ w < 1 ∧
    postMean = w * priorMean + (1 - w) * mle ∧
    postVar ≤ 1 / (4 * (α + β + (n : ℝ) + 1))

/-! ## C3. Gamma–Poisson conjugate density identity -/

def gamma_poisson_conjugate_update : Prop :=
  ∀ {n : ℕ} (α β lam : ℝ) (y : Fin n → ℕ),
    0 < α → 0 < β → 0 < lam →
    let S : ℕ := ∑ i, y i
    lam ^ (α - 1) * Real.exp (-(β * lam)) * (∏ i, lam ^ (y i) * Real.exp (-lam)) =
      lam ^ (α + (S : ℝ) - 1) * Real.exp (-((β + (n : ℝ)) * lam))

/-! ## C4. Hellinger–TV sandwich inequality -/

def hellinger_tv_sandwich : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ),
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 ≤ q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => Real.sqrt (p x * q x)) μ →
    let H2 := (1 / 2 : ℝ) * ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 ∂μ
    let TV := (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ
    H2 = 1 - ∫ x, Real.sqrt (p x * q x) ∂μ ∧
    H2 ≤ TV ∧
    TV ^ 2 ≤ 2 * H2

/-! ## C5. Exact Jensen negative-bias of log Ẑ -/

def log_zhat_jensen_bias : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Zhat : Ω → ℝ),
    (∀ x, 0 < Zhat x) →
    Integrable Zhat μ →
    Integrable (fun x => Real.log (Zhat x)) μ →
    (∫ x, Real.log (Zhat x) ∂μ) ≤ Real.log (∫ x, Zhat x ∂μ)

/-! ## C6. 1D Gaussian KL divergence non-negativity & zero-iff-equal -/

def gaussian_1d_kl_closed_form : Prop :=
  ∀ (μ₁ μ₂ σ₁ σ₂ : ℝ),
    0 < σ₁ → 0 < σ₂ →
    let kl := Real.log (σ₂ / σ₁) + (σ₁ ^ 2 + (μ₁ - μ₂) ^ 2) / (2 * σ₂ ^ 2) - 1 / 2
    0 ≤ kl ∧ (kl = 0 ↔ μ₁ = μ₂ ∧ σ₁ = σ₂)

/-! ## C7. Finite-space mutual information non-negativity -/

def mutual_info_nonneg_finite : Prop :=
  ∀ {n m : ℕ} (p : Fin n → Fin m → ℝ),
    (∀ i j, 0 < p i j) →
    (∑ i, ∑ j, p i j) = 1 →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    let pY : Fin m → ℝ := fun j => ∑ i, p i j
    0 ≤ ∑ i, ∑ j, p i j * Real.log (p i j / (pX i * pY j))

/-! ## C8. Finite Bayes' rule normalization & prior = expected posterior -/

def bayes_rule_finite_normalization : Prop :=
  ∀ {n m : ℕ} (prior : Fin n → ℝ) (lik : Fin n → Fin m → ℝ),
    (∀ i, 0 ≤ prior i) →
    (∑ i, prior i) = 1 →
    (∀ i j, 0 ≤ lik i j) →
    (∀ i, ∑ j, lik i j = 1) →
    let Z : Fin m → ℝ := fun j => ∑ i, prior i * lik i j
    let post : Fin m → Fin n → ℝ := fun j i => if Z j = 0 then 0 else prior i * lik i j / Z j
    (∑ j, Z j) = 1 ∧
    (∀ j, 0 < Z j → (∑ i, post j i) = 1) ∧
    (∀ i, (∑ j, Z j * post j i) = prior i)

end CascadeVNext.Phase3BayesTheorySpec
