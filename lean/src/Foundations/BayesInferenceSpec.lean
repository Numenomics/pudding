/-
  Cascade vNext — Phase 3 Wave 6 Batch P Frozen Specification
  ============================================================

  Classical & modern Bayesian inference and e-values (P1–P8):
    P1: Laplace's rule of succession (bounds & shrinkage identity)
    P2: Normal–Normal sequential updating order-invariance
    P3: Bayesian model averaging (BMA) Law of Total Variance
    P4: Normal–Normal empirical Bayes risk dominance over MLE and prior mean
    P5: Conjugate Dirichlet–Categorical posterior predictive & shrinkage
    P6: Predictive cross-entropy KL decomposition & Bayes optimality
    P7: Likelihood ratio e-value identity & Markov / Ville 1-step validity
    P8: E-value closure under convex combinations and independent products

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3BayesInferenceSpec

open scoped BigOperators

/-- P1: Laplace's rule of succession.
Under a Uniform(0,1) = Beta(1,1) prior, after `k` successes in `n` trials,
the posterior predictive probability `(k + 1) / (n + 2)` lies strictly in `(0, 1)`
and for `n > 0` is a convex combination of `1/2` and `k/n`. -/
def LaplaceRuleOfSuccessionProp : Prop :=
  ∀ (k n : ℕ),
    k ≤ n →
    let p : ℝ := ((k : ℝ) + 1) / ((n : ℝ) + 2)
    (0 < p ∧ p < 1) ∧
    (0 < n →
      p = (2 / ((n : ℝ) + 2)) * (1 / 2) +
            ((n : ℝ) / ((n : ℝ) + 2)) * ((k : ℝ) / (n : ℝ)))

/-- P2: Normal–Normal sequential updating order-invariance.
Updating a Normal(`μ₀, τ₀`) prior sequentially with `(x₁, τ₁)` then `(x₂, τ₂)`
yields the same posterior precision and mean as updating in reverse order or in a batch. -/
def NormalNormalSequentialInvarianceProp : Prop :=
  ∀ (μ₀ τ₀ x₁ τ₁ x₂ τ₂ : ℝ),
    0 < τ₀ →
    0 < τ₁ →
    0 < τ₂ →
    let τ12 : ℝ := (τ₀ + τ₁) + τ₂
    let μ1 : ℝ := (τ₀ * μ₀ + τ₁ * x₁) / (τ₀ + τ₁)
    let μ12 : ℝ := ((τ₀ + τ₁) * μ1 + τ₂ * x₂) / τ12
    let τ21 : ℝ := (τ₀ + τ₂) + τ₁
    let μ2 : ℝ := (τ₀ * μ₀ + τ₂ * x₂) / (τ₀ + τ₂)
    let μ21 : ℝ := ((τ₀ + τ₂) * μ2 + τ₁ * x₁) / τ21
    τ12 = τ21 ∧
    μ12 = (τ₀ * μ₀ + τ₁ * x₁ + τ₂ * x₂) / (τ₀ + τ₁ + τ₂) ∧
    μ12 = μ21

/-- P3: Bayesian model averaging (BMA) Law of Total Variance.
The BMA predictive variance equals within-model variance plus between-model variance. -/
def BmaLawOfTotalVarianceProp : Prop :=
  ∀ {K : ℕ} (w μ v : Fin K → ℝ),
    (∀ k, 0 ≤ w k) →
    (∑ k, w k = 1) →
    (∀ k, 0 ≤ v k) →
    let μBMA : ℝ := ∑ k, w k * μ k
    let vWithin : ℝ := ∑ k, w k * v k
    let vBetween : ℝ := ∑ k, w k * (μ k - μBMA) ^ 2
    (0 ≤ vBetween) ∧
    (vWithin ≤ vWithin + vBetween) ∧
    (∑ k, w k * (v k + (μ k) ^ 2) - μBMA ^ 2 = vWithin + vBetween)

/-- P4: Normal–Normal empirical Bayes risk dominance.
The Bayes risk of the shrinkage estimator `B X` (`B = τ² / (τ² + σ²)`) equals
`σ² τ² / (τ² + σ²)`, strictly beating both the MLE risk `σ²` and prior-mean risk `τ²`. -/
def NormalNormalEmpiricalBayesRiskDominanceProp : Prop :=
  ∀ (σ2 τ2 : ℝ),
    0 < σ2 →
    0 < τ2 →
    let B : ℝ := τ2 / (τ2 + σ2)
    let rEB : ℝ := B ^ 2 * σ2 + (1 - B) ^ 2 * τ2
    rEB = σ2 * τ2 / (τ2 + σ2) ∧
    rEB < σ2 ∧
    rEB < τ2

/-- P5: Conjugate Dirichlet–Categorical posterior predictive & shrinkage.
Posterior predictive weights `(α_k + c_k) / (S + N)` are strictly positive, sum to 1,
and when `N > 0` are a convex combination of prior means and empirical frequencies. -/
def DirichletCategoricalPosteriorPredictiveProp : Prop :=
  ∀ {K : ℕ} (α c : Fin K → ℝ),
    0 < K →
    (∀ k, 0 < α k) →
    (∀ k, 0 ≤ c k) →
    let S : ℝ := ∑ k, α k
    let N : ℝ := ∑ k, c k
    let pHat : Fin K → ℝ := fun k => (α k + c k) / (S + N)
    (∀ k, 0 < pHat k) ∧
    (∑ k, pHat k = 1) ∧
    (0 < N → ∀ k, pHat k = (S / (S + N)) * (α k / S) + (N / (S + N)) * (c k / N))

/-- P6: Predictive cross-entropy KL decomposition and Bayes optimality.
Expected log-loss equals Shannon entropy plus KL divergence, so the true distribution
minimizes predictive cross-entropy. -/
def PredictiveCrossEntropyKLDecompositionProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    (∑ i, p i * (-Real.log (q i)) =
      (∑ i, p i * (-Real.log (p i))) + ∑ i, p i * Real.log (p i / q i)) ∧
    (∑ i, p i * (-Real.log (p i)) ≤ ∑ i, p i * (-Real.log (q i)))

/-- P7: Likelihood ratio e-value identity and 1-step Markov / Ville validity.
Under the null `p₀`, the likelihood ratio `L = p₁ / p₀` has mean 1 and
`P_{p₀}(L ≥ 1/α) ≤ α` for any `α > 0`. -/
def LikelihoodRatioEValueAndMarkovProp : Prop :=
  ∀ {n : ℕ} (p0 p1 : Fin n → ℝ) (α : ℝ),
    (∀ i, 0 < p0 i) →
    (∀ i, 0 ≤ p1 i) →
    (∑ i, p0 i = 1) →
    (∑ i, p1 i = 1) →
    0 < α →
    let L : Fin n → ℝ := fun i => p1 i / p0 i
    (∑ i, p0 i * L i = 1) ∧
    (∑ i ∈ Finset.univ.filter (fun i => 1 / α ≤ L i), p0 i ≤ α)

/-- P8: E-value closure under convex combinations and independent products. -/
def EValueConvexAndProductClosureProp : Prop :=
  (∀ {K n : ℕ} (p : Fin n → ℝ) (w : Fin K → ℝ) (E : Fin K → Fin n → ℝ),
      (∀ k, 0 ≤ w k) →
      (∑ k, w k = 1) →
      (∀ k, ∑ i, p i * E k i ≤ 1) →
      ∑ i, p i * (∑ k, w k * E k i) ≤ 1) ∧
  (∀ {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) (E1 : Fin m → ℝ) (E2 : Fin n → ℝ),
      (∀ i, 0 ≤ p i) →
      (∀ j, 0 ≤ q j) →
      (∀ i, 0 ≤ E1 i) →
      (∀ j, 0 ≤ E2 j) →
      (∑ i, p i * E1 i ≤ 1) →
      (∑ j, q j * E2 j ≤ 1) →
      ∑ i, ∑ j, (p i * q j) * (E1 i * E2 j) ≤ 1)

end CascadeVNext.Phase3BayesInferenceSpec
