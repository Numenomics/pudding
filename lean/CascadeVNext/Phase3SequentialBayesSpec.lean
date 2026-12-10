/-
  Cascade vNext — Phase 3 Wave 8 Batch V Frozen Specification
  ============================================================

  Sequential analysis, martingales, bandits & calibration (V1–V8):
    V1: 2-step finite optional stopping theorem for martingales
    V2: 2-step finite Doob's maximal inequality for nonnegative submartingales
    V3: Bayesian bandit simple regret nonnegativity & optimality characterization
    V4: UCB1 Hoeffding confidence radius monotonicity & optimism
    V5: Hedge / exponential weights 1-step potential inequality
    V6: Finite-sample conformal prediction coverage bound
    V7: Expected Calibration Error (ECE) squared ≤ Brier calibration term
    V8: Savage–Dickey / Normal–Normal Bayes factor Occam's razor & monotonicity

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3SequentialBayesSpec

open scoped BigOperators

/-- V1: 2-step finite optional stopping theorem for martingales.
For a 2-step filtration `(i, j)` with `p(i) q(i, j)` and a martingale
(`∑_j q(i, j) M₂(i, j) = M₁(i)`, `∑_i p(i) M₁(i) = M₀`), stopping at step 1 on `A`
and step 2 on `Aᶜ` preserves expectation `M₀`. -/
def OptionalStoppingTwoStepFiniteProp : Prop :=
  ∀ {m n : ℕ} (p : Fin m → ℝ) (q : Fin m → Fin n → ℝ)
    (M₀ : ℝ) (M₁ : Fin m → ℝ) (M₂ : Fin m → Fin n → ℝ) (A : Finset (Fin m)),
    (∀ i, ∑ j, q i j = 1) →
    (∀ i, ∑ j, q i j * M₂ i j = M₁ i) →
    (∑ i, p i * M₁ i = M₀) →
    ∑ i, p i * (if i ∈ A then M₁ i else ∑ j, q i j * M₂ i j) = M₀

/-- V2: 2-step finite Doob's maximal inequality for nonnegative submartingales.
If `X₁, X₂ ≥ 0` and `∑_j q(i, j) X₂(i, j) ≥ X₁(i)`, then for `t > 0`,
`t * P(max(X₁, X₂) ≥ t) ≤ E[X₂]`. -/
def DoobMaximalTwoStepSubmartingaleProp : Prop :=
  ∀ {m n : ℕ} (p : Fin m → ℝ) (q : Fin m → Fin n → ℝ)
    (X₁ : Fin m → ℝ) (X₂ : Fin m → Fin n → ℝ) (t : ℝ),
    0 < t →
    (∀ i, 0 ≤ p i) →
    (∀ i j, 0 ≤ q i j) →
    (∀ i, ∑ j, q i j = 1) →
    (∀ i, 0 ≤ X₁ i) →
    (∀ i j, 0 ≤ X₂ i j) →
    (∀ i, X₁ i ≤ ∑ j, q i j * X₂ i j) →
    t * (∑ i, ∑ j, if t ≤ max (X₁ i) (X₂ i j) then p i * q i j else 0) ≤
      ∑ i, ∑ j, p i * q i j * X₂ i j

/-- V3: Bayesian bandit simple regret nonnegativity and zero-regret characterization. -/
def BanditSimpleRegretOptimalityProp : Prop :=
  ∀ {K : ℕ} (μ π : Fin K → ℝ) (aStar : Fin K),
    (∀ a, μ a ≤ μ aStar) →
    (∀ a, 0 ≤ π a) →
    (0 ≤ ∑ a, π a * (μ aStar - μ a)) ∧
    ((∑ a, π a * (μ aStar - μ a) = 0) ↔ ∀ a, 0 < π a → μ a = μ aStar)

/-- V4: UCB1 Hoeffding confidence radius monotonicity and optimism. -/
def UcbHoeffdingRadiusMonotonicityProp : Prop :=
  ∀ (t μHat μ : ℝ) (n₁ n₂ : ℕ),
    2 ≤ t →
    0 < n₁ →
    n₁ < n₂ →
    let r : ℕ → ℝ := fun n => Real.sqrt (2 * Real.log t / (n : ℝ))
    (0 < r n₁) ∧
    (r n₂ < r n₁) ∧
    (|μHat - μ| ≤ r n₁ → μ ≤ μHat + r n₁ ∧ μHat + r n₁ ≤ μ + 2 * r n₁)

/-- V5: Hedge / Multiplicative Weights 1-step potential inequality.
For `ℓ_i ∈ [0, 1]` and `η > 0`, `log (∑ w_i exp(-η ℓ_i)) ≤ -(1 - exp(-η)) ∑ w_i ℓ_i`. -/
def HedgeExponentialWeightsPotentialProp : Prop :=
  ∀ {n : ℕ} (w ℓ : Fin n → ℝ) (η : ℝ),
    0 < η →
    (∀ i, 0 ≤ w i) →
    (∑ i, w i = 1) →
    (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1) →
    Real.log (∑ i, w i * Real.exp (-η * ℓ i)) ≤
      -(1 - Real.exp (-η)) * (∑ i, w i * ℓ i)

/-- V6: Finite-sample conformal prediction coverage bound.
If at most `n + 1 - k` of `n + 1` scores strictly exceed threshold `t`,
then the empirical coverage `|{i | s_i ≤ t}| / (n + 1)` is at least `k / (n + 1)`. -/
def ConformalPredictionFiniteCoverageProp : Prop :=
  ∀ {n k : ℕ} (s : Fin (n + 1) → ℝ) (t : ℝ),
    k ≤ n + 1 →
    (Finset.univ.filter (fun i => t < s i)).card ≤ n + 1 - k →
    (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      ((Finset.univ.filter (fun i => s i ≤ t)).card : ℝ) / ((n + 1 : ℕ) : ℝ)

/-- V7: Expected Calibration Error (ECE) squared is bounded by the Brier calibration term. -/
def EceSquaredLeBrierCalibrationProp : Prop :=
  ∀ {B : ℕ} (w q p : Fin B → ℝ),
    (∀ b, 0 ≤ w b) →
    (∑ b, w b = 1) →
    (∑ b, w b * |q b - p b|) ^ 2 ≤ ∑ b, w b * (q b - p b) ^ 2

/-- V8: Savage–Dickey / Normal–Normal Bayes factor Occam's razor and monotonicity in `x²`. -/
def NormalNormalBayesFactorOccamProp : Prop :=
  ∀ (σ2 τ2 x₁ x₂ : ℝ),
    0 < σ2 →
    0 < τ2 →
    let logBF : ℝ → ℝ := fun x =>
      (1 / 2) * Real.log (σ2 / (σ2 + τ2)) +
        (1 / 2) * (x ^ 2 / σ2) * (τ2 / (σ2 + τ2))
    (logBF 0 < 0) ∧
    (x₁ ^ 2 < x₂ ^ 2 → logBF x₁ < logBF x₂)

end CascadeVNext.Phase3SequentialBayesSpec
