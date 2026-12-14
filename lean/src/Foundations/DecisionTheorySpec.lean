import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 3 — Batch H: Bayesian Decision Theory & Proper Scoring Rules (Frozen Spec)

Eight frozen `Prop` targets formalizing proper scoring rules, Bayes decision
optimality, minimax–Bayes, quantile/pinball loss, Murphy decomposition, and
convex-loss Rao–Blackwellization:

* **H1 (`brier_score_strictly_proper`)**: Brier score strict propriety `(q - p)² ≥ 0`.
* **H2 (`log_score_strictly_proper`)**: finite logarithmic score strict propriety.
* **H3 (`bayes_risk_optimal_action_finite`)**: pointwise posterior-loss minimization minimizes Bayes risk.
* **H4 (`minimax_le_bayes_risk`)**: Bayes risk ≤ worst-case risk (minimax–Bayes theorem).
* **H5 (`quantile_loss_pinball_optimal`)**: pinball loss `ρ_τ` is minimized by any `τ`-quantile.
* **H6 (`quadratic_loss_vector_mean`)**: vector squared-error Bayes risk minimized by posterior mean vector.
* **H7 (`brier_calibration_refinement_finite`)**: Murphy calibration–refinement decomposition of Brier score.
* **H8 (`rao_blackwell_convex_loss_finite`)**: finite-partition Rao–Blackwell theorem for convex losses.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3DecisionTheorySpec

/-! ## H1. Brier score is strictly proper -/

def brier_score_strictly_proper : Prop :=
  ∀ (p q : ℝ),
    let expBrier := fun r => p * (r - 1) ^ 2 + (1 - p) * r ^ 2
    expBrier q - expBrier p = (q - p) ^ 2 ∧
    expBrier p ≤ expBrier q ∧
    (expBrier q = expBrier p ↔ q = p)

/-! ## H2. Logarithmic scoring rule is strictly proper -/

def log_score_strictly_proper : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    (∑ i, p i * (-Real.log (p i))) ≤ (∑ i, p i * (-Real.log (q i))) ∧
    ((∑ i, p i * (-Real.log (q i))) = (∑ i, p i * (-Real.log (p i))) ↔ ∀ i, q i = p i)

/-! ## H3. Pointwise posterior-loss minimization minimizes Bayes risk -/

def bayes_risk_optimal_action_finite : Prop :=
  ∀ {Θ X A : Type*} [Fintype Θ] [Fintype X]
    (joint : Θ → X → ℝ) (L : Θ → A → ℝ) (δStar δ : X → A),
    (∀ θ x, 0 ≤ joint θ x) →
    (∀ x a, (∑ θ, joint θ x * L θ (δStar x)) ≤ (∑ θ, joint θ x * L θ a)) →
    (∑ θ, ∑ x, joint θ x * L θ (δStar x)) ≤ (∑ θ, ∑ x, joint θ x * L θ (δ x))

/-! ## H4. Fundamental minimax–Bayes inequality -/

def minimax_le_bayes_risk : Prop :=
  ∀ {Θ : Type*} [Fintype Θ] (prior : Θ → ℝ) (R : Θ → ℝ) (M : ℝ),
    (∀ θ, 0 ≤ prior θ) →
    (∑ θ, prior θ) = 1 →
    (∀ θ, R θ ≤ M) →
    (∑ θ, prior θ * R θ) ≤ M

/-! ## H5. Pinball / quantile loss is minimized by any τ-quantile -/

def pinballLoss (τ u : ℝ) : ℝ :=
  if 0 ≤ u then τ * u else (τ - 1) * u

def quantile_loss_pinball_optimal : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (τ q c : ℝ),
    0 < τ → τ < 1 →
    Measurable X →
    Integrable X μ →
    τ ≤ μ.real {x | X x ≤ q} →
    1 - τ ≤ μ.real {x | q ≤ X x} →
    (∫ x, pinballLoss τ (X x - q) ∂μ) ≤ (∫ x, pinballLoss τ (X x - c) ∂μ)

/-! ## H6. Vector squared-error Bayes risk minimized by posterior mean vector -/

def quadratic_loss_vector_mean : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (X : Ω → Fin d → ℝ) (c : Fin d → ℝ),
    (∀ j, MemLp (fun x => X x j) 2 μ) →
    let m : Fin d → ℝ := fun j => ∫ x, X x j ∂μ
    (∫ x, ∑ j, (X x j - c j) ^ 2 ∂μ) =
      (∫ x, ∑ j, (X x j - m j) ^ 2 ∂μ) + (∑ j, (m j - c j) ^ 2) ∧
    (∫ x, ∑ j, (X x j - m j) ^ 2 ∂μ) ≤ (∫ x, ∑ j, (X x j - c j) ^ 2 ∂μ)

/-! ## H7. Murphy calibration–refinement decomposition of Brier score -/

def brier_calibration_refinement_finite : Prop :=
  ∀ {K : ℕ} (w f ybar : Fin K → ℝ),
    (∀ k, 0 ≤ w k) →
    (∑ k, w k) = 1 →
    let brier : ℝ := ∑ k, w k * (ybar k * (f k - 1) ^ 2 + (1 - ybar k) * (f k) ^ 2)
    let calib : ℝ := ∑ k, w k * (f k - ybar k) ^ 2
    let refine : ℝ := ∑ k, w k * (ybar k * (1 - ybar k))
    brier = calib + refine

/-! ## H8. Finite-partition Rao–Blackwell theorem for convex losses -/

def rao_blackwell_convex_loss_finite : Prop :=
  ∀ {n m : ℕ} (p : Fin n → Fin m → ℝ) (δ : Fin n → Fin m → ℝ) (L : ℝ → ℝ),
    ConvexOn ℝ Set.univ L →
    (∀ i j, 0 ≤ p i j) →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    (∀ i, 0 < pX i) →
    let δHat : Fin n → ℝ := fun i => (∑ j, p i j * δ i j) / pX i
    (∑ i, pX i * L (δHat i)) ≤ (∑ i, ∑ j, p i j * L (δ i j))

end CascadeVNext.Phase3DecisionTheorySpec
