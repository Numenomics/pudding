import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 — Batch B: Optimality & Error Bounds (Frozen Spec)

Eight frozen `Prop` targets covering Bayes risk optimality, variational
inference, importance sampling diagnostics, variance reduction, and divergence
data-processing inequalities:

* **B1 (`posterior_mean_minimizes_mse`)**: exact MSE decomposition and optimality of posterior mean.
* **B2 (`posterior_median_minimizes_mae`)**: L1 Bayes risk optimality of posterior median.
* **B3 (`kl_nonneg_densities`)**: Gibbs' inequality `KL(p ‖ q) ≥ 0`.
* **B4 (`elbo_plus_kl_eq_log_evidence`)**: exact `ELBO(q) + KL(q ‖ p) = log Z` identity.
* **B5 (`kish_ess_bounds`)**: `1 ≤ ESS_Kish(w) ≤ M`, attaining `M` on uniform weights.
* **B6 (`control_variate_optimal_beta`)**: optimal control-variate coefficient and variance reduction.
* **B7 (`antithetic_variance_reduction`)**: variance halving for negatively correlated antithetic pairs.
* **B8 (`chi2_dpi_finite`)**: Data Processing Inequality for finite-state `χ²`-divergence.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3OptBoundsSpec

/-! ## B1. Posterior mean minimizes squared-error Bayes risk -/

def posterior_mean_minimizes_mse : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ),
    MemLp X 2 μ →
    let m := ∫ x, X x ∂μ
    (∫ x, (X x - c) ^ 2 ∂μ) = (∫ x, (X x - m) ^ 2 ∂μ) + (m - c) ^ 2 ∧
    (∫ x, (X x - m) ^ 2 ∂μ) ≤ (∫ x, (X x - c) ^ 2 ∂μ)

/-! ## B2. Posterior median minimizes L1 Bayes risk -/

def posterior_median_minimizes_mae : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (m c : ℝ),
    Measurable X →
    Integrable X μ →
    (1 / 2 : ℝ) ≤ μ.real {x | X x ≤ m} →
    (1 / 2 : ℝ) ≤ μ.real {x | m ≤ X x} →
    (∫ x, |X x - m| ∂μ) ≤ (∫ x, |X x - c| ∂μ)

/-! ## B3. Gibbs' inequality: KL(p ‖ q) ≥ 0 -/

def kl_nonneg_densities : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ),
    (∀ x, 0 < p x) →
    (∀ x, 0 < q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => p x * Real.log (p x / q x)) μ →
    0 ≤ ∫ x, p x * Real.log (p x / q x) ∂μ

/-! ## B4. Variational inference: ELBO(q) + KL(q ‖ p) = log Z -/

def elbo_plus_kl_eq_log_evidence : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q pTilde : Ω → ℝ) (Z : ℝ),
    0 < Z →
    (∀ x, 0 < q x) →
    (∀ x, 0 < pTilde x) →
    Integrable q μ →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => pTilde x / Z) μ →
    (∫ x, pTilde x / Z ∂μ) = 1 →
    Integrable (fun x => q x * Real.log (pTilde x / q x)) μ →
    Integrable (fun x => q x * Real.log (q x / (pTilde x / Z))) μ →
    (∫ x, q x * Real.log (pTilde x / q x) ∂μ) +
      (∫ x, q x * Real.log (q x / (pTilde x / Z)) ∂μ) = Real.log Z ∧
    (∫ x, q x * Real.log (pTilde x / q x) ∂μ) ≤ Real.log Z

/-! ## B5. Kish ESS deterministic bounds: 1 ≤ ESS ≤ M -/

def kish_ess_bounds : Prop :=
  ∀ {M : ℕ} (w : Fin M → ℝ),
    0 < M →
    (∀ i, 0 ≤ w i) →
    0 < ∑ i, w i →
    let ess := (∑ i, w i) ^ 2 / (∑ i, w i ^ 2)
    1 ≤ ess ∧ ess ≤ (M : ℝ) ∧
    ((∀ i j, w i = w j) → ess = (M : ℝ))

/-! ## B6. Optimal control variate coefficient and variance reduction -/

def control_variate_optimal_beta : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (β : ℝ),
    MemLp X 2 μ →
    MemLp Y 2 μ →
    let mX := ∫ x, X x ∂μ
    let mY := ∫ x, Y x ∂μ
    let varX := ∫ x, (X x - mX) ^ 2 ∂μ
    let varY := ∫ x, (Y x - mY) ^ 2 ∂μ
    let covXY := ∫ x, (X x - mX) * (Y x - mY) ∂μ
    0 < varY →
    let βStar := covXY / varY
    let varAdj := fun b => ∫ x, ((X x - b * Y x) - (mX - b * mY)) ^ 2 ∂μ
    varAdj βStar = varX - covXY ^ 2 / varY ∧
    varAdj βStar ≤ varAdj β ∧
    varAdj βStar ≤ varX

/-! ## B7. Antithetic variates variance reduction -/

def antithetic_variance_reduction : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ),
    MemLp X 2 μ →
    MemLp Y 2 μ →
    let mX := ∫ x, X x ∂μ
    let mY := ∫ x, Y x ∂μ
    let varX := ∫ x, (X x - mX) ^ 2 ∂μ
    let varY := ∫ x, (Y x - mY) ^ 2 ∂μ
    let covXY := ∫ x, (X x - mX) * (Y x - mY) ∂μ
    varX = varY →
    covXY ≤ 0 →
    (∫ x, ((X x + Y x) / 2 - (mX + mY) / 2) ^ 2 ∂μ) ≤ varX / 2

/-! ## B8. Data Processing Inequality for finite-state χ²-divergence -/

def chi2_dpi_finite : Prop :=
  ∀ {n m : ℕ} (p q : Fin n → ℝ) (K : Fin n → Fin m → ℝ),
    (∀ i, 0 < q i) →
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    (∀ j, 0 < ∑ i, q i * K i j) →
    (∑ j, (∑ i, p i * K i j) ^ 2 / (∑ i, q i * K i j)) ≤
      (∑ i, p i ^ 2 / q i)

end CascadeVNext.Phase3OptBoundsSpec
