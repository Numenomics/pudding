import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 2 — Batch E: Exponential Families, Fisher Info & Concentration (Frozen Spec)

Eight frozen `Prop` targets covering exponential family geometry, Cramér–Rao,
concentration inequalities, and divergence monotonicity:

* **E1 (`exp_family_log_partition_deriv`)**: `A'(η) = E_η[T]` and `A''(η) = Var_η(T) ≥ 0`.
* **E2 (`exp_family_kl_bregman`)**: `KL(p_{η₁} ‖ p_{η₂}) = A(η₂) - A(η₁) - A'(η₁)(η₂ - η₁) ≥ 0`.
* **E3 (`cramer_rao_finite_score`)**: finite-state Cramér–Rao variance lower bound `Var(T) ≥ 1 / I(θ)`.
* **E4 (`chebyshev_inequality_prob`)**: Chebyshev's inequality in `MeasureTheory`.
* **E5 (`chernoff_mgf_bound`)**: exponential Chernoff MGF tail bound.
* **E6 (`jensen_convex_finite`)**: finite discrete Jensen's inequality for convex functions.
* **E7 (`am_gm_weighted_finite`)**: weighted AM–GM inequality `∏ x_i^{w_i} ≤ ∑ w_i x_i`.
* **E8 (`renyi_monotone_order_2_kl`)**: `KL(p ‖ q) ≤ log(∫ p² / q)` (Rényi order-2 dominance over KL).
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3ExpFamilySpec

/-! ## E1. Exponential family log-partition derivatives -/

def logPart {n : ℕ} (h T : Fin n → ℝ) (η : ℝ) : ℝ :=
  Real.log (∑ i, h i * Real.exp (η * T i))

def expFamProb {n : ℕ} (h T : Fin n → ℝ) (η : ℝ) (i : Fin n) : ℝ :=
  h i * Real.exp (η * T i) / (∑ j, h j * Real.exp (η * T j))

def exp_family_log_partition_deriv : Prop :=
  ∀ {n : ℕ} (h T : Fin n → ℝ) (η : ℝ),
    (∀ i, 0 ≤ h i) →
    (∃ i, 0 < h i) →
    let m := ∑ i, expFamProb h T η i * T i
    let v := ∑ i, expFamProb h T η i * (T i - m) ^ 2
    HasDerivAt (logPart h T) m η ∧
    HasDerivAt (fun e => ∑ i, expFamProb h T e i * T i) v η ∧
    0 ≤ v

/-! ## E2. Exponential family KL = Bregman divergence of log-partition -/

def exp_family_kl_bregman : Prop :=
  ∀ {n : ℕ} (h T : Fin n → ℝ) (η₁ η₂ : ℝ),
    (∀ i, 0 < h i) →
    0 < n →
    let m₁ := ∑ i, expFamProb h T η₁ i * T i
    (∑ i, expFamProb h T η₁ i * Real.log (expFamProb h T η₁ i / expFamProb h T η₂ i)) =
      logPart h T η₂ - logPart h T η₁ - m₁ * (η₂ - η₁) ∧
    0 ≤ logPart h T η₂ - logPart h T η₁ - m₁ * (η₂ - η₁)

/-! ## E3. Finite-state Cramér–Rao lower bound -/

def cramer_rao_finite_score : Prop :=
  ∀ {n : ℕ} (p dp T : Fin n → ℝ) (θ : ℝ),
    (∀ i, 0 < p i) →
    (∑ i, p i) = 1 →
    (∑ i, dp i) = 0 →
    (∑ i, p i * T i) = θ →
    (∑ i, dp i * T i) = 1 →
    let info := ∑ i, dp i ^ 2 / p i
    let varT := ∑ i, p i * (T i - θ) ^ 2
    0 < info ∧ 1 / info ≤ varT

/-! ## E4. Chebyshev's inequality on a probability space -/

def chebyshev_inequality_prob : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (t : ℝ),
    Measurable X →
    MemLp X 2 μ →
    0 < t →
    let m := ∫ x, X x ∂μ
    μ.real {x | t ≤ |X x - m|} ≤ (∫ x, (X x - m) ^ 2 ∂μ) / t ^ 2

/-! ## E5. Exponential Chernoff MGF tail bound -/

def chernoff_mgf_bound : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (t lam : ℝ),
    Measurable X →
    0 < lam →
    Integrable (fun x => Real.exp (lam * X x)) μ →
    μ.real {x | t ≤ X x} ≤ Real.exp (-(lam * t)) * (∫ x, Real.exp (lam * X x) ∂μ)

/-! ## E6. Finite discrete Jensen's inequality -/

def jensen_convex_finite : Prop :=
  ∀ {n : ℕ} (s : Set ℝ) (f : ℝ → ℝ) (w x : Fin n → ℝ),
    ConvexOn ℝ s f →
    (∀ i, 0 ≤ w i) →
    (∑ i, w i) = 1 →
    (∀ i, x i ∈ s) →
    f (∑ i, w i * x i) ≤ ∑ i, w i * f (x i)

/-! ## E7. Weighted AM–GM inequality -/

def am_gm_weighted_finite : Prop :=
  ∀ {n : ℕ} (w x : Fin n → ℝ),
    (∀ i, 0 ≤ w i) →
    (∑ i, w i) = 1 →
    (∀ i, 0 < x i) →
    (∏ i, x i ^ w i) ≤ ∑ i, w i * x i

/-! ## E8. KL bounded by Rényi order-2 divergence (log(1 + χ²)) -/

def renyi_monotone_order_2_kl : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ),
    (∀ x, 0 < p x) →
    (∀ x, 0 < q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => p x * Real.log (p x / q x)) μ →
    Integrable (fun x => p x ^ 2 / q x) μ →
    (∫ x, p x * Real.log (p x / q x) ∂μ) ≤ Real.log (∫ x, p x ^ 2 / q x ∂μ)

end CascadeVNext.Phase3ExpFamilySpec
