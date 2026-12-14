import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 3 — Batch I: Entropy, Divergences & Sub-Gaussian Concentration (Frozen Spec)

Eight frozen `Prop` targets covering Shannon entropy, Jensen–Shannon divergence,
Hoeffding's lemma, sub-Gaussian tail bounds, TV metric axioms, and Hellinger–χ² bounds:

* **I1 (`shannon_entropy_bounds_finite`)**: `0 ≤ H(p) ≤ log n`, attaining `log n` iff `p` is uniform.
* **I2 (`conditioning_reduces_entropy_finite`)**: `H(X | Y) ≤ H(X)` on finite joint distributions.
* **I3 (`subadditivity_entropy_finite`)**: `H(X, Y) ≤ H(X) + H(Y)` on finite joint distributions.
* **I4 (`js_divergence_symmetric_bounded`)**: Jensen–Shannon divergence is symmetric, `≥ 0`, and `≤ log 2`.
* **I5 (`hoeffding_lemma_bounded_rv`)**: Hoeffding's MGF lemma `E[e^{λX}] ≤ exp(λ²(b-a)²/8)` for `X ∈ [a, b]`, `E[X] = 0`.
* **I6 (`subgaussian_tail_bound`)**: sub-Gaussian MGF implies `P(X - m ≥ t) ≤ exp(-t² / (2σ²))`.
* **I7 (`total_variation_metric_finite`)**: finite TV distance is symmetric, `∈ [0, 1]`, zero-iff-equal, and obeys triangle inequality.
* **I8 (`hellinger_le_half_chi2`)**: `H²(p, q) ≤ (1/2) χ²(p ‖ q)` for positive probability densities.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3InfoGeomSpec

/-! ## I1. Shannon entropy bounds on finite state spaces -/

def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

def shannon_entropy_bounds_finite : Prop :=
  ∀ {n : ℕ} (p : Fin n → ℝ),
    0 < n →
    (∀ i, 0 < p i) →
    (∑ i, p i) = 1 →
    0 ≤ shannonEntropy p ∧
    shannonEntropy p ≤ Real.log (n : ℝ) ∧
    (shannonEntropy p = Real.log (n : ℝ) ↔ ∀ i, p i = 1 / (n : ℝ))

/-! ## I2. Conditioning reduces entropy: H(X | Y) ≤ H(X) -/

def conditioning_reduces_entropy_finite : Prop :=
  ∀ {n m : ℕ} (p : Fin n → Fin m → ℝ),
    (∀ i j, 0 < p i j) →
    (∑ i, ∑ j, p i j) = 1 →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    let pY : Fin m → ℝ := fun j => ∑ i, p i j
    let hX : ℝ := -∑ i, pX i * Real.log (pX i)
    let hXgivenY : ℝ := -∑ i, ∑ j, p i j * Real.log (p i j / pY j)
    hXgivenY ≤ hX

/-! ## I3. Subadditivity of Shannon entropy: H(X, Y) ≤ H(X) + H(Y) -/

def subadditivity_entropy_finite : Prop :=
  ∀ {n m : ℕ} (p : Fin n → Fin m → ℝ),
    (∀ i j, 0 < p i j) →
    (∑ i, ∑ j, p i j) = 1 →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    let pY : Fin m → ℝ := fun j => ∑ i, p i j
    let hXY : ℝ := -∑ i, ∑ j, p i j * Real.log (p i j)
    let hX : ℝ := -∑ i, pX i * Real.log (pX i)
    let hY : ℝ := -∑ j, pY j * Real.log (pY j)
    hXY ≤ hX + hY

/-! ## I4. Jensen–Shannon divergence: symmetric, nonnegative, and ≤ log 2 -/

def klFin {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

def jsDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  let m : Fin n → ℝ := fun i => (p i + q i) / 2
  (1 / 2 : ℝ) * klFin p m + (1 / 2 : ℝ) * klFin q m

def js_divergence_symmetric_bounded : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    jsDiv p q = jsDiv q p ∧
    0 ≤ jsDiv p q ∧
    jsDiv p q ≤ Real.log 2

/-! ## I5. Hoeffding's lemma for bounded mean-zero random variables -/

def hoeffding_lemma_bounded_rv : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b lam : ℝ),
    a ≤ b →
    Measurable X →
    (∀ x, a ≤ X x ∧ X x ≤ b) →
    (∫ x, X x ∂μ) = 0 →
    (∫ x, Real.exp (lam * X x) ∂μ) ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8)

/-! ## I6. Sub-Gaussian MGF implies Gaussian tail decay -/

def subgaussian_tail_bound : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (m σ t : ℝ),
    Measurable X →
    0 < σ → 0 < t →
    (∀ lam : ℝ, 0 < lam →
      Integrable (fun x => Real.exp (lam * (X x - m))) μ ∧
      (∫ x, Real.exp (lam * (X x - m)) ∂μ) ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) →
    μ.real {x | t ≤ X x - m} ≤ Real.exp (-(t ^ 2 / (2 * σ ^ 2)))

/-! ## I7. Finite total-variation distance metric properties -/

def tvFin {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, |p i - q i|

def total_variation_metric_finite : Prop :=
  ∀ {n : ℕ} (p q r : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
    (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    0 ≤ tvFin p q ∧
    tvFin p q ≤ 1 ∧
    tvFin p q = tvFin q p ∧
    (tvFin p q = 0 ↔ ∀ i, p i = q i) ∧
    tvFin p r ≤ tvFin p q + tvFin q r

/-! ## I8. Hellinger squared bounded by half χ²-divergence -/

def hellinger_le_half_chi2 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ),
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 < q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => Real.sqrt (p x * q x)) μ →
    Integrable (fun x => p x ^ 2 / q x) μ →
    (1 - ∫ x, Real.sqrt (p x * q x) ∂μ) ≤ (1 / 2 : ℝ) * ((∫ x, p x ^ 2 / q x ∂μ) - 1)

end CascadeVNext.Phase3InfoGeomSpec
