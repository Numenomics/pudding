/-
  Cascade vNext — Phase 3 Wave 8 Batch W Frozen Specification
  ============================================================

  Kernels, RKHS, Stein discrepancy & nonparametrics (W1–W8):
    W1: PSD kernel Cauchy–Schwarz inequality
    W2: Maximum Mean Discrepancy (MMD²) nonnegativity & expansion
    W3: 1D Gaussian RBF kernel symmetry, bounds & unit-iff-equal
    W4: PSD kernel closure under nonnegative linear combinations & rank-1 features
    W5: Finite-state Kernelized Stein Discrepancy (KSD²) nonnegativity
    W6: Empirical CDF monotonicity, bounds & upper saturation
    W7: Kaplan–Meier product-limit survival monotonicity & Nelson–Aalen bound
    W8: Dirichlet Process stick-breaking (GEM) exact telescoping identity

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3NonparamAndKernelSpec

open scoped BigOperators

/-- W1: Positive-semidefinite kernel Cauchy–Schwarz inequality. -/
def PsdKernelCauchySchwarzProp : Prop :=
  ∀ {α : Type*} (k : α → α → ℝ),
    (∀ x y, k x y = k y x) →
    (∀ c₁ c₂ : ℝ, ∀ x₁ x₂ : α,
      0 ≤ c₁ ^ 2 * k x₁ x₁ + 2 * c₁ * c₂ * k x₁ x₂ + c₂ ^ 2 * k x₂ x₂) →
    ∀ x y : α, 0 ≤ k x x ∧ (k x y) ^ 2 ≤ k x x * k y y

/-- W2: Maximum Mean Discrepancy (MMD²) nonnegativity and quadratic expansion. -/
def MmdSquaredNonnegAndExpansionProp : Prop :=
  ∀ {n : ℕ} (k : Fin n → Fin n → ℝ) (p q : Fin n → ℝ),
    (∀ i j, k i j = k j i) →
    (∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * k i j * v j) →
    (0 ≤ ∑ i, ∑ j, (p i - q i) * k i j * (p j - q j)) ∧
    (∑ i, ∑ j, (p i - q i) * k i j * (p j - q j) =
      (∑ i, ∑ j, p i * k i j * p j) -
        2 * (∑ i, ∑ j, p i * k i j * q j) +
        (∑ i, ∑ j, q i * k i j * q j))

/-- W3: 1D Gaussian RBF kernel symmetry, bounds, and unit-iff-equal. -/
def GaussianRbfKernelPropertiesProp : Prop :=
  ∀ (ℓ x y : ℝ),
    0 < ℓ →
    let k : ℝ → ℝ → ℝ := fun a b => Real.exp (-(a - b) ^ 2 / (2 * ℓ ^ 2))
    (k x y = k y x) ∧
    (k x x = 1) ∧
    (0 < k x y ∧ k x y ≤ 1) ∧
    (k x y = 1 ↔ x = y)

/-- W4: PSD kernel closure under nonnegative linear combinations and rank-1 feature maps. -/
def KernelPsdConeAndFeatureClosureProp : Prop :=
  (∀ {n : ℕ} (k₁ k₂ : Fin n → Fin n → ℝ) (a b : ℝ) (v : Fin n → ℝ),
      0 ≤ a → 0 ≤ b →
      (0 ≤ ∑ i, ∑ j, v i * k₁ i j * v j) →
      (0 ≤ ∑ i, ∑ j, v i * k₂ i j * v j) →
      0 ≤ ∑ i, ∑ j, v i * (a * k₁ i j + b * k₂ i j) * v j) ∧
  (∀ {n : ℕ} (φ v : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, v i * (φ i * φ j) * v j)

/-- W5: Finite-state Kernelized Stein Discrepancy (KSD²) nonnegativity. -/
def KsdSquaredNonnegFiniteProp : Prop :=
  ∀ {n : ℕ} (k : Fin n → Fin n → ℝ) (q s : Fin n → ℝ),
    (∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * k i j * v j) →
    0 ≤ ∑ i, ∑ j, (q i * s i) * k i j * (q j * s j)

/-- W6: Empirical CDF monotonicity, unit-interval bounds, and upper saturation. -/
def EmpiricalCdfMonotoneBoundsProp : Prop :=
  ∀ {n : ℕ} (x : Fin n → ℝ),
    0 < n →
    let ecdf : ℝ → ℝ := fun t =>
      ((Finset.univ.filter (fun i => x i ≤ t)).card : ℝ) / (n : ℝ)
    (∀ t, 0 ≤ ecdf t ∧ ecdf t ≤ 1) ∧
    (∀ s t, s ≤ t → ecdf s ≤ ecdf t) ∧
    (∀ t, (∀ i, x i ≤ t) → ecdf t = 1)

/-- W7: Kaplan–Meier product-limit survival monotonicity and Nelson–Aalen exponential bound.
For hazard increments `h_t ∈ [0, 1]`, `S(k) = ∏_{t < k} (1 - h_t)` satisfies
`0 ≤ S(k) ≤ 1`, `S(k + 1) ≤ S(k)`, and `S(k) ≤ exp(-∑_{t < k} h_t)`. -/
def KaplanMeierSurvivalNelsonAalenBoundProp : Prop :=
  ∀ (h : ℕ → ℝ) (k : ℕ),
    (∀ t, 0 ≤ h t ∧ h t ≤ 1) →
    let S : ℕ → ℝ := fun m => ∏ t ∈ Finset.range m, (1 - h t)
    (0 ≤ S k ∧ S k ≤ 1) ∧
    (S (k + 1) ≤ S k) ∧
    (S k ≤ Real.exp (-(∑ t ∈ Finset.range k, h t)))

/-- W8: Dirichlet Process stick-breaking (GEM) exact telescoping identity.
For `v_k ∈ [0, 1]` and `w_k = v_k * ∏_{j < k} (1 - v_j)`,
`∑_{k < m} w_k + ∏_{k < m} (1 - v_k) = 1`, with `0 ≤ w_k` and `∑_{k < m} w_k ≤ 1`. -/
def DirichletProcessStickBreakingSumProp : Prop :=
  ∀ (v : ℕ → ℝ) (m : ℕ),
    (∀ k, 0 ≤ v k ∧ v k ≤ 1) →
    let w : ℕ → ℝ := fun k => v k * ∏ j ∈ Finset.range k, (1 - v j)
    (∀ k, 0 ≤ w k) ∧
    ((∑ k ∈ Finset.range m, w k) + (∏ k ∈ Finset.range m, (1 - v k)) = 1) ∧
    (∑ k ∈ Finset.range m, w k ≤ 1)

end CascadeVNext.Phase3NonparamAndKernelSpec
