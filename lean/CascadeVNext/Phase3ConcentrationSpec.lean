/-
  Cascade vNext — Phase 3 Wave 6 Batch Q Frozen Specification
  ============================================================

  Concentration, information geometry & convexity bounds (Q1–Q8):
    Q1: 2-variable Efron–Stein variance inequality (finite product distribution)
    Q2: Log-sum-exp smooth-max sandwich
    Q3: Rényi divergence monotonicity: D_{1/2} ≤ KL ≤ D_2
    Q4: Finite log-sum inequality
    Q5: Joint convexity of finite KL divergence
    Q6: Concavity of finite Shannon entropy
    Q7: Information projection Pythagorean identity & inequality for KL
    Q8: Bennett / Bernstein elementary exponential quadratic bound

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3ConcentrationSpec

open scoped BigOperators

/-- Q1: 2-variable Efron–Stein variance inequality on a finite product space.
`Var(f(X, Y)) ≤ E_X[Var_Y(f(X, Y))] + E_Y[Var_X(f(X, Y))]`. -/
def EfronSteinTwoVariableFiniteProp : Prop :=
  ∀ {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) (f : Fin m → Fin n → ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    (∀ j, 0 ≤ q j) →
    (∑ j, q j = 1) →
    let μ : ℝ := ∑ i, ∑ j, p i * q j * f i j
    let fX : Fin m → ℝ := fun i => ∑ j, q j * f i j
    let fY : Fin n → ℝ := fun j => ∑ i, p i * f i j
    ∑ i, ∑ j, p i * q j * (f i j - μ) ^ 2 ≤
      (∑ i, p i * ∑ j, q j * (f i j - fX i) ^ 2) +
        (∑ j, q j * ∑ i, p i * (f i j - fY j) ^ 2)

/-- Q2: Log-sum-exp smooth-max sandwich.
For any `β > 0` and maximizer `i₀` of `x : Fin n → ℝ`,
`x i₀ ≤ (1/β) log (∑ exp(β x_i)) ≤ x i₀ + (log n) / β`. -/
def LogSumExpSmoothMaxSandwichProp : Prop :=
  ∀ {n : ℕ} (x : Fin n → ℝ) (β : ℝ) (i₀ : Fin n),
    0 < β →
    (∀ i, x i ≤ x i₀) →
    x i₀ ≤ (1 / β) * Real.log (∑ i, Real.exp (β * x i)) ∧
    (1 / β) * Real.log (∑ i, Real.exp (β * x i)) ≤ x i₀ + Real.log (n : ℝ) / β

/-- Q3: Rényi divergence monotonicity across orders 1/2, 1 (KL), and 2.
`D_{1/2}(p ‖ q) ≤ KL(p ‖ q) ≤ D_2(p ‖ q)`. -/
def RenyiHalfKLTwoOrderProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    -2 * Real.log (∑ i, Real.sqrt (p i * q i)) ≤ ∑ i, p i * Real.log (p i / q i) ∧
    ∑ i, p i * Real.log (p i / q i) ≤ Real.log (∑ i, (p i) ^ 2 / q i)

/-- Q4: Finite log-sum inequality.
For positive vectors `a, b : Fin n → ℝ` (`n > 0`),
`(∑ a_i) log ((∑ a_i) / (∑ b_i)) ≤ ∑ a_i log (a_i / b_i)`. -/
def LogSumInequalityFiniteProp : Prop :=
  ∀ {n : ℕ} (a b : Fin n → ℝ),
    0 < n →
    (∀ i, 0 < a i) →
    (∀ i, 0 < b i) →
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * Real.log (a i / b i)

/-- Q5: Joint convexity of finite KL divergence. -/
def KLJointlyConvexFiniteProp : Prop :=
  ∀ {n : ℕ} (p₁ p₂ q₁ q₂ : Fin n → ℝ) (lam : ℝ),
    0 < n →
    0 < lam →
    lam < 1 →
    (∀ i, 0 < p₁ i) →
    (∀ i, 0 < p₂ i) →
    (∀ i, 0 < q₁ i) →
    (∀ i, 0 < q₂ i) →
    let pL : Fin n → ℝ := fun i => lam * p₁ i + (1 - lam) * p₂ i
    let qL : Fin n → ℝ := fun i => lam * q₁ i + (1 - lam) * q₂ i
    ∑ i, pL i * Real.log (pL i / qL i) ≤
      lam * (∑ i, p₁ i * Real.log (p₁ i / q₁ i)) +
        (1 - lam) * (∑ i, p₂ i * Real.log (p₂ i / q₂ i))

/-- Q6: Concavity of finite Shannon entropy. -/
def ShannonEntropyConcaveFiniteProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ) (lam : ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    0 ≤ lam →
    lam ≤ 1 →
    let m : Fin n → ℝ := fun i => lam * p i + (1 - lam) * q i
    lam * (∑ i, -(p i * Real.log (p i))) + (1 - lam) * (∑ i, -(q i * Real.log (q i))) ≤
      ∑ i, -(m i * Real.log (m i))

/-- Q7: Information projection Pythagorean identity and inequality for KL divergence. -/
def KLPythagoreanInequalityFiniteProp : Prop :=
  ∀ {n : ℕ} (p pStar q : Fin n → ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < pStar i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, pStar i = 1) →
    (∑ i, q i = 1) →
    (∑ i, p i * Real.log (p i / q i) =
      (∑ i, p i * Real.log (p i / pStar i)) +
        (∑ i, pStar i * Real.log (pStar i / q i)) +
        ∑ i, (p i - pStar i) * Real.log (pStar i / q i)) ∧
    ((0 ≤ ∑ i, (p i - pStar i) * Real.log (pStar i / q i)) →
      (∑ i, p i * Real.log (p i / pStar i)) +
        (∑ i, pStar i * Real.log (pStar i / q i)) ≤
        ∑ i, p i * Real.log (p i / q i))

/-- Q8: Bennett / Bernstein elementary exponential quadratic bound.
For all `u : ℝ`, `exp u - 1 - u ≤ (u² / 2) * exp (max 0 u)`. -/
def BennettExpQuadraticBoundProp : Prop :=
  ∀ u : ℝ, Real.exp u - 1 - u ≤ (u ^ 2 / 2) * Real.exp (max 0 u)

end CascadeVNext.Phase3ConcentrationSpec
