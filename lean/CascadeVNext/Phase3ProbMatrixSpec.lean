/-
  Cascade vNext — Phase 3 Wave 7 Batch T Frozen Specification
  ============================================================

  Multivariate algebra, linear models & tail/duality inequalities (T1–T8):
    T1: 2×2 symmetric positive-definite Schur complement quadratic form criterion
    T2: Bivariate Gaussian conditional variance reduction
    T3: Sherman–Morrison rank-1 matrix inverse update identity
    T4: Expected quadratic form identity for finite random vectors
    T5: Ridge regression MSE decomposition and optimal λ* beating OLS
    T6: Finite-state Paley–Zygmund lower tail inequality
    T7: Finite-state Cantelli one-sided Chebyshev inequality
    T8: Legendre–Fenchel–Young duality for exp and negative entropy

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3ProbMatrixSpec

open scoped BigOperators

/-- T1: 2×2 symmetric positive-definite Schur complement criterion.
If `a > 0` and `a c - b² > 0`, then `a x² + 2 b x y + c y²` completes the square
with Schur complement `c - b²/a > 0`, is nonnegative, and vanishes iff `x = 0 ∧ y = 0`. -/
def SchurComplement2x2PdProp : Prop :=
  ∀ (a b c x y : ℝ),
    0 < a →
    0 < a * c - b ^ 2 →
    (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 =
      a * (x + (b / a) * y) ^ 2 + (c - b ^ 2 / a) * y ^ 2) ∧
    (0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ∧
    (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = 0 ↔ x = 0 ∧ y = 0)

/-- T2: Bivariate Gaussian conditional variance reduction.
For `σ₁² > 0` and `ρ ∈ [-1, 1]`, `0 ≤ σ₁² (1 - ρ²) ≤ σ₁²`, with strict inequality when `ρ ≠ 0`. -/
def BivariateGaussianConditionalVarReductionProp : Prop :=
  ∀ (σ1Sq ρ : ℝ),
    0 < σ1Sq →
    -1 ≤ ρ →
    ρ ≤ 1 →
    (0 ≤ σ1Sq * (1 - ρ ^ 2)) ∧
    (σ1Sq * (1 - ρ ^ 2) ≤ σ1Sq) ∧
    (ρ ≠ 0 → σ1Sq * (1 - ρ ^ 2) < σ1Sq)

/-- T3: Sherman–Morrison rank-1 matrix inverse update identity.
If `A * Ainv = 1` and `s = 1 + v ⬝ᵥ (Ainv *ᵥ u) ≠ 0`, then
`(A + u vᵀ) * (Ainv - s⁻¹ (Ainv u)(vᵀ Ainv)) = 1`. -/
def ShermanMorrisonRank1IdentityProp : Prop :=
  ∀ {n : ℕ} (A Ainv : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
    A * Ainv = 1 →
    let w : Fin n → ℝ := Ainv.mulVec u
    let z : Fin n → ℝ := Matrix.vecMul v Ainv
    let s : ℝ := 1 + dotProduct v w
    s ≠ 0 →
    (A + Matrix.vecMulVec u v) * (Ainv - (1 / s) • Matrix.vecMulVec w z) = 1

/-- T4: Expected quadratic form identity for finite random vectors.
`E[(X - μ)ᵀ A (X - μ)] + μᵀ A μ = E[Xᵀ A X]` for any symmetric matrix `A`. -/
def ExpectedQuadraticFormIdentityProp : Prop :=
  ∀ {m n : ℕ} (p : Fin m → ℝ) (X : Fin m → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∑ k, p k = 1) →
    (∀ i j, A i j = A j i) →
    let μ : Fin n → ℝ := fun i => ∑ k, p k * X k i
    (∑ k, p k * ∑ i, ∑ j, (X k i - μ i) * A i j * (X k j - μ j)) +
        (∑ i, ∑ j, μ i * A i j * μ j) =
      ∑ k, p k * ∑ i, ∑ j, X k i * A i j * X k j

/-- T5: Ridge regression MSE decomposition and optimal penalty `λ* = σ² / θ²` beating OLS. -/
def RidgeRegressionOptimalLambdaProp : Prop :=
  ∀ (θ σ2 s lam : ℝ),
    0 < σ2 →
    0 < s →
    0 < lam →
    let mse : ℝ → ℝ := fun l =>
      (s / (s + l)) ^ 2 * (σ2 / s) + (l / (s + l)) ^ 2 * θ ^ 2
    (θ ≠ 0 →
      let lamStar : ℝ := σ2 / θ ^ 2
      mse lamStar = σ2 * θ ^ 2 / (s * θ ^ 2 + σ2) ∧
      mse lamStar < mse 0 ∧
      mse lamStar ≤ mse lam)

/-- T6: Finite-state Paley–Zygmund lower tail inequality.
For nonnegative `Z` with positive mean `μ = ∑ p_i Z_i` and `θ ∈ [0, 1]`,
`(1 - θ)² μ² / E[Z²] ≤ P(Z ≥ θ μ)`. -/
def PaleyZygmundInequalityFiniteProp : Prop :=
  ∀ {n : ℕ} (p Z : Fin n → ℝ) (θ : ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    (∀ i, 0 ≤ Z i) →
    (0 < ∑ i, p i * Z i) →
    0 ≤ θ →
    θ ≤ 1 →
    let μ : ℝ := ∑ i, p i * Z i
    let m2 : ℝ := ∑ i, p i * (Z i) ^ 2
    ((1 - θ) ^ 2 * μ ^ 2) / m2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => θ * μ ≤ Z i), p i

/-- T7: Finite-state Cantelli one-sided Chebyshev inequality.
For mean `μ`, variance `v = ∑ p_i (X_i - μ)²`, and `t > 0`,
`P(X - μ ≥ t) ≤ v / (v + t²)`. -/
def CantelliOneSidedChebyshevFiniteProp : Prop :=
  ∀ {n : ℕ} (p X : Fin n → ℝ) (t : ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    0 < t →
    let μ : ℝ := ∑ i, p i * X i
    let v : ℝ := ∑ i, p i * (X i - μ) ^ 2
    ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i - μ), p i ≤ v / (v + t ^ 2)

/-- T8: Legendre–Fenchel–Young duality for `exp` and negative entropy.
For `x > 0` and `y : ℝ`, `x * y ≤ x * log x - x + exp y`, with equality iff `y = log x`. -/
def FenchelYoungLogExpDualityProp : Prop :=
  ∀ (x y : ℝ),
    0 < x →
    (x * y ≤ x * Real.log x - x + Real.exp y) ∧
    (x * y = x * Real.log x - x + Real.exp y ↔ y = Real.log x)

end CascadeVNext.Phase3ProbMatrixSpec
