/-
  Cascade vNext — Phase 3 Wave 5 Batch N Frozen Specification
  ============================================================

  Measure-theoretic Monte Carlo & probabilistic inequalities (N1–N8):
    N1: Measure-level variance identity, nonnegativity, and affine scaling
    N2: Measure-level Chebyshev inequality
    N3: Measure-level L² covariance Cauchy–Schwarz inequality
    N4: Measure-level Law of Total Variance over a finite measurable partition
    N5: Measure-level Importance Sampling unbiasedness & variance identity
    N6: Measure-level involutive HMC invariance (measure-preserving involution)
    N7: Measure-level defensive mixture KL upper bound
    N8: Measure-level metric-space Kantorovich–Rubinstein weak duality

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CascadeVNext.Phase3MeasureMCTSpec

open MeasureTheory
open scoped BigOperators

/-- N1: Measure-level variance identity, nonnegativity, and affine scaling.
For a probability measure `μ` and `X ∈ L²(μ)` with mean `m = ∫ X dμ`:
`∫ (X - m)² dμ = ∫ X² dμ - m² ≥ 0`, and `Var(a X + b) = a² Var(X)`. -/
def MeasureVarianceNonnegAndAffineProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X : α → ℝ),
    Integrable X μ →
    Integrable (fun x => (X x) ^ 2) μ →
    let m : ℝ := ∫ x, X x ∂μ
    (∫ x, (X x - m) ^ 2 ∂μ = (∫ x, (X x) ^ 2 ∂μ) - m ^ 2) ∧
    (0 ≤ ∫ x, (X x - m) ^ 2 ∂μ) ∧
    (∀ a b : ℝ,
      ∫ x, ((a * X x + b) - (a * m + b)) ^ 2 ∂μ = a ^ 2 * ∫ x, (X x - m) ^ 2 ∂μ)

/-- N2: Measure-level Chebyshev inequality for a probability measure.
For measurable `X ∈ L²(μ)` with mean `m` and `ε > 0`,
`μ.real {x | ε ≤ |X x - m|} ≤ (∫ (X - m)² dμ) / ε²`. -/
def MeasureChebyshevInequalityProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X : α → ℝ) (ε : ℝ),
    Measurable X →
    Integrable X μ →
    Integrable (fun x => (X x) ^ 2) μ →
    0 < ε →
    let m : ℝ := ∫ x, X x ∂μ
    μ.real {x | ε ≤ |X x - m|} ≤ (∫ x, (X x - m) ^ 2 ∂μ) / ε ^ 2

/-- N3: Measure-level L² covariance Cauchy–Schwarz inequality.
For a probability measure `μ` and `X, Y ∈ L²(μ)`,
`(Cov(X, Y))² ≤ Var(X) · Var(Y)`. -/
def MeasureCovarianceCauchySchwarzProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X Y : α → ℝ),
    Integrable X μ →
    Integrable Y μ →
    Integrable (fun x => (X x) ^ 2) μ →
    Integrable (fun x => (Y x) ^ 2) μ →
    Integrable (fun x => X x * Y x) μ →
    let mX : ℝ := ∫ x, X x ∂μ
    let mY : ℝ := ∫ x, Y x ∂μ
    (∫ x, (X x - mX) * (Y x - mY) ∂μ) ^ 2 ≤
      (∫ x, (X x - mX) ^ 2 ∂μ) * (∫ x, (Y x - mY) ^ 2 ∂μ)

/-- N4: Measure-level Law of Total Variance over a finite measurable partition.
`Var(X) = E[Var(X | strata)] + Var(E[X | strata])`. -/
def MeasureLawOfTotalVarianceProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {K : ℕ} (S : Fin K → Set α) (X : α → ℝ),
    (∀ k, MeasurableSet (S k)) →
    (∀ k, 0 < μ.real (S k)) →
    Set.PairwiseDisjoint (Set.univ : Set (Fin K)) S →
    (⋃ k, S k) = Set.univ →
    Integrable X μ →
    Integrable (fun x => (X x) ^ 2) μ →
    let m : ℝ := ∫ x, X x ∂μ
    let mS : Fin K → ℝ := fun k => (∫ x in S k, X x ∂μ) / μ.real (S k)
    ∫ x, (X x - m) ^ 2 ∂μ =
      (∑ k, ∫ x in S k, (X x - mS k) ^ 2 ∂μ) +
        ∑ k, μ.real (S k) * (mS k - m) ^ 2

/-- N5: Measure-level Importance Sampling unbiasedness and variance identity.
For normalized densities `p, q` with `q > 0`, the IS estimator `(p/q) f` under `q`
is unbiased for `E_p[f]` and has variance `∫ (p²/q) f² dμ - (E_p[f])²`. -/
def MeasureIsUnbiasedAndVarianceProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q f : α → ℝ),
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 < q x) →
    (∫ x, q x ∂μ = 1) →
    Integrable q μ →
    Integrable (fun x => f x * p x) μ →
    Integrable (fun x => (p x ^ 2 / q x) * (f x) ^ 2) μ →
    (∫ x, ((p x / q x) * f x) * q x ∂μ = ∫ x, f x * p x ∂μ) ∧
    (let m : ℝ := ∫ x, f x * p x ∂μ
     ∫ x, ((p x / q x) * f x - m) ^ 2 * q x ∂μ =
      (∫ x, (p x ^ 2 / q x) * (f x) ^ 2 ∂μ) - m ^ 2)

/-- N6: Measure-level involutive HMC invariance.
For a measure-preserving involution `T` (`T (T x) = x`) and `T`-invariant density `π`,
`∫ f(T x) π(x) dμ = ∫ f(x) π(x) dμ`. -/
def MeasureInvolutiveHmcInvarianceProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (T : α → α) (π f : α → ℝ),
    MeasurePreserving T μ μ →
    (∀ x, T (T x) = x) →
    (∀ x, π (T x) = π x) →
    ∫ x, f (T x) * π x ∂μ = ∫ x, f x * π x ∂μ

/-- N7: Measure-level defensive mixture KL upper bound.
For `q_α = (1 - α) p + α h` with `0 < α < 1`, `KL(p ‖ q_α) ≤ -log(1 - α)`. -/
def MeasureDefensiveMixtureKLBoundProp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p h : α → ℝ) (a : ℝ),
    0 < a →
    a < 1 →
    (∀ x, 0 < p x) →
    (∀ x, 0 ≤ h x) →
    Integrable p μ →
    (∫ x, p x ∂μ = 1) →
    let q : α → ℝ := fun x => (1 - a) * p x + a * h x
    Integrable (fun x => p x * Real.log (p x / q x)) μ →
    ∫ x, p x * Real.log (p x / q x) ∂μ ≤ -Real.log (1 - a)

/-- N8: Measure-level metric-space Kantorovich–Rubinstein weak duality.
For any coupling probability measure `γ` on `α × α` and any `L`-Lipschitz function `f`,
`|∫ f(x) dγ - ∫ f(y) dγ| ≤ L · ∫ dist(x, y) dγ`. -/
def MeasureKantorovichRubinsteinWeakDualityProp : Prop :=
  ∀ {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (γ : Measure (α × α)) [IsProbabilityMeasure γ]
    (f : α → ℝ) (L : ℝ),
    0 ≤ L →
    (∀ x y : α, |f x - f y| ≤ L * dist x y) →
    Integrable (fun p : α × α => f p.1) γ →
    Integrable (fun p : α × α => f p.2) γ →
    Integrable (fun p : α × α => dist p.1 p.2) γ →
    |∫ p, f p.1 ∂γ - ∫ p, f p.2 ∂γ| ≤ L * ∫ p, dist p.1 p.2 ∂γ

end CascadeVNext.Phase3MeasureMCTSpec
