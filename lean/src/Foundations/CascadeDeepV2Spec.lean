/-
  Cascade vNext — Phase 3 Wave 5 Batch M Frozen Specification
  ============================================================

  Deeper Cascade vNext & Monte Carlo theory (M1–M8):
    M1: General K-expert Gaussian Product-of-Experts precision & mean combination
    M2: Posterior-derived Harmonic Mean identity & finite-sample AM–HM inequality
    M3: Tempered / annealed path thermodynamic integration & log-Z convexity
    M4: Finite-state Metropolis–Hastings detailed balance & stationarity
    M5: Peskun ordering Dirichlet form dominance
    M6: Antithetic variates variance reduction
    M7: Control variates optimal coefficient & variance reduction
    M8: Kish effective sample size bounds (1 ≤ ESS ≤ n)

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CascadeVNext.Phase3CascadeDeepV2Spec

open MeasureTheory
open scoped BigOperators

/-- M1: General K-expert Gaussian Product-of-Experts precision and mean combination.
The sum of weighted quadratic forms splits into the combined precision quadratic form
plus the between-expert discrepancy, and the combined precision dominates every expert. -/
def PoeGaussianKExpertsPrecisionAndMeanProp : Prop :=
  ∀ {K : ℕ} (τ μ : Fin K → ℝ),
    (∀ k, 0 < τ k) →
    (0 < ∑ k, τ k) →
    let τTot : ℝ := ∑ k, τ k
    let μTot : ℝ := (∑ k, τ k * μ k) / τTot
    (∀ x : ℝ,
      ∑ k, τ k * (x - μ k) ^ 2 =
        τTot * (x - μTot) ^ 2 + ∑ k, τ k * (μ k - μTot) ^ 2) ∧
    (∀ k : Fin K, τ k ≤ τTot) ∧
    (2 ≤ K → ∀ k : Fin K, τ k < τTot)

/-- M2: Posterior-derived Harmonic Mean identity and finite-sample AM–HM inequality.
(1) Under posterior density `p = L · π₀ / Z`, `E_p[1/L] = 1/Z`.
(2) For any positive finite sample `L_1, ..., L_n`, the harmonic mean is at most the arithmetic mean. -/
def HarmonicMeanPosteriorIdentityAndAmHmProp : Prop :=
  (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α)
      (π₀ L : α → ℝ) (Z : ℝ),
      0 < Z →
      (∀ x, 0 < L x) →
      (∫ x, π₀ x ∂μ = 1) →
      ∫ x, (1 / L x) * (L x * π₀ x / Z) ∂μ = 1 / Z) ∧
  (∀ {n : ℕ} (L : Fin n → ℝ),
      0 < n →
      (∀ i, 0 < L i) →
      (n : ℝ) / (∑ i, (L i)⁻¹) ≤ (∑ i, L i) / (n : ℝ))

/-- M3: Tempered / annealed path thermodynamic integration identity.
For `Z(β) = ∑ π₀(i) exp(β log L(i))`, `(d/dβ) log Z(β) = E_{p_β}[log L]`
and `log Z(1) - log Z(0) = ∫_0^1 E_{p_β}[log L] dβ`. -/
def ThermodynamicIntegrationLogZProp : Prop :=
  ∀ {n : ℕ} (π₀ L : Fin n → ℝ),
    0 < n →
    (∀ i, 0 < π₀ i) →
    (∀ i, 0 < L i) →
    let Z : ℝ → ℝ := fun β => ∑ i, π₀ i * Real.exp (β * Real.log (L i))
    let ElogL : ℝ → ℝ := fun β =>
      ∑ i, (π₀ i * Real.exp (β * Real.log (L i)) / Z β) * Real.log (L i)
    (∀ β : ℝ, HasDerivAt (fun t => Real.log (Z t)) (ElogL β) β) ∧
    (Real.log (Z 1) - Real.log (Z 0) = ∫ β in (0 : ℝ)..1, ElogL β)

/-- M4: Finite-state Metropolis–Hastings detailed balance and stationarity.
For positive target `π` and row-stochastic proposal `Q`, the MH transition kernel `K`
is row-stochastic, satisfies detailed balance `π_i K_{ij} = π_j K_{ji}`, and leaves `π` stationary. -/
def MetropolisHastingsDetailedBalanceProp : Prop :=
  ∀ {n : ℕ} (π : Fin n → ℝ) (Q : Fin n → Fin n → ℝ),
    (∀ i, 0 < π i) →
    (∀ i j, 0 ≤ Q i j) →
    (∀ i, ∑ j, Q i j = 1) →
    let α : Fin n → Fin n → ℝ := fun i j =>
      if Q i j = 0 then 0 else min 1 ((π j * Q j i) / (π i * Q i j))
    let K : Fin n → Fin n → ℝ := fun i j =>
      if i = j then 1 - ∑ k ∈ Finset.univ.erase i, Q i k * α i k
      else Q i j * α i j
    (∀ i j, 0 ≤ K i j) ∧
    (∀ i, ∑ j, K i j = 1) ∧
    (∀ i j, π i * K i j = π j * K j i) ∧
    (∀ j, ∑ i, π i * K i j = π j)

/-- M5: Peskun ordering Dirichlet form dominance.
If reversible kernels `K₁, K₂` share stationary distribution `π` and `K₂ i j ≤ K₁ i j`
for all `i ≠ j`, then the Dirichlet form satisfies `ℰ(K₂, f) ≤ ℰ(K₁, f)` for all `f`. -/
def PeskunDirichletFormDominanceProp : Prop :=
  ∀ {n : ℕ} (π : Fin n → ℝ) (K₁ K₂ : Fin n → Fin n → ℝ) (f : Fin n → ℝ),
    (∀ i, 0 ≤ π i) →
    (∀ i, ∑ j, K₁ i j = 1) →
    (∀ i, ∑ j, K₂ i j = 1) →
    (∀ i j, π i * K₁ i j = π j * K₁ j i) →
    (∀ i j, π i * K₂ i j = π j * K₂ j i) →
    (∀ i j, i ≠ j → K₂ i j ≤ K₁ i j) →
    ∑ i, π i * f i * (f i - ∑ j, K₂ i j * f j) ≤
      ∑ i, π i * f i * (f i - ∑ j, K₁ i j * f j)

/-- M6: Antithetic variates variance reduction.
For two identically distributed variables with common mean `μ` and variance `v`,
`Var((X + Y)/2) = (v + Cov(X, Y)) / 2`, which is `≤ v / 2` whenever `Cov(X, Y) ≤ 0`. -/
def AntitheticVariatesVarianceReductionProp : Prop :=
  ∀ {n : ℕ} (p X Y : Fin n → ℝ) (μ v : ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    (∑ i, p i * (X i - μ) ^ 2 = v) →
    (∑ i, p i * (Y i - μ) ^ 2 = v) →
    (∑ i, p i * ((X i + Y i) / 2 - μ) ^ 2 =
      (v + ∑ i, p i * (X i - μ) * (Y i - μ)) / 2) ∧
    ((∑ i, p i * (X i - μ) * (Y i - μ) ≤ 0) →
      ∑ i, p i * ((X i + Y i) / 2 - μ) ^ 2 ≤ v / 2)

/-- M7: Control variates optimal coefficient and variance reduction.
For `c* = Cov(X, Y) / Var(Y)`, `Var(X - c (Y - μ_Y)) = Var(X) - Cov(X, Y)² / Var(Y) + Var(Y) (c - c*)²`,
so `c*` achieves the unique minimum variance `Var(X) - Cov(X, Y)² / Var(Y) ≤ Var(X)`. -/
def ControlVariatesOptimalReductionProp : Prop :=
  ∀ {n : ℕ} (p X Y : Fin n → ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    let μX : ℝ := ∑ i, p i * X i
    let μY : ℝ := ∑ i, p i * Y i
    let vX : ℝ := ∑ i, p i * (X i - μX) ^ 2
    let vY : ℝ := ∑ i, p i * (Y i - μY) ^ 2
    let covXY : ℝ := ∑ i, p i * (X i - μX) * (Y i - μY)
    0 < vY →
    let cStar : ℝ := covXY / vY
    (∀ c : ℝ,
      ∑ i, p i * ((X i - c * (Y i - μY)) - μX) ^ 2 =
        vX - covXY ^ 2 / vY + vY * (c - cStar) ^ 2) ∧
    (∑ i, p i * ((X i - cStar * (Y i - μY)) - μX) ^ 2 = vX - covXY ^ 2 / vY) ∧
    (vX - covXY ^ 2 / vY ≤ vX)

/-- M8: Kish effective sample size bounds (`1 ≤ ESS ≤ n`).
For nonnegative weights `w_1, ..., w_n` with positive total weight,
`1 ≤ (∑ w_i)² / (∑ w_i²) ≤ n`. -/
def KishEssBoundsProp : Prop :=
  ∀ {n : ℕ} (w : Fin n → ℝ),
    0 < n →
    (∀ i, 0 ≤ w i) →
    (0 < ∑ i, w i) →
    let ess : ℝ := (∑ i, w i) ^ 2 / (∑ i, (w i) ^ 2)
    1 ≤ ess ∧ ess ≤ (n : ℝ)

end CascadeVNext.Phase3CascadeDeepV2Spec
