/-
  Cascade vNext — Phase 3 Wave 5 Batch L Frozen Specification
  ============================================================

  Core Bayesian statistics, variational inference, PAC-Bayes, and
  divergence inequalities (L1–L8):
    L1: Donsker–Varadhan variational formula for finite KL divergence
    L2: PAC-Bayes / Gibbs posterior optimality
    L3: Finite-state Cramér–Rao lower bound
    L4: Le Cam's TV–Bhattacharyya affinity bounds
    L5: Hellinger-squared vs. KL divergence inequality
    L6: Convexity of finite cumulant generating function (log-MGF)
    L7: Conjugate Beta–Binomial shrinkage and predictive overdispersion
    L8: Conjugate Gamma–Poisson shrinkage and Negative-Binomial overdispersion

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CascadeVNext.Phase3BayesianCoreSpec

open scoped BigOperators

/-- L1: Donsker–Varadhan variational formula for finite KL divergence.
For positive finite distributions `p, q` and any test function `f`,
`∑ p_i f_i - log (∑ q_i exp(f_i)) ≤ KL(p ‖ q)`, with equality at `f_i = log(p_i / q_i)`. -/
def DonskerVaradhanKLFiniteProp : Prop :=
  ∀ {n : ℕ} (p q f : Fin n → ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    (∑ i, p i * f i - Real.log (∑ i, q i * Real.exp (f i)) ≤
      ∑ i, p i * Real.log (p i / q i)) ∧
    (let fStar : Fin n → ℝ := fun i => Real.log (p i / q i)
     ∑ i, p i * fStar i - Real.log (∑ i, q i * Real.exp (fStar i)) =
      ∑ i, p i * Real.log (p i / q i))

/-- L2: PAC-Bayes / Gibbs posterior optimality.
For prior `q`, loss `L`, and inverse temperature `β > 0`, the Gibbs posterior
`p*_i = q_i exp(-β L_i) / Z` decomposes and uniquely minimizes the PAC-Bayes
free-energy objective `E_p[L] + (1/β) KL(p ‖ q)`. -/
def GibbsPosteriorPacBayesOptimalProp : Prop :=
  ∀ {n : ℕ} (q L p : Fin n → ℝ) (β : ℝ),
    0 < β →
    (∀ i, 0 < q i) →
    (∀ i, 0 < p i) →
    (∑ i, q i = 1) →
    (∑ i, p i = 1) →
    let Z : ℝ := ∑ i, q i * Real.exp (-β * L i)
    let pStar : Fin n → ℝ := fun i => q i * Real.exp (-β * L i) / Z
    (∑ i, p i * L i + (1 / β) * ∑ i, p i * Real.log (p i / q i) =
      -(1 / β) * Real.log Z + (1 / β) * ∑ i, p i * Real.log (p i / pStar i)) ∧
    (-(1 / β) * Real.log Z ≤
      ∑ i, p i * L i + (1 / β) * ∑ i, p i * Real.log (p i / q i)) ∧
    (∑ i, pStar i * L i + (1 / β) * ∑ i, pStar i * Real.log (pStar i / q i) =
      -(1 / β) * Real.log Z)

/-- L3: Finite-state Cramér–Rao lower bound.
If `s` is a zero-mean score function satisfying the unbiasedness identity
`∑ p_i T_i s_i = 1`, then `Var_p(T) · I(θ) ≥ 1`. -/
def CramerRaoFiniteProp : Prop :=
  ∀ {n : ℕ} (p T s : Fin n → ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    (∑ i, p i * s i = 0) →
    (∑ i, p i * T i * s i = 1) →
    let μ : ℝ := ∑ i, p i * T i
    1 ≤ (∑ i, p i * (T i - μ) ^ 2) * (∑ i, p i * (s i) ^ 2)

/-- L4: Le Cam's TV–Bhattacharyya affinity bounds.
For finite distributions `p, q` with `TV = (1/2) ∑ |p_i - q_i|` and
Bhattacharyya coefficient `BC = ∑ √(p_i q_i)`,
`1 - BC ≤ TV ≤ √(1 - BC²)`. -/
def LeCamTVBhattacharyyaBoundsProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i) →
    (∀ i, 0 ≤ q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    let TV : ℝ := (1 / 2) * ∑ i, |p i - q i|
    let BC : ℝ := ∑ i, Real.sqrt (p i * q i)
    1 - BC ≤ TV ∧ TV ≤ Real.sqrt (1 - BC ^ 2)

/-- L5: Hellinger-squared vs. KL divergence inequality.
For positive finite distributions `p, q`,
`H²(p, q) = (1/2) ∑ (√p_i - √q_i)² ≤ (1/2) KL(p ‖ q)`. -/
def HellingerSqLeHalfKLProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ),
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i = 1) →
    (∑ i, q i = 1) →
    (1 / 2) * ∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤
      (1 / 2) * ∑ i, p i * Real.log (p i / q i)

/-- L6: Convexity of the finite cumulant generating function (log-MGF).
For any finite probability distribution `p` and random variable `X`,
`ψ(t) = log (∑ p_i exp(t X_i))` is convex on `ℝ`. -/
def CgfConvexFiniteProp : Prop :=
  ∀ {n : ℕ} (p X : Fin n → ℝ) (t₁ t₂ lam : ℝ),
    (∀ i, 0 ≤ p i) →
    (∑ i, p i = 1) →
    0 ≤ lam →
    lam ≤ 1 →
    Real.log (∑ i, p i * Real.exp ((lam * t₁ + (1 - lam) * t₂) * X i)) ≤
      lam * Real.log (∑ i, p i * Real.exp (t₁ * X i)) +
        (1 - lam) * Real.log (∑ i, p i * Real.exp (t₂ * X i))

/-- L7: Conjugate Beta–Binomial posterior mean shrinkage and predictive overdispersion.
The posterior mean is a strict convex combination of the prior mean and MLE,
and for `n ≥ 2` the Beta–Binomial predictive variance strictly exceeds the Binomial variance. -/
def BetaBinomialShrinkageAndOverdispersionProp : Prop :=
  ∀ (α β k : ℝ) (n : ℕ),
    0 < α →
    0 < β →
    0 < n →
    0 ≤ k →
    k ≤ (n : ℝ) →
    let μ₀ : ℝ := α / (α + β)
    let w : ℝ := (α + β) / (α + β + (n : ℝ))
    (0 < w ∧ w < 1) ∧
    ((α + k) / (α + β + (n : ℝ)) = w * μ₀ + (1 - w) * (k / (n : ℝ))) ∧
    (1 < n →
      (n : ℝ) * μ₀ * (1 - μ₀) <
        (n : ℝ) * μ₀ * (1 - μ₀) * ((α + β + (n : ℝ)) / (α + β + 1)))

/-- L8: Conjugate Gamma–Poisson posterior mean shrinkage and Negative-Binomial overdispersion.
The posterior mean is a strict convex combination of the prior mean and sample mean,
and the Gamma–Poisson predictive variance strictly exceeds the Poisson variance. -/
def GammaPoissonShrinkageAndOverdispersionProp : Prop :=
  ∀ (α β s : ℝ) (n : ℕ),
    0 < α →
    0 < β →
    0 < n →
    0 ≤ s →
    let μ₀ : ℝ := α / β
    let w : ℝ := β / (β + (n : ℝ))
    (0 < w ∧ w < 1) ∧
    ((α + s) / (β + (n : ℝ)) = w * μ₀ + (1 - w) * (s / (n : ℝ))) ∧
    (μ₀ < μ₀ + μ₀ ^ 2 / α) ∧
    (μ₀ + μ₀ ^ 2 / α = (α / β) * (1 + 1 / β))

end CascadeVNext.Phase3BayesianCoreSpec
