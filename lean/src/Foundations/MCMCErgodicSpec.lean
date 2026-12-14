/-
  Cascade vNext — Phase 3 Wave 6 Batch O Frozen Specification
  ============================================================

  MCMC convergence, coupling, spectral theory & EM (O1–O8):
    O1: Coupling inequality for finite total variation distance
    O2: Reversible Markov chain 2-step PSD & L² variance contraction
    O3: Lazy reversible Markov chain positive semidefiniteness
    O4: Dobrushin n-step geometric TV contraction
    O5: Cheeger indicator Dirichlet form & variance identity
    O6: 2-block Gibbs sampler detailed balance (random-scan) & stationarity (systematic-scan)
    O7: Auxiliary-variable slice sampling reversibility & PSD
    O8: Finite-state EM monotone marginal log-likelihood

  FROZEN SPEC: Prover agents MUST NOT edit this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace CascadeVNext.Phase3MCMCErgodicSpec

open scoped BigOperators

/-- O1: Coupling inequality for finite total variation distance.
For any coupling `γ` with marginals `p` and `q`, `TV(p, q) ≤ P_γ(X ≠ Y)`. -/
def CouplingTVInequalityFiniteProp : Prop :=
  ∀ {n : ℕ} (p q : Fin n → ℝ) (γ : Fin n → Fin n → ℝ),
    (∀ i j, 0 ≤ γ i j) →
    (∀ i, ∑ j, γ i j = p i) →
    (∀ j, ∑ i, γ i j = q j) →
    (1 / 2) * ∑ i, |p i - q i| ≤ ∑ i, ∑ j, if i ≠ j then γ i j else 0

/-- O2: Reversible Markov chain 2-step PSD and L² variance contraction.
For a reversible stochastic kernel `K` with stationary distribution `π`,
`⟨f, K² f⟩_π = ‖K f‖²_{L²(π)} ≥ 0` and `Var_π(K f) ≤ Var_π(f)`. -/
def ReversibleTwoStepPsdAndVarContractionProp : Prop :=
  ∀ {n : ℕ} (π : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (f : Fin n → ℝ),
    (∀ i, 0 ≤ π i) →
    (∑ i, π i = 1) →
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    (∀ i j, π i * K i j = π j * K j i) →
    let Kf : Fin n → ℝ := fun i => ∑ j, K i j * f j
    let μ : ℝ := ∑ i, π i * f i
    (∑ i, π i * f i * (∑ k, (∑ j, K i j * K j k) * f k) = ∑ j, π j * (Kf j) ^ 2) ∧
    (0 ≤ ∑ i, π i * f i * (∑ k, (∑ j, K i j * K j k) * f k)) ∧
    (∑ i, π i * (Kf i - μ) ^ 2 ≤ ∑ i, π i * (f i - μ) ^ 2)

/-- O3: Lazy reversible Markov chain positive semidefiniteness.
For any reversible stochastic kernel `K`, `K_lazy = (1/2) I + (1/2) K` satisfies
`0 ≤ ⟨f, K_lazy f⟩_π ≤ ⟨f, f⟩_π`. -/
def LazyReversibleKernelPsdProp : Prop :=
  ∀ {n : ℕ} (π : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (f : Fin n → ℝ),
    (∀ i, 0 ≤ π i) →
    (∀ i j, 0 ≤ K i j) →
    (∀ i, ∑ j, K i j = 1) →
    (∀ i j, π i * K i j = π j * K j i) →
    let KLazy : Fin n → Fin n → ℝ := fun i j =>
      (1 / 2) * (if i = j then 1 else 0) + (1 / 2) * K i j
    (0 ≤ ∑ i, π i * f i * (∑ j, KLazy i j * f j)) ∧
    (∑ i, π i * f i * (∑ j, KLazy i j * f j) ≤ ∑ i, π i * (f i) ^ 2)

/-- O4: Dobrushin n-step geometric TV contraction.
If a stochastic kernel `K` contracts TV by factor `α ≥ 0` in one step,
then `m` steps contract TV by `α ^ m`. -/
def DobrushinNStepTVContractionProp : Prop :=
  ∀ {n : ℕ} (K : Fin n → Fin n → ℝ) (α : ℝ),
    0 ≤ α →
    (∀ i, ∑ j, K i j = 1) →
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun p j => ∑ i, p i * K i j
    (∀ p q : Fin n → ℝ,
      (∑ i, p i = 1) → (∑ i, q i = 1) →
      (1 / 2) * ∑ j, |step p j - step q j| ≤ α * ((1 / 2) * ∑ i, |p i - q i|)) →
    ∀ (m : ℕ) (p q : Fin n → ℝ),
      (∑ i, p i = 1) → (∑ i, q i = 1) →
      (1 / 2) * ∑ i, |(step^[m] p) i - (step^[m] q) i| ≤
        α ^ m * ((1 / 2) * ∑ i, |p i - q i|)

/-- O5: Cheeger indicator Dirichlet form and variance identity.
For any subset `A`, `ℰ(K, 1_A) = ∑_{i ∈ A, j ∉ A} π_i K_{ij}` and
`Var_π(1_A) = π(A) (1 - π(A))`. -/
def CheegerIndicatorDirichletIdentityProp : Prop :=
  ∀ {n : ℕ} (π : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (A : Finset (Fin n)),
    (∑ i, π i = 1) →
    (∀ i, ∑ j, K i j = 1) →
    let ind : Fin n → ℝ := fun i => if i ∈ A then 1 else 0
    (∑ i, π i * ind i * (ind i - ∑ j, K i j * ind j) =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, π i * K i j) ∧
    (∑ i, π i * (ind i - ∑ k, π k * ind k) ^ 2 =
      (∑ i ∈ A, π i) * (1 - ∑ i ∈ A, π i))

/-- O6: 2-block Gibbs sampler detailed balance (random-scan) and stationarity (systematic-scan).
For a joint distribution `π(i, j)` with positive marginals, each conditional update is
reversible, their average (random-scan Gibbs) is reversible, and their composition
(systematic-scan Gibbs) leaves `π` stationary. -/
def GibbsTwoBlockInvarianceProp : Prop :=
  ∀ {m n : ℕ} (π : Fin m → Fin n → ℝ),
    (∀ i j, 0 ≤ π i j) →
    (∀ i, 0 < ∑ j, π i j) →
    (∀ j, 0 < ∑ i, π i j) →
    let K1 : (Fin m × Fin n) → (Fin m × Fin n) → ℝ := fun a b =>
      if a.2 = b.2 then π b.1 b.2 / (∑ k, π k a.2) else 0
    let K2 : (Fin m × Fin n) → (Fin m × Fin n) → ℝ := fun a b =>
      if a.1 = b.1 then π b.1 b.2 / (∑ l, π a.1 l) else 0
    let KRand : (Fin m × Fin n) → (Fin m × Fin n) → ℝ := fun a b =>
      (1 / 2) * K1 a b + (1 / 2) * K2 a b
    let KSys : (Fin m × Fin n) → (Fin m × Fin n) → ℝ := fun a c =>
      ∑ b : Fin m × Fin n, K1 a b * K2 b c
    (∀ a b, π a.1 a.2 * K1 a b = π b.1 b.2 * K1 b a) ∧
    (∀ a b, π a.1 a.2 * K2 a b = π b.1 b.2 * K2 b a) ∧
    (∀ a b, π a.1 a.2 * KRand a b = π b.1 b.2 * KRand b a) ∧
    (∀ c, ∑ a : Fin m × Fin n, π a.1 a.2 * KSys a c = π c.1 c.2)

/-- O7: Auxiliary-variable slice sampling reversibility and positive semidefiniteness.
For `π(i) = ∑_u m(i, u)` with `M(u) = ∑_i m(i, u) > 0`, the two-step kernel
`K(i, j) = ∑_u (m(i, u)/π(i)) (m(j, u)/M(u))` is row-stochastic, reversible, and PSD. -/
def SliceSamplingAuxiliaryReversiblePsdProp : Prop :=
  ∀ {n U : ℕ} (π : Fin n → ℝ) (m : Fin n → Fin U → ℝ),
    (∀ i, 0 < π i) →
    (∀ i u, 0 ≤ m i u) →
    (∀ i, ∑ u, m i u = π i) →
    (∀ u, 0 < ∑ i, m i u) →
    let M : Fin U → ℝ := fun u => ∑ i, m i u
    let K : Fin n → Fin n → ℝ := fun i j => ∑ u, (m i u / π i) * (m j u / M u)
    (∀ i, ∑ j, K i j = 1) ∧
    (∀ i j, π i * K i j = π j * K j i) ∧
    (∀ f : Fin n → ℝ, 0 ≤ ∑ i, π i * f i * (∑ j, K i j * f j))

/-- O8: Finite-state EM monotone marginal log-likelihood.
The log-likelihood change equals the Q-function increase plus a nonnegative KL divergence,
so any Q-increasing update cannot decrease the marginal log-likelihood. -/
def EmMonotoneMarginalLogLikelihoodProp : Prop :=
  ∀ {Z : ℕ} (pOld pNew : Fin Z → ℝ),
    0 < Z →
    (∀ z, 0 < pOld z) →
    (∀ z, 0 < pNew z) →
    let LOld : ℝ := ∑ z, pOld z
    let LNew : ℝ := ∑ z, pNew z
    let q : Fin Z → ℝ := fun z => pOld z / LOld
    (Real.log LNew - Real.log LOld =
      (∑ z, q z * Real.log (pNew z) - ∑ z, q z * Real.log (pOld z)) +
        ∑ z, q z * Real.log (q z / (pNew z / LNew))) ∧
    ((∑ z, q z * Real.log (pOld z) ≤ ∑ z, q z * Real.log (pNew z)) →
      Real.log LOld ≤ Real.log LNew)

end CascadeVNext.Phase3MCMCErgodicSpec
