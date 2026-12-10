import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Cascade vNext Phase 3 Wave 2 — Batch F: Bayesian Decision & Information Theory (Frozen Spec)

Eight frozen `Prop` targets expanding the Bayesian statistics & information
theory library in `pudding`:

* **F1 (`kl_pinsker_two_state`)**: exact 2-state Pinsker inequality `2(p - q)² ≤ kl(p ‖ q)`.
* **F2 (`jeffreys_prior_reparam_invariant`)**: 1D reparametrization invariance of Jeffreys prior.
* **F3 (`bayes_factor_transitivity`)**: Bayes factor transitivity, reciprocity & posterior odds update.
* **F4 (`dirichlet_multinomial_posterior_mean`)**: K-category Dirichlet–Multinomial posterior mean convex combination.
* **F5 (`inverse_gamma_normal_variance_update`)**: Inverse-Gamma–Normal conjugate variance density identity.
* **F6 (`law_of_total_variance_finite`)**: law of total expectation & law of total variance on finite joints.
* **F7 (`kl_chain_rule_finite`)**: chain rule for finite-state KL divergence.
* **F8 (`f_divergence_nonneg_finite`)**: general finite-state `f`-divergence non-negativity.
-/

noncomputable section

open Real
open scoped BigOperators

namespace CascadeVNext.Phase3BayesMoreSpec

/-! ## F1. Exact 2-state Pinsker inequality -/

def kl_pinsker_two_state : Prop :=
  ∀ (p q : ℝ),
    0 < p → p < 1 → 0 < q → q < 1 →
    2 * (p - q) ^ 2 ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-! ## F2. 1D Jeffreys prior reparametrization invariance -/

def jeffreys_prior_reparam_invariant : Prop :=
  ∀ (I_psi dphi : ℝ),
    0 ≤ I_psi →
    let I_theta := I_psi * dphi ^ 2
    Real.sqrt I_theta = Real.sqrt I_psi * |dphi|

/-! ## F3. Bayes factor transitivity, reciprocity & posterior odds -/

def bayes_factor_transitivity : Prop :=
  ∀ (Z₁ Z₂ Z₃ π₁ π₂ : ℝ),
    0 < Z₁ → 0 < Z₂ → 0 < Z₃ → 0 < π₁ → 0 < π₂ →
    let BF₁₂ := Z₁ / Z₂
    let BF₂₃ := Z₂ / Z₃
    let BF₁₃ := Z₁ / Z₃
    let BF₂₁ := Z₂ / Z₁
    let post₁ := π₁ * Z₁ / (π₁ * Z₁ + π₂ * Z₂)
    let post₂ := π₂ * Z₂ / (π₁ * Z₁ + π₂ * Z₂)
    BF₁₂ * BF₂₃ = BF₁₃ ∧
    BF₁₂ * BF₂₁ = 1 ∧
    post₁ / post₂ = BF₁₂ * (π₁ / π₂)

/-! ## F4. K-category Dirichlet–Multinomial posterior mean -/

def dirichlet_multinomial_posterior_mean : Prop :=
  ∀ {K : ℕ} (α : Fin K → ℝ) (n : Fin K → ℕ),
    (∀ k, 0 < α k) →
    0 < K →
    let α₀ : ℝ := ∑ k, α k
    let N : ℕ := ∑ k, n k
    0 < N →
    let w : ℝ := α₀ / (α₀ + (N : ℝ))
    let postMean : Fin K → ℝ := fun k => (α k + (n k : ℝ)) / (α₀ + (N : ℝ))
    0 < w ∧ w < 1 ∧
    (∑ k, postMean k) = 1 ∧
    (∀ k, postMean k = w * (α k / α₀) + (1 - w) * ((n k : ℝ) / (N : ℝ)))

/-! ## F5. Inverse-Gamma–Normal conjugate variance density identity -/

def inverse_gamma_normal_variance_update : Prop :=
  ∀ {n : ℕ} (α β μ σ : ℝ) (y : Fin n → ℝ),
    0 < α → 0 < β → 0 < σ →
    let ss : ℝ := ∑ i, (y i - μ) ^ 2
    (σ ^ 2) ^ (-(α + 1)) * Real.exp (-(β / σ ^ 2)) *
      (∏ i, σ⁻¹ * Real.exp (-((y i - μ) ^ 2 / (2 * σ ^ 2)))) =
    (σ ^ 2) ^ (-(α + (n : ℝ) / 2 + 1)) * Real.exp (-((β + ss / 2) / σ ^ 2))

/-! ## F6. Law of total expectation & total variance on finite joints -/

def law_of_total_variance_finite : Prop :=
  ∀ {n m : ℕ} (p : Fin n → Fin m → ℝ) (X : Fin n → Fin m → ℝ),
    (∀ i j, 0 ≤ p i j) →
    (∑ i, ∑ j, p i j) = 1 →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    (∀ i, 0 < pX i) →
    let condMean : Fin n → ℝ := fun i => (∑ j, p i j * X i j) / pX i
    let condVar : Fin n → ℝ := fun i => (∑ j, p i j * (X i j - condMean i) ^ 2) / pX i
    let totalMean : ℝ := ∑ i, ∑ j, p i j * X i j
    let totalVar : ℝ := ∑ i, ∑ j, p i j * (X i j - totalMean) ^ 2
    (∑ i, pX i * condMean i) = totalMean ∧
    totalVar = (∑ i, pX i * condVar i) + (∑ i, pX i * (condMean i - totalMean) ^ 2)

/-! ## F7. Chain rule for finite-state KL divergence -/

def kl_chain_rule_finite : Prop :=
  ∀ {n m : ℕ} (p q : Fin n → Fin m → ℝ),
    (∀ i j, 0 < p i j) →
    (∀ i j, 0 < q i j) →
    0 < m →
    let pX : Fin n → ℝ := fun i => ∑ j, p i j
    let qX : Fin n → ℝ := fun i => ∑ j, q i j
    let pCond : Fin n → Fin m → ℝ := fun i j => p i j / pX i
    let qCond : Fin n → Fin m → ℝ := fun i j => q i j / qX i
    (∑ i, ∑ j, p i j * Real.log (p i j / q i j)) =
      (∑ i, pX i * Real.log (pX i / qX i)) +
      (∑ i, pX i * ∑ j, pCond i j * Real.log (pCond i j / qCond i j))

/-! ## F8. General finite-state f-divergence non-negativity -/

def f_divergence_nonneg_finite : Prop :=
  ∀ {n : ℕ} (f : ℝ → ℝ) (p q : Fin n → ℝ),
    ConvexOn ℝ (Set.Ioi 0) f →
    f 1 = 0 →
    (∀ i, 0 < p i) →
    (∀ i, 0 < q i) →
    (∑ i, p i) = 1 →
    (∑ i, q i) = 1 →
    0 ≤ ∑ i, q i * f (p i / q i)

end CascadeVNext.Phase3BayesMoreSpec
