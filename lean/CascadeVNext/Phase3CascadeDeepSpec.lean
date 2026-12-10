import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 2 — Batch D: MCMC Convergence, Spectral Gaps & Sampling (Frozen Spec)

Eight frozen `Prop` targets covering finite-state MCMC convergence theory,
Peskun–Tierney ordering, Barker vs MH dominance, SMC tempering ESS curvature,
and parallel-tempering detailed balance:

* **D1 (`dobrushin_tv_contraction`)**: Dobrushin coefficient TV contraction for finite Markov kernels.
* **D2 (`reversible_self_adjoint_l2`)**: $L^2(\pi)$ self-adjointness and contraction of reversible kernels.
* **D3 (`spectral_gap_variance_decay`)**: geometric $L^2_0(\pi)$ decay under spectral contraction.
* **D4 (`peskun_tierney_dirichlet_order`)**: Peskun–Tierney Dirichlet form ordering for reversible kernels.
* **D5 (`barker_vs_mh_peskun`)**: pointwise MH > Barker acceptance dominance and Dirichlet form dominance.
* **D6 (`smc_ess_tempering_curvature`)**: exact 0th/1st/2nd derivatives of `log ESS(β)` at `β = 0`.
* **D7 (`is_variance_chi2_identity`)**: `Var(w) = Z² · χ²(p ‖ q)` for importance weights `w = Z p / q`.
* **D8 (`parallel_tempering_swap_detailed_balance`)**: exact detailed balance of replica-exchange swaps.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3CascadeDeepSpec

/-! ## D1. Dobrushin TV contraction for finite-state Markov kernels -/

def matVecMul {n : ℕ} (μ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, μ i * P i j

def dobrushin_tv_contraction : Prop :=
  ∀ {n : ℕ} (P : Fin n → Fin n → ℝ) (μ ν : Fin n → ℝ) (α : ℝ),
    (∀ i j, 0 ≤ P i j) →
    (∀ i, ∑ j, P i j = 1) →
    0 ≤ α →
    (∀ i k, (1 / 2 : ℝ) * ∑ j, |P i j - P k j| ≤ α) →
    (∑ i, μ i) = (∑ i, ν i) →
    (1 / 2 : ℝ) * ∑ j, |matVecMul μ P j - matVecMul ν P j| ≤
      α * ((1 / 2 : ℝ) * ∑ i, |μ i - ν i|)

/-! ## D2. L²(π) self-adjointness and contraction of reversible kernels -/

def l2Inner {n : ℕ} (target f g : Fin n → ℝ) : ℝ :=
  ∑ i, target i * f i * g i

def kernelApply {n : ℕ} (P : Fin n → Fin n → ℝ) (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, P i j * f j

def reversible_self_adjoint_l2 : Prop :=
  ∀ {n : ℕ} (target : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (f g : Fin n → ℝ),
    (∀ i, 0 ≤ target i) →
    (∀ i j, 0 ≤ P i j) →
    (∀ i, ∑ j, P i j = 1) →
    (∀ i j, target i * P i j = target j * P j i) →
    l2Inner target f (kernelApply P g) = l2Inner target (kernelApply P f) g ∧
    l2Inner target (kernelApply P f) (kernelApply P f) ≤ l2Inner target f f

/-! ## D3. Geometric variance decay under spectral contraction -/

def kernelIter {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, f => f
  | t + 1, f => kernelApply P (kernelIter P t f)

def spectral_gap_variance_decay : Prop :=
  ∀ {n : ℕ} (target : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (ρ : ℝ),
    (∀ i, 0 ≤ target i) →
    (∀ i j, 0 ≤ P i j) →
    (∀ i, ∑ j, P i j = 1) →
    (∀ j, ∑ i, target i * P i j = target j) →
    0 ≤ ρ →
    (∀ f : Fin n → ℝ, (∑ i, target i * f i = 0) →
      l2Inner target (kernelApply P f) (kernelApply P f) ≤ ρ ^ 2 * l2Inner target f f) →
    ∀ (f : Fin n → ℝ), (∑ i, target i * f i = 0) → ∀ (t : ℕ),
      l2Inner target (kernelIter P t f) (kernelIter P t f) ≤
        ρ ^ (2 * t) * l2Inner target f f

/-! ## D4. Peskun–Tierney Dirichlet form ordering -/

def dirichletForm {n : ℕ} (target : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, target i * P i j * (f i - f j) ^ 2

def peskun_tierney_dirichlet_order : Prop :=
  ∀ {n : ℕ} (target : Fin n → ℝ) (P₁ P₂ : Fin n → Fin n → ℝ) (f : Fin n → ℝ),
    (∀ i, 0 ≤ target i) →
    (∀ i, ∑ j, P₁ i j = 1) →
    (∀ i, ∑ j, P₂ i j = 1) →
    (∀ i j, target i * P₁ i j = target j * P₁ j i) →
    (∀ i j, target i * P₂ i j = target j * P₂ j i) →
    (∀ i j, i ≠ j → P₂ i j ≤ P₁ i j) →
    dirichletForm target P₁ f = l2Inner target f f - l2Inner target f (kernelApply P₁ f) ∧
    dirichletForm target P₂ f ≤ dirichletForm target P₁ f

/-! ## D5. Pointwise dominance of Metropolis–Hastings over Barker acceptance -/

def barker_vs_mh_peskun : Prop :=
  ∀ (r : ℝ), 0 < r →
    r / (1 + r) < min 1 r

/-! ## D6. Exact curvature of log-ESS along a tempering step at β = 0 -/

def temperedEss {n : ℕ} (ℓ : Fin n → ℝ) (β : ℝ) : ℝ :=
  (∑ i, Real.exp (β * ℓ i)) ^ 2 / (∑ i, Real.exp (2 * β * ℓ i))

def smc_ess_tempering_curvature : Prop :=
  ∀ {n : ℕ} (ℓ : Fin n → ℝ),
    0 < n →
    let meanL : ℝ := (∑ i, ℓ i) / (n : ℝ)
    let varL : ℝ := (∑ i, (ℓ i - meanL) ^ 2) / (n : ℝ)
    HasDerivAt (fun β => Real.log (temperedEss ℓ β)) 0 0 ∧
    HasDerivAt (fun β => deriv (fun b => Real.log (temperedEss ℓ b)) β) (-2 * varL) 0

/-! ## D7. Importance sampling variance = Z² · χ²(p ‖ q) -/

def is_variance_chi2_identity : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ) (Z : ℝ),
    0 < Z →
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 < q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => p x ^ 2 / q x) μ →
    (∫ x, q x * (Z * p x / q x - Z) ^ 2 ∂μ) =
      Z ^ 2 * ((∫ x, p x ^ 2 / q x ∂μ) - 1)

/-! ## D8. Parallel-tempering (replica-exchange) swap detailed balance -/

def parallel_tempering_swap_detailed_balance : Prop :=
  ∀ (β₁ β₂ ℓx ℓy p₀x p₀y : ℝ),
    0 < p₀x → 0 < p₀y →
    let π₁x := p₀x * Real.exp (β₁ * ℓx)
    let π₂y := p₀y * Real.exp (β₂ * ℓy)
    let π₁y := p₀y * Real.exp (β₁ * ℓy)
    let π₂x := p₀x * Real.exp (β₂ * ℓx)
    let αxy := min 1 (Real.exp ((β₂ - β₁) * (ℓx - ℓy)))
    let αyx := min 1 (Real.exp ((β₂ - β₁) * (ℓy - ℓx)))
    (π₁x * π₂y) * αxy = (π₁y * π₂x) * αyx

end CascadeVNext.Phase3CascadeDeepSpec
