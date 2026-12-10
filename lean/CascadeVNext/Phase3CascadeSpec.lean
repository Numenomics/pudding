import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 — Batch A: Cascade Holes & Optimality (Frozen Spec)

Eight frozen `Prop` targets addressing open Phase 3 obligations from
`VNEXT_REPORT.md` §16 and newly surfaced Cascade architecture improvements
(`Numenomics/numenomics#12–#14`):

* **A1 (`defensive_domination_ess_tv`)**: domination-bound defensive IS ESS & TV certificate.
* **A2 (`second_moment_reweight_monotone`)**: monotone second-moment basin reweighting for Pathfinder mixtures.
* **A3 (`poe_beta_transform_pushforward`)**: exact closed-form Beta sampler for 2-expert `α | θ`.
* **A4 (`feynman_poe_dirichlet_norm_three`)**: 3-expert Feynman–PoE Dirichlet normalization.
* **A5 (`coupled_mcmc_unbiased_telescoping`)**: Jacob–O'Leary–Atchadé telescoping unbiasedness for bounded meeting time.
* **A6 (`mh_detailed_balance_invariant`)**: finite-state Metropolis–Hastings detailed balance & invariance.
* **A7 (`tempering_log_z_convex`)**: thermodynamic integration first/second derivatives & convexity of `log Z(β)`.
* **A8 (`tempering_path_cauchy_schwarz_optimal`)**: equal-thermodynamic-length tempering ladder optimality.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3CascadeSpec

/-! ## A1. Domination-bound defensive IS ESS & TV envelope (`numenomics#14`) -/

def defensive_domination_ess_tv : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p qCore h : Ω → ℝ) (α C : ℝ),
    0 ≤ α → α < 1 → 1 ≤ C →
    (∀ x, 0 ≤ p x) → (∀ x, 0 < qCore x) → (∀ x, 0 ≤ h x) →
    (∀ x, p x ≤ C * qCore x) →
    Integrable p μ → Integrable qCore μ → Integrable h μ →
    (∫ x, p x ∂μ) = 1 → (∫ x, qCore x ∂μ) = 1 → (∫ x, h x ∂μ) = 1 →
    let q := fun x => (1 - α) * qCore x + α * h x
    Integrable (fun x => p x ^ 2 / q x) μ →
    (∫ x, p x ^ 2 / q x ∂μ) ≤ C / (1 - α) ∧
    (∫ x, |p x - q x| ∂μ) ^ 2 ≤ C / (1 - α) - 1

/-! ## A2. Monotone second-moment Pathfinder basin reweighting (`numenomics#12`) -/

def second_moment_reweight_monotone : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (q : Fin K → Ω → ℝ) (lam : Fin K → ℝ) (p : Ω → ℝ),
    (∀ c, 0 < lam c) →
    (∑ c, lam c) = 1 →
    (∀ c x, 0 < q c x) →
    (∀ x, 0 ≤ p x) →
    let qLam : Ω → ℝ := fun x => ∑ c, lam c * q c x
    let s : Fin K → ℝ := fun c => Real.sqrt (lam c * (lam c * ∫ x, (p x / qLam x) ^ 2 * (q c x) ∂μ))
    let S : ℝ := ∑ c, s c
    0 < S →
    (∀ c, 0 < s c) →
    Integrable (fun x => p x ^ 2 / qLam x) μ →
    (∀ c, Integrable (fun x => (p x / qLam x) ^ 2 * q c x) μ) →
    let lamPlus : Fin K → ℝ := fun c => s c / S
    let qPlus : Ω → ℝ := fun x => ∑ c, lamPlus c * q c x
    Integrable (fun x => p x ^ 2 / qPlus x) μ →
    (∫ x, p x ^ 2 / qPlus x ∂μ) ≤ S ^ 2 ∧
    S ^ 2 ≤ (∫ x, p x ^ 2 / qLam x ∂μ)

/-! ## A3. Exact Beta-transform pushforward sampler for 2-expert PoE (`numenomics#13`) -/

def poe_beta_transform_pushforward : Prop :=
  ∀ (A₁ A₂ ν₁ ν₂ : ℝ) (f : ℝ → ℝ),
    0 < A₁ → 0 < A₂ → 0 < ν₁ → 0 < ν₂ →
    ContinuousOn f (Set.Icc 0 1) →
    let B := Real.Gamma ν₁ * Real.Gamma ν₂ / Real.Gamma (ν₁ + ν₂)
    let phi : ℝ → ℝ := fun t => t * A₂ / (t * A₂ + (1 - t) * A₁)
    (∫ t in (0 : ℝ)..1,
      f (phi t) * (t ^ (ν₁ - 1) * (1 - t) ^ (ν₂ - 1) / B)) =
    (∫ α in (0 : ℝ)..1,
      f α * (α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ /
        (B * (α * A₁ + (1 - α) * A₂) ^ (ν₁ + ν₂))))

/-! ## A4. 3-expert Feynman–PoE Dirichlet normalization -/

def feynman_poe_dirichlet_norm_three : Prop :=
  ∀ (A₁ A₂ A₃ ν₁ ν₂ ν₃ : ℝ),
    0 < A₁ → 0 < A₂ → 0 < A₃ → 0 < ν₁ → 0 < ν₂ → 0 < ν₃ →
    (Real.Gamma (ν₁ + ν₂ + ν₃) / (Real.Gamma ν₁ * Real.Gamma ν₂ * Real.Gamma ν₃)) *
      (∫ u in (0 : ℝ)..1,
        ∫ v in (0 : ℝ)..(1 - u),
          u ^ (ν₁ - 1) * v ^ (ν₂ - 1) * (1 - u - v) ^ (ν₃ - 1) *
            A₁ ^ ν₁ * A₂ ^ ν₂ * A₃ ^ ν₃ /
            (u * A₁ + v * A₂ + (1 - u - v) * A₃) ^ (ν₁ + ν₂ + ν₃)) = 1

/-! ## A5. Unbiased coupled MCMC telescoping identity for bounded meeting time (§16) -/

def coupled_mcmc_unbiased_telescoping : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T k : ℕ) (hX hY : ℕ → Ω → ℝ) (τ : Ω → ℕ),
    k ≤ T →
    (∀ ω, τ ω ≤ T) →
    (∀ t ω, τ ω ≤ t → hX t ω = hY (t - 1) ω) →
    (∀ t ≤ T, Integrable (hX t) μ) →
    (∀ t ≤ T, Integrable (hY t) μ) →
    (∀ t, k + 1 ≤ t → t ≤ T → (∫ ω, hX (t - 1) ω ∂μ) = (∫ ω, hY (t - 1) ω ∂μ)) →
    (∫ ω, (hX k ω + ∑ t ∈ Finset.Ico (k + 1) (τ ω), (hX t ω - hY (t - 1) ω)) ∂μ) =
      (∫ ω, hX T ω ∂μ)

/-! ## A6. Finite-state Metropolis–Hastings detailed balance & invariance (§16) -/

def mhKernel {n : ℕ} (target : Fin n → ℝ) (Q : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then
    1 - ∑ k ∈ Finset.univ.erase i, Q i k * min 1 (target k * Q k i / (target i * Q i k))
  else
    Q i j * min 1 (target j * Q j i / (target i * Q i j))

def mh_detailed_balance_invariant : Prop :=
  ∀ {n : ℕ} (target : Fin n → ℝ) (Q : Fin n → Fin n → ℝ),
    (∀ i, 0 < target i) →
    (∀ i j, 0 ≤ Q i j) →
    (∀ i, ∑ j, Q i j = 1) →
    (∀ i j, Q i j = 0 ↔ Q j i = 0) →
    let P := mhKernel target Q
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, ∑ j, P i j = 1) ∧
    (∀ i j, target i * P i j = target j * P j i) ∧
    (∀ j, ∑ i, target i * P i j = target j)

/-! ## A7. Thermodynamic integration derivatives & convexity of log Z(β) -/

def temperedZ {n : ℕ} (w ℓ : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (β * ℓ i)

def temperedMean {n : ℕ} (w ℓ : Fin n → ℝ) (β : ℝ) : ℝ :=
  (∑ i, w i * Real.exp (β * ℓ i) * ℓ i) / temperedZ w ℓ β

def temperedVar {n : ℕ} (w ℓ : Fin n → ℝ) (β : ℝ) : ℝ :=
  (∑ i, w i * Real.exp (β * ℓ i) * (ℓ i - temperedMean w ℓ β) ^ 2) / temperedZ w ℓ β

def tempering_log_z_convex : Prop :=
  ∀ {n : ℕ} (w ℓ : Fin n → ℝ) (β : ℝ),
    (∀ i, 0 ≤ w i) →
    (∃ i, 0 < w i) →
    HasDerivAt (fun b => Real.log (temperedZ w ℓ b)) (temperedMean w ℓ β) β ∧
    HasDerivAt (fun b => temperedMean w ℓ b) (temperedVar w ℓ β) β ∧
    0 ≤ temperedVar w ℓ β

/-! ## A8. Equal-thermodynamic-length tempering ladder optimality -/

def tempering_path_cauchy_schwarz_optimal : Prop :=
  ∀ {L : ℕ} (Δ : Fin L → ℝ) (Λ : ℝ),
    0 < L →
    (∑ k, Δ k) = Λ →
    Λ ^ 2 / (L : ℝ) ≤ ∑ k, (Δ k) ^ 2 ∧
    ((∑ k, (Δ k) ^ 2 = Λ ^ 2 / (L : ℝ)) ↔ ∀ k, Δ k = Λ / (L : ℝ))

end CascadeVNext.Phase3CascadeSpec
