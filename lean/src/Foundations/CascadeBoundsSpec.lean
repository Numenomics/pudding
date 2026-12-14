import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Wave 4 — Batch J: Cascade Quantitative Error & Geometry Bounds (Frozen Spec)

Eight frozen `Prop` targets covering SNIS ratio error envelopes, harmonic-mean
evidence bias, Gelman–Rubin ANOVA decomposition, convexity of mixture `χ²`,
involutive HMC detailed balance, SMC telescoping, PoE precision dominance,
and TV-to-Wasserstein-1 bounds:

* **J1 (`snis_ratio_error_envelope`)**: SNIS error bound under multiplicative weight perturbation `a ≤ w/w* ≤ b`.
* **J2 (`harmonic_mean_estimator_upward_bias`)**: harmonic mean evidence estimator has `E[Ẑ_HM] ≥ Z`.
* **J3 (`gelman_rubin_anova_identity`)**: exact total-variance = within-chain + between-chain ANOVA split.
* **J4 (`mixture_chi2_convex_in_alpha`)**: `α ↦ ∫ p² / ((1 - α) q₁ + α q₂)` is convex on `[0, 1]`.
* **J5 (`involutive_hmc_detailed_balance`)**: involutive map `Ψ` with `Ψ ∘ Ψ = id` satisfies MH Boltzmann detailed balance.
* **J6 (`smc_log_evidence_telescoping`)**: exact telescoping of tempered SMC evidence ratios & log-ratios.
* **J7 (`poe_precision_pd_loewner`)**: weighted sum of PD expert precisions is PD and Loewner-dominates each component.
* **J8 (`wasserstein1_le_diam_mul_tv`)**: finite-space 1-Lipschitz dual distance ≤ `diam · TV(p, q)`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3CascadeBoundsSpec

/-! ## J1. SNIS ratio error envelope under weight perturbation -/

def snis_ratio_error_envelope : Prop :=
  ∀ {n : ℕ} (w wStar f : Fin n → ℝ) (a b : ℝ),
    0 < a → a ≤ b →
    (∀ i, 0 < wStar i) →
    (∀ i, 0 ≤ f i) →
    (∀ i, a * wStar i ≤ w i ∧ w i ≤ b * wStar i) →
    0 < ∑ i, wStar i →
    let μStar := (∑ i, wStar i * f i) / (∑ i, wStar i)
    let μHat := (∑ i, w i * f i) / (∑ i, w i)
    (a / b) * μStar ≤ μHat ∧ μHat ≤ (b / a) * μStar

/-! ## J2. Harmonic mean evidence estimator is upwardly biased -/

def harmonic_mean_estimator_upward_bias : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Zhat : Ω → ℝ) (Z : ℝ),
    0 < Z →
    (∀ x, 0 < Zhat x) →
    Integrable Zhat μ →
    Integrable (fun x => (Zhat x)⁻¹) μ →
    (∫ x, (Zhat x)⁻¹ ∂μ) = Z⁻¹ →
    Z ≤ ∫ x, Zhat x ∂μ

/-! ## J3. Gelman–Rubin multi-chain ANOVA variance identity -/

def gelman_rubin_anova_identity : Prop :=
  ∀ {M N : ℕ} (x : Fin M → Fin N → ℝ),
    0 < M → 0 < N →
    let chainMean : Fin M → ℝ := fun m => (∑ i, x m i) / (N : ℝ)
    let grandMean : ℝ := (∑ m, chainMean m) / (M : ℝ)
    let totalSS : ℝ := ∑ m, ∑ i, (x m i - grandMean) ^ 2
    let withinSS : ℝ := ∑ m, ∑ i, (x m i - chainMean m) ^ 2
    let betweenSS : ℝ := (N : ℝ) * ∑ m, (chainMean m - grandMean) ^ 2
    totalSS = withinSS + betweenSS

/-! ## J4. Mixture χ² second-moment functional is convex in mixing weight α -/

def mixture_chi2_convex_in_alpha : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q₁ q₂ : Ω → ℝ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    (∀ x, 0 ≤ p x) → (∀ x, 0 < q₁ x) → (∀ x, 0 < q₂ x) →
    Integrable (fun x => p x ^ 2 / q₁ x) μ →
    Integrable (fun x => p x ^ 2 / q₂ x) μ →
    Integrable (fun x => p x ^ 2 / ((1 - α) * q₁ x + α * q₂ x)) μ →
    (∫ x, p x ^ 2 / ((1 - α) * q₁ x + α * q₂ x) ∂μ) ≤
      (1 - α) * (∫ x, p x ^ 2 / q₁ x ∂μ) + α * (∫ x, p x ^ 2 / q₂ x ∂μ)

/-! ## J5. Involutive HMC / MAMS Boltzmann detailed balance -/

def involutive_hmc_detailed_balance : Prop :=
  ∀ {Z : Type*} (Ψ : Z → Z) (H : Z → ℝ),
    (∀ z, Ψ (Ψ z) = z) →
    ∀ z,
      let dH := H (Ψ z) - H z
      let dHRev := H (Ψ (Ψ z)) - H (Ψ z)
      dHRev = -dH ∧
      Real.exp (-H z) * min 1 (Real.exp (-dH)) =
        Real.exp (-H (Ψ z)) * min 1 (Real.exp (-dHRev))

/-! ## J6. Tempered SMC evidence ratio & log-evidence telescoping -/

def smc_log_evidence_telescoping : Prop :=
  ∀ (T : ℕ) (Z : ℕ → ℝ),
    (∀ t ≤ T, 0 < Z t) →
    (∏ t ∈ Finset.range T, Z (t + 1) / Z t) = Z T / Z 0 ∧
    (∑ t ∈ Finset.range T, Real.log (Z (t + 1) / Z t)) = Real.log (Z T) - Real.log (Z 0)

/-! ## J7. Product-of-Experts Gaussian precision positive-definiteness & Loewner dominance -/

def poe_precision_pd_loewner : Prop :=
  ∀ {K d : ℕ} (w : Fin K → ℝ) (P : Fin K → Matrix (Fin d) (Fin d) ℝ),
    0 < K →
    (∀ k, 0 < w k) →
    (∀ k (x : Fin d → ℝ), x ≠ 0 → 0 < x ⬝ᵥ (P k *ᵥ x)) →
    let Pfused : Matrix (Fin d) (Fin d) ℝ := ∑ k, w k • P k
    (∀ x : Fin d → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Pfused *ᵥ x)) ∧
    (∀ k (x : Fin d → ℝ), w k * (x ⬝ᵥ (P k *ᵥ x)) ≤ x ⬝ᵥ (Pfused *ᵥ x))

/-! ## J8. 1-Lipschitz Wasserstein-1 dual bounded by diameter times TV -/

def wasserstein1_le_diam_mul_tv : Prop :=
  ∀ {n : ℕ} (p q f : Fin n → ℝ) (D : ℝ),
    0 ≤ D →
    (∑ i, p i) = 1 → (∑ i, q i) = 1 →
    (∀ i j, |f i - f j| ≤ D) →
    |∑ i, f i * (p i - q i)| ≤ D * ((1 / 2 : ℝ) * ∑ i, |p i - q i|)

end CascadeVNext.Phase3CascadeBoundsSpec
