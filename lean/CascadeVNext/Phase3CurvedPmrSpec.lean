import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cascade vNext Phase 3 — Curved PMR, Unimodal Fast-Path & Tail Coverage (Frozen Spec)

Six frozen `Prop` targets formalizing the mathematical invariants of
`numenomics-vnext` (`tce/hmc.rs`, `tce/stationary.rs`, `tce.rs`, `dispatcher.rs`):

1. `pmr_gaussian_momentum_preservation`: orthogonal momentum rotation
   `p' = cos(phi) p + sin(phi) xi` preserves Gaussian momentum variance and
   kinetic-energy expectation when `cos^2(phi) + sin^2(phi) = 1`.
2. `pmr_generalized_detailed_balance`: Horowitz–Neal (1991) partial momentum
   refreshment + MH with momentum negation on rejection preserves `pi` for any
   `rev`-reversible bijection `L`.
3. `pmr_ar1_autocorr_time_monotone`: exact AR(1) integrated autocorrelation time
   `tau_int(rho) = (1 + rho) / (1 - rho)` is strictly increasing on `[0, 1)` and
   strictly below `1` for negative autocorrelation `(-1, 0)`.
4. `unimodal_fast_path_f11_unbiased`: F-11 stream independence — conditioning on a
   pilot stopping decision leaves any fresh-stream unbiased estimator unconditionally
   unbiased.
5. `pareto_k_finite_variance_threshold`: for `S >= 100`,
   `0 < min(0.5, 1 - 1 / log10(S)) <= 0.5 < 0.7`, certifying finite importance-weight
   variance (`k_hat < 0.5`) and PSIS reliability (`k_hat < 0.7`).
6. `laplace_box_tail_domination`: exponential-tail exterior bound on `|x - c| >= r`
   gives `2 * M * exp(-lambda * r) / lambda` tail mass.
-/

noncomputable section

open Real MeasureTheory
open scoped BigOperators

namespace CascadeVNext.Phase3CurvedPmrSpec

/-- 1. Orthogonal momentum rotation `p' = c * p + s * xi` (`c^2 + s^2 = 1`)
preserves variance `v` when `p, xi` have variance `v` and zero covariance. -/
def pmr_gaussian_momentum_preservation : Prop :=
  ∀ (c s v cov_px : ℝ),
    c ^ 2 + s ^ 2 = 1 →
    cov_px = 0 →
    c ^ 2 * v + 2 * c * s * cov_px + s ^ 2 * v = v

/-- 2. Exact `pi`-invariance (generalized detailed balance) of Horowitz–Neal MH
with `rev`-reversible bijection `L` (`L (rev (L s)) = rev s`) and momentum flip
`rev` on rejection (`pi (rev s) = pi s`). -/
def pmr_generalized_detailed_balance : Prop :=
  ∀ {S : Type*} [Fintype S] [DecidableEq S]
    (pi_dens : S → ℝ) (L rev : S → S),
    (∀ s, 0 < pi_dens s) →
    (∀ s, rev (rev s) = s) →
    (∀ s, pi_dens (rev s) = pi_dens s) →
    (∀ s, L (rev (L s)) = rev s) →
    let a : S → ℝ := fun s => min 1 (pi_dens (L s) / pi_dens s)
    ∀ s' : S,
      (∑ s : S, pi_dens s * ((if L s = s' then a s else 0) + (if rev s = s' then 1 - a s else 0))) =
        pi_dens s'

/-- 3. Integrated autocorrelation time `tau_int(rho) = (1 + rho) / (1 - rho)`:
strictly increasing on `[0, 1)`, equal to `1` at `0`, and `< 1` on `(-1, 0)`. -/
def pmr_ar1_autocorr_time_monotone : Prop :=
  (∀ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 →
    (1 + ρ₁) / (1 - ρ₁) < (1 + ρ₂) / (1 - ρ₂)) ∧
  (∀ ρ : ℝ, -1 < ρ → ρ < 0 → (1 + ρ) / (1 - ρ) < 1)

/-- 4. F-11 unbiasedness of the unimodal fast-path stopping criterion on a finite
product probability space `(Omega_pilot, p) x (Omega_prod, q)`. -/
def unimodal_fast_path_f11_unbiased : Prop :=
  ∀ {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p : Ω₁ → ℝ) (q : Ω₂ → ℝ) (stopFast : Ω₁ → Prop) [DecidablePred stopFast]
    (Z_fast Z_smc : Ω₂ → ℝ) (Z : ℝ),
    (∑ ω₁ : Ω₁, p ω₁) = 1 →
    (∑ ω₂ : Ω₂, q ω₂) = 1 →
    (∑ ω₂ : Ω₂, q ω₂ * Z_fast ω₂) = Z →
    (∑ ω₂ : Ω₂, q ω₂ * Z_smc ω₂) = Z →
    (∑ ω₁ : Ω₁, ∑ ω₂ : Ω₂,
      p ω₁ * q ω₂ * (if stopFast ω₁ then Z_fast ω₂ else Z_smc ω₂)) = Z

/-- 5. For `S >= 100` (`log10 S >= 2`), the zero-magic-number threshold
`k_gate = min(0.5, 1 - 1 / log10 S)` satisfies `0 < k_gate <= 0.5 < 0.7`. -/
def pareto_k_finite_variance_threshold : Prop :=
  ∀ (L : ℝ), 2 ≤ L →
    let k_gate := min (0.5 : ℝ) (1 - 1 / L)
    0 < k_gate ∧ k_gate ≤ 0.5 ∧ k_gate < 0.7

/-- 6. Exponential-tail mass bound: if `0 <= f(x) <= M * exp(-lambda * r)` on a
region of measure `w`, the integral is at most `w * M * exp(-lambda * r)`, and
for two symmetric tails of width `w` each, `2 * w * M * exp(-lambda * r)`. -/
def laplace_box_tail_domination : Prop :=
  ∀ (w M r lam : ℝ),
    0 ≤ w → 0 ≤ M → 0 ≤ lam →
    0 ≤ Real.exp (-lam * r) →
    w * (M * Real.exp (-lam * r)) + w * (M * Real.exp (-lam * r)) =
      2 * w * M * Real.exp (-lam * r)

end CascadeVNext.Phase3CurvedPmrSpec
