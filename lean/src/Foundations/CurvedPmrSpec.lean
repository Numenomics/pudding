import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cascade vNext Phase 3 — Curved PMR, Unimodal Fast-Path & Tail Coverage (Frozen Spec)

Six `Prop` targets formalizing the mathematical invariants of
`numenomics-cascade` (`tce/hmc.rs`, `tce/stationary.rs`, `tce.rs`, `dispatcher.rs`):

1. `pmr_orthogonal_variance_algebra`: scalar algebraic variance identity
   `c^2 * v + 2 * c * s * cov_px + s^2 * v = v` when `c^2 + s^2 = 1` and `cov_px = 0`.
2. `pmr_generalized_detailed_balance`: Horowitz–Neal (1991) partial momentum
   refreshment + MH with momentum negation on rejection preserves `pi` for any
   `rev`-reversible bijection `L`.
3. `pmr_ar1_autocorr_time_monotone`: exact AR(1) integrated autocorrelation time
   `tau_int(rho) = (1 + rho) / (1 - rho)` is strictly increasing on `[0, 1)` and
   strictly below `1` for negative autocorrelation `(-1, 0)`.
4. `unimodal_fast_path_f11_unbiased`: F-11 stream independence — conditioning on a
   pilot stopping decision leaves any fresh-stream unbiased estimator unconditionally
   unbiased.
5. `psis_k_gate_formula_bounds`: scalar bounds on the PSIS Pareto-`k` gate formula
   `k_gate(L) = min(0.5, 1 - 1 / L)` for `L > 1` (`0 < k_gate <= 0.5 < 0.7`, and
   `k_gate = 0.5` for `L >= 2`).
6. `laplace_box_tail_domination`: Lebesgue exterior-tail domination bound — any
   function `f` bounded by `M * exp(-lam * |x - c|)` on `|x - c| >= r` (`r >= 0`,
   `M >= 0`, `lam > 0`) has exterior tail mass at most `2 * M * exp(-lam * r) / lam`.
-/

noncomputable section

open Real MeasureTheory
open scoped BigOperators ENNReal

namespace Cascade.Phase3CurvedPmrSpec

/-- 1. Scalar algebraic identity for the variance formula of an orthogonal linear
combination: when `c^2 + s^2 = 1` and `cov_px = 0`,
`c^2 * v + 2 * c * s * cov_px + s^2 * v = v`.
(Purely scalar algebra; does not formalize Gaussian distributions or random variables.) -/
def pmr_orthogonal_variance_algebra : Prop :=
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

/-- 5. Scalar bounds on the PSIS Pareto-`k` gate formula `k_gate(L) = min(0.5, 1 - 1 / L)`
for `1 < L` (intended for `L = log10 S`, `S > 10`): `0 < k_gate <= 0.5 < 0.7`, and
`k_gate = 0.5` whenever `2 <= L`.
(Purely scalar gate-threshold arithmetic; does not formalize generalized Pareto tail
variance.) -/
def psis_k_gate_formula_bounds : Prop :=
  ∀ (L : ℝ), 1 < L →
    let k_gate := min (0.5 : ℝ) (1 - 1 / L)
    0 < k_gate ∧ k_gate ≤ 0.5 ∧ k_gate < 0.7 ∧ (2 ≤ L → k_gate = 0.5)

/-- 6. Exponential-tail exterior domination bound: for any `c`, half-width `r >= 0`,
amplitude `M >= 0`, and decay rate `lam > 0`, if `f x <= M * exp(-lam * |x - c|)` on
the box exterior `{x : ℝ | r <= |x - c|}`, then the lower Lebesgue integral of
`ENNReal.ofReal (f x)` over `{x : ℝ | r <= |x - c|}` is bounded above by
`ENNReal.ofReal (2 * M * exp(-lam * r) / lam)`. -/
def laplace_box_tail_domination : Prop :=
  ∀ (c r M lam : ℝ) (f : ℝ → ℝ),
    0 ≤ r → 0 ≤ M → 0 < lam →
    (∀ x, r ≤ |x - c| → f x ≤ M * Real.exp (-lam * |x - c|)) →
    ∫⁻ x in {x : ℝ | r ≤ |x - c|}, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (2 * M * Real.exp (-lam * r) / lam)

end Cascade.Phase3CurvedPmrSpec
