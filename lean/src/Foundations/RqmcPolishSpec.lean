import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cascade vNext Phase 3 — RQMC Polish, Diagonal Shrinkage & Adaptive Tail (Frozen Spec)

Four frozen `Prop` targets formalizing the mathematical invariants of the RQMC
empirical mixture-IS polish (`tce/polish.rs`):

1. `cranley_patterson_fract_bijection`:
   For any `x : ℝ` and `u ∈ [0, 1)`, the Cranley–Patterson modulo-1 shift
   `y = Int.fract (x + u)` lies in `[0, 1)` and has exact two-sided inverse
   `Int.fract (y - x) = u`, preserving `Uniform[0, 1)` marginals.
2. `rqmc_mixture_is_unbiased`:
   By linearity of expectation (without requiring independence across draws `i`),
   any component-stratified RQMC estimator whose `i`-th draw in component `k`
   has marginal `q_k k` is strictly unbiased for `Z = ∑ x, pi x` (F-11).
3. `diagonal_shrinkage_pd_and_trace`:
   For any symmetric positive-definite covariance `Σ` and shrinkage `λ ∈ [0, 1]`,
   `(1 - λ) * Σ + λ * diag(Σ)` is strictly positive-definite and preserves `tr(Σ)`.
4. `student_t_tail_domination`:
   For `0 < ν₁ ≤ ν₂`, `0 ≤ d`, and all Mahalanobis distances `q ≥ 0`,
   `(1 + q / ν₁) ^ (ν₁ + d) ≤ (ν₂ / ν₁) ^ (ν₁ + d) * (1 + q / ν₂) ^ (ν₂ + d)`,
   so `t_{ν₁}` dominates `t_{ν₂}` everywhere in the tails.
-/

noncomputable section

open scoped BigOperators

namespace CascadeVNext.Phase3RqmcPolishSpec

/-- 1. Cranley–Patterson modulo-1 shift is a bijection on `[0, 1)` with exact inverse. -/
def cranley_patterson_fract_bijection : Prop :=
  ∀ (x u : ℝ), 0 ≤ u → u < 1 →
    0 ≤ Int.fract (x + u) ∧ Int.fract (x + u) < 1 ∧
      Int.fract (Int.fract (x + u) - x) = u

/-- 2. Component-stratified RQMC mixture IS is strictly F-11 unbiased for `Z`
(linearity of expectation holds without independence across draws `i`). -/
def rqmc_mixture_is_unbiased : Prop :=
  ∀ {X K : Type*} [Fintype X] [Fintype K]
    (pi q : X → ℝ) (q_k : K → X → ℝ) (N_k : K → ℕ) (N : ℕ),
    0 < N →
    (∑ k : K, N_k k) = N →
    (∀ x, q x = ∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * q_k k x) →
    (∀ x, q x ≠ 0) →
    (1 / (N : ℝ)) * ∑ k : K, ∑ _i ∈ Finset.range (N_k k),
      ∑ x : X, q_k k x * (pi x / q x) = ∑ x : X, pi x

/-- 3. Diagonal-target covariance shrinkage `(1 - λ) Σ + λ diag(Σ)` is strictly
positive-definite and trace-preserving for `λ ∈ [0, 1]`. -/
def diagonal_shrinkage_pd_and_trace : Prop :=
  ∀ (d : ℕ) (S : Fin d → Fin d → ℝ) (lam : ℝ),
    0 ≤ lam → lam ≤ 1 →
    (∀ v : Fin d → ℝ, (∃ i, v i ≠ 0) →
      0 < ∑ i : Fin d, ∑ j : Fin d, v i * S i j * v j) →
    let S_reg : Fin d → Fin d → ℝ := fun i j =>
      (1 - lam) * S i j + lam * (if i = j then S i j else 0)
    (∀ v : Fin d → ℝ, (∃ i, v i ≠ 0) →
      0 < ∑ i : Fin d, ∑ j : Fin d, v i * S_reg i j * v j) ∧
    (∑ i : Fin d, S_reg i i = ∑ i : Fin d, S i i)

/-- 4. Heavy-tailed Student-t (`ν₁ ≤ ν₂`) dominates lighter-tailed `t_{ν₂}`
everywhere in Mahalanobis distance `q ≥ 0`. -/
def student_t_tail_domination : Prop :=
  ∀ (ν₁ ν₂ d q : ℝ),
    0 < ν₁ → ν₁ ≤ ν₂ → 0 ≤ d → 0 ≤ q →
    (1 + q / ν₁) ^ (ν₁ + d) ≤ (ν₂ / ν₁) ^ (ν₁ + d) * (1 + q / ν₂) ^ (ν₂ + d)

end CascadeVNext.Phase3RqmcPolishSpec
