import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cascade vNext Phase 3 — Atlas SOTA Polish & Stratified Readout (Frozen Spec)

Five frozen `Prop` targets formalizing the mathematical invariants of the
zero-magic-number Empirical Mixture-IS Polish (`tce/polish.rs`) in
`numenomics-cascade`:

1. `stratified_mixture_is_unbiased`:
   For any finite mixture `q(x) = ∑ k, (N_k / N) * q_k(x)` with `N_k` samples
   drawn from each component `q_k` (`∑ k, N_k = N`), the component-stratified
   balance-heuristic IS estimator has exact expectation `∑ x, pi(x) = Z`
   (F-11 unbiasedness).
2. `stratified_variance_domination`:
   The variance of the stratified mixture IS estimator is at most the variance
   of the unstratified multinomial mixture IS estimator, with exact gap
   `(1 / N) * ∑ k, p_k * (μ_k - Z)^2 ≥ 0`.
3. `systematic_stratum_offspring_bounds`:
   For any contiguous stratum of normalized weights summing to `W_S ∈ [0, 1]`
   and `M ≥ 1` systematic draws `U_j = (u + j) / M` (`u ∈ [0, 1)`), the
   stratum offspring count `N_S` satisfies `M * W_S - 1 < N_S < M * W_S + 1`
   (at most 1 particle of resampling noise beyond `M * W_S`).
4. `hamilton_apportionment_exact_sum_and_bound`:
   For any non-negative weights `w_k` summing to `S > 0` and integer `N`,
   exact-sum integer counts `c_k` produced by floor + remainder distribution
   sum to `N` and satisfy `|c_k - N * w_k / S| < 1`.
5. `shrinkage_and_quantile_laws_monotone`:
   - Empirical Bayes covariance shrinkage `λ(d, n) = (d + 1) / (n + d + 1)`
     lies in `(0, 1)` for `d ≥ 1, n ≥ 1` and is strictly decreasing in `n`.
   - Bahadur–Kiefer quantile sample size `n_q(c_q, ε) = c_q / ε^2` is strictly
     positive and strictly decreasing in `ε > 0`.
-/

noncomputable section

open scoped BigOperators

namespace Cascade.Phase3AtlasSotaSpec

/-- 1. Component-stratified balance-heuristic IS is strictly unbiased for `Z`. -/
def stratified_mixture_is_unbiased : Prop :=
  ∀ {X K : Type*} [Fintype X] [Fintype K]
    (pi q : X → ℝ) (q_k : K → X → ℝ) (N_k : K → ℕ) (N : ℕ),
    0 < N →
    (∑ k : K, N_k k) = N →
    (∀ x, q x = ∑ k : K, ((N_k k : ℝ) / (N : ℝ)) * q_k k x) →
    (∀ x, q x ≠ 0) →
    (1 / (N : ℝ)) * ∑ k : K, (N_k k : ℝ) * ∑ x : X, q_k k x * (pi x / q x) =
      ∑ x : X, pi x

/-- 2. Stratified mixture IS variance is at most multinomial mixture IS variance,
with exact between-component variance gap `(1 / N) * ∑ k, p_k * (μ_k - Z)^2`. -/
def stratified_variance_domination : Prop :=
  ∀ {K : Type*} [Fintype K]
    (p μ σ2 : K → ℝ) (Z : ℝ) (N : ℕ),
    0 < N →
    (∀ k, 0 ≤ p k) →
    (∑ k : K, p k) = 1 →
    (∑ k : K, p k * μ k) = Z →
    let var_strat := (1 / (N : ℝ)) * ∑ k : K, p k * σ2 k
    let var_mult := (1 / (N : ℝ)) * ((∑ k : K, p k * σ2 k) + ∑ k : K, p k * (μ k - Z) ^ 2)
    var_strat ≤ var_mult ∧
      var_mult - var_strat = (1 / (N : ℝ)) * ∑ k : K, p k * (μ k - Z) ^ 2

/-- 3. Systematic resampling stratum offspring count lies within `< 1` of `M * W_S`. -/
def systematic_stratum_offspring_bounds : Prop :=
  ∀ (M : ℕ) (u a b : ℝ),
    0 < M →
    0 ≤ u → u < 1 →
    0 ≤ a → a ≤ b → b ≤ 1 →
    let count := (Finset.filter (fun j : ℕ =>
      let t := (u + (j : ℝ)) / (M : ℝ)
      a ≤ t ∧ t < b) (Finset.range M)).card
    (M : ℝ) * (b - a) - 1 < (count : ℝ) ∧ (count : ℝ) < (M : ℝ) * (b - a) + 1

/-- 4. Largest-remainder (Hamilton) integer apportionment: for any `K` nonnegative
weights `w : Fin K → ℝ` with `S = ∑ k, w k > 0` and total budget `N : ℕ`, let
`q k = N * w k / S`, `f k = ⌊q k⌋₊`, `r k = q k - f k`, and `R = N - ∑ k, f k`.
Then:
- There exists a largest-remainder subset `T : Finset (Fin K)` of cardinality `R`
  (`∀ k ∈ T, ∀ j ∉ T, r j ≤ r k`).
- For EVERY such largest-remainder subset `T`, the integer counts
  `c k = f k + (if k ∈ T then 1 else 0)` sum to `N` identically (`∑ k, c k = N`)
  and satisfy the strict quota bound `|(c k : ℝ) - q k| < 1` for every `k`. -/
def hamilton_apportionment_exact_sum_and_bound : Prop :=
  ∀ (K N : ℕ) (w : Fin K → ℝ),
    (∀ k, 0 ≤ w k) →
    0 < ∑ k : Fin K, w k →
    let S : ℝ := ∑ k : Fin K, w k
    let q : Fin K → ℝ := fun k => (N : ℝ) * w k / S
    let f : Fin K → ℕ := fun k => Nat.floor (q k)
    let r : Fin K → ℝ := fun k => q k - (f k : ℝ)
    let R : ℕ := N - ∑ k : Fin K, f k
    (∃ T : Finset (Fin K), T.card = R ∧ ∀ k ∈ T, ∀ j ∉ T, r j ≤ r k) ∧
    (∀ T : Finset (Fin K), T.card = R → (∀ k ∈ T, ∀ j ∉ T, r j ≤ r k) →
      let c : Fin K → ℕ := fun k => f k + if k ∈ T then 1 else 0
      (∑ k : Fin K, c k) = N ∧ ∀ k : Fin K, |(c k : ℝ) - q k| < 1)

/-- 5. Zero-magic-number shrinkage & quantile sizing laws:
`λ(d, n) = (d + 1) / (n + d + 1) ∈ (0, 1)` is strictly decreasing in `n`, and
`n_q(c_q, ε) = c_q / ε^2` is positive and strictly decreasing in `ε`. -/
def shrinkage_and_quantile_laws_monotone : Prop :=
  (∀ d n₁ n₂ : ℕ, 1 ≤ d → 1 ≤ n₁ → n₁ < n₂ →
    let lam := fun n : ℕ => ((d + 1 : ℝ) / ((n + d + 1 : ℕ) : ℝ))
    0 < lam n₂ ∧ lam n₂ < lam n₁ ∧ lam n₁ < 1) ∧
  (∀ c_q ε₁ ε₂ : ℝ, 0 < c_q → 0 < ε₁ → ε₁ < ε₂ →
    0 < c_q / ε₂ ^ 2 ∧ c_q / ε₂ ^ 2 < c_q / ε₁ ^ 2)

end Cascade.Phase3AtlasSotaSpec
