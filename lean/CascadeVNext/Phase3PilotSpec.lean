import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Notation

/-!
# Cascade vNext Phase 3 Pilot Specification (Frozen)

Six frozen `Prop` targets spanning:
1. **Cascade Defensive IS & Error Envelopes** (`defensive_ess_floor_general`,
   `is_kahn_marshall_optimal`, `tv_le_half_sqrt_chi2`): general dimension-free
   ESS floor for arbitrary target/tail densities, Kahn–Marshall proposal
   optimality, and the exact χ²-to-TV error envelope.
2. **Phase 3 Open Obligations from `VNEXT_REPORT.md` §16**
   (`suwa_todo_kernel_invariant`, `stratified_rao_blackwell_pythagoras`,
   `feynman_poe_dirichlet_norm_two`): kernel-level invariance of Suwa–Todo
   from global balance, exact Pythagorean variance reduction for finite-partition
   stratification / Rao-Blackwellization, and the general 2-expert Feynman-PoE
   Dirichlet normalization identity.

Every proof module must prove `theorem <name> : CascadeVNext.Phase3PilotSpec.<name>`
using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide`.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext.Phase3PilotSpec

/-! ## T1. Dimension-free defensive IS efficiency floor for arbitrary target & tail -/

/-- For any defensive mixture `q_α = (1 - α) p + α h` with `α ∈ [0, 1)`,
nonnegative densities `p, h`, and `∫ p = 1`, the importance-sampling second
moment satisfies `∫ p² / q_α ≤ 1 / (1 - α)`, giving `ESS / M ≥ 1 - α`
independently of dimension and target shape. -/
def defensive_ess_floor_general : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p h : Ω → ℝ) (α : ℝ),
    0 ≤ α → α < 1 →
    Integrable p μ →
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 ≤ h x) →
    (∫ x, p x ∂μ) = 1 →
    Integrable (fun x => p x ^ 2 / ((1 - α) * p x + α * h x)) μ →
    (∫ x, p x ^ 2 / ((1 - α) * p x + α * h x) ∂μ) ≤ 1 / (1 - α)

/-! ## T2. Kahn–Marshall importance sampling optimality -/

/-- For any nonnegative integrable `f * π` and strictly positive proposal
density `q` with `∫ q = 1`, `(∫ f π)² ≤ ∫ (f π)² / q`, with equality attained
by the optimal proposal `q*(x) = (f(x) π(x)) / ∫ f π` whenever `∫ f π > 0`. -/
def is_kahn_marshall_optimal : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g q : Ω → ℝ),
    (∀ x, 0 ≤ g x) →
    (∀ x, 0 < q x) →
    Integrable g μ →
    Integrable q μ →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => g x ^ 2 / q x) μ →
    (∫ x, g x ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 / q x ∂μ) ∧
    (0 < ∫ x, g x ∂μ →
      let Z := ∫ x, g x ∂μ
      (∫ x, g x ^ 2 / (g x / Z) ∂μ) = Z ^ 2)

/-! ## T3. Exact χ²-to-TV error envelope -/

/-- For probability densities `p, q` with `q > 0` pointwise and finite second
moment `∫ p² / q`, the L1 / total-variation distance is bounded by
`(∫ |p - q|)² ≤ ∫ p² / q - 1`, i.e. `TV(p, q) ≤ (1/2) √(χ²(p ‖ q))`. -/
def tv_le_half_sqrt_chi2 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p q : Ω → ℝ),
    (∀ x, 0 ≤ p x) →
    (∀ x, 0 < q x) →
    Integrable p μ →
    Integrable q μ →
    (∫ x, p x ∂μ) = 1 →
    (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => p x ^ 2 / q x) μ →
    (∫ x, |p x - q x| ∂μ) ^ 2 ≤ (∫ x, p x ^ 2 / q x ∂μ) - 1

/-! ## T4. Kernel-level invariance of Suwa–Todo from global balance (§16) -/

/-- Induced Markov transition matrix from a nonnegative flow matrix `v` and
weights `w` (staying put on zero-weight states). -/
def flowKernel {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if w i = 0 then (if i = j then 1 else 0) else v i j / w i

/-- Any nonnegative flow `v` satisfying global balance (`∑_j v i j = w i` and
`∑_i v i j = w j`) induces a stochastic kernel `P = flowKernel w v` that leaves
the normalized target `π_i = w_i / Z` strictly invariant and preserves the
expectation of every test function `f`. -/
def suwa_todo_kernel_invariant : Prop :=
  ∀ {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Fin n → ℝ),
    (∀ i, 0 ≤ w i) →
    0 < ∑ i, w i →
    (∀ i j, 0 ≤ v i j) →
    (∀ i, ∑ j, v i j = w i) →
    (∀ j, ∑ i, v i j = w j) →
    let Z := ∑ i, w i
    let target : Fin n → ℝ := fun i => w i / Z
    let P := flowKernel w v
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, ∑ j, P i j = 1) ∧
    (∀ j, ∑ i, target i * P i j = target j) ∧
    (∀ f : Fin n → ℝ, ∑ i, target i * (∑ j, P i j * f j) = ∑ i, target i * f i)

/-! ## T5. Stratified / Rao-Blackwell Pythagorean variance reduction -/

/-- Piecewise-constant conditional expectation of `X` on a finite measurable
partition `A : Fin K → Set Ω`. -/
def partitionCondExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (A : Fin K → Set Ω) (X : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ k : Fin K, (A k).indicator (fun _ => (∫ y in A k, X y ∂μ) / μ.real (A k)) x

/-- Exact Pythagorean variance decomposition for finite-partition conditioning
(stratification / Stage-0 Rao-Blackwellization): for a probability measure `μ`,
a measurable partition `A` of `univ` into positive-measure cells, and `X ∈ L²(μ)`,
`∫ (X - m)² = ∫ (X - X̂)² + ∫ (X̂ - m)²`, hence `Var(X̂) ≤ Var(X)`. -/
def stratified_rao_blackwell_pythagoras : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : ℕ} (A : Fin K → Set Ω) (X : Ω → ℝ),
    (∀ k, MeasurableSet (A k)) →
    Pairwise (fun i j => Disjoint (A i) (A j)) →
    (⋃ k, A k) = Set.univ →
    (∀ k, 0 < μ.real (A k)) →
    MemLp X 2 μ →
    let m := ∫ x, X x ∂μ
    let Xhat := partitionCondExp μ A X
    (∫ x, (X x - m) ^ 2 ∂μ) =
      (∫ x, (X x - Xhat x) ^ 2 ∂μ) + (∫ x, (Xhat x - m) ^ 2 ∂μ) ∧
    (∫ x, (Xhat x - m) ^ 2 ∂μ) ≤ (∫ x, (X x - m) ^ 2 ∂μ)

/-! ## T6. General 2-expert Feynman-PoE Dirichlet normalization (§16) -/

/-- The 2-expert Feynman parametrization identity for `poe.rs`: for any
`A₁, A₂ > 0` and shape exponents `ν₁, ν₂ > 0`, the Dirichlet-ratio conditional
density `p_c(α | θ)` integrates to 1 on `(0, 1)`. -/
def feynman_poe_dirichlet_norm_two : Prop :=
  ∀ (A₁ A₂ ν₁ ν₂ : ℝ),
    0 < A₁ → 0 < A₂ → 0 < ν₁ → 0 < ν₂ →
    (Real.Gamma (ν₁ + ν₂) / (Real.Gamma ν₁ * Real.Gamma ν₂)) *
      (∫ α in (0 : ℝ)..1,
        α ^ (ν₁ - 1) * (1 - α) ^ (ν₂ - 1) * A₁ ^ ν₁ * A₂ ^ ν₂ /
          (α * A₁ + (1 - α) * A₂) ^ (ν₁ + ν₂)) = 1

end CascadeVNext.Phase3PilotSpec
