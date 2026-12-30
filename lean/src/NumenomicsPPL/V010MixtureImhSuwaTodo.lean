import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# `NumenomicsPPL.V010MixtureImhSuwaTodo` — Frozen Mixture IMH & Suwa–Todo Pool

Formalizes the mathematical soundness invariants for `v0.10.0` Pillar 2 Part A:

## Section 1 — Frozen Multi-Component Defensive Mixture IMH
* `frozenMixtureDensity`, `frozenMixtureDensity_nonneg`, `frozenMixtureDensity_pos`,
  `frozenMixtureDensity_defensive_lower` — finite convex mixture `q(x) = ∑ m, w m * qComp m x`
  and pointwise dominance from a single defensive heavy-tail component.
* `imhAccept`, `imhAccept_nonneg`, `imhAccept_le_one`, `frozenMixture_imh_detailed_balance` —
  exact detailed balance `π x * q y * imhAccept π q x y = π y * q x * imhAccept π q y x`
  when evaluating the full mixture density `q`.
* `componentDensity_imh_breaks_detailed_balance` — explicit 2-state, 2-component counterexample
  showing detailed balance fails both when using a single component's acceptance ratio against
  the full mixture proposal AND when substituting the selected component density `qComp m y`
  for `q y` in the IMH acceptance denominator on overlapping components.
* `frozenMixture_imh_accept_floor`, `frozenMixture_imh_transition_density_minorization`,
  `frozenMixture_imh_doeblin_minorization` — when `δ * π x ≤ q x` (`hπx : 0 < π x`,
  `hπy : 0 ≤ π y`, `hqy : 0 < q y`), the acceptance probability satisfies
  `min 1 (δ * (π y / q y)) ≤ imhAccept π q x y`; when `δ * π ≤ q` holds at both `x` and `y`,
  `δ * π y ≤ q y * imhAccept π q x y`; and with `0 ≤ δ` and `δ * π ≤ q` everywhere, the
  one-step IMH set function `imhStepMass` dominates
  `ENNReal.ofReal δ * (μ.withDensity (fun y => ENNReal.ofReal (π y)))`.
* `doeblin_minorization_l1_contraction`, `doeblin_minorization_l1_geometric` — on any finite
  state space `Fin n`, any row-sum-1 matrix `P` satisfying `δ * π j ≤ P i j` (`∑ j, π j = 1`)
  satisfies `l1Dist (stepDist μ P) (stepDist ν P) ≤ (1 - δ) * l1Dist μ ν` for unit-sum vectors
  `μ, ν`, yielding `l1Dist (iterDist P k μ) π ≤ (1 - δ)^k * l1Dist μ π` for any unit-sum `μ`,
  stationary `π`, and `δ ≤ 1` (giving strict geometric decay when `0 < δ ≤ 1`).

## Section 2 — Exact Non-Reversible Suwa–Todo Geometric Allocation (`Fin n`)
* `intervalOverlap`, `cumWeight`, `suwaTodoFlow`, `suwaTodoKernel` — exact Suwa–Todo (2010,
  Phys. Rev. Lett. 105, 120603) cyclic cumulative-weight shift by `w_max = w 0` for positive
  weights `w : Fin n → ℝ` with `∀ i, w i ≤ w 0`.
* `suwaTodoFlow_nonneg`, `suwaTodoKernel_nonneg`, `suwaTodoFlow_row_sum`,
  `suwaTodoKernel_row_sum` — valid row-stochastic Markov kernel.
* `suwaTodoFlow_col_sum`, `suwaTodoKernel_global_balance` — exact global balance
  `∑ i, w i * P i j = w j` for all positive weights (without requiring detailed balance).
* `suwaTodoFlow_diag`, `suwaTodoKernel_rejection_free`, `suwaTodo_total_self_flow_optimal` —
  exact diagonal self-flow `v i i = max 0 (2 * w i - ∑ k, w k)`, strict rejection-freeness
  `P i i = 0` whenever `∀ i, 2 * w i ≤ ∑ k, w k`, and proof that total self-rejection flow
  `∑ i, v i i` achieves the global-balance lower bound across all valid Markov kernels.
* `suwaTodo_three_state_nonreversible_witness` — explicit 3-state witness `w = ![5, 4, 3]`
  establishing exact global balance, strict non-reversibility (`w 0 * P 0 1 ≠ w 1 * P 1 0`),
  zero self-rejection, and strictly lower weighted self-rejection than off-diagonal uniform
  Metropolis on the same weights.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: Frozen Multi-Component Defensive Mixture IMH -/

/-- Frozen finite-mixture proposal density `q(x) = ∑ m, w m * qComp m x`. -/
def frozenMixtureDensity {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α) : ℝ :=
  ∑ m : Fin M, w m * qComp m x

/-- Independent Metropolis–Hastings acceptance probability
`α(x, y) = min 1 ((π y * q x) / (π x * q y))`. -/
def imhAccept {α : Type*} (π q : α → ℝ) (x y : α) : ℝ :=
  min 1 ((π y * q x) / (π x * q y))

/-- Helper: `a * min 1 (b / a) = min a b` for nonnegative reals `a, b`. -/
private lemma mul_min_one_div_eq_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [min_eq_left hb]
  · rw [mul_min_of_nonneg _ _ ha'.le, mul_one, mul_div_cancel₀ _ ha'.ne']

theorem frozenMixtureDensity_nonneg {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x) :
    0 ≤ frozenMixtureDensity w qComp x :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (hq m)

theorem frozenMixtureDensity_pos {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x)
    (hpos : ∃ m : Fin M, 0 < w m ∧ 0 < qComp m x) :
    0 < frozenMixtureDensity w qComp x := by
  obtain ⟨m₀, hwm₀, hqm₀⟩ := hpos
  unfold frozenMixtureDensity
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hw m) (hq m))
    ⟨m₀, Finset.mem_univ m₀, mul_pos hwm₀ hqm₀⟩

/-- A single defensive component `m₀` satisfying `δ * π x ≤ w m₀ * qComp m₀ x` guarantees the
full frozen mixture satisfies `δ * π x ≤ frozenMixtureDensity w qComp x`. -/
theorem frozenMixtureDensity_defensive_lower {α : Type*} {M : ℕ}
    (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (π : α → ℝ) (δ : ℝ) (x : α)
    (hw : ∀ m, 0 ≤ w m) (hq : ∀ m, 0 ≤ qComp m x)
    (m₀ : Fin M) (hdef : δ * π x ≤ w m₀ * qComp m₀ x) :
    δ * π x ≤ frozenMixtureDensity w qComp x := by
  calc
    δ * π x ≤ w m₀ * qComp m₀ x := hdef
    _ ≤ ∑ m : Fin M, w m * qComp m x :=
      Finset.single_le_sum (fun m _ => mul_nonneg (hw m) (hq m)) (Finset.mem_univ m₀)

theorem imhAccept_nonneg {α : Type*} (π q : α → ℝ) (x y : α)
    (hπx : 0 ≤ π x) (hπy : 0 ≤ π y) (hqx : 0 ≤ q x) (hqy : 0 ≤ q y) :
    0 ≤ imhAccept π q x y := by
  unfold imhAccept
  exact le_min zero_le_one (div_nonneg (mul_nonneg hπy hqx) (mul_nonneg hπx hqy))

theorem imhAccept_le_one {α : Type*} (π q : α → ℝ) (x y : α) :
    imhAccept π q x y ≤ 1 :=
  min_le_left _ _

/-- **Exact Detailed Balance of Frozen Mixture IMH:**
Using the full mixture density `q = frozenMixtureDensity w qComp`, the IMH transition flow
satisfies `π x * q y * imhAccept π q x y = π y * q x * imhAccept π q y x` pointwise. -/
theorem frozenMixture_imh_detailed_balance {α : Type*} {M : ℕ}
    (π : α → ℝ) (w : Fin M → ℝ) (qComp : Fin M → α → ℝ) (x y : α)
    (hπx : 0 ≤ π x) (hπy : 0 ≤ π y)
    (hw : ∀ m, 0 ≤ w m) (hqx : ∀ m, 0 ≤ qComp m x) (hqy : ∀ m, 0 ≤ qComp m y) :
    let q := frozenMixtureDensity w qComp
    π x * q y * imhAccept π q x y = π y * q x * imhAccept π q y x := by
  intro q
  have hqx_nn : 0 ≤ q x := frozenMixtureDensity_nonneg w qComp x hw hqx
  have hqy_nn : 0 ≤ q y := frozenMixtureDensity_nonneg w qComp y hw hqy
  unfold imhAccept
  rw [mul_min_one_div_eq_min (mul_nonneg hπx hqy_nn) (mul_nonneg hπy hqx_nn),
    mul_min_one_div_eq_min (mul_nonneg hπy hqx_nn) (mul_nonneg hπx hqy_nn), min_comm]

/-- **Counterexample: Substituting a Component Density Breaks Detailed Balance:**
On a 2-state space (`Fin 2`) with a 2-component overlapping frozen mixture (`w = ![1/2, 1/2]`):
1. Evaluating `imhAccept` with component `qComp 0` instead of the full mixture `q` violates
   detailed balance against the mixture proposal `q`.
2. Even when sampling `m ~ w` and `y ~ qComp m`, substituting the selected component density
   `qComp m y` for the full mixture `q y` in the IMH denominator while keeping `q x` in the
   numerator violates detailed balance (`13/100 ≠ 17/100`). -/
theorem componentDensity_imh_breaks_detailed_balance :
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let qComp : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 2, 1 / 2]]
     let q := frozenMixtureDensity w qComp
     π 0 * q 1 * imhAccept π (qComp 0) 0 1 ≠ π 1 * q 0 * imhAccept π (qComp 0) 1 0) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let π : Fin 2 → ℝ := ![3 / 5, 2 / 5]
     let qComp : Fin 2 → Fin 2 → ℝ := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
     let q := frozenMixtureDensity w qComp
     let buggyFlow (x y : Fin 2) : ℝ :=
       π x * ∑ m : Fin 2, w m * qComp m y * min 1 ((π y * q x) / (π x * qComp m y))
     buggyFlow 0 1 ≠ buggyFlow 1 0) := by
  constructor
  · dsimp only
    simp [frozenMixtureDensity, imhAccept, Fin.sum_univ_two]
    norm_num
  · dsimp only
    simp [frozenMixtureDensity, Fin.sum_univ_two]
    norm_num

/-- **Pointwise IMH Acceptance Floor:**
When `δ * π x ≤ q x` with `0 < π x`, `0 ≤ π y`, and `0 < q y`, the IMH acceptance probability
satisfies `min 1 (δ * (π y / q y)) ≤ imhAccept π q x y`. -/
theorem frozenMixture_imh_accept_floor {α : Type*}
    (π q : α → ℝ) (δ : ℝ) (x y : α)
    (hπx : 0 < π x) (hπy : 0 ≤ π y) (hqy : 0 < q y)
    (hdom : δ * π x ≤ q x) :
    min 1 (δ * (π y / q y)) ≤ imhAccept π q x y := by
  unfold imhAccept
  refine min_le_min le_rfl ?_
  have h1 : δ * (π y / q y) = (π y * (δ * π x)) / (π x * q y) := by
    field_simp [hπx.ne', hqy.ne']
  rw [h1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdom hπy) (mul_pos hπx hqy).le

/-- **Pointwise IMH Transition-Density Minorization:**
When `0 < π x`, `0 ≤ π y`, `0 < q y`, `δ * π x ≤ q x`, and `δ * π y ≤ q y`, the accepted
proposal density satisfies `δ * π y ≤ q y * imhAccept π q x y`. -/
theorem frozenMixture_imh_transition_density_minorization {α : Type*}
    (π q : α → ℝ) (δ : ℝ) (x y : α)
    (hπx : 0 < π x) (hπy : 0 ≤ π y) (hqy : 0 < q y)
    (hdomx : δ * π x ≤ q x) (hdomy : δ * π y ≤ q y) :
    δ * π y ≤ q y * imhAccept π q x y := by
  have hmul : q y * imhAccept π q x y = min (q y) ((π y * q x) / π x) := by
    unfold imhAccept
    rw [mul_min_of_nonneg _ _ hqy.le, mul_one]
    congr 1
    field_simp [hπx.ne', hqy.ne']
  rw [hmul]
  refine le_min hdomy ?_
  have h1 : δ * π y = (π y * (δ * π x)) / π x := by
    field_simp [hπx.ne']
  rw [h1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdomx hπy) hπx.le

/-- One-step IMH transition set-function with accept density `q y * imhAccept π q x y`
and rejection mass `rej x` at the current state `x`. -/
def imhStepMass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (π q : α → ℝ) (rej : α → ℝ≥0∞) (x : α) (A : Set α) : ℝ≥0∞ :=
  (∫⁻ y in A, ENNReal.ofReal (q y * imhAccept π q x y) ∂μ) + rej x * Measure.dirac x A

/-- **Measure-Level Doeblin Minorization for Defensive Frozen Mixture IMH:**
Under `0 ≤ δ`, `0 < π x`, global nonnegativity `∀ y, 0 ≤ π y`, global strict positivity
`∀ y, 0 < q y`, and `∀ y, δ * π y ≤ q y` for the frozen mixture `q`, the one-step IMH set
function `imhStepMass` (with arbitrary nonnegative rejection mass `rej x`, without asserting
Markov normalization) dominates `ENNReal.ofReal δ * (μ.withDensity (fun y => ENNReal.ofReal (π y))) A`
for every measurable set `A`. -/
theorem frozenMixture_imh_doeblin_minorization {α : Type*} [MeasurableSpace α] {M : ℕ}
    (μ : Measure α) (π : α → ℝ) (w : Fin M → ℝ) (qComp : Fin M → α → ℝ)
    (rej : α → ℝ≥0∞) (δ : ℝ) (x : α) (A : Set α) (hA : MeasurableSet A)
    (hδ : 0 ≤ δ) (hπx : 0 < π x) (hπ : ∀ y, 0 ≤ π y)
    (hq_pos : ∀ y, 0 < frozenMixtureDensity w qComp y)
    (hdom : ∀ y, δ * π y ≤ frozenMixtureDensity w qComp y) :
    ENNReal.ofReal δ * (μ.withDensity (fun y => ENNReal.ofReal (π y))) A ≤
      imhStepMass μ π (frozenMixtureDensity w qComp) rej x A := by
  set q := frozenMixtureDensity w qComp
  rw [withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ le_self_add
  refine setLIntegral_mono' hA fun y _ => ?_
  rw [← ENNReal.ofReal_mul hδ]
  exact ENNReal.ofReal_le_ofReal
    (frozenMixture_imh_transition_density_minorization π q δ x y hπx (hπ y)
      (hq_pos y) (hdom x) (hdom y))

/-- One-step pushforward of a distribution vector `μ` by a transition matrix `P` on `Fin n`. -/
def stepDist {n : ℕ} (μ : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, μ i * P i j

/-- `k`-step pushforward of a distribution vector `μ` by a transition matrix `P` on `Fin n`. -/
def iterDist {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, μ => μ
  | k + 1, μ => stepDist (iterDist P k μ) P

/-- L1 distance `∑ i, |μ i - ν i|` (twice total variation distance) on `Fin n`. -/
def l1Dist {n : ℕ} (μ ν : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |μ i - ν i|

/-- **Dobrushin L1 Contraction under Doeblin Minorization (`1 - δ` rate):**
For any row-sum-1 matrix `P` on `Fin n` satisfying `δ * π j ≤ P i j` with `∑ j, π j = 1`,
pushing any two unit-sum vectors `μ, ν` through `P` contracts their L1 distance by at most
`(1 - δ)`. -/
theorem doeblin_minorization_l1_contraction {n : ℕ}
    (P : Fin n → Fin n → ℝ) (π μ ν : Fin n → ℝ) (δ : ℝ)
    (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hπsum : ∑ j : Fin n, π j = 1)
    (hμsum : ∑ i : Fin n, μ i = 1)
    (hνsum : ∑ i : Fin n, ν i = 1)
    (hmin : ∀ i j, δ * π j ≤ P i j) :
    l1Dist (stepDist μ P) (stepDist ν P) ≤ (1 - δ) * l1Dist μ ν := by
  unfold l1Dist stepDist
  have hdiff : ∀ j : Fin n,
      (∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j) =
        ∑ i : Fin n, (μ i - ν i) * (P i j - δ * π j) := by
    intro j
    have hzero : ∑ i : Fin n, (μ i - ν i) * (δ * π j) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμsum, hνsum, sub_self, zero_mul]
    calc
      (∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)
          = ∑ i : Fin n, (μ i - ν i) * P i j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : Fin n, (μ i - ν i) * P i j) - ∑ i : Fin n, (μ i - ν i) * (δ * π j) := by
            rw [hzero, sub_zero]
      _ = ∑ i : Fin n, (μ i - ν i) * (P i j - δ * π j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
  calc
    ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|
        = ∑ j : Fin n, |∑ i : Fin n, (μ i - ν i) * (P i j - δ * π j)| := by
          refine Finset.sum_congr rfl fun j _ => by rw [hdiff j]
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, |(μ i - ν i) * (P i j - δ * π j)| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, |μ i - ν i| * (P i j - δ * π j) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmin i j))]
    _ = ∑ i : Fin n, ∑ j : Fin n, |μ i - ν i| * (P i j - δ * π j) := Finset.sum_comm
    _ = ∑ i : Fin n, |μ i - ν i| * (∑ j : Fin n, (P i j - δ * π j)) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin n, |μ i - ν i| * (1 - δ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_sub_distrib, hProw i, ← Finset.mul_sum, hπsum, mul_one]
    _ = (1 - δ) * ∑ i : Fin n, |μ i - ν i| := by
          rw [← Finset.sum_mul, mul_comm]

/-- **Iterated L1 Bound `(1 - δ)^k` under Doeblin Minorization:**
If `π` is stationary for `P` (`stepDist π P = π`), `δ ≤ 1`, `∑ j, P i j = 1`, `∑ j, π j = 1`,
`∑ i, μ i = 1`, and `δ * π j ≤ P i j`, then `l1Dist (iterDist P k μ) π ≤ (1 - δ)^k * l1Dist μ π`
for all `k : ℕ` (which yields strict geometric decay when `0 < δ ≤ 1`). -/
theorem doeblin_minorization_l1_geometric {n : ℕ}
    (P : Fin n → Fin n → ℝ) (π μ : Fin n → ℝ) (δ : ℝ)
    (hδ1 : δ ≤ 1)
    (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hπsum : ∑ j : Fin n, π j = 1)
    (hπstat : stepDist π P = π)
    (hμsum : ∑ i : Fin n, μ i = 1)
    (hmin : ∀ i j, δ * π j ≤ P i j) :
    ∀ k : ℕ, l1Dist (iterDist P k μ) π ≤ (1 - δ) ^ k * l1Dist μ π := by
  have hsum_iter : ∀ k : ℕ, ∑ i : Fin n, iterDist P k μ i = 1 := by
    intro k
    induction k with
    | zero => exact hμsum
    | succ k ih =>
      show ∑ j : Fin n, ∑ i : Fin n, iterDist P k μ i * P i j = 1
      rw [Finset.sum_comm]
      calc
        ∑ i : Fin n, ∑ j : Fin n, iterDist P k μ i * P i j
            = ∑ i : Fin n, iterDist P k μ i * (∑ j : Fin n, P i j) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, iterDist P k μ i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hProw i, mul_one]
        _ = 1 := ih
  intro k
  induction k with
  | zero => simp [iterDist]
  | succ k ih =>
    have hstep : l1Dist (stepDist (iterDist P k μ) P) (stepDist π P) ≤
        (1 - δ) * l1Dist (iterDist P k μ) π :=
      doeblin_minorization_l1_contraction P π (iterDist P k μ) π δ
        hProw hπsum (hsum_iter k) hπsum hmin
    rw [hπstat] at hstep
    calc
      l1Dist (iterDist P (k + 1) μ) π
          ≤ (1 - δ) * l1Dist (iterDist P k μ) π := hstep
      _ ≤ (1 - δ) * ((1 - δ) ^ k * l1Dist μ π) :=
            mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
      _ = (1 - δ) ^ (k + 1) * l1Dist μ π := by ring

/-! ## Section 2: Exact Non-Reversible Suwa–Todo Geometric Allocation (`Fin n`) -/

/-- Exact 1D interval overlap length `|[a₁, b₁) ∩ [a₂, b₂)| = max 0 (min b₁ b₂ - max a₁ a₂)`. -/
def intervalOverlap (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  max 0 (min b₁ b₂ - max a₁ a₂)

private lemma intervalOverlap_nonneg (a₁ b₁ a₂ b₂ : ℝ) :
    0 ≤ intervalOverlap a₁ b₁ a₂ b₂ :=
  le_max_left _ _

private lemma intervalOverlap_comm (a₁ b₁ a₂ b₂ : ℝ) :
    intervalOverlap a₁ b₁ a₂ b₂ = intervalOverlap a₂ b₂ a₁ b₁ := by
  unfold intervalOverlap
  rw [min_comm b₁ b₂, max_comm a₁ a₂]

private lemma intervalOverlap_add_right {a₁ b₁ u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    intervalOverlap a₁ b₁ u v + intervalOverlap a₁ b₁ v w = intervalOverlap a₁ b₁ u w := by
  unfold intervalOverlap
  rcases le_total a₁ b₁ with hab | hba
  · rcases le_total b₁ u with hbu | hub
    · have h1 : min b₁ v - max a₁ u ≤ 0 := by
        have := min_le_left b₁ v; have := le_max_right a₁ u; linarith
      have h2 : min b₁ w - max a₁ v ≤ 0 := by
        have := min_le_left b₁ w; have := le_max_right a₁ v; linarith
      have h3 : min b₁ w - max a₁ u ≤ 0 := by
        have := min_le_left b₁ w; have := le_max_right a₁ u; linarith
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, add_zero]
    · rcases le_total w a₁ with hwa | haw
      · have h1 : min b₁ v - max a₁ u ≤ 0 := by
          have := min_le_right b₁ v; have := le_max_left a₁ u; linarith
        have h2 : min b₁ w - max a₁ v ≤ 0 := by
          have := min_le_right b₁ w; have := le_max_left a₁ v; linarith
        have h3 : min b₁ w - max a₁ u ≤ 0 := by
          have := min_le_right b₁ w; have := le_max_left a₁ u; linarith
        rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, add_zero]
      · rcases le_total v a₁ with hva | hav
        · have h1 : min b₁ v - max a₁ u ≤ 0 := by
            have := min_le_right b₁ v; have := le_max_left a₁ u; linarith
          have hmax1 : max a₁ v = a₁ := max_eq_left hva
          have hmax2 : max a₁ u = a₁ := max_eq_left (le_trans huv hva)
          rw [max_eq_left h1, zero_add, hmax1, hmax2]
        · rcases le_total b₁ v with hbv | hvb
          · have h2 : min b₁ w - max a₁ v ≤ 0 := by
              have := min_le_left b₁ w; have := le_max_right a₁ v; linarith
            have hmin1 : min b₁ v = b₁ := min_eq_left hbv
            have hmin2 : min b₁ w = b₁ := min_eq_left (le_trans hbv hvw)
            rw [max_eq_left h2, add_zero, hmin1, hmin2]
          · have hmin1 : min b₁ v = v := min_eq_right hvb
            have hmax2 : max a₁ v = v := max_eq_right hav
            have hle1 : max a₁ u ≤ v := max_le hav huv
            have hle2 : v ≤ min b₁ w := le_min hvb hvw
            have hle3 : max a₁ u ≤ min b₁ w := le_trans hle1 hle2
            rw [hmin1, hmax2, max_eq_right (sub_nonneg.mpr hle1),
              max_eq_right (sub_nonneg.mpr hle2), max_eq_right (sub_nonneg.mpr hle3)]
            ring
  · have h1 : min b₁ v - max a₁ u ≤ 0 := by
      have := min_le_left b₁ v; have := le_max_left a₁ u; linarith
    have h2 : min b₁ w - max a₁ v ≤ 0 := by
      have := min_le_left b₁ w; have := le_max_left a₁ v; linarith
    have h3 : min b₁ w - max a₁ u ≤ 0 := by
      have := min_le_left b₁ w; have := le_max_left a₁ u; linarith
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, add_zero]

private lemma intervalOverlap_add_left {u v w a₂ b₂ : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    intervalOverlap u v a₂ b₂ + intervalOverlap v w a₂ b₂ = intervalOverlap u w a₂ b₂ := by
  rw [intervalOverlap_comm u v, intervalOverlap_comm v w, intervalOverlap_comm u w]
  exact intervalOverlap_add_right huv hvw

private lemma intervalOverlap_of_subset {a b u v : ℝ}
    (hab : a ≤ b) (hua : u ≤ a) (hbv : b ≤ v) :
    intervalOverlap a b u v = b - a := by
  unfold intervalOverlap
  rw [min_eq_left hbv, max_eq_left hua, max_eq_right (sub_nonneg.mpr hab)]

/-- Cumulative weight `S_k = ∑_{m < k} w m` for `k : ℕ`. -/
def cumWeight {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin n, if m.1 < k then w m else 0

private lemma cumWeight_zero {n : ℕ} (w : Fin n → ℝ) : cumWeight w 0 = 0 := by
  simp [cumWeight]

private lemma cumWeight_succ {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    cumWeight w (i.1 + 1) = cumWeight w i.1 + w i := by
  unfold cumWeight
  have hpt : ∀ m : Fin n,
      (if m.1 < i.1 + 1 then w m else 0) =
        (if m.1 < i.1 then w m else 0) + (if m = i then w m else 0) := by
    intro m
    by_cases hlt : m.1 < i.1
    · have hne : m ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : m = i
      · subst heq; simp
      · have hne_val : m.1 ≠ i.1 := fun h => heq (Fin.ext h)
        have hnot : ¬ m.1 < i.1 + 1 := by omega
        simp [hlt, hnot, heq]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

private lemma cumWeight_of_ge {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    cumWeight w k = ∑ m : Fin n, w m := by
  unfold cumWeight
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [lt_of_lt_of_le m.2 hk]

private lemma cumWeight_mono {n : ℕ} (w : Fin n → ℝ) (hnn : ∀ i, 0 ≤ w i) :
    Monotone (cumWeight w) := by
  intro a b hab
  unfold cumWeight
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact hnn m
  · exact le_rfl

private lemma cumWeight_one {n : ℕ} (w : Fin n → ℝ) (hn : 0 < n) :
    cumWeight w 1 = w ⟨0, hn⟩ := by
  simpa [cumWeight_zero] using cumWeight_succ w ⟨0, hn⟩

/-- Unrolled target interval lower endpoint in `[w 0, S + w 0)` for Suwa–Todo cyclic allocation:
state `0` wraps to `[S, S + w 0)`, while states `j ≠ 0` sit at `[S_j, S_{j+1}) ⊆ [w 0, S)`. -/
def suwaTargetLo {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then ∑ m : Fin n, w m else cumWeight w j.1

/-- Unrolled target interval upper endpoint in `(w 0, S + w 0]` for Suwa–Todo cyclic allocation
(reaching `S + w 0` at `j = 0`). -/
def suwaTargetHi {n : ℕ} (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then (∑ m : Fin n, w m) + w j else cumWeight w (j.1 + 1)

/-- Exact Suwa–Todo (2010) geometric flow `v i j` for weights `w : Fin n → ℝ`, shifting source
intervals `[S_i, S_{i+1})` forward by `w 0` modulo `S = ∑ m, w m`. -/
def suwaTodoFlow {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if h : 0 < n then
    intervalOverlap
      (cumWeight w i.1 + w ⟨0, h⟩)
      (cumWeight w (i.1 + 1) + w ⟨0, h⟩)
      (suwaTargetLo w j)
      (suwaTargetHi w j)
  else 0

/-- Exact Suwa–Todo transition probability matrix `P i j = v i j / w i`. -/
def suwaTodoKernel {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  suwaTodoFlow w i j / w i

theorem suwaTodoFlow_nonneg {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    0 ≤ suwaTodoFlow w i j := by
  unfold suwaTodoFlow
  split_ifs
  · exact intervalOverlap_nonneg _ _ _ _
  · exact le_rfl

theorem suwaTodoKernel_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (i j : Fin n) :
    0 ≤ suwaTodoKernel w i j :=
  div_nonneg (suwaTodoFlow_nonneg w i j) (hw i).le

private lemma sum_intervalOverlap_cumWeight {n : ℕ} (w : Fin n → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (a b shift : ℝ) :
    ∀ k : ℕ, k ≤ n →
      (∑ m : Fin n, if m.1 < k then
        intervalOverlap (cumWeight w m.1 + shift) (cumWeight w (m.1 + 1) + shift) a b else 0) =
      intervalOverlap shift (cumWeight w k + shift) a b := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [cumWeight_zero, intervalOverlap]
  | succ k ih =>
    intro hk
    have hk_lt : k < n := hk
    set idx : Fin n := ⟨k, hk_lt⟩
    have hsplit : ∀ m : Fin n,
        (if m.1 < k + 1 then
          intervalOverlap (cumWeight w m.1 + shift) (cumWeight w (m.1 + 1) + shift) a b else 0) =
        (if m.1 < k then
          intervalOverlap (cumWeight w m.1 + shift) (cumWeight w (m.1 + 1) + shift) a b else 0) +
        (if m = idx then
          intervalOverlap (cumWeight w m.1 + shift) (cumWeight w (m.1 + 1) + shift) a b else 0) := by
      intro m
      by_cases hlt : m.1 < k
      · have hne : m ≠ idx := fun h => by subst h; exact lt_irrefl _ hlt
        simp only [hlt, Nat.lt_succ_of_lt hlt, hne, ↓reduceIte, add_zero]
      · by_cases heq : m = idx
        · subst heq; simp only [idx, lt_irrefl, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
            zero_add]
        · have hne_val : m.1 ≠ k := fun h => heq (Fin.ext h)
          have hnot : ¬ m.1 < k + 1 := by omega
          simp only [hlt, hnot, heq, ↓reduceIte, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih (Nat.le_of_succ_le hk), Finset.sum_ite_eq' Finset.univ idx]
    simp only [Finset.mem_univ, ↓reduceIte]
    have h1 : shift ≤ cumWeight w k + shift := by
      have := cumWeight_mono w hnn (Nat.zero_le k)
      rw [cumWeight_zero] at this
      linarith
    have h2 : cumWeight w k + shift ≤ cumWeight w (k + 1) + shift := by
      have := cumWeight_mono w hnn (Nat.le_succ k)
      linarith
    exact intervalOverlap_add_left h1 h2

private lemma sum_intervalOverlap_cumWeight_right {n : ℕ} (w : Fin n → ℝ) (hnn : ∀ i, 0 ≤ w i)
    (a b : ℝ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (∑ m : Fin n, if 1 ≤ m.1 ∧ m.1 < k then
        intervalOverlap a b (cumWeight w m.1) (cumWeight w (m.1 + 1)) else 0) =
      intervalOverlap a b (cumWeight w 1) (cumWeight w k) := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkn
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : (∑ m : Fin n, if 1 ≤ m.1 ∧ m.1 < 0 + 1 then
          intervalOverlap a b (cumWeight w m.1) (cumWeight w (m.1 + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          have hnot : ¬ (1 ≤ m.1 ∧ m.1 < 0 + 1) := by omega
          simp only [hnot, ↓reduceIte]
      rw [h0]
      unfold intervalOverlap
      symm
      exact max_eq_left (by linarith [min_le_right b (cumWeight w 1), le_max_right a (cumWeight w 1)])
    · have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      set idx : Fin n := ⟨k, hkn⟩
      have hsplit : ∀ m : Fin n,
          (if 1 ≤ m.1 ∧ m.1 < k + 1 then
            intervalOverlap a b (cumWeight w m.1) (cumWeight w (m.1 + 1)) else 0) =
          (if 1 ≤ m.1 ∧ m.1 < k then
            intervalOverlap a b (cumWeight w m.1) (cumWeight w (m.1 + 1)) else 0) +
          (if m = idx then
            intervalOverlap a b (cumWeight w m.1) (cumWeight w (m.1 + 1)) else 0) := by
        intro m
        by_cases hm : m = idx
        · subst hm
          have hc1 : 1 ≤ idx.1 ∧ idx.1 < k + 1 := ⟨hk_ge, Nat.lt_succ_self k⟩
          have hc2 : ¬ (1 ≤ idx.1 ∧ idx.1 < k) := by dsimp only [idx]; omega
          rw [ite_eq_left_iff.mpr (fun h => (h hc1).elim),
            ite_eq_right_iff.mpr (fun h => (hc2 h).elim),
            ite_eq_left_iff.mpr (fun h => (h rfl).elim), zero_add]
        · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim), add_zero]
          have hne_val : m.1 ≠ k := fun h => hm (Fin.ext h)
          have hiff : (1 ≤ m.1 ∧ m.1 < k + 1) ↔ (1 ≤ m.1 ∧ m.1 < k) := by omega
          simp only [hiff]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [ih hk_ge (Nat.le_of_succ_le hkn), Finset.sum_ite_eq' Finset.univ idx]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact intervalOverlap_add_right
        (cumWeight_mono w hnn hk_ge) (cumWeight_mono w hnn (Nat.le_succ k))

/-- **Row-Sum Normalization of Suwa–Todo Flows:** `∑ j, suwaTodoFlow w i j = w i`. -/
theorem suwaTodoFlow_row_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i : Fin n) :
    ∑ j : Fin n, suwaTodoFlow w i j = w i := by
  set z0 : Fin n := ⟨0, hn⟩
  set a := cumWeight w i.1 + w z0
  set b := cumWeight w (i.1 + 1) + w z0
  have hflow : ∀ j : Fin n,
      suwaTodoFlow w i j = intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j) := by
    intro j; simp [suwaTodoFlow, hn, a, b, z0]
  simp_rw [hflow]
  have hsplit : (∑ j : Fin n, intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j)) =
      intervalOverlap a b (suwaTargetLo w z0) (suwaTargetHi w z0) +
        ∑ j : Fin n, if 1 ≤ j.1 ∧ j.1 < n then
          intervalOverlap a b (cumWeight w j.1) (cumWeight w (j.1 + 1)) else 0 := by
    have hpt : ∀ j : Fin n,
        intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j) =
          (if j = z0 then intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j) else 0) +
          (if 1 ≤ j.1 ∧ j.1 < n then
            intervalOverlap a b (cumWeight w j.1) (cumWeight w (j.1 + 1)) else 0) := by
      intro j
      by_cases hj : j = z0
      · subst hj
        have hnot : ¬ (1 ≤ z0.1 ∧ z0.1 < n) := by dsimp only [z0]; omega
        simp only [hnot, ↓reduceIte, add_zero]
      · have hjpos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (fun h0 => hj (Fin.ext h0))
        have hj0 : j.1 ≠ 0 := by omega
        have hlo : suwaTargetLo w j = cumWeight w j.1 := by simp [suwaTargetLo, hj0]
        have hhi : suwaTargetHi w j = cumWeight w (j.1 + 1) := by simp [suwaTargetHi, hj0]
        rw [hlo, hhi]
        rw [ite_eq_right_iff.mpr (fun h => (hj h).elim), zero_add,
          ite_eq_left_iff.mpr (fun h => (h ⟨hjpos, j.2⟩).elim)]
    calc
      (∑ j : Fin n, intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j))
          = ∑ j : Fin n,
              ((if j = z0 then intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j) else 0) +
               (if 1 ≤ j.1 ∧ j.1 < n then
                 intervalOverlap a b (cumWeight w j.1) (cumWeight w (j.1 + 1)) else 0)) :=
            Finset.sum_congr rfl fun j _ => hpt j
      _ = (∑ j : Fin n, if j = z0 then
              intervalOverlap a b (suwaTargetLo w j) (suwaTargetHi w j) else 0) +
            ∑ j : Fin n, if 1 ≤ j.1 ∧ j.1 < n then
              intervalOverlap a b (cumWeight w j.1) (cumWeight w (j.1 + 1)) else 0 :=
            Finset.sum_add_distrib
      _ = intervalOverlap a b (suwaTargetLo w z0) (suwaTargetHi w z0) +
            ∑ j : Fin n, if 1 ≤ j.1 ∧ j.1 < n then
              intervalOverlap a b (cumWeight w j.1) (cumWeight w (j.1 + 1)) else 0 := by
            rw [Finset.sum_ite_eq' Finset.univ z0]
            simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsplit, sum_intervalOverlap_cumWeight_right w hw a b n hn le_rfl,
    cumWeight_one w hn, cumWeight_of_ge w le_rfl]
  have hlo0 : suwaTargetLo w z0 = ∑ m : Fin n, w m := by
    unfold suwaTargetLo; exact ite_eq_left_iff.mpr fun h => (h rfl).elim
  have hhi0 : suwaTargetHi w z0 = (∑ m : Fin n, w m) + w z0 := by
    unfold suwaTargetHi; exact ite_eq_left_iff.mpr fun h => (h rfl).elim
  rw [hlo0, hhi0, add_comm]
  have h1 : w (⟨0, hn⟩ : Fin n) ≤ ∑ m : Fin n, w m :=
    Finset.single_le_sum (fun m _ => hw m) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have h2 : ∑ m : Fin n, w m ≤ (∑ m : Fin n, w m) + w (⟨0, hn⟩ : Fin n) :=
    le_add_of_nonneg_right (hw _)
  rw [intervalOverlap_add_right h1 h2]
  have hab : a ≤ b := by
    have := cumWeight_succ w i
    dsimp only [a, b]; linarith [hw i]
  have hua : w ⟨0, hn⟩ ≤ a := by
    have := cumWeight_mono w hw (Nat.zero_le i.1)
    rw [cumWeight_zero] at this
    dsimp only [a, z0]; linarith
  have hbv : b ≤ (∑ m : Fin n, w m) + w ⟨0, hn⟩ := by
    have := cumWeight_mono w hw (Nat.succ_le_of_lt i.2)
    rw [cumWeight_of_ge w le_rfl] at this
    dsimp only [b, z0]; linarith
  rw [intervalOverlap_of_subset hab hua hbv]
  dsimp only [a, b]
  rw [cumWeight_succ w i]
  ring

/-- **Row-Stochasticity of the Suwa–Todo Kernel:** `∑ j, suwaTodoKernel w i j = 1`. -/
theorem suwaTodoKernel_row_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (i : Fin n) :
    ∑ j : Fin n, suwaTodoKernel w i j = 1 := by
  unfold suwaTodoKernel
  rw [← Finset.sum_div, suwaTodoFlow_row_sum hn w (fun k => (hw k).le) i, div_self (hw i).ne']

/-- **Column-Sum Identity (Exact Global Balance of Flows):** `∑ i, suwaTodoFlow w i j = w j`. -/
theorem suwaTodoFlow_col_sum {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (j : Fin n) :
    ∑ i : Fin n, suwaTodoFlow w i j = w j := by
  set z0 : Fin n := ⟨0, hn⟩
  have hsum : (∑ i : Fin n, suwaTodoFlow w i j) =
      ∑ i : Fin n, if i.1 < n then
        intervalOverlap (cumWeight w i.1 + w z0) (cumWeight w (i.1 + 1) + w z0)
          (suwaTargetLo w j) (suwaTargetHi w j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [suwaTodoFlow, hn, i.2, z0]
  rw [hsum, sum_intervalOverlap_cumWeight w hw _ _ _ n le_rfl, cumWeight_of_ge w le_rfl]
  rw [intervalOverlap_comm]
  by_cases hj : j.1 = 0
  · simp only [suwaTargetLo, suwaTargetHi, hj, ↓reduceIte]
    have hjeq : j = z0 := Fin.ext hj
    subst hjeq
    have h1 : ∑ m : Fin n, w m ≤ (∑ m : Fin n, w m) + w z0 := le_add_of_nonneg_right (hw z0)
    have h2 : w z0 ≤ ∑ m : Fin n, w m :=
      Finset.single_le_sum (fun m _ => hw m) (Finset.mem_univ z0)
    rw [intervalOverlap_of_subset h1 h2 le_rfl]
    ring
  · simp only [suwaTargetLo, suwaTargetHi, hj, ↓reduceIte]
    have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
    have h1 : cumWeight w j.1 ≤ cumWeight w (j.1 + 1) := cumWeight_mono w hw (Nat.le_succ _)
    have h2 : w z0 ≤ cumWeight w j.1 := by
      rw [← cumWeight_one w hn]
      exact cumWeight_mono w hw hj1
    have h3 : cumWeight w (j.1 + 1) ≤ (∑ m : Fin n, w m) + w z0 := by
      have hle : cumWeight w (j.1 + 1) ≤ ∑ m : Fin n, w m := by
        rw [← cumWeight_of_ge w le_rfl]
        exact cumWeight_mono w hw (Nat.succ_le_of_lt j.2)
      linarith [hw z0]
    rw [intervalOverlap_of_subset h1 h2 h3, cumWeight_succ w j]
    ring

/-- **Exact Global Balance of the Suwa–Todo Kernel:**
For any positive weights `w : Fin n → ℝ`, `∑ i, w i * suwaTodoKernel w i j = w j`. -/
theorem suwaTodoKernel_global_balance {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (j : Fin n) :
    ∑ i : Fin n, w i * suwaTodoKernel w i j = w j := by
  have hterm : ∀ i : Fin n, w i * suwaTodoKernel w i j = suwaTodoFlow w i j := fun i => by
    unfold suwaTodoKernel
    exact mul_div_cancel₀ _ (hw i).ne'
  simp_rw [hterm]
  exact suwaTodoFlow_col_sum hn w (fun k => (hw k).le) j

/-- **Exact Diagonal Self-Flow Formula:**
When `w 0` is a maximum weight (`∀ i, w i ≤ w 0`), every state `i` satisfies
`suwaTodoFlow w i i = max 0 (2 * w i - ∑ k, w k)`. -/
theorem suwaTodoFlow_diag {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩) (i : Fin n) :
    suwaTodoFlow w i i = max 0 (2 * w i - ∑ k : Fin n, w k) := by
  set z0 : Fin n := ⟨0, hn⟩
  set S := ∑ k : Fin n, w k
  by_cases hi : i.1 = 0
  · have hieq : i = z0 := Fin.ext hi
    subst hieq
    have hlo0 : suwaTargetLo w z0 = S := by simp [suwaTargetLo, z0, S]
    have hhi0 : suwaTargetHi w z0 = S + w z0 := by simp [suwaTargetHi, z0, S]
    have hflow0 : suwaTodoFlow w z0 z0 =
        intervalOverlap (w z0) (w z0 + w z0) S (S + w z0) := by
      unfold suwaTodoFlow
      simp only [hn, ↓reduceDIte, hlo0, hhi0]
      change intervalOverlap (cumWeight w 0 + w z0) (cumWeight w 1 + w z0) S (S + w z0) = _
      rw [cumWeight_zero, zero_add, cumWeight_one w hn]
    rw [hflow0]
    unfold intervalOverlap
    have hwS : w z0 ≤ S := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ z0)
    have hmin : min (w z0 + w z0) (S + w z0) = w z0 + w z0 := min_eq_left (by linarith)
    have hmax' : max (w z0) S = S := max_eq_right hwS
    rw [hmin, hmax']
    congr 1
    ring
  · simp only [suwaTodoFlow, hn, ↓reduceDIte, suwaTargetLo, suwaTargetHi, hi, ↓reduceIte,
      intervalOverlap]
    have hstep : cumWeight w (i.1 + 1) ≤ cumWeight w i.1 + w z0 := by
      rw [cumWeight_succ w i]
      linarith [hmax i]
    have hlhs : min (cumWeight w (i.1 + 1) + w z0) (cumWeight w (i.1 + 1)) -
        max (cumWeight w i.1 + w z0) (cumWeight w i.1) ≤ 0 := by
      have h1 : min (cumWeight w (i.1 + 1) + w z0) (cumWeight w (i.1 + 1)) ≤
          cumWeight w (i.1 + 1) := min_le_right _ _
      have h2 : cumWeight w i.1 + w z0 ≤ max (cumWeight w i.1 + w z0) (cumWeight w i.1) :=
        le_max_left _ _
      linarith
    have hne : z0 ≠ i := fun h => hi (by rw [← h])
    have hpair : w z0 + w i ≤ S := by
      have hsub : ({z0, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
      rwa [Finset.sum_pair hne] at hle
    have hrhs : 2 * w i - S ≤ 0 := by linarith [hmax i]
    rw [max_eq_left hlhs, max_eq_left hrhs]

/-- **Rejection-Free Condition:**
Whenever `∀ i, 2 * w i ≤ ∑ k, w k` (and `w 0` is a maximum weight), the Suwa–Todo kernel is
strictly rejection-free: `suwaTodoKernel w i i = 0` for every state `i`. -/
theorem suwaTodoKernel_rejection_free {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩)
    (hdom : ∀ i, 2 * w i ≤ ∑ k : Fin n, w k) (i : Fin n) :
    suwaTodoKernel w i i = 0 := by
  unfold suwaTodoKernel
  rw [suwaTodoFlow_diag hn w (fun k => (hw k).le) hmax i,
    max_eq_left (sub_nonpos.mpr (hdom i)), zero_div]

/-- **Optimality of Suwa–Todo Average Rejection:**
For any valid Markov transition matrix `P` on `Fin n` satisfying global balance for `w`
(`∀ j, ∑ i, w i * P i j = w j`), its total weighted self-rejection flow `∑ i, w i * P i i`
is at least the Suwa–Todo total self-rejection flow `∑ i, suwaTodoFlow w i i`. -/
theorem suwaTodo_total_self_flow_optimal {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ w ⟨0, hn⟩)
    (P : Fin n → Fin n → ℝ)
    (hPnn : ∀ i j, 0 ≤ P i j) (hProw : ∀ i, ∑ j : Fin n, P i j = 1)
    (hbal : ∀ j, ∑ i : Fin n, w i * P i j = w j) :
    ∑ i : Fin n, suwaTodoFlow w i i ≤ ∑ i : Fin n, w i * P i i := by
  set z0 : Fin n := ⟨0, hn⟩
  set S := ∑ k : Fin n, w k
  have hsuwa_sum : ∑ i : Fin n, suwaTodoFlow w i i = max 0 (2 * w z0 - S) := by
    have hpt : ∀ i : Fin n,
        suwaTodoFlow w i i = if i = z0 then max 0 (2 * w z0 - S) else 0 := by
      intro i
      rw [suwaTodoFlow_diag hn w hw hmax i]
      by_cases hi : i = z0
      · subst hi; simp only [↓reduceIte, S]
      · have hne : z0 ≠ i := Ne.symm hi
        have hpair : w z0 + w i ≤ S := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({z0, i} : Finset (Fin n))) (fun k _ _ => hw k)
          rwa [Finset.sum_pair hne] at hle
        have hle0 : 2 * w i - ∑ k : Fin n, w k ≤ 0 := by
          change 2 * w i - S ≤ 0
          linarith [hmax i]
        simp only [hi, ↓reduceIte, max_eq_left hle0]
    simp_rw [hpt]
    rw [Finset.sum_ite_eq' Finset.univ z0]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsuwa_sum]
  have hP_le_one : ∀ i j, P i j ≤ 1 := fun i j => by
    calc
      P i j ≤ ∑ k : Fin n, P i k :=
        Finset.single_le_sum (fun k _ => hPnn i k) (Finset.mem_univ j)
      _ = 1 := hProw i
  have h0_bound : 2 * w z0 - S ≤ w z0 * P z0 z0 := by
    have hbal0 := hbal z0
    have hrest : ∑ i ∈ Finset.univ.erase z0, w i * P i z0 ≤ ∑ i ∈ Finset.univ.erase z0, w i :=
      Finset.sum_le_sum fun i _ => by
        calc
          w i * P i z0 ≤ w i * 1 := mul_le_mul_of_nonneg_left (hP_le_one i z0) (hw i)
          _ = w i := mul_one _
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun i => w i * P i z0) (Finset.mem_univ z0)
    have hsplit2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ z0)
    dsimp only [S]
    linarith
  have hsingle : w z0 * P z0 z0 ≤ ∑ i : Fin n, w i * P i i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (hPnn i i)) (Finset.mem_univ z0)
  have hnonneg : 0 ≤ ∑ i : Fin n, w i * P i i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hPnn i i)
  exact max_le hnonneg (le_trans h0_bound hsingle)

/-- Off-diagonal uniform-proposal Metropolis kernel on 3 states (proposing each other state
with probability `1/2`, rejecting with probability `1 - min 1 (w j / w i)`). -/
def mhOffDiag3 (w : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then
    1 - ∑ k : Fin 3, if k = i then 0 else (1 / 2 : ℝ) * min 1 (w k / w i)
  else
    (1 / 2 : ℝ) * min 1 (w j / w i)

/-- **Explicit 3-State Non-Reversibility & Strict Rejection Improvement Witness:**
On `Fin 3` with weights `w = ![5, 4, 3]`:
1. `suwaTodoKernel w` satisfies exact global balance `∀ j, ∑ i, w i * P i j = w j`.
2. `suwaTodoKernel w` is strictly non-reversible: `w 0 * P 0 1 ≠ w 1 * P 1 0` (`4 ≠ 2`).
3. `suwaTodoKernel w` is strictly rejection-free (`∀ i, P i i = 0`).
4. `suwaTodoKernel w` has strictly lower total self-rejection flow than off-diagonal uniform
   Metropolis (`0 < 2`). -/
theorem suwaTodo_three_state_nonreversible_witness :
    let w : Fin 3 → ℝ := ![5, 4, 3]
    (∀ j : Fin 3, ∑ i : Fin 3, w i * suwaTodoKernel w i j = w j) ∧
    (w 0 * suwaTodoKernel w 0 1 ≠ w 1 * suwaTodoKernel w 1 0) ∧
    (∀ i : Fin 3, suwaTodoKernel w i i = 0) ∧
    (∑ i : Fin 3, w i * suwaTodoKernel w i i < ∑ i : Fin 3, w i * mhOffDiag3 w i i) := by
  intro w
  have hw : ∀ i : Fin 3, 0 < w i := fun i => by fin_cases i <;> norm_num [w]
  have hmax : ∀ i : Fin 3, w i ≤ w ⟨0, by decide⟩ := fun i => by fin_cases i <;> norm_num [w]
  have hdom : ∀ i : Fin 3, 2 * w i ≤ ∑ k : Fin 3, w k := fun i => by
    fin_cases i <;> simp [w, Fin.sum_univ_three] <;> norm_num
  refine ⟨suwaTodoKernel_global_balance (by decide) w hw, ?_,
    suwaTodoKernel_rejection_free (by decide) w hw hmax hdom, ?_⟩
  · simp only [suwaTodoKernel, suwaTodoFlow, suwaTargetLo, suwaTargetHi, cumWeight,
      intervalOverlap, Fin.sum_univ_three]
    norm_num [w]
  · have hsuwa0 : ∑ i : Fin 3, w i * suwaTodoKernel w i i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [suwaTodoKernel_rejection_free (by decide) w hw hmax hdom i, mul_zero]
    rw [hsuwa0]
    simp only [mhOffDiag3, Fin.sum_univ_three]
    norm_num [w]

end NumenomicsPPL
