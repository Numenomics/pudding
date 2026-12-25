import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
Statement-only comparator challenge for `Cascade.Transforms.StraightLine`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Cascade.Transforms.StraightLine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

/-! ## 1. Values -/

/-- Operation `i` depends on `j` only if `dep i j`. -/
def Reads (f : ι → (ι → α) → α) (dep : ι → ι → Prop) : Prop :=
  ∀ i x y, (∀ j, dep i j → x j = y j) → f i x = f i y

/-- Batches that contain every operation once, none reading a result of its own or a later batch. -/
structure IsSchedule (dep : ι → ι → Prop) (bs : List (Finset ι)) : Prop where
  cover : ∀ i, ∃ B ∈ bs, i ∈ B
  within : ∀ B ∈ bs, ∀ i ∈ B, ∀ j ∈ B, ¬dep i j
  later : bs.Pairwise fun B C => Disjoint B C ∧ ∀ i ∈ B, ∀ j ∈ C, ¬dep i j

/-- Compute all operations of the batch `B` from the values `x`. -/
def step (f : ι → (ι → α) → α) (x : ι → α) (B : Finset ι) : ι → α :=
  fun i => if i ∈ B then f i x else x i

/-- Run the batches in order, starting from arbitrary values. -/
def run (f : ι → (ι → α) → α) (bs : List (Finset ι)) (x₀ : ι → α) : ι → α :=
  bs.foldl (step f) x₀

omit [Fintype ι] [DecidableEq ι] in
/-- What a schedule has not run yet when it reaches the batch `B` is not read by `B`. -/
theorem IsSchedule.done {dep : ι → ι → Prop} {pre post : List (Finset ι)} {B : Finset ι}
    (h : IsSchedule dep (pre ++ B :: post)) {i j : ι} (hi : i ∈ B) (hij : dep i j) :
    ∃ C ∈ pre, j ∈ C := by
  sorry

omit [Fintype ι] in
/-- A schedule computes every solution of the equations `x i = f i x`. -/
theorem run_eq_of_solves {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (x₀ : ι → α) {x : ι → α}
    (hx : ∀ i, x i = f i x) : run f bs x₀ = x := by
  sorry

omit [Fintype ι] in
/-- The result of a schedule satisfies the equation of every operation. -/
theorem run_solves {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (x₀ : ι → α) (i : ι) :
    run f bs x₀ i = f i (run f bs x₀) := by
  sorry

/-- All schedules compute the same values. -/
theorem run_eq_run {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs cs : List (Finset ι)} (hb : IsSchedule dep bs) (hc : IsSchedule dep cs) (x₀ y₀ : ι → α) :
    run f bs x₀ = run f cs y₀ := by
  sorry

omit [Fintype ι] [DecidableEq ι] in
/-- One operation at a time, in any topological order. -/
theorem singletons_isSchedule {dep : ι → ι → Prop} {order : List ι} (hall : ∀ i, i ∈ order)
    (hnd : order.Nodup) (hself : ∀ i, ¬dep i i) (htop : order.Pairwise fun i j => ¬dep i j) :
    IsSchedule dep (order.map fun i => {i}) := by
  sorry

omit [DecidableEq ι] in
/-- All operations of a level at once, if every operand has a smaller level. -/
theorem levels_isSchedule {dep : ι → ι → Prop} {level : ι → ℕ} {n : ℕ}
    (hdep : ∀ i j, dep i j → level j < level i) (hn : ∀ i, level i < n) :
    IsSchedule dep ((List.range n).map fun k => univ.filter fun i => level i = k) := by
  sorry

/-! ## 2. Gradient -/

/-- Add the adjoints of the operations of `B`, times the partial derivatives `D i j` of operation
`i` in operand `j`, to those of the operands. -/
def scatter (D : ι → ι → ℝ) (B : Finset ι) (a : ι → ℝ) : ι → ℝ :=
  fun j => a j + ∑ i ∈ B, a i * D i j

/-- Go through the batches from the last to the first, starting from the seeds `s`. -/
def sweep (D : ι → ι → ℝ) (bs : List (Finset ι)) (s : ι → ℝ) : ι → ℝ :=
  bs.foldr (scatter D) s

/-- The reverse sweep solves the adjoint equations. -/
theorem sweep_solves {D : ι → ι → ℝ} {dep : ι → ι → Prop} (hD : ∀ i j, D i j ≠ 0 → dep i j)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (s : ι → ℝ) (j : ι) :
    sweep D bs s j = s j + ∑ i, sweep D bs s i * D i j := by
  sorry

/-- Seeds times tangents equals adjoints times inputs, for tangents `t i = b i + ∑ D i j t j`. -/
theorem sweep_dot {D : ι → ι → ℝ} {dep : ι → ι → Prop} (hD : ∀ i j, D i j ≠ 0 → dep i j)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (s b t : ι → ℝ)
    (ht : ∀ i, t i = b i + ∑ j, D i j * t j) :
    ∑ i, s i * t i = ∑ i, sweep D bs s i * b i := by
  sorry

/-- All schedules give the same adjoints. -/
theorem sweep_eq_sweep {D : ι → ι → ℝ} {dep : ι → ι → Prop} (hD : ∀ i j, D i j ≠ 0 → dep i j)
    {bs cs : List (Finset ι)} (hb : IsSchedule dep bs) (hc : IsSchedule dep cs) (s : ι → ℝ) :
    sweep D bs s = sweep D cs s := by
  sorry

/-- **The reverse sweep is the derivative.** Move the input of a program along a line with
parameter `τ`. If operation `i` has the partial derivatives `D i j` in its operands and `b i` in
`τ`, the sweep from the seeds `s` gives the derivative of `∑ s i x i`. -/
theorem hasDerivAt_run {f : ℝ → ι → (ι → ℝ) → ℝ} {dep : ι → ι → Prop} (hf : ∀ τ, Reads (f τ) dep)
    {bs cs : List (Finset ι)} (hb : IsSchedule dep bs) (hc : IsSchedule dep cs) (x₀ : ι → ℝ)
    {τ₀ : ℝ} {D : ι → ι → ℝ} (hD : ∀ i j, D i j ≠ 0 → dep i j) {b : ι → ℝ}
    {L : ι → ℝ × (ι → ℝ) →L[ℝ] ℝ}
    (hL : ∀ i, HasFDerivAt (fun p : ℝ × (ι → ℝ) => f p.1 i p.2) (L i) (τ₀, run (f τ₀) bs x₀))
    (hLb : ∀ i r t, L i (r, t) = r * b i + ∑ j, D i j * t j) (s : ι → ℝ) :
    HasDerivAt (fun τ => ∑ i, s i * run (f τ) bs x₀ i) (∑ i, sweep D cs s i * b i) τ₀ := by
  sorry

/-! ## 3. Log-Jacobian -/

/-- The determinant of a matrix that is triangular in the order of the levels. -/
theorem det_eq_prod_diag {J : Matrix ι ι ℝ} {level : ι → ℕ}
    (hJ : ∀ i j, i ≠ j → J i j ≠ 0 → level j < level i) : J.det = ∏ i, J i i := by
  sorry

/-- **The log-Jacobian of a hierarchical non-centering.** Coordinate `i` has the scale
`exp (w i * φ (g i))`, where coordinates with the same `g i` share the log-scale `φ (g i)`. The
log-determinant is the sum over the different log-scales, each times its summed weights. -/
theorem logDet_eq_weighted_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {J : Matrix ι ι ℝ}
    {level : ι → ℕ} (hJ : ∀ i j, i ≠ j → J i j ≠ 0 → level j < level i) (g : ι → κ) (φ : κ → ℝ)
    (w : ι → ℝ) (hdiag : ∀ i, J i i = Real.exp (w i * φ (g i))) :
    Real.log |J.det| = ∑ k, φ k * ∑ i with g i = k, w i := by
  sorry

end Cascade.Transforms.StraightLine
