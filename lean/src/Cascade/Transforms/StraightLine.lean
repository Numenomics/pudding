import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Straight-line programs in batches

The engine evaluates a hierarchical change of coordinates, its log-Jacobian and its gradient as one
straight-line program whose operations are run in batches: all operations of a batch at once, the
batches one after the other. This file proves that the batches change nothing.

1. **Values.** A schedule is a list of batches in which no operation reads a result of its own or a
   later batch (`IsSchedule`). Every schedule computes the one solution of the equations of the
   program (`run_solves`, `run_eq_of_solves`), so all schedules agree (`run_eq_run`). Two of them:
   one operation at a time in topological order (`singletons_isSchedule`), and level by level, for
   any level that is larger than those of the operands (`levels_isSchedule`).
2. **Gradient.** Going through the batches backwards and adding the adjoint of every operation to
   those of its operands solves the adjoint equations (`sweep_solves`), so the result does not
   depend on the schedule either (`sweep_eq_sweep`), and it is the derivative of the program
   (`hasDerivAt_run`).
3. **Log-Jacobian.** The Jacobian of a hierarchical non-centering has the scales on its diagonal
   and is triangular in the order of the levels. Its log-determinant is the sum of the log-scales
   for any nesting, and equal log-scales can be added up as one with a weight
   (`logDet_eq_weighted_sum`). In contrast to `MultiParentFunnelAndBasinV06.TriangularFunnel`, the
   scales need not be bounded.

Real arithmetic; rounding is not modelled.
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
  obtain ⟨C, hC, hj⟩ := h.cover j
  rcases List.mem_append.1 hC with hC | hC
  · exact ⟨C, hC, hj⟩
  rcases List.mem_cons.1 hC with rfl | hC
  · exact absurd hij (h.within C (by simp) i hi j hj)
  · have := (List.pairwise_cons.1 (List.pairwise_append.1 h.later).2.1).1 C hC
    exact absurd hij (this.2 i hi j hj)

omit [Fintype ι] in
/-- A schedule computes every solution of the equations `x i = f i x`. -/
theorem run_eq_of_solves {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (x₀ : ι → α) {x : ι → α}
    (hx : ∀ i, x i = f i x) : run f bs x₀ = x := by
  have key : ∀ pre post : List (Finset ι), bs = pre ++ post →
      ∀ B ∈ pre, ∀ i ∈ B, run f pre x₀ i = x i := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => intro _ _ B hB; simp at hB
    | append_singleton pre B ih =>
      intro post hbs C hC i hi
      rw [List.append_assoc, List.singleton_append] at hbs
      have ih := ih _ hbs
      have hrun : run f (pre ++ [B]) x₀ = step f (run f pre x₀) B := by simp [run]
      rw [hrun, step]
      split_ifs with hiB
      · rw [hx i]
        refine hf i _ _ fun j hj => ?_
        obtain ⟨C, hC, hjC⟩ := (hbs ▸ h).done hiB hj
        exact ih C hC j hjC
      · rcases List.mem_append.1 hC with hC | hC
        · exact ih C hC i hi
        · rw [List.mem_singleton] at hC; subst hC; exact absurd hi hiB
  funext i
  obtain ⟨B, hB, hi⟩ := h.cover i
  exact key bs [] (by simp) B hB i hi

omit [Fintype ι] in
/-- The result of a schedule satisfies the equation of every operation. -/
theorem run_solves {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (x₀ : ι → α) (i : ι) :
    run f bs x₀ i = f i (run f bs x₀) := by
  have key : ∀ pre post : List (Finset ι), bs = pre ++ post →
      ∀ B ∈ pre, ∀ i ∈ B, run f pre x₀ i = f i (run f pre x₀) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => intro _ _ B hB; simp at hB
    | append_singleton pre B ih =>
      intro post hbs C hC i hi
      rw [List.append_assoc, List.singleton_append] at hbs
      have ih := ih _ hbs
      have hs := hbs ▸ h
      have hrun : run f (pre ++ [B]) x₀ = step f (run f pre x₀) B := by simp [run]
      have hlater := (List.pairwise_append.1 hs.later).2.2
      rw [hrun]
      -- Neither `B` nor an earlier batch reads what `B` computes.
      have same : ∀ C ∈ pre ++ [B], ∀ i ∈ C,
          f i (step f (run f pre x₀) B) = f i (run f pre x₀) := by
        intro C hC i hi
        refine hf i _ _ fun j hj => ?_
        have hjB : j ∉ B := by
          intro hjB
          rcases List.mem_append.1 hC with hC | hC
          · exact (hlater C hC B (by simp)).2 i hi j hjB hj
          · rw [List.mem_singleton] at hC; subst hC
            exact hs.within C (by simp) i hi j hjB hj
        simp [step, hjB]
      rw [same C hC i hi]
      by_cases hiB : i ∈ B
      · simp [step, hiB]
      · rcases List.mem_append.1 hC with hC | hC
        · simpa [step, hiB] using ih C hC i hi
        · rw [List.mem_singleton] at hC; subst hC; exact absurd hi hiB
  obtain ⟨B, hB, hi⟩ := h.cover i
  exact key bs [] (by simp) B hB i hi

/-- All schedules compute the same values. -/
theorem run_eq_run {f : ι → (ι → α) → α} {dep : ι → ι → Prop} (hf : Reads f dep)
    {bs cs : List (Finset ι)} (hb : IsSchedule dep bs) (hc : IsSchedule dep cs) (x₀ y₀ : ι → α) :
    run f bs x₀ = run f cs y₀ :=
  run_eq_of_solves hf hb x₀ (run_solves hf hc y₀)

omit [Fintype ι] [DecidableEq ι] in
/-- One operation at a time, in any topological order. -/
theorem singletons_isSchedule {dep : ι → ι → Prop} {order : List ι} (hall : ∀ i, i ∈ order)
    (hnd : order.Nodup) (hself : ∀ i, ¬dep i i) (htop : order.Pairwise fun i j => ¬dep i j) :
    IsSchedule dep (order.map fun i => {i}) where
  cover i := ⟨{i}, List.mem_map.2 ⟨i, hall i, rfl⟩, by simp⟩
  within B hB i hi j hj := by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hB
    rw [mem_singleton] at hi hj
    subst hi; subst hj; exact hself _
  later := by
    rw [List.pairwise_map]
    refine (List.Pairwise.and hnd htop).imp fun {i j} h => ⟨by simpa using h.1, ?_⟩
    intro a ha b hb
    rw [mem_singleton] at ha hb
    subst ha; subst hb; exact h.2

omit [DecidableEq ι] in
/-- All operations of a level at once, if every operand has a smaller level. -/
theorem levels_isSchedule {dep : ι → ι → Prop} {level : ι → ℕ} {n : ℕ}
    (hdep : ∀ i j, dep i j → level j < level i) (hn : ∀ i, level i < n) :
    IsSchedule dep ((List.range n).map fun k => univ.filter fun i => level i = k) where
  cover i := ⟨_, List.mem_map.2 ⟨level i, List.mem_range.2 (hn i), rfl⟩, by simp⟩
  within B hB i hi j hj hij := by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hB
    have hi := (mem_filter.1 hi).2
    have hj := (mem_filter.1 hj).2
    have := hdep i j hij
    omega
  later := by
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {k l} hkl => ⟨?_, ?_⟩
    · rw [disjoint_left]
      intro i hi hj
      have hi := (mem_filter.1 hi).2
      have hj := (mem_filter.1 hj).2
      omega
    · intro i hi j hj hij
      have hi := (mem_filter.1 hi).2
      have hj := (mem_filter.1 hj).2
      have := hdep i j hij
      omega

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
  have key : ∀ bs : List (Finset ι), (∀ B ∈ bs, ∀ i ∈ B, ∀ j ∈ B, ¬dep i j) →
      (bs.Pairwise fun B C => Disjoint B C ∧ ∀ i ∈ B, ∀ j ∈ C, ¬dep i j) →
      ∀ j, sweep D bs s j = s j + ∑ i ∈ bs.foldr (· ∪ ·) ∅, sweep D bs s i * D i j := by
    intro bs
    induction bs with
    | nil => intro _ _ j; simp [sweep]
    | cons B bs ih =>
      intro hin hlater j
      obtain ⟨hB, hlater⟩ := List.pairwise_cons.1 hlater
      have ih := ih (fun C hC => hin C (List.mem_cons_of_mem _ hC)) hlater
      set U := bs.foldr (· ∪ ·) ∅ with hU
      have hmem : ∀ i ∈ U, ∃ C ∈ bs, i ∈ C := by
        rw [hU]
        clear * -
        induction bs with
        | nil => simp
        | cons C bs ih =>
          intro i hi
          rcases mem_union.1 hi with hi | hi
          · exact ⟨C, by simp, hi⟩
          · obtain ⟨E, hE, hiE⟩ := ih i hi
            exact ⟨E, List.mem_cons_of_mem _ hE, hiE⟩
      have hdisj : Disjoint B U := by
        rw [disjoint_left]
        intro i hi hiU
        obtain ⟨C, hC, hiC⟩ := hmem i hiU
        exact disjoint_left.1 (hB C hC).1 hi hiC
      -- The adjoints of `B` and of later batches are final.
      have final : ∀ i ∈ B ∪ U, sweep D (B :: bs) s i = sweep D bs s i := by
        intro i hi
        have : ∑ k ∈ B, sweep D bs s k * D k i = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have : D k i = 0 := by
            by_contra hne
            rcases mem_union.1 hi with hi | hi
            · exact hin B (by simp) k hk i hi (hD k i hne)
            · obtain ⟨C, hC, hiC⟩ := hmem i hi
              exact (hB C hC).2 k hk i hiC (hD k i hne)
          rw [this, mul_zero]
        change sweep D bs s i + ∑ k ∈ B, sweep D bs s k * D k i = _
        rw [this, add_zero]
      change _ = s j + ∑ i ∈ B ∪ U, sweep D (B :: bs) s i * D i j
      rw [sum_congr rfl fun i hi => by rw [final i hi], sum_union hdisj]
      change sweep D bs s j + ∑ i ∈ B, sweep D bs s i * D i j = _
      rw [ih j]
      ring
  have hall : bs.foldr (· ∪ ·) ∅ = (univ : Finset ι) := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨B, hB, hi⟩ := h.cover i
    clear * - hB hi
    induction bs with
    | nil => simp at hB
    | cons C bs ih =>
      rcases List.mem_cons.1 hB with rfl | hB
      · exact mem_union_left _ hi
      · exact mem_union_right _ (ih hB)
  have := key bs h.within h.later j
  rwa [hall] at this

/-- Seeds times tangents equals adjoints times inputs, for tangents `t i = b i + ∑ D i j t j`. -/
theorem sweep_dot {D : ι → ι → ℝ} {dep : ι → ι → Prop} (hD : ∀ i j, D i j ≠ 0 → dep i j)
    {bs : List (Finset ι)} (h : IsSchedule dep bs) (s b t : ι → ℝ)
    (ht : ∀ i, t i = b i + ∑ j, D i j * t j) :
    ∑ i, s i * t i = ∑ i, sweep D bs s i * b i := by
  set a := sweep D bs s with ha
  have hs : ∀ j, s j = a j - ∑ i, a i * D i j := fun j => by
    rw [ha]; linarith [sweep_solves hD h s j]
  have hb : ∀ i, b i = t i - ∑ j, D i j * t j := fun i => by linarith [ht i]
  simp_rw [hs, hb, sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- All schedules give the same adjoints. -/
theorem sweep_eq_sweep {D : ι → ι → ℝ} {dep : ι → ι → Prop} (hD : ∀ i j, D i j ≠ 0 → dep i j)
    {bs cs : List (Finset ι)} (hb : IsSchedule dep bs) (hc : IsSchedule dep cs) (s : ι → ℝ) :
    sweep D bs s = sweep D cs s := by
  funext k
  -- The tangents of the unit input at `k`, computed by a schedule.
  let g : ι → (ι → ℝ) → ℝ := fun i t => (if i = k then 1 else 0) + ∑ j, D i j * t j
  have hg : Reads g dep := by
    intro i x y hxy
    change _ + ∑ j, _ = _ + ∑ j, _
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    by_cases hj : D i j = 0
    · simp [hj]
    · rw [hxy j (hD i j hj)]
  have ht := run_solves hg hb 0
  have h1 := sweep_dot hD hb s _ _ ht
  have h2 := sweep_dot hD hc s _ _ ht
  simpa using h1.symm.trans h2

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
  let g : ι → (ι → ℝ) → ℝ := fun i t => b i + ∑ j, D i j * t j
  have hg : Reads g dep := by
    intro i x y hxy
    change _ + ∑ j, _ = _ + ∑ j, _
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    by_cases hj : D i j = 0
    · simp [hj]
    · rw [hxy j (hD i j hj)]
  set t := run g bs 0 with htdef
  have ht : ∀ i, t i = b i + ∑ j, D i j * t j := run_solves hg hb 0
  rw [← sweep_dot hD hc s b t ht]
  have key : ∀ pre post : List (Finset ι), bs = pre ++ post →
      ∀ B ∈ pre, ∀ i ∈ B, HasDerivAt (fun τ => run (f τ) bs x₀ i) (t i) τ₀ := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil => intro _ _ B hB; simp at hB
    | append_singleton pre B ih =>
      intro post hbs C hC i hi
      rw [List.append_assoc, List.singleton_append] at hbs
      have ih := ih _ hbs
      rcases List.mem_append.1 hC with hC | hC
      · exact ih C hC i hi
      rw [List.mem_singleton] at hC; subst hC
      classical
      -- Hold everything that operation `i` does not read at its value for `τ₀`.
      let y : ℝ → ι → ℝ := fun τ j => if dep i j then run (f τ) bs x₀ j else run (f τ₀) bs x₀ j
      let y' : ι → ℝ := fun j => if dep i j then t j else 0
      have hy : HasDerivAt y y' τ₀ := by
        refine hasDerivAt_pi.2 fun j => ?_
        by_cases hij : dep i j
        · obtain ⟨E, hE, hj⟩ := (hbs ▸ hb).done hi hij
          simpa [y, y', hij] using ih E hE j hj
        · simpa [y, y', hij] using hasDerivAt_const τ₀ (run (f τ₀) bs x₀ j)
      have hy₀ : y τ₀ = run (f τ₀) bs x₀ := by funext j; simp [y]
      have hcomp : HasDerivAt (fun τ => f τ i (y τ)) (L i (1, y')) τ₀ := by
        have hpair : HasDerivAt (fun τ => (τ, y τ)) (1, y') τ₀ := (hasDerivAt_id τ₀).prodMk hy
        have hLi : HasFDerivAt (fun p : ℝ × (ι → ℝ) => f p.1 i p.2) (L i) (τ₀, y τ₀) := by
          rw [hy₀]; exact hL i
        exact hLi.comp_hasDerivAt τ₀ hpair
      have hval : L i (1, y') = t i := by
        rw [hLb, ht i, one_mul]
        refine congrArg _ (sum_congr rfl fun j _ => ?_)
        by_cases hj : D i j = 0
        · simp [hj]
        · simp [y', hD i j hj]
      rw [hval] at hcomp
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
      change run (f τ) bs x₀ i = f τ i (y τ)
      rw [run_solves (hf τ) hb x₀ i]
      exact hf τ i _ _ fun j hj => by simp [y, hj]
  have hall : ∀ i, HasDerivAt (fun τ => run (f τ) bs x₀ i) (t i) τ₀ := fun i => by
    obtain ⟨B, hB, hi⟩ := hb.cover i
    exact key bs [] (by simp) B hB i hi
  exact HasDerivAt.fun_sum fun i _ => (hall i).const_mul (s i)

/-! ## 3. Log-Jacobian -/

/-- The determinant of a matrix that is triangular in the order of the levels. -/
theorem det_eq_prod_diag {J : Matrix ι ι ℝ} {level : ι → ℕ}
    (hJ : ∀ i j, i ≠ j → J i j ≠ 0 → level j < level i) : J.det = ∏ i, J i i := by
  have hT : J.transpose.BlockTriangular level := by
    intro i j hij
    by_contra hne
    have := hJ j i (fun h => by subst h; exact lt_irrefl _ hij) hne
    omega
  rw [← Matrix.det_transpose, hT.det]
  have hblock : ∀ k, (J.transpose.toSquareBlock level k).det = ∏ i : {i // level i = k}, J i i := by
    intro k
    have : J.transpose.toSquareBlock level k =
        Matrix.diagonal fun i : {i // level i = k} => J i i := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij]
        by_contra hne
        have := hJ j i (fun h => hij (Subtype.ext h.symm)) hne
        rw [i.2, j.2] at this
        exact lt_irrefl _ this
    rw [this, Matrix.det_diagonal]
  simp_rw [hblock]
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ.image level) (g := level)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  refine prod_congr rfl fun k _ => ?_
  exact (prod_subtype (univ.filter fun i => level i = k) (by simp) fun i => J i i).symm

/-- **The log-Jacobian of a hierarchical non-centering.** Coordinate `i` has the scale
`exp (w i * φ (g i))`, where coordinates with the same `g i` share the log-scale `φ (g i)`. The
log-determinant is the sum over the different log-scales, each times its summed weights. -/
theorem logDet_eq_weighted_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {J : Matrix ι ι ℝ}
    {level : ι → ℕ} (hJ : ∀ i j, i ≠ j → J i j ≠ 0 → level j < level i) (g : ι → κ) (φ : κ → ℝ)
    (w : ι → ℝ) (hdiag : ∀ i, J i i = Real.exp (w i * φ (g i))) :
    Real.log |J.det| = ∑ k, φ k * ∑ i with g i = k, w i := by
  rw [det_eq_prod_diag hJ, prod_congr rfl fun i _ => hdiag i, ← Real.exp_sum,
    abs_of_pos (Real.exp_pos _), Real.log_exp, ← sum_fiberwise univ g]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2, mul_comm]

end Cascade.Transforms.StraightLine
