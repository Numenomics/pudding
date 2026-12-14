import Cascade.Specs.Milestone5Spec
import Cascade.Kernels.WalnutsNutsBridge
import Cascade.Kernels.StickyZigZagCoupled
import Cascade.Certificates.CertFloatingPoint

/-!
# Milestone 5 anti-vacuity witnesses

Concrete non-trivial witnesses confirming Milestone 5 certificate preconditions are inhabited:
* Concrete `OutwardRound` instance (`rd x = x - 1, ru x = x + 1`).
* Concrete 4-limb base-`2^32` list for `dyadicWideMantissaTruncSound`.
* Concrete 2-cell 2D partition (`[0, 1] × [0, 1]` and `[1, 2] × [0, 1]` covering `[0, 2] × [0, 1]`)
  exercising the recursive guillotine-split branch of `bspVerifyExec`.
-/

noncomputable section

namespace Cascade.Milestone5Sanity

open Cascade

/-- Non-trivial outward rounding operator (`±1` pad). -/
def padRound : OutwardRound where
  rd x := x - 1
  ru x := x + 1
  rd_le x := by linarith
  le_ru x := by linarith

theorem outward_round_witness :
    (RealInterval.mk 1 2).addOut padRound (RealInterval.mk 3 4) = RealInterval.mk 3 7 := by
  simp [RealInterval.addOut, padRound]
  norm_num

/-- Concrete 4-limb base-`2^32` witness (`[1, 0, 0, 5]`) for top-3 truncation. -/
theorem dyadic_trunc_witness :
    ∀ l ∈ ([1, 0, 0, 5] : List ℕ), l < 2 ^ 32 := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> norm_num

/-- Concrete 2-cell 2D partition (`[0, 1] × [0, 1]` and `[1, 2] × [0, 1]` covering
`[0, 2] × [0, 1]`) exercising the recursive split branch of `bspVerifyExec` with `budget = 2`. -/
theorem greedy_bsp_exec_witness :
    bspVerifyExec
      [ ((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
        ((![(1 : ℝ), 0]), (![(2 : ℝ), 1])) ]
      ![(0 : ℝ), 0] ![(2 : ℝ), 1] 2 = true := by
  classical
  unfold bspVerifyExec
  have h1 : ∀ c ∈ ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
      ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)),
      ¬ (∀ j : Fin 2, c.1 j ≤ ![(0 : ℝ), 0] j ∧ ![(2 : ℝ), 1] j ≤ c.2 j) := by
    intro c hc hcov
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have := (hcov 0).2; norm_num at this
    · have := (hcov 0).1; norm_num at this
  have hnotany : ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
      ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)).any
        (fun c => decide (∀ j : Fin 2, c.1 j ≤ ![(0 : ℝ), 0] j ∧ ![(2 : ℝ), 1] j ≤ c.2 j)) = false := by
    rw [List.any_eq_false]
    intro c hc
    rw [decide_eq_true_eq]
    exact h1 c hc
  have hcand : (List.finRange 2).flatMap (fun j =>
      (([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
        ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)).flatMap
          fun c => [c.1 j, c.2 j]).filterMap fun s =>
        if decide ((![(0 : ℝ), 0] : Vec 2) j < s ∧ s < (![(2 : ℝ), 1] : Vec 2) j)
        then some (j, s) else none) = [(0, (1 : ℝ)), (0, (1 : ℝ))] := by
    simp [List.finRange]
  have hL : boxesOverlapStrictly ![(0 : ℝ), 0] (Function.update ![(2 : ℝ), 1] 0 1)
      ![(0 : ℝ), 0] ![(1 : ℝ), 1] := by
    intro j
    fin_cases j <;> simp [Function.update]
  have hR : boxesOverlapStrictly (Function.update ![(0 : ℝ), 0] 0 1) ![(2 : ℝ), 1]
      ![(1 : ℝ), 0] ![(2 : ℝ), 1] := by
    intro j
    fin_cases j <;> simp [Function.update]
  have hLnR : ¬ boxesOverlapStrictly ![(0 : ℝ), 0] (Function.update ![(2 : ℝ), 1] 0 1)
      ![(1 : ℝ), 0] ![(2 : ℝ), 1] := by
    intro h
    have := h 0
    simp [Function.update] at this
  have hRnL : ¬ boxesOverlapStrictly (Function.update ![(0 : ℝ), 0] 0 1) ![(2 : ℝ), 1]
      ![(0 : ℝ), 0] ![(1 : ℝ), 1] := by
    intro h
    have := h 0
    simp [Function.update] at this
  dsimp only
  rw [show ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
      ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)).isEmpty = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, hnotany]
  rw [hcand]
  have hfind : ([(0, (1 : ℝ)), (0, (1 : ℝ))] : List (Fin 2 × ℝ)).find?
      (fun js => decide (∀ c ∈ ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
        ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)),
        ¬ (c.1 js.1 < js.2 ∧ js.2 < c.2 js.1))) = some (0, 1) := by
    simp [List.find?]
  rw [hfind]
  dsimp only
  have hfL : ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
      ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)).filter
      (fun c => decide (boxesOverlapStrictly ![(0 : ℝ), 0]
        (Function.update ![(2 : ℝ), 1] 0 1) c.1 c.2)) =
      [((![(0 : ℝ), 0]), (![(1 : ℝ), 1]))] := by
    simp [List.filter, hL, hLnR]
  have hfR : ([((![(0 : ℝ), 0]), (![(1 : ℝ), 1])),
      ((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] : List (Vec 2 × Vec 2)).filter
      (fun c => decide (boxesOverlapStrictly (Function.update ![(0 : ℝ), 0] 0 1)
        ![(2 : ℝ), 1] c.1 c.2)) =
      [((![(1 : ℝ), 0]), (![(2 : ℝ), 1]))] := by
    simp [List.filter, hR, hRnL]
  rw [hfL, hfR]
  simp [bspVerifyExec]

end Cascade.Milestone5Sanity
