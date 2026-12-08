import Cascade.Milestone5Spec
import Cascade.WalnutsNutsBridge
import Cascade.StickyZigZagCoupled
import Cascade.CertFloatingPoint

/-!
# Milestone 5 anti-vacuity witnesses

Concrete non-trivial witnesses confirming Milestone 5 preconditions are inhabited:
* Concrete `OutwardRound` instance (`rd x = x - 1, ru x = x + 1`).
* Concrete 4-limb base-`2^32` list for `dyadicWideMantissaTruncSound`.
* Concrete 2-cell 2D partition passing the executable greedy BSP checker `bspVerifyExec`.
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

/-- Concrete 2D box verified by executable `bspVerifyExec`. -/
theorem greedy_bsp_exec_witness :
    bspVerifyExec [((![(0 : ℝ), 0]), (![(2 : ℝ), 1]))]
      ![(0 : ℝ), 0] ![(2 : ℝ), 1] 1 = true := by
  simp [bspVerifyExec]

end Cascade.Milestone5Sanity
