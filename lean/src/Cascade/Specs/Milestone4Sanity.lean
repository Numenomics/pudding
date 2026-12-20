import Cascade.Specs.Milestone4Spec
import Cascade.Kernels.StickyZigZag
import Cascade.Certificates.CrownCert
import Cascade.Certificates.SteinSosCert
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Milestone 4 anti-vacuity witnesses

Concrete non-trivial witnesses verifying that all Milestone 4 preconditions are inhabited:
* Concrete `LinearRateBound` (`a = -1, b = 2, E = 4`) returning `some (5 / 2)`.
* Concrete 2-cell 2D axis-aligned BSP split satisfying `BspCovers` and non-overlap.
* Concrete standard Gaussian Stein operator `p_1 = 1, p_0 = -X` satisfying `ValidSteinOp`.
* Concrete exact `DyadicRat` arithmetic witness (`3 * 2^(-1) + 5 * 2^(-2) = 11 / 4`).
* Concrete `L = [[1, 0], [2, 3]]` Gram SOS polynomial positivity witness.
-/

noncomputable section

namespace Cascade.Milestone4Sanity

open Cascade Polynomial Matrix

/-- Concrete crossing-zero affine rate bound `a = -1, b = 2, E = 4` hits `τ = 5 / 2`. -/
theorem linear_rate_crossing_witness :
    linearRateSampleTime (-1) 2 4 = some (5 / 2) := by
  unfold linearRateSampleTime
  have hsqrt : Real.sqrt (2 * 4 / 2) = 2 := by
    norm_num
  norm_num [hsqrt]

/-- Concrete 2-cell partition of `[0, 2] × [0, 1]` split along `x_0 = 1`. -/
def bspLeft : Vec 2 × Vec 2 := (![0, 0], ![1, 1])
def bspRight : Vec 2 × Vec 2 := (![1, 0], ![2, 1])

theorem bsp_two_cell_valid :
    BspCovers [bspLeft, bspRight] ![0, 0] ![2, 1] ∧
    ¬ boxesOverlapStrictly bspLeft.1 bspLeft.2 bspRight.1 bspRight.2 := by
  refine ⟨?_, ?_⟩
  · refine BspCovers.split ![0, 0] ![2, 1] 0 1 (by norm_num) (by norm_num) ?_ ?_
    · refine BspCovers.leaf _ _ bspLeft (by simp) ?_
      intro j; fin_cases j <;> simp [bspLeft]
    · refine BspCovers.leaf _ _ bspRight (by simp) ?_
      intro j; fin_cases j <;> simp [bspRight]
  · intro h
    have h0 := h 0
    simp [bspLeft, bspRight] at h0

/-- Standard Gaussian Stein operator `(A g)(x) = g'(x) - x g(x)` (`p_1 = 1, p_0 = -X`) is valid. -/
theorem gaussian_stein_op_valid : ValidSteinOp 1 (-Polynomial.X) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    exact odd_one
  · rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
    norm_num

/-- Concrete exact dyadic arithmetic witness `(3 * 2⁻¹) + (5 * 2⁻²) = 11 / 4`. -/
theorem dyadic_witness_exact :
    (DyadicRat.add ⟨3, -1⟩ ⟨5, -2⟩).toReal = 11 / 4 := by
  have h := (Cascade.SteinSosCert.dyadicExactRepr ⟨3, -1⟩ ⟨5, -2⟩).1
  rw [h]
  simp [DyadicRat.toReal]
  norm_num

/-- Concrete non-diagonal 2×2 lower-triangular Cholesky Gram SOS witness `L = [[1, 0], [2, 3]]`. -/
theorem gram_sos_witness :
    (gramSosPoly (!![(1 : ℝ), 0; 2, 3])).eval 1 = 18 := by
  have h := (Cascade.SteinSosCert.sosGramNonneg !![(1 : ℝ), 0; 2, 3] 1).1
  rw [h]
  simp [Fin.sum_univ_two]
  norm_num

end Cascade.Milestone4Sanity
