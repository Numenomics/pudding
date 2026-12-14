import Cascade.Specs.Milestone3Spec
import Cascade.Kernels.MamsGeometry
import Cascade.Kernels.Walnuts
import Cascade.Kernels.NutsOrbit

/-!
# Milestone 3 anti-vacuity witnesses

Concrete non-trivial witnesses demonstrating that every Milestone 3 precondition is
inhabited and non-vacuous:
* Concrete `d = 3` unit velocity and non-collinear force for MAMS spherical kick & rapidity branch.
* Concrete `d = 3, k = 2` non-diagonal, non-identity `LowRankMetric` satisfying `Valid`.
* Concrete accepted `walnutsStep` witness using `omelyanMn2Step` at `d = 2`.
* Concrete depth-2 (`2^2 = 4`) positive Boltzmann weight vector for `buildTreeProb` and
  `nutsDoublingKernel`.
-/

noncomputable section

namespace Cascade.Milestone3Sanity

open Cascade Matrix
open scoped BigOperators

/-- Concrete unit velocity `u = (3/5, 4/5, 0) ∈ S²`. -/
def u3 : Vec 3 := ![3 / 5, 4 / 5, 0]

/-- Concrete force `f = (0, 1, 0)` (not collinear with `u3`, `|⟨e, u3⟩| = 4/5 < 1`). -/
def f3 : Vec 3 := ![0, 1, 0]

theorem mams_witness_valid :
    sqn f3 ≠ 0 ∧ sqn u3 = 1 ∧ |vecDot (mamsUnitForce f3) u3| < 1 := by
  have hsf : sqn f3 = 1 := by simp [sqn, f3, Fin.sum_univ_three]
  have hsu : sqn u3 = 1 := by simp [sqn, u3, Fin.sum_univ_three]; norm_num
  have hnormf : euclNorm f3 = 1 := by rw [euclNorm, hsf, Real.sqrt_one]
  refine ⟨by rw [hsf]; norm_num, hsu, ?_⟩
  simp only [mamsUnitForce, radProj, hnormf, inv_one, one_mul, vecDot, Fin.sum_univ_three]
  norm_num [f3, u3]

/-- Non-trivial `d = 3, k = 2` `LowRankMetric` with distinct diagonal entries, non-diagonal
invertible lower-triangular `blockL`, orthonormal basis `{e_0, e_1}`, and eigenvalues `(4, 1/4)`. -/
def metric3 : LowRankMetric 3 2 where
  diag := ![2, 3, 5]
  blockL := !![1, 0, 0; 1, 2, 0; 0, 0, 1]
  basis := ![![1, 0, 0], ![0, 1, 0]]
  eig := ![4, 1 / 4]

theorem low_rank_metric_valid : metric3.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [metric3]
  · simp [metric3, Matrix.det_fin_three]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [metric3, vecDot, Fin.sum_univ_three]
  · intro a; fin_cases a <;> norm_num [metric3]

/-- Concrete harmonic oscillator Hamiltonian `H(q, p) = ½ (‖q‖² + ‖p‖²)` on `ℝ² × ℝ²`. -/
def harmH (qp : Vec 2 × Vec 2) : ℝ :=
  (1 / 2 : ℝ) * (sqn qp.1 + sqn qp.2)

theorem harmH_even (qp : Vec 2 × Vec 2) : harmH (momFlip qp) = harmH qp := by
  simp [harmH, momFlip, sqn]

/-- Concrete accepted WALNUTS step at `k = 0` (`tol = 10`, harmonic oscillator Omelyan MN2). -/
theorem walnuts_witness_accepted :
    ∃ z' : Vec 2 × Vec 2,
      walnutsStep (omelyanMn2Step (fun q => -q) (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 5))
        harmH 10 (1 / 10) 2 ((![1, 0], ![0, 1])) = some (z', 0) := by
  set step := omelyanMn2Step (fun q : Vec 2 => -q) (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 5)
  set z0 : Vec 2 × Vec 2 := (![1, 0], ![0, 1])
  have hH0 : |harmH (walnutsMicroTraj step (1 / 10) 0 z0) - harmH z0| ≤ 10 := by
    simp only [walnutsMicroTraj, pow_zero, div_one, Function.iterate_one, step, omelyanMn2Step,
      matKick, matDrift, harmH, sqn, z0, Fin.sum_univ_two, Matrix.one_mulVec]
    norm_num
  have hsel : walnutsSelectLevel step harmH 10 (1 / 10) 2 z0 = 0 := by
    unfold walnutsSelectLevel
    have hrange : List.range 2 = [0, 1] := rfl
    rw [hrange]
    simp only [List.find?_cons, decide_eq_true hH0]
  refine ⟨walnutsMicroTraj step (1 / 10) 0 z0, ?_⟩
  unfold walnutsStep
  simp only [hsel, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte]

/-- Concrete depth-2 (`2^2 = 4`) positive Boltzmann weights `(1, 2, 3, 4)` for NUTS orbit tests. -/
def nutsW4 : Fin (2 ^ 2) → ℝ := ![1, 2, 3, 4]

theorem nuts_weights_pos : ∀ i : Fin (2 ^ 2), 0 < nutsW4 i := by
  intro i
  fin_cases i <;> norm_num [nutsW4]

end Cascade.Milestone3Sanity
