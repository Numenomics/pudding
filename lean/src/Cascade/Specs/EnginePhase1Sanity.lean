import Cascade.Transforms.SchurHoisting

/-!
# Anti-vacuity witnesses

The Phase-1 theorems quantify over inputs that satisfy `Wiener.Valid`, `Schur.IsCholesky`,
a `Rounding`, `Conformal.Exchangeable`, the determinant hypotheses of the hoisted Schur
capstone and the minorant hypotheses of the TV certificate. This file exhibits a concrete
non-trivial inhabitant of each, so none of those theorems is vacuously true.
-/

noncomputable section

namespace CascadeVNext.Sanity

open CascadeVNext MeasureTheory

/-- A cache with positive total decision time, a proper prior and a Gaussian link. -/
theorem wiener_valid : Wiener.Valid ⟨0, 1, 2⟩ ⟨0, 1⟩ (some ⟨0, 0, 1, 1⟩) := by
  unfold Wiener.Valid
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro l hl
  simp only [Option.mem_def, Option.some.injEq] at hl
  subst hl
  exact one_pos

/-- A non-diagonal lower-triangular factor. -/
def L₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 1]

/-- Its Gram matrix `L₂ L₂ᵀ`. -/
def P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 2]

theorem cholesky_witness : Schur.IsCholesky L₂ P₂ := by
  unfold Schur.IsCholesky L₂ P₂
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · intro i
    fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- A rounding pair that really moves both endpoints outward. -/
def outwardRounding : Rounding where
  dn := fun x => x - 1
  up := fun x => x + 1
  dn_le := fun x => sub_le_self x zero_le_one
  le_up := fun _ => le_add_of_nonneg_right zero_le_one

/-- Three calibration-plus-test scores with a permutation-invariant joint law. -/
theorem exchangeable_witness :
    Conformal.Exchangeable (Measure.dirac ()) (fun (_ : Fin 3) (_ : Unit) => (0 : ℝ)) :=
  fun _ => rfl

/-- The determinant hypotheses of `hoisted_schur_eq_dense_marginal` hold for one
observation, one coefficient, unit prior precision and unit noise. -/
theorem capstone_hypotheses :
    (0 : ℝ) < 1 ∧ 0 < (1 : Matrix (Fin 1) (Fin 1) ℝ).det
      ∧ 0 < ((1 : Matrix (Fin 1) (Fin 1) ℝ)
          + ((1 : ℝ) ^ 2)⁻¹
            • (Schur.hoist (1 : Matrix (Fin 1) (Fin 1) ℝ) fun _ => 1).gram).det := by
  refine ⟨one_pos, by simp, ?_⟩
  rw [(SchurHoisting.hoist_stats 1 1 1 fun _ => 1).1]
  simp

/-- The hypotheses of the TV certificate hold with a strict gap: target mass `2`,
minorant mass `1`, `M = 1`, `U = 1`. -/
theorem tv_hypotheses :
    Integrable (fun _ : Unit => (2 : ℝ)) (Measure.dirac ())
      ∧ Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ())
      ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1
      ∧ (1 : ℝ) ≤ ∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())
      ∧ ∫ _ : Unit, ((2 : ℝ) - 1) ∂(Measure.dirac ()) ≤ 1 := by
  refine ⟨integrable_const _, integrable_const _, zero_le_one, one_le_two, one_pos, ?_, ?_⟩
  · simp
  · simp
    norm_num

end CascadeVNext.Sanity
