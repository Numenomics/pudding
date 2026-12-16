import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Finset
open scoped RealInnerProductSpace
noncomputable section

namespace Posterior.TrajectoryWindows

abbrev Flow := Fin 3 → Fin 3 → ℝ

def C (i j : Fin 3) : ℝ := if i=j then 0 else if j=i+1 then 1 else -1

def tilt (e : Flow) (s : ℝ) (i j : Fin 3) : ℝ := e i j + s * C i j

theorem cycleSkew (i j : Fin 3) : C i j = -C j i := by
  fin_cases i <;> fin_cases j <;> simp +decide [C]

theorem zeroRow (i : Fin 3) : ∑ j, C i j = 0 := by
  fin_cases i <;> simp +decide [C,Fin.sum_univ_succ]

theorem zeroCol (j : Fin 3) : ∑ i, C i j = 0 := by
  calc
    _ = ∑ i, -C j i := sum_congr rfl fun _ _ => cycleSkew _ _
    _ = _ := by rw [sum_neg_distrib,zeroRow,neg_zero]

theorem holds (e : Flow) (s : ℝ) (i : Fin 3) : tilt e s i i = e i i := by
  simp [tilt,C]

theorem invariant {e : Flow} {w : Fin 3 → ℝ} {s : ℝ}
    (hne : ∀ i j, 0 ≤ e i j)
    (hs : ∀ i j, i ≠ j → |s| ≤ e i j)
    (rev : ∀ i j, e i j = e j i)
    (hw : ∀ i, ∑ j, e i j = w i) :
    (∀ i j, 0 ≤ tilt e s i j) ∧ (∀ i, ∑ j, tilt e s i j = w i) ∧
    (∀ j, ∑ i, tilt e s i j = w j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rw [holds]
      exact hne _ _
    · have h' := abs_le.mp (hs i j h)
      simp only [tilt, C, ite_eq_right h]
      split <;> linarith [h'.1,h'.2]
  · intro i
    unfold tilt
    rw [sum_add_distrib,hw,← mul_sum,zeroRow,mul_zero,add_zero]
  · intro j
    unfold tilt
    rw [sum_add_distrib,← mul_sum,zeroCol,mul_zero,add_zero]
    exact (sum_congr rfl fun i _ => rev i j).trans (hw j)

theorem rewardLaw (e r : Flow) (s : ℝ) (sym : ∀ i j, r i j = r j i) :
    (∑ i, ∑ j, tilt e s i j * r i j) = ∑ i, ∑ j, e i j * r i j := by
  have hz : (∑ i, ∑ j, C i j * r i j) = 0 := by
    have h : (∑ i, ∑ j, C i j * r i j) = -(∑ i, ∑ j, C i j * r i j) := by
      conv_rhs => rw [sum_comm]
      simp_rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [cycleSkew i j, sym i j, neg_mul]
    linarith
  calc
    _ = (∑ i, ∑ j, e i j * r i j) + s * ∑ i, ∑ j, C i j * r i j := by
      simp_rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold tilt; ring
    _ = _ := by rw [hz,mul_zero,add_zero]

/- For a discounted variance H = I - ρ P is the positive part and A is
   ρ times the skew perturbation. Baseline and modified potential solutions
   have right hand sides m and m+d. The incoming reward has mean m-d. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem difference (H A : E →ₗ[ℝ] E)
    (sym : ∀ u v, ⟪u,H v⟫ = ⟪v,H u⟫) (skew : ∀ u, ⟪u,A u⟫ = 0)
    (m d z y : E) (hz : H z = m) (hy : H y - A y = m + d) :
    ⟪m,z⟫ - ⟪m-d,y⟫ = ⟪z-y,H (z-y)⟫ := by
  have eq := congrArg (fun x => ⟪y,x⟫) hy
  simp only [inner_sub_right,inner_add_right,skew,sub_zero] at eq
  rw [map_sub,inner_sub_left m,inner_sub_left z,inner_sub_right,inner_sub_right]
  rw [sym z y,hz,eq,real_inner_comm m z,real_inner_comm m y,real_inner_comm d y]
  ring

theorem comparison (H A : E →ₗ[ℝ] E)
    (sym : ∀ u v, ⟪u,H v⟫ = ⟪v,H u⟫) (skew : ∀ u, ⟪u,A u⟫ = 0)
    (pos : ∀ u, 0 ≤ ⟪u,H u⟫)
    (m d z y : E) (hz : H z = m) (hy : H y - A y = m + d)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (r2 : ℝ) :
    r2 + 2*ρ*⟪m-d,y⟫ ≤ r2 + 2*ρ*⟪m,z⟫ := by
  have h := difference H A sym skew m d z y hz hy
  have h' := pos (z-y)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [h,h'])
    (mul_nonneg (by norm_num) hρ)) _

end Posterior.TrajectoryWindows
