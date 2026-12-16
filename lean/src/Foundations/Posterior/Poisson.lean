import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace Posterior.PoissonBudget

/- Real algebra after the first-level projection inequality. The Poisson
   identity, the transfer from hypergraphs and the identification of the
   rare-jump experiment are separate arguments. -/
def objective (d t : ℝ) : ℝ := d*t-t^2

theorem tangent (x t : ℝ) :
    Real.exp (-(t^2))*(1+t^2-x^2) ≤ Real.exp (-(x^2)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2-x^2))
    (Real.exp_pos (-(t^2))).le
  rw [← Real.exp_add, show -(t^2)+(t^2-x^2) = -(x^2) by ring] at h
  linarith only [h]

theorem square {d x : ℝ} (h : d - 2*x = 2*x*objective d x) (t : ℝ) :
    objective d t + (1+objective d x)*(t-x)^2 =
       objective d x*(1+t^2-x^2) := by
  unfold objective at *
  linear_combination (t-x)*h

theorem optimum {d x : ℝ} (h : d - 2*x = 2*x*objective d x)
    (hp : 0 ≤ objective d x) (t : ℝ) :
    Real.exp (-(t^2))*objective d t +
    (1+objective d x)*Real.exp (-(t^2))*(t-x)^2 ≤
     Real.exp (-(x^2))*objective d x := by
  have h1 := mul_le_mul_of_nonneg_right (tangent x t) hp
  have h2 := congrArg (fun z => Real.exp (-(t^2))*z) (square h t)
  linarith only [h1,h2]

theorem stability {d x t b J : ℝ} (h : d - 2*x = 2*x*objective d x)
    (hp : 0 ≤ objective d x) (hb : 1/2 ≤ b) (hb' : b ≤ Real.exp (-(t^2)))
    (hj : 0 ≤ J) (hu : J ≤ b*objective d t) :
    J + (1+objective d x)*(t-x)^2/2 ≤ Real.exp (-(x^2))*objective d x := by
  have hn : 0 ≤ objective d t :=
    nonneg_of_mul_nonneg_right (hj.trans hu) (by linarith only [hb] : 0 < b)
  have he := mul_le_mul_of_nonneg_right hb' hn
  have ht := mul_le_mul_of_nonneg_right (hb.trans hb')
    (mul_nonneg (add_nonneg zero_le_one hp) (sq_nonneg (t-x)))
  linarith only [he,ht,hu,optimum h hp t]

theorem scalarIdentity {d x t b J V W T : ℝ}
    (h : d - 2*x = 2*x*objective d x)
    (cost : b*objective d t - J = b*T + b*t/(2*d)*(W+V)) :
    Real.exp (-(x^2))*objective d x - J =
      objective d x*(Real.exp (-(x^2))-Real.exp (-(t^2))*(1+t^2-x^2)) +
      (1+objective d x)*Real.exp (-(t^2))*(t-x)^2 +
      (Real.exp (-(t^2))-b)*objective d t + b*T + b*t/(2*d)*(W+V) := by
  have ht := congrArg (fun z => Real.exp (-(t^2))*z) (square h t)
  linarith only [ht,cost]

/- Finite weighted sums of jump locations. This checks the decomposition
   once the event identities have supplied the normalized influences g. -/
variable {ι : Type*} [Fintype ι]

def total (w f : ι → ℝ) : ℝ := ∑ i, w i*f i

theorem decompose (w y g : ι → ℝ) {d t b : ℝ}
    (hd : 0 < d) (ht : 0 < t) (h : total w (fun i => (g i)^2) = t^2) :
    b*objective d t - b*total w (fun i => y i*g i) =
      b*total w (fun i => g i*(1-g i)) +
      b*t/(2*d)*(d^2-total w (fun i => (1+y i)^2)+
        total w (fun i => (1+y i-d/t*g i)^2)) := by
  have h1 : total w (fun i => g i*(1-g i)) = total w g - t^2 := by
    rw [← h]
    unfold total
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : total w (fun i => (1+y i-d/t*g i)^2) =
     total w (fun i => (1+y i)^2) - 2*d/t*(total w g+total w (fun i => y i*g i))
       + (d/t)^2*t^2 := by
    conv_rhs => rhs; rhs; rw [← h]
    unfold total
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1,h2]
  unfold objective
  field_simp
  ring

theorem finiteUpper (w y g : ι → ℝ) {d x t b : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i)
    (hg : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (h : total w (fun i => (g i)^2) = t^2)
    (hh : b ≤ Real.exp (-(t^2))) (hb : 1/2 ≤ b)
    (budget : total w (fun i => (1+y i)^2) ≤ d^2)
    (critical : d-2*x = 2*x*objective d x) (value : 0 ≤ objective d x) :
    b*total w (fun i => y i*g i) + (1+objective d x)*(t-x)^2/2 ≤
       Real.exp (-(x^2))*objective d x := by
  have bp : 0 ≤ b := by linarith only [hb]
  have h1 : 0 ≤ total w (fun i => y i*g i) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hy i) (hg i).1)
  have h2 : 0 ≤ total w (fun i => g i*(1-g i)) :=
    sum_nonneg fun i _ => mul_nonneg (hw i)
      (mul_nonneg (hg i).1 (sub_nonneg.mpr (hg i).2))
  have h3 : 0 ≤ total w (fun i => (1+y i-d/t*g i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  apply stability critical value hb hh (mul_nonneg bp h1)
  apply sub_nonneg.mp
  rw [decompose w y g hd ht h]
  exact add_nonneg (mul_nonneg bp h2)
    (mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr budget) h3))

/- An atom of intensity x² and size y attains the upper expression. -/
theorem parameter {d y x : ℝ} (hy : 1 < y) (hx : 0 < x)
    (h : x^2 = (y-1)/(2*y)) (hd : d = (1+y)*x) :
    objective d x = x^2*y ∧ 0 < objective d x ∧ d-2*x = 2*x*objective d x ∧
    d^2 = x^2*(1+y)^2 ∧ x^2 < 1/2 := by
  have hp := zero_lt_one.trans hy
  have he : x^2*(2*y) = y-1 := (eq_div_iff (by positivity)).mp h
  have hv : objective d x = x^2*y := by unfold objective; rw [hd]; ring
  refine ⟨hv,by rw [hv]; positivity,?_,by rw [hd]; ring,?_⟩
  · rw [hv,hd]
    linear_combination -x*he
  · rw [h, div_lt_iff₀ (by positivity)]
    linarith

end Posterior.PoissonBudget
