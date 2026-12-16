import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Posterior.Bridge

/- Ω is an entire finite marked path. For each site the key keeps its
   exterior, omitting the site and any local marks that are integrated
   out. κ may be a type of tuples of differing sizes. The underlying
   path weights need only be nonnegative and may encode any start. -/
variable {Ω κ ι : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]

structure Site (Ω κ : Type*) where
  key : Ω → κ
  f : Ω → ℝ
  r : Ω → ℝ
  valid : ∀ x, 0 ≤ r x ∧ r x ≤ 1

def E (p v : Ω → ℝ) : ℝ := ∑ x, p x * v x

def row (p : Ω → ℝ) (s : Site Ω κ) (y : κ) (x : Ω) : ℝ :=
  if s.key x = y then p x * s.r x else 0

def center (p : Ω → ℝ) (s : Site Ω κ) (y : κ) : ℝ :=
  E (row p s y) s.f / ∑ x, row p s y x

def err (p : Ω → ℝ) (s : Site Ω κ) (x : Ω) : ℝ :=
  s.f x - center p s (s.key x)

def R (p : Ω → ℝ) (s : Site Ω κ) (x : Ω) : ℝ := s.r x * err p s x

def D (p : Ω → ℝ) (s : Site Ω κ) : ℝ :=
  E p (fun x => s.r x * (err p s x)^2)

def saved (s : Site Ω κ) (v : Ω → ℝ) : Prop :=
  ∃ g : κ → ℝ, ∀ x, v x = g (s.key x)

variable {p : Ω → ℝ}

omit [Fintype κ] in
theorem centeredRow (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) (y : κ) :
    ∑ x, row p s y x * (s.f x - center p s y) = 0 := by
  have nn (x : Ω) : 0 ≤ row p s y x := by
    unfold row
    split
    · exact mul_nonneg (hp x) (s.valid x).1
    · exact le_rfl
  by_cases hz : ∑ x, row p s y x = 0
  · have z (x : Ω) : row p s y x = 0 :=
      le_antisymm ((single_le_sum (f:=row p s y) (fun u _ => nn u) (mem_univ x)).trans_eq hz)
        (nn x)
    simp [z]
  · simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    change E (row p s y) s.f - _ = _
    rw [center,mul_div_cancel₀ _ hz,sub_self]

theorem orth (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) {v : Ω → ℝ} (hv : saved s v) :
    E p (fun x => R p s x * v x) = 0 := by
  obtain ⟨g,hg⟩ := hv
  calc
    _ = ∑ y, (∑ x, row p s y x * (s.f x - center p s y)) * g y := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [row,ite_mul,R,err,hg,mul_assoc]
    _ = 0 := by simp [centeredRow hp s]

theorem meanZero (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) : E p (R p s) = 0 := by
  simpa only [mul_one] using orth hp s (v:=fun _ => 1) ⟨fun _ => 1, fun _ => rfl⟩

omit [Fintype κ] in
theorem cost (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) :
    E p (fun x => R p s x ^ 2) ≤ D p s := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
  change R p s x ^ 2 ≤ s.r x * (err p s x)^2
  rw [R,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith only [(s.valid x).1,(s.valid x).2] : s.r x ^ 2 ≤ s.r x)
    (sq_nonneg _)

omit [Fintype κ] in
theorem nonnegD (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) : 0 ≤ D p s :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (mul_nonneg (s.valid x).1 (sq_nonneg _))

theorem cross (hp : ∀ x, 0 ≤ p x) (s : Site Ω κ) (S : Ω → ℝ)
    (hs : saved s (fun x => S x - s.f x)) :
    E p (fun x => R p s x * S x) = D p s := by
  obtain ⟨g,hg⟩ := hs
  have h : saved s (fun x => S x - s.f x + center p s (s.key x)) :=
    ⟨fun y => g y + center p s y, fun x => by simp only at hg ⊢; rw [hg]⟩
  have hz := orth hp s h
  rw [← sub_eq_zero]
  unfold D E at *
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ hz
  exact sum_congr rfl fun x _ => by unfold R err; ring

/- A color is a set of sites whose distinct residuals keep one another's
   exterior. Odd or even sites of a Markov path have this property. -/
def Separate (p : Ω → ℝ) (s : ι → Site Ω κ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → saved (s i) (R p (s j))

def total (p : Ω → ℝ) (s : ι → Site Ω κ) (A : Finset ι) (x : Ω) : ℝ :=
  ∑ i ∈ A, R p (s i) x

def gain (p : Ω → ℝ) (s : ι → Site Ω κ) (A : Finset ι) : ℝ :=
  ∑ i ∈ A, D p (s i)

omit [Fintype κ] in
theorem totalCross (s : ι → Site Ω κ) (A : Finset ι) (S : Ω → ℝ) :
    E p (fun x => total p s A x * S x) =
      ∑ i ∈ A, E p (fun x => R p (s i) x * S x) := by
  unfold E total
  simp_rw [sum_mul,mul_sum]
  exact sum_comm

theorem colorCost (hp : ∀ x, 0 ≤ p x) (s : ι → Site Ω κ) (A : Finset ι)
    (ha : Separate p s A) :
    E p (fun x => total p s A x ^ 2) ≤ gain p s A := by
  simp_rw [sq,totalCross]
  refine sum_le_sum fun i hi => ?_
  have h :
      E p (fun x => R p (s i) x * total p s A x) =
        ∑ j ∈ A, E p (fun x => R p (s i) x * R p (s j) x) := by
    unfold E total
    simp_rw [mul_sum]
    exact sum_comm
  rw [h,sum_eq_single_of_mem i hi]
  · simpa only [sq] using cost hp (s i)
  · intro j hj hji
    exact orth hp (s i) (ha i hi j hj (Ne.symm hji))

theorem colorCross (hp : ∀ x, 0 ≤ p x) (s : ι → Site Ω κ) (A : Finset ι)
    (S : Ω → ℝ) (hs : ∀ i ∈ A, saved (s i) (fun x => S x - (s i).f x)) :
    E p (fun x => total p s A x * S x) = gain p s A := by
  rw [totalCross]
  exact sum_congr rfl fun i hi => cross hp _ _ (hs i hi)

theorem colorZero (hp : ∀ x, 0 ≤ p x) (s : ι → Site Ω κ) (A : Finset ι) :
    E p (total p s A) = 0 := by
  have h := totalCross (p:=p) s A (fun _ => 1)
  simp only [mul_one,meanZero hp,sum_const_zero] at h
  exact h

def report (p : Ω → ℝ) (s : ι → Site Ω κ) (A B : Finset ι) (S : Ω → ℝ)
    (x : Ω) : ℝ := S x - (total p s A x + total p s B x)/2

theorem mean (hp : ∀ x, 0 ≤ p x) (s : ι → Site Ω κ) (A B : Finset ι) (S : Ω → ℝ) :
    E p (report p s A B S) = E p S := by
  have h : E p (report p s A B S) = E p S - (E p (total p s A) + E p (total p s B))/2 := by
    unfold E report
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,colorZero hp,colorZero hp]
  ring

def risk (p S : Ω → ℝ) (b : ℝ) : ℝ := E p (fun x => (S x-b)^2)

theorem coldPath (hp : ∀ x, 0 ≤ p x) (s : ι → Site Ω κ) (A B : Finset ι)
    (S : Ω → ℝ) (b : ℝ) (ha : Separate p s A) (hb : Separate p s B)
    (hs : ∀ i, saved (s i) (fun x => S x - (s i).f x)) :
    risk p (report p s A B S) b + (gain p s A + gain p s B)/2 ≤ risk p S b := by
  have idn (u v w : ℝ) :
      u^2 - (u - (v+w)/2)^2 =
       v*u+w*u - (v^2+w^2)/2 + (v-w)^2/4 := by ring
  have hx (x : Ω) : (S x-b)^2 - (report p s A B S x-b)^2 =
      total p s A x*(S x-b)+total p s B x*(S x-b)
      -(total p s A x^2+total p s B x^2)/2+(total p s A x-total p s B x)^2/4 := by
    rw [report,sub_right_comm (S x) _ b,idn]
  have adjust (i : ι) : saved (s i) (fun x => S x-b-(s i).f x) := by
    obtain ⟨g,hg⟩ := hs i
    exact ⟨fun y => g y-b,fun x => by simp only at hg ⊢; rw [sub_right_comm,hg]⟩
  have h : risk p S b - risk p (report p s A B S) b =
      E p (fun x => total p s A x*(S x-b)) + E p (fun x => total p s B x*(S x-b))
      - (E p (fun x => total p s A x^2)+E p (fun x => total p s B x^2))/2
      + E p (fun x => (total p s A x-total p s B x)^2/4) := by
    unfold risk E
    simp only
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib,
      sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [← mul_sub,hx]; ring
  rw [colorCross hp s A (fun x => S x-b) (fun i _ => adjust i),
      colorCross hp s B (fun x => S x-b) (fun i _ => adjust i)] at h
  have pos : 0 ≤ E p (fun x => (total p s A x-total p s B x)^2/4) :=
    sum_nonneg (fun x _ => mul_nonneg (hp x) (by positivity))
  linarith only [h,pos,colorCost hp s A ha,colorCost hp s B hb]

end Posterior.Bridge
