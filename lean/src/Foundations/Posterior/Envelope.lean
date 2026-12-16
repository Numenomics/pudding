import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace Posterior.CrossedRejection

/- First-order pointwise sandwich for the exponential of a correction.
   The variables are log densities relative to the same reference.
   No bounded-support hypothesis on these real variables is needed. -/

theorem below_tangent_cap (x : ℝ) (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x^2/2 := by
  have he := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hx)
  have hc : 0 ≤ 1 + x + x^2/2 := by nlinarith [sq_nonneg (x+1)]
  have he' := mul_le_mul_of_nonneg_left he hc
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-x)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]
  nlinarith [sq_nonneg (x^2)]

theorem positive_half (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x * (1 - x/2) ≤ 1 + x/2 := by
  have h := Real.exp_bound' hx h1 (show 0 < 3 by decide)
  rw [show 3 = 1 + 1 + 1 from rfl] at h
  repeat rw [Finset.sum_range_succ] at h
  norm_num [Nat.factorial] at h
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-x/2 by linarith)
  nlinarith only [hh, show 0 ≤ x^3 by positivity, show 0 ≤ x^4 by positivity]

theorem positive_side (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x * (1 - x/2) ≤ 1 + x/2 := by
  by_cases h : x ≤ 2
  · have hh := positive_half (x/2) (by linarith) (by linarith)
    have hsq := pow_le_pow_left₀
      (show 0 ≤ Real.exp (x/2) * (1-x/2/2) by
        exact mul_nonneg (Real.exp_pos _).le (by linarith)) hh 2
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show x/2+x/2=x by ring] at hsq
    apply (mul_le_mul_iff_left₀ (show 0 < (1-x/2/2)^2 by
      exact sq_pos_of_pos (by linarith))).mp
    have hh2 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1-x/2 by linarith)
    nlinarith only [hh2, show 0 ≤ x^3 by positivity]
  · have hl := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le
      (show 1-x/2 ≤ 0 by linarith)
    linarith

theorem positive_remainder (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x ≤ (1+x/2)^2 + Real.exp x * x^2/4 := by
  have h := mul_le_mul_of_nonneg_right (positive_side x hx)
    (show 0 ≤ 1+x/2 by linarith)
  nlinarith only [h]

def upper (ν u h : ℝ) : ℝ :=
  Real.exp ν * ((1+(u-ν)/2)^2 + h*(u-ν)^2/4)

def lower (ν v : ℝ) : ℝ :=
  Real.exp ν * (1+(v-ν))

theorem global_upper {ν u f h : ℝ} (hν : 0 ≤ ν) (hu : f ≤ u)
    (hh : 1 ≤ h) (he : Real.exp f ≤ h) :
    Real.exp f ≤ upper ν u h := by
  unfold upper
  have heq : Real.exp f = Real.exp ν * Real.exp (f-ν) := by
    rw [← Real.exp_add, show ν+(f-ν)=f by ring]
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases hn : u ≤ ν
  · have h1 := below_tangent_cap (u-ν) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (u-ν))
    have h4 : Real.exp (f-ν) ≤ Real.exp (u-ν) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith only [h1,h2,h4]
  by_cases hf : f ≤ ν
  · have h0 : Real.exp (f-ν) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (u-ν))
    nlinarith
  · have h0 : Real.exp (f-ν) ≤ h :=
      (Real.exp_le_exp.mpr (show f-ν ≤ f by linarith)).trans he
    have h1 := positive_remainder (f-ν) (by linarith)
    have h2 : (1+(f-ν)/2)^2 ≤ (1+(u-ν)/2)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (f-ν)^2 ≤ (u-ν)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := mul_le_mul h0 h3 (sq_nonneg (f-ν)) (by linarith)
    linarith only [h1,h2,h4]

theorem global_lower {ν v f : ℝ} (hv : v ≤ f) : lower ν v ≤ Real.exp f := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-ν))
    (Real.exp_pos ν).le
  rw [← Real.exp_add, show ν+(v-ν)=v by ring] at h
  unfold lower
  rw [add_comm 1]
  exact h.trans (Real.exp_le_exp.mpr hv)

/- A fourth moment comparison for independent finite laws.  A and B here
   are centered variables. Their uncentered means are l/r + u/r and l/r - u/r
   where r is the positive square root of two. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def moment (w x : ι → ℝ) (d : ℕ) := ∑ i, w i * x i ^ d

theorem second_nonneg {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ moment w x 2 :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem regression_bound {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (c : ℝ) :
    3*(moment w x 2)^2 - moment w x 2 * c^2/12 ≤
    3*moment w x 4 + c*moment w x 3 := by
  let p := moment w x 2
  have hn : 0 ≤ ∑ i, 3 * w i * (x i^2 - p + c*x i/6)^2 :=
    sum_nonneg fun i _ => mul_nonneg (by have := hw i; positivity) (sq_nonneg _)
  have he : (∑ i, 3 * w i * (x i^2 - p + c*x i/6)^2) =
      3 * moment w x 4 + c * moment w x 3 + (c^2/12-6*p) * moment w x 2 -
      c*p * (∑ i, w i * x i) + 3*p^2 * (∑ i, w i) := by
    unfold moment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he, hx, hs] at hn
  dsimp only [p] at hn
  linarith

theorem shift_fourth {w x : ι → ℝ} (hs : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (a : ℝ) :
    ∑ i, w i * (x i + a)^4 =
    moment w x 4 + 4*a*moment w x 3 + 6*a^2*moment w x 2 + a^4 := by
  calc
    _ = moment w x 4 + 4*a*moment w x 3 + 6*a^2*moment w x 2 +
        4*a^3*(∑ i, w i * x i) + a^4*(∑ i, w i) := by
      unfold moment
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hx, hs]; ring

theorem independent_fourth {w x : ι → ℝ} {v y : κ → ℝ}
    (hs : ∑ i, w i = 1) (hx : ∑ i, w i * x i = 0)
    (ht : ∑ a, v a = 1) (hy : ∑ a, v a * y a = 0) (l : ℝ) :
    ∑ i, w i * (∑ a, v a * (y a + (x i + l))^4) =
    moment w x 4 + moment v y 4 + 4*l*(moment w x 3+moment v y 3) +
    6*l^2*(moment w x 2 + moment v y 2) + 6*moment w x 2*moment v y 2 + l^4 := by
  simp_rw [shift_fourth ht hy]
  calc
    _ = (∑ i, w i*(x i+l)^4) +
        (moment v y 4 + 4*l*moment v y 3 + 6*l^2*moment v y 2)*(∑ i, w i) +
        (4*moment v y 3 + 12*l*moment v y 2)*(∑ i, w i*x i) +
        6*moment v y 2*moment w x 2 := by
      rw [show moment w x 2 = ∑ i, w i*x i^2 from rfl, mul_sum, mul_sum, mul_sum]
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hs, hx, shift_fourth hs hx]; ring

theorem residual_nonneg (r l u p q : ℝ)
    (hr : 0 < r) (hr2 : r^2=2) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ 3*(p-q)^2 + ((16*r-18)/3*l^2 + 4/3*u^2)*(p+q)
      + (8+16*r)/3*l*u*(p-q) + l^4 + 12*l^2*u^2 + 2*u^4 := by
  have ha : 0 ≤ (16*r-18)/3 := by nlinarith
  have hb : (8+16*r)/3 ≤ 12 := by nlinarith
  have hc : 0 ≤ (8+16*r)/3 := by linarith
  have hd : 0 ≤ ((16*r-18)/3*l^2 + 4/3*u^2)*(p+q) := by positivity
  have he : 0 ≤ 3*(p-q)^2 + (8+16*r)/3*l*u*(p-q) + 12*l^2*u^2 := by
    rcases le_total 0 (l*u*(p-q)) with ht | ht
    · nlinarith only [sq_nonneg (p-q), mul_nonneg hc ht, sq_nonneg (l*u)]
    · nlinarith only [sq_nonneg (p-q+2*l*u),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) ht]
  linarith only [he,hd, show 0 ≤ l^4 by positivity, show 0 ≤ u^4 by positivity]

theorem fourth_core (r l u p q : ℝ)
    (hr : 0 < r) (hr2 : r^2=2) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let a := r*(l+u)/2
    let b := r*(l-u)/2
    0 ≤ 3*p^2 - p*(16*a-4*l)^2/12 + 3*q^2 - q*(16*b-4*l)^2/12 +
      24*(a^2*p+b^2*q) - 6*l^2*(p+q) - 6*p*q + 4*(a^4+b^4)-l^4 := by
  dsimp only
  apply le_trans (residual_nonneg r l u p q hr hr2 hp hq)
  apply le_of_eq
  have h4 : r^4=4 := by rw [show (4:ℕ)=2*2 by decide, pow_mul,hr2]; norm_num
  ring_nf
  rw [h4,hr2]
  ring

theorem independent_bound {w x : ι → ℝ} {v y : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∑ i, w i*x i = 0)
    (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) (hy : ∑ i, v i*y i = 0)
    (r l u : ℝ) (hr : 0 < r) (hr2 : r^2=2) :
    (∑ i, w i * (∑ a, v a * (y a + (x i + l))^4)) ≤
      4*((∑ i, w i*(x i+r*(l+u)/2)^4) + (∑ i, v i*(y i+r*(l-u)/2)^4)) := by
  rw [independent_fourth hs hx ht hy, shift_fourth hs hx, shift_fourth ht hy]
  have h := fourth_core r l u (moment w x 2) (moment v y 2) hr hr2
    (second_nonneg hw) (second_nonneg hv)
  have hl := regression_bound hw hs hx (16*(r*(l+u)/2)-4*l)
  have hu := regression_bound hv ht hy (16*(r*(l-u)/2)-4*l)
  dsimp only at h
  linarith only [h,hl,hu]

/- Finite-reference mass and the probability of the last comparison.
   U and V are the supplied upper and lower bounds on the log tilt F.
   H is any integrable majorant of both 1 and exp(F). -/
def boundWidth (ν u v h : ℝ) : ℝ :=
  u - v + (1+h)*(u-ν)^2/4

theorem point_width (ν u v h : ℝ) :
    upper ν u h - lower ν v = Real.exp ν * boundWidth ν u v h := by
  unfold upper lower boundWidth
  ring

theorem mass_ceiling {w f u v h : ι → ℝ} {ν : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hν : 0 ≤ ν)
    (hu : ∀ i, f i ≤ u i) (hv : ∀ i, v i ≤ f i)
    (hh : ∀ i, 1 ≤ h i) (he : ∀ i, Real.exp (f i) ≤ h i) :
    let Z := ∑ i, w i * Real.exp (f i)
    let M := ∑ i, w i * upper ν (u i) (h i)
    let A := ∑ i, w i * max (lower ν (v i)) 0
    A ≤ Z ∧ Z ≤ M ∧ M - A ≤
        Real.exp ν * ∑ i, w i * boundWidth ν (u i) (v i) (h i) := by
  dsimp only
  constructor
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (max_le (global_lower (hv i)) (Real.exp_pos _).le) (hw i)
  constructor
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (global_upper hν (hu i) (hh i) (he i)) (hw i)
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub, mul_left_comm (Real.exp ν), ← point_width]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_max_left _ _) _) (hw i)

theorem conditional_law {w f u h : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν) (hu : ∀ i, f i ≤ u i) (hh : ∀ i, 1 ≤ h i)
    (he : ∀ i, Real.exp (f i) ≤ h i)
    (hz : 0 < ∑ i, w i * Real.exp (f i))
    (hm : 0 < ∑ i, w i * upper ν (u i) (h i)) (i : ι) :
    let Z := ∑ j, w j * Real.exp (f j)
    let M := ∑ j, w j * upper ν (u j) (h j)
    let m := upper ν (u i) (h i)
    0 < Real.exp (f i)/m ∧ Real.exp (f i)/m ≤ 1 ∧
      (w i*m/M) * (Real.exp (f i)/m) / (Z/M) = w i*Real.exp (f i)/Z := by
  have hp := global_upper hν (hu i) (hh i) (he i)
  have hc := (Real.exp_pos _).trans_le hp
  dsimp only
  exact ⟨div_pos (Real.exp_pos _) hc, (div_le_one hc).mpr hp, by field_simp⟩

theorem finite_certificate {lo hi z : ℝ} (hl : (999351099539:ℝ)/10^12 ≤ lo)
    (hh : hi ≤ (1004885091296:ℝ)/10^12) (hz : lo ≤ z) (hu : z ≤ hi) :
    (99449291:ℝ)/10^8 < z / hi ∧ 1 - lo/hi < (550709:ℝ)/10^8 := by
  have hp : 0 < hi := by linarith
  have hb : (99449291:ℝ)/10^8 < lo / hi := by
    rw [lt_div_iff₀ hp]
    linarith
  have h := div_le_div_of_nonneg_right hz hp.le
  constructor <;> linarith

end Posterior.CrossedRejection
