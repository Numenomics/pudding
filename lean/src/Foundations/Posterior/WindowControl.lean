import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
noncomputable section

namespace Posterior.WindowControl

variable {α : Type*} [Fintype α]

/- Fixed window. The matrix e is the joint probability of the two indices,
   so e i j = w i * K i j. The default Cascade coefficient is η = 1/2. -/
structure Window (α : Type*) [Fintype α] where
  w : α → ℝ
  e : α → α → ℝ
  total : ∑ i, w i = 1
  nonneg : ∀ i j, 0 ≤ e i j
  rows : ∀ i, ∑ j, e i j = w i
  rev : ∀ i j, e i j = e j i
  floor : ∀ i j, w i * w j / 2 ≤ e i j

def E (W : Window α) (F : α → α → ℝ) : ℝ := ∑ i, ∑ j, W.e i j * F i j
def D (W : Window α) (v : α → ℝ) : ℝ := E W (fun i j => (v i-v j)^2/2)
def R (g z : α → ℝ) (i j : α) : ℝ := g j-z i
def Row (W : Window α) (g z : α → ℝ) : Prop :=
  ∀ i, ∑ j, W.e i j * g j = W.w i * z i

theorem flip (W : Window α) (f : α → α → ℝ) :
    E W f = E W (fun i j => f j i) := by
  unfold E
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [W.rev i j]

theorem same (W : Window α) (f : α → ℝ) :
    E W (fun i _ => f i) = ∑ i, W.w i * f i := by
  unfold E
  simp_rw [← sum_mul, W.rows]

theorem difference (W : Window α) (f : α → ℝ) :
    E W (fun i j => f i - f j) = 0 := by
  have h := flip W (fun i _ => f i)
  unfold E at h ⊢
  simp_rw [mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr h

/- This is rowwise, valid before an equilibrium distribution is invoked. -/
theorem centered {W : Window α} {g z : α → ℝ} (hz : Row W g z) (i : α) :
    ∑ j, W.e i j * R g z i j = 0 := by
  unfold R
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul,W.rows,hz i,sub_self]

theorem orthogonal {W : Window α} {g z : α → ℝ} (hz : Row W g z) (h : α → ℝ) :
    E W (fun i j => h i * R g z i j) = 0 := by
  unfold E
  apply sum_eq_zero
  intro i _
  calc
    _ = h i * ∑ j, W.e i j * R g z i j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [centered hz, mul_zero]

/- If v = g + K g then the outgoing correlation agrees with the
   Dirichlet form applied to v, for every future test h. -/
theorem incoming {W : Window α} {g z v : α → ℝ} (hz : Row W g z)
    (solve : ∀ i, v i = g i + z i) (h : α → ℝ) :
    E W (fun i j => R g z i j * h j) =
      E W (fun i j => (v j-v i) * h j) := by
  have a := (flip W (fun i j => h j * R g z j i)).trans (orthogonal hz h)
  conv_lhs =>
    arg 2
    ext i j
    rw [show R g z i j * h j = (v j - v i)*h j + h j*R g z j i by
      rw [solve,solve]; unfold R; ring]
  unfold E at a ⊢
  simp_rw [mul_add, sum_add_distrib]
  linarith only [a]

theorem positive (W : Window α) (c : α → ℝ) :
    0 ≤ E W (fun i j => c i^2/2 + c i*c j) := by
  have diagonal := same W (fun i => c i^2)
  have diagonal' := (flip W (fun _ j => c j^2)).trans diagonal
  have id : E W (fun i j => c i^2/2+c i*c j) =
      (∑ i, ∑ j, (W.e i j - W.w i * W.w j / 2) * (c i + c j)^2 / 2) +
      (∑ i, W.w i * c i)^2/2 := by
    have d1 : (∑ i, ∑ j, W.w i * c i^2 * W.w j) = ∑ i, W.w i * c i^2 := by
      simp_rw [← mul_sum, W.total,mul_one]
    have d2 : (∑ i, ∑ j, W.w j * c j^2 * W.w i) = ∑ i, W.w i * c i^2 := by
      rw [sum_comm]; exact d1
    have d3 : (∑ i, ∑ j, W.w i * c i * (W.w j * c j)) = (∑ i, W.w i * c i)^2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul, sq]
    have a : (∑ i, ∑ j, (W.e i j - W.w i * W.w j / 2) * (c i + c j)^2/2) =
        E W (fun i j => c i^2/2+c i*c j) + E W (fun _ j => c j^2)/2 -
        (∑ i, ∑ j, W.w i*c i^2*W.w j)/4 - (∑ i, ∑ j, W.w j*c j^2*W.w i)/4 -
        (∑ i, ∑ j, W.w i*c i*(W.w j*c j))/2 := by
      unfold E
      simp_rw [sum_div, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [diagonal',d1,d2,d3] at a
    linarith only [a]
  rw [id]
  refine add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by positivity)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (W.floor i j)) (sq_nonneg _)) (by norm_num)

theorem secondMoment {W : Window α} {g z v : α → ℝ} (hz : Row W g z)
    (solve : ∀ i, v i = g i + z i) :
    E W (fun i j => (R g z i j)^2) ≤ 2 * D W v := by
  let c := fun i => g i - z i
  let a := fun i => g i + 2*z i
  have ha : 0 ≤ D W a := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (W.nonneg i j) (div_nonneg (sq_nonneg _) (by norm_num))
  have hb := positive W c
  have h1 := orthogonal hz c
  have h2 := difference W (fun i => (c i)^2/2)
  have he : 3 * D W v - (3/2) * E W (fun i j => R g z i j ^ 2)
      - D W a - E W (fun i j => c i^2/2+c i*c j) =
      -3 * E W (fun i j => c i * R g z i j) +
      E W (fun i j => c i^2/2-c j^2/2) := by
    unfold D E
    simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [solve,solve]
    unfold R c a
    ring
  linarith only [he,ha,hb,h1,h2]

/- Spectral polynomial for the constant-coefficient version. -/
def accum (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, (1-x^(i+1))

theorem accumLower (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-(1:ℝ)/2) 1) :
    (2/3) * n * (1-x) ≤ accum n x := by
  have hxn : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hpow (j : ℕ) : x^j ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hxn)
  rcases le_total 0 x with h|h
  · have hh (i : ℕ) : 1-x ≤ 1-x^(i+1) := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right (hpow i) h]
    calc
      _ ≤ n * (1-x) := by
        have h0 := mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hx.2)
        linarith only [h0]
      _ = ∑ _i ∈ range n, (1-x) := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => hh i
  · have geom : (1-x) * (∑ i ∈ range n, x^(i+1)) = x*(1-x^n) := by
      clear hpow
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih, pow_succ x n]
        ring
    have sn : (∑ i ∈ range n, x^(i+1)) ≤ 0 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<1-x by linarith)
      rw [geom,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hpow n))
    have h0 := mul_le_mul_of_nonneg_left hx.1 (show (0:ℝ) ≤ n by positivity)
    unfold accum
    rw [sum_sub_distrib]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith only [sn,h0]

/- The following theorem consumes the second moment and mixed moment
   identities of the marked path, and the reversible spectral expansion.
   S and Rsum are sums, not means. Their joint sample space is arbitrary
   finite Ω. The spectral support need not consist of distinct eigenvalues. -/
variable {Ω : Type*} [Fintype Ω]

def error (p X : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ w, p w * (X w / n - t)^2

theorem finiteMean (n : ℕ) (hn : 0 < n) (p S Rsum : Ω → ℝ) (u zvals : α → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hl : ∀ i, zvals i ∈ Set.Icc (-(1:ℝ)/2) 1)
    (h0 : ∑ w, p w * Rsum w = 0)
    (hm : ∑ w, p w * (Rsum w)^2 ≤ 2*(n:ℝ) * ∑ i, u i * (1-zvals i))
    (hc : ∑ w, p w * S w * Rsum w = ∑ i, u i * accum n (zvals i)) (t : ℝ) :
    error p (fun w => S w - Rsum w/3) n t +
      (2/(9*(n:ℝ))) * (∑ i, u i * (1-zvals i)) ≤ error p S n t := by
  have hn' : 0 < (n:ℝ) := by positivity
  have cross : (2/3) * (n:ℝ) * (∑ i, u i * (1-zvals i)) ≤ ∑ w, p w * S w * Rsum w := by
    rw [hc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = u i * ((2/3) * (n:ℝ) * (1-zvals i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (accumLower n (hl i)) (hu i)
  have id : (9*(n:ℝ)^2) * (error p S n t - error p (fun w => S w - Rsum w/3) n t) =
       6 * (∑ w, p w * S w * Rsum w) - 6*(n:ℝ)*t * (∑ w, p w * Rsum w)
       - (∑ w, p w * Rsum w^2) := by
    unfold error
    rw [← sum_sub_distrib]
    simp_rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    field_simp
    ring
  rw [h0, mul_zero] at id
  apply le_of_mul_le_mul_left _ (show 0 < 9*(n:ℝ)^2 by positivity)
  have ht : 9*(n:ℝ)^2 * (2/(9*(n:ℝ))) = 2*(n:ℝ) := by field_simp
  rw [mul_add, ← mul_assoc _ (2/(9*(n:ℝ))), ht]
  linarith only [hm,cross,id]

end Posterior.WindowControl
