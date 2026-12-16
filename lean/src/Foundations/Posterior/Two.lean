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

namespace Posterior.PosteriorBatch

variable {α : Type*} [Fintype α]

def mean (q x : α → ℝ) : ℝ := ∑ i, q i * x i

def keep (s x y : ℝ) : ℝ := (1 + s * (x - y)) / 2

def output (q x : α → ℝ) (s : ℝ) (i : α) : ℝ :=
  (∑ j, q i * q j * keep s (x i) (x j)) +
  (∑ j, q j * q i * (1 - keep s (x j) (x i)))

def target (q x : α → ℝ) (d : ℝ) (i : α) : ℝ :=
  q i * (1 + d * x i) / (1 + d * mean q x)

def tv (p q : α → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

def loss (s d p : ℝ) : ℝ := p * (1-p) * |s - d / (1 + d*p)|

theorem keepValid {s x y : ℝ} (hs : |s| ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : keep s x y ∈ Set.Icc (0:ℝ) 1 := by
  have ha : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hb : |s * (x - y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hs ha (abs_nonneg _) zero_le_one).trans (by norm_num)
  unfold keep
  exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩

theorem meanValid {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : mean q x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hq i) (hx i).1, ?_⟩
  calc
    mean q x ≤ ∑ i, q i := sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hq i) (hx i).2
    _ = 1 := hn

theorem outputLaw (q x : α → ℝ) (s : ℝ) (i : α) (hn : ∑ i, q i = 1) :
    output q x s i = q i * (1 + s * (x i - mean q x)) := by
  unfold output keep mean
  rw [← sum_add_distrib]
  calc
    _ = ∑ j, ((q i * (1 + s * x i)) * q j - (q i * s) * (q j * x j)) := by
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hn]; ring

theorem outputUnit (q x : α → ℝ) (s : ℝ) (hn : ∑ i, q i = 1) :
    ∑ i, output q x s i = 1 := by
  calc
    _ = ∑ i, (q i * (1 - s * mean q x) + (q i * x i) * s) := by
      refine sum_congr rfl fun i _ => ?_
      rw [outputLaw q x s i hn]
      ring
    _ = 1 := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hn]; unfold mean; ring

theorem targetUnit {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) :
    ∑ i, target q x d i = 1 := by
  have hp := (meanValid hq hn hx).1
  unfold target
  rw [← sum_div]
  have hw : (∑ i, q i * (1 + d * x i)) = 1 + d * mean q x := by
    conv_rhs => unfold mean; rw [mul_sum]
    calc
      _ = ∑ i, (q i + d * (q i * x i)) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib, hn]
  rw [hw]
  exact div_self (by positivity)

theorem chord {x p : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    |x - p| ≤ x * (1-p) + (1-x) * p := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hp.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hp.1]

theorem meanDeviation {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, q i * |x i - mean q x| ≤ 2 * mean q x * (1 - mean q x) := by
  let p := mean q x
  have hp : p ∈ Set.Icc (0:ℝ) 1 := meanValid hq hn hx
  calc
    _ ≤ ∑ i, (q i * x i * (1-p) + (q i - q i * x i) * p) := by
      refine sum_le_sum fun i _ => ?_
      apply le_trans (mul_le_mul_of_nonneg_left (chord (hx i) hp) (hq i))
      exact le_of_eq (by ring)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, hn]
      change p * (1-p) + (1-p) * p = 2 * p * (1-p)
      ring

theorem reduceToBinary {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    tv (output q x s) (target q x d) ≤ loss s d (mean q x) := by
  have hp := (meanValid hq hn hx).1
  have hnz : 1 + d * mean q x ≠ 0 := by positivity
  have pt (i : α) : |output q x s i - target q x d i| =
      q i * |x i - mean q x| * |s - d / (1 + d * mean q x)| := by
    rw [outputLaw q x s i hn]
    unfold target
    have e : q i * (1 + s * (x i - mean q x)) - q i * (1 + d*x i)/(1+d*mean q x) =
        q i * (x i - mean q x) * (s - d/(1+d*mean q x)) := by
      field_simp
      ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (hq i)]
  unfold tv loss
  simp_rw [pt]
  rw [← sum_mul]
  have h := mul_le_mul_of_nonneg_right (meanDeviation hq hn hx) (abs_nonneg (s-d/(1+d*mean q x)))
  linarith

def gain (d : ℝ) : ℝ := 2*d/(2+d)
def priority (d : ℝ) : ℝ := d/(1+d)
def ceiling (d : ℝ) : ℝ := d^2 / (6 * Real.sqrt 3 * (2+d))
def floorRisk (d : ℝ) : ℝ := d^2 / (12 * Real.sqrt 3 * (1+d+d^2/6))
def low : ℝ := (1 - 1 / Real.sqrt 3) / 2

theorem gainValid {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 2) : |gain d| ≤ 1 := by
  have hd0 := hd.1
  unfold gain
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity : 0 < 2 + d)).mpr (by linarith [hd.2])

theorem outputNonneg {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : |s| ≤ 1) (i : α) :
    0 ≤ output q x s i := by
  refine add_nonneg (sum_nonneg fun j _ => ?_) (sum_nonneg fun j _ => ?_)
  · exact mul_nonneg (mul_nonneg (hq i) (hq j)) (keepValid hs (hx i) (hx j)).1
  · exact mul_nonneg (mul_nonneg (hq j) (hq i))
      (sub_nonneg.mpr (keepValid hs (hx j) (hx i)).2)

theorem targetNonneg {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (i : α) :
    0 ≤ target q x d i := by
  have hi := hq i
  have hi' := (hx i).1
  have hm := (meanValid hq hn hx).1
  unfold target
  positivity

theorem cubic (p : ℝ) : p * (1-p) * |2*p - 1| ≤ 1 / (6 * Real.sqrt 3) := by
  let z := |2*p-1|
  let s := Real.sqrt 3
  have h : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < s := by unfold s; positivity
  have hz : 0 ≤ z := abs_nonneg _
  have hz2 : z^2=(2*p-1)^2 := sq_abs _
  have hc : 0 ≤ (s*z-1)^2*(s*z+2) := mul_nonneg (sq_nonneg _) (by positivity)
  have hid : (s*z-1)^2*(s*z+2)=3*s*z^3-3*s*z+2 := by
    linear_combination s*z^3*h
  have hp : (6*s)*(p*(1-p)*z)=(3*s*z-3*s*z^3)/2 := by
    linear_combination 3/2*s*z*hz2
  change p * (1-p) * z ≤ 1/(6*s)
  rw [le_div_iff₀ (by positivity : 0 < 6*s), mul_comm _ (6*s)]
  linarith

theorem binaryBound {p d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) :
    loss (gain d) d p ≤ ceiling d := by
  have hp0 := hp.1
  have hp1 := hp.2
  have key : gain d - d/(1+d*p) = d^2 * (2*p-1) / ((2+d)*(1+d*p)) := by
    unfold gain
    field_simp
    ring
  unfold loss ceiling
  rw [key, abs_div, abs_mul, abs_of_nonneg (sq_nonneg d),
      abs_of_pos (by positivity : 0 < (2+d)*(1+d*p))]
  rw [← mul_div_assoc]
  have hc := cubic p
  have hd1 : 0 < Real.sqrt 3 := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 6 * Real.sqrt 3)] at hc
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (p*(1-p)*|2*p-1| * (6*Real.sqrt 3)) * (d^2*(2+d)) := by ring
    _ ≤ 1 * (d^2*(2+d)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      have hh := mul_nonneg (show 0 ≤ d^2*(2+d) by positivity) (mul_nonneg hd hp0)
      nlinarith only [hh]

theorem guarantee {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 2) :
    tv (output q x (gain d)) (target q x d) ≤ ceiling d :=
  (reduceToBinary hq hn hx hd.1 (gain d)).trans (binaryBound (meanValid hq hn hx) hd.1)

def coin (p : ℝ) (i : Bool) : ℝ := if i then p else 1-p
def bit (i : Bool) : ℝ := if i then 1 else 0

theorem coinData {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, 0 ≤ coin p i) ∧ (∑ i, coin p i = 1) ∧
    (∀ i, bit i ∈ Set.Icc (0:ℝ) 1) ∧ mean (coin p) bit = p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · simp [coin]
  · intro i
    cases i <;> simp [bit]
  · simp [mean, coin, bit]

theorem coinTV {p d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d) (s : ℝ) :
    tv (output (coin p) bit s) (target (coin p) bit d) = loss s d p := by
  obtain ⟨_, hn, _, hm⟩ := coinData hp
  have hp0 := hp.1
  have hp1 := sub_nonneg.mpr hp.2
  have eq (i : Bool) : output (coin p) bit s i - target (coin p) bit d i =
      coin p i * (bit i-p) * (s-d/(1+d*p)) := by
    rw [outputLaw _ _ _ _ hn]
    unfold target
    rw [hm]
    field_simp
    ring
  unfold tv loss
  rw [Fintype.sum_bool, eq, eq]
  simp only [coin, bit, Bool.false_eq_true, ite_false, ite_true, zero_sub, abs_mul,
    abs_neg, abs_of_nonneg hp0, abs_of_nonneg hp1]
  ring

theorem binaryAttains {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    tv (output q x s) (target q x d) ≤
      tv (output (coin (mean q x)) bit s) (target (coin (mean q x)) bit d) := by
  rw [coinTV (meanValid hq hn hx) hd]
  exact reduceToBinary hq hn hx hd s

theorem priorityFormula {d : ℝ} (hd : 0 ≤ d) :
    loss (priority d) d (1/3) = 4*d^2 / (9*(1+d)*(3+d)) := by
  have h : priority d - d / (1 + d * (1/3)) ≤ 0 := by
    unfold priority
    rw [sub_nonpos]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  unfold loss
  rw [abs_of_nonpos h]
  unfold priority
  field_simp
  ring

theorem comparison {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt 3 * tv (output q x (gain d)) (target q x d) ≤
      tv (output (coin (1/3)) bit (priority d)) (target (coin (1/3)) bit d) := by
  have hd0 := hd.1
  have hs : 0 < Real.sqrt 3 := by positivity
  have hu : d ∈ Set.Icc (0:ℝ) 2 := ⟨hd0, by linarith [hd.2]⟩
  rw [coinTV (by constructor <;> norm_num) hd0, priorityFormula hd0]
  apply le_trans (mul_le_mul_of_nonneg_left (guarantee hq hn hx hu) hs.le)
  unfold ceiling
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_nonneg (show 0 ≤ Real.sqrt 3 * d^2 by positivity)
    (mul_nonneg (sub_nonneg.mpr hd.2) (show (0:ℝ) ≤ 9*d+21 by positivity))
  linarith only [h]

/- The two endpoint experiment. A rule need not be symmetric in its two
arguments. Its probabilities of selecting high in the two mixed cases
are a and b. Neither may depend on the unknown probability p. -/
def anonymousHigh (p a b : ℝ) : ℝ := p^2 + p*(1-p)*a + (1-p)*p*b
def coinError (d a b p : ℝ) : ℝ :=
  |anonymousHigh p a b - p*(1+d)/(1+d*p)|

theorem anonymousReduction {p d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (a b : ℝ) : coinError d a b p = loss (a+b-1) d p := by
  have hp0 := hp.1
  have hp1 := sub_nonneg.mpr hp.2
  have e : anonymousHigh p a b - p*(1+d)/(1+d*p)
      = p*(1-p)*(a+b-1-d/(1+d*p)) := by
    unfold anonymousHigh
    field_simp
    ring
  unfold coinError loss
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hp0 hp1)]

theorem anyExtension {q x : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d)
    {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a+b-1| ≤ 1 ∧
    tv (output q x (a+b-1)) (target q x d) ≤ coinError d a b (mean q x) := by
  refine ⟨abs_le.mpr ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩, ?_⟩
  rw [anonymousReduction (meanValid hq hn hx) hd]
  exact reduceToBinary hq hn hx hd _

theorem lowFacts :
    low ∈ Set.Icc (0:ℝ) 1 ∧ 1-low ∈ Set.Icc (0:ℝ) 1 ∧
    low*(1-low) = 1/6 ∧ 1-2*low = 1/Real.sqrt 3 := by
  have hs : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : 1 / Real.sqrt 3 ≤ 1 :=
    (div_le_iff₀ hs).mpr (by nlinarith)
  have hv : 0 < 1 / Real.sqrt 3 := by positivity
  unfold low
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, by ring⟩
  field_simp
  nlinarith only [hs2]

theorem twoLower {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) :
    floorRisk d ≤ max (coinError d a b low) (coinError d a b (1-low)) := by
  obtain ⟨hl, hh, hv, he⟩ := lowFacts
  have hp := hl.1
  have hq := hh.1
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [anonymousReduction hl hd, anonymousReduction hh hd]
  have key : d/(1+d*low)-d/(1+d*(1-low)) = 12 * floorRisk d := by
    have e : (1+d*low)*(1+d*(1-low))=1+d+d^2/6 := by
      linear_combination d^2 * hv
    rw [div_sub_div _ _ (by positivity) (by positivity), e]
    unfold floorRisk
    have e2 : d*(1+d*(1-low))-(1+d*low)*d=d^2*(1-2*low) := by ring
    rw [e2, he]
    field_simp
  have hu := le_max_left (loss (a+b-1) d low) (loss (a+b-1) d (1-low))
  have hl' := le_max_right (loss (a+b-1) d low) (loss (a+b-1) d (1-low))
  unfold loss at hu hl' ⊢
  rw [hv, sub_sub_cancel, mul_comm (1-low) low, hv] at hu hl' ⊢
  have h1 := neg_le_abs (a+b-1-d/(1+d*low))
  have h2 := le_abs_self (a+b-1-d/(1+d*(1-low)))
  linarith only [key, hu, hl', h1, h2]

theorem ratioIdentity {d : ℝ} (hd : 0 ≤ d) :
    ceiling d = (2 * (1+d+d^2/6) / (2+d)) * floorRisk d := by
  have hs : 0 < Real.sqrt 3 := by positivity
  unfold ceiling floorRisk
  field_simp
  ring

end Posterior.PosteriorBatch
