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

/- Two whole simulations. The seed includes every input used by one copy.
   No assumption of stationarity, unbiasedness or independence through time. -/
namespace Posterior.PairedRuns

variable {α : Type*} [Fintype α]

def E (q f : α → ℝ) : ℝ := ∑ i, q i * f i

def iid (q : α → ℝ) (i j : α) : ℝ := q i * q j

def paired (q h : α → ℝ) (i j : α) : ℝ := q i * q j * (1 - h i * h j)

def Coupling (q : α → ℝ) (J : α → α → ℝ) : Prop :=
  (∀ i j, 0 ≤ J i j) ∧ (∀ i, ∑ j, J i j = q i) ∧ (∀ j, ∑ i, J i j = q j)

def mse (J : α → α → ℝ) (f : α → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * ((f i + f j)/2 - t)^2

def Safe (q : α → ℝ) (J : α → α → ℝ) : Prop :=
  Coupling q J ∧ ∀ (f : α → ℝ) (t : ℝ), mse J f t ≤ mse (iid q) f t

def joint (J : α → α → ℝ) (f g : α → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * f i * g j

theorem iidLaw {q : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1) :
    Coupling q (iid q) := by
  refine ⟨fun i j => mul_nonneg (hq i) (hq j), ?_, ?_⟩
  · intro i
    unfold iid
    rw [← mul_sum, hn, mul_one]
  · intro j
    unfold iid
    rw [← sum_mul, hn, one_mul]

theorem pairedLaw {q h : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hh : ∀ i, |h i| ≤ 1) (hz : E q h = 0) : Coupling q (paired q h) := by
  have row (i : α) : ∑ j, paired q h i j = q i := by
    calc
      _ = ∑ j, (q i * q j - (q i * h i) * (q j * h j)) := by
        exact sum_congr rfl fun j _ => by unfold paired; ring
      _ = _ := by
        unfold E at hz
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hz, hn]
        ring
  refine ⟨?_, row, ?_⟩
  · intro i j
    apply mul_nonneg (mul_nonneg (hq i) (hq j))
    apply sub_nonneg.mpr
    apply le_trans (le_abs_self (h i * h j))
    rw [abs_mul]
    exact (mul_le_mul (hh i) (hh j) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · intro j
    exact (sum_congr rfl fun i _ => show paired q h i j = paired q h j i by
      unfold paired; ring).trans (row j)

theorem productIdentity (u v : α → ℝ) :
    ∑ i, ∑ j, u i * v j = (∑ i, u i) * (∑ j, v j) := by
  simp_rw [← mul_sum]
  rw [← sum_mul]

theorem iidMoment (q f g : α → ℝ) : joint (iid q) f g = E q f * E q g := by
  unfold joint iid E
  rw [← productIdentity (fun i => q i * f i) (fun j => q j * g j)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairedMoment (q h f g : α → ℝ) :
    joint (paired q h) f g =
       E q f * E q g - E q (fun i => f i * h i) * E q (fun i => g i * h i) := by
  calc
    _ = ∑ i, ∑ j, ((q i * f i) * (q j * g j) -
             (q i * (f i * h i)) * (q j * (g j * h j))) := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold paired; ring
    _ = _ := by
      simp_rw [sum_sub_distrib]
      rw [productIdentity (fun i => q i * f i) (fun i => q i * g i),
          productIdentity (fun i => q i * (f i*h i)) (fun i => q i * (g i*h i))]
      rfl

theorem riskExpansion {q : α → ℝ} {J : α → α → ℝ} (hj : Coupling q J)
    (f : α → ℝ) (t : ℝ) :
    2 * mse J f t = E q (fun i => (f i - t)^2) + joint J (fun i => f i - t) (fun i => f i - t) := by
  let z := fun i => f i - t
  have row : (∑ i, ∑ j, J i j * (z i)^2) = E q (fun i => (f i-t)^2) := by
    simp_rw [← sum_mul, hj.2.1]
    rfl
  have col : (∑ i, ∑ j, J i j * (z j)^2) = E q (fun i => (f i-t)^2) := by
    rw [sum_comm]
    simp_rw [← sum_mul, hj.2.2]
    rfl
  have hz : 4 * mse J f t =
      (∑ i, ∑ j, J i j * (z i)^2) + (∑ i, ∑ j, J i j * (z j)^2) + 2 * joint J z z := by
    unfold mse joint
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold z; ring
  rw [row,col] at hz
  change _ = _ + joint J z z
  linarith

theorem gainIdentity {q h : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hh : ∀ i, |h i| ≤ 1) (hz : E q h = 0) (f : α → ℝ) (t : ℝ) :
    2 * (mse (iid q) f t - mse (paired q h) f t) = (E q (fun i => f i * h i))^2 := by
  have h1 := riskExpansion (iidLaw hq hn) f t
  have h2 := riskExpansion (pairedLaw hq hn hh hz) f t
  have h3 : E q (fun i => (f i - t) * h i) = E q (fun i => f i * h i) := by
    unfold E at hz ⊢
    calc
      _ = ∑ i, (q i * (f i * h i) - t * (q i * h i)) := sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hz]; ring
  rw [iidMoment] at h1
  rw [pairedMoment,h3] at h2
  linarith only [h1,h2]

theorem pairedSafe {q h : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (hh : ∀ i, |h i| ≤ 1) (hz : E q h = 0) : Safe q (paired q h) := by
  refine ⟨pairedLaw hq hn hh hz, ?_⟩
  intro f t
  linarith only [gainIdentity hq hn hh hz f t, sq_nonneg (E q (fun i => f i * h i))]

/- Challenge any coupling satisfying the same simultaneous MSE guarantee.
   It need not be symmetric or be built from one bounded feature. -/
theorem safeSquare {q : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hs : Safe q J) (f : α → ℝ) :
    joint J f f ≤ E q f ^ 2 := by
  have h1 := riskExpansion (iidLaw hq hn) f 0
  have h2 := riskExpansion hs.1 f 0
  simp only [sub_zero, iidMoment] at h1 h2
  linarith only [h1,h2,hs.2 f 0]

theorem entryBound {q : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hs : Safe q J) (a b : α) :
    |2*q a*q b-(J a b+J b a)| ≤ 2*q a*q b := by
  classical
  have hJ := hs.1.1
  apply abs_le.mpr
  refine ⟨?_, by linarith only [hJ a b, hJ b a]⟩
  have left (i j : α) : J i j ≤ q i := by
    calc
      _ ≤ ∑ t, J i t := single_le_sum (f:=J i) (fun j _ => hJ i j) (mem_univ j)
      _ = _ := hs.1.2.1 i
  have right (i j : α) : J i j ≤ q j := by
    calc
      _ ≤ ∑ t, J t j := single_le_sum (f:=fun i => J i j) (fun i _ => hJ i j) (mem_univ i)
      _ = _ := hs.1.2.2 j
  rcases (hq a).eq_or_lt with h|ha
  · rw [← h]
    linarith [left a b, right b a]
  rcases (hq b).eq_or_lt with h|hb
  · rw [← h]
    linarith [left b a, right a b]
  let f := fun i : α => (if i = a then q b else 0) + (if i = b then q a else 0)
  have he : E q f = q a * q b + q b * q a := by
    simp [E, f, mul_add, mul_ite, sum_add_distrib]
  have hj : joint J f f =
      (J a a*q b*q b + J a b*q b*q a) + (J b a*q a*q b + J b b*q a*q a) := by
    simp [joint, f, mul_add, add_mul, mul_ite, ite_mul, sum_add_distrib]
    ring
  have h := safeSquare hq hn hs f
  rw [he,hj] at h
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [h, mul_nonneg (hJ a a) (sq_nonneg (q b)), mul_nonneg (hJ b b) (sq_nonneg (q a))]

theorem riskDifference {q : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hj : Coupling q J) (f : α → ℝ) (t : ℝ) :
    2 * (mse (iid q) f t - mse J f t) = E q f^2 - joint J f f := by
  have step {M : α → α → ℝ} (hm : Coupling q M) :
      joint M (fun i => f i - t) (fun i => f i - t) = joint M f f - 2*t*(E q f) + t^2 := by
    have row : (∑ i, ∑ j, M i j * f i) = E q f := by
      simp_rw [← sum_mul,hm.2.1]
      rfl
    have col : (∑ i, ∑ j, M i j * f j) = E q f := by
      rw [sum_comm]
      simp_rw [← sum_mul,hm.2.2]
      rfl
    have mass : (∑ i, ∑ j, M i j) = 1 := by simp_rw [hm.2.1,hn]
    calc
      _ = joint M f f - t * (∑ i, ∑ j, M i j * f i)
           - t * (∑ i, ∑ j, M i j * f j) + t^2 * (∑ i, ∑ j, M i j) := by
        unfold joint
        simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [row,col,mass]; ring
  have h1 := riskExpansion (iidLaw hq hn) f t
  have h2 := riskExpansion hj f t
  rw [step (iidLaw hq hn),iidMoment] at h1
  rw [step hj] at h2
  linarith only [h1,h2]

theorem momentBound {q : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hs : Safe q J) (g : α → ℝ) :
    E q g ^ 2 - joint J g g ≤ E q (fun i => |g i|)^2 := by
  have hc : ∑ i, ∑ j, (2*q i*q j-(J i j+J j i))*g i*g j ≤
      ∑ i, ∑ j, 2 * (q i * |g i|) * (q j * |g j|) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (entryBound hq hn hs i j) (abs_nonneg _)) (abs_nonneg _))
    exact le_of_eq (by ring)
  have he : (∑ i, ∑ j, (2*q i*q j-(J i j+J j i))*g i*g j) =
      2 * (E q g ^ 2 - joint J g g) := by
    have rev : (∑ i, ∑ j, J j i*g j*g i) = joint J g g := by rw [sum_comm]; rfl
    calc
      _ = 2 * joint (iid q) g g - joint J g g - (∑ i, ∑ j, J j i*g j*g i) := by
        unfold joint iid
        simp_rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [iidMoment,rev]; ring
  have hh : (∑ i, ∑ j, 2 * (q i * |g i|) * (q j * |g j|)) =
      2 * E q (fun i => |g i|)^2 := by
    unfold E
    rw [sq, ← productIdentity (fun i => q i * |g i|) (fun i => q i * |g i|)]
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,hh] at hc
  linarith only [hc]

theorem universalCeiling {q : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hs : Safe q J) (f : α → ℝ) (t c : ℝ) :
    2 * (mse (iid q) f t - mse J f t) ≤ E q (fun i => |f i - c|)^2 := by
  have h1 := riskExpansion (iidLaw hq hn) f c
  have h2 := riskExpansion hs.1 f c
  rw [iidMoment] at h1
  have hh := momentBound hq hn hs (fun i => f i - c)
  have h3 := riskDifference hq hn hs.1 f t
  have h4 := riskDifference hq hn hs.1 f c
  linarith only [h1,h2,hh,h3,h4]

theorem medianOptimal {q h f : α → ℝ} {J : α → α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hn : ∑ i, q i = 1) (hh : ∀ i, |h i| ≤ 1) (hz : E q h = 0)
    {c : ℝ} (ha : ∀ i, (f i-c) * h i = |f i-c|) (hs : Safe q J) (t : ℝ) :
    mse (paired q h) f t ≤ mse J f t := by
  have he : E q (fun i => |f i - c|) = E q (fun i => f i * h i) := by
    unfold E at hz ⊢
    calc
      _ = ∑ i, (q i * (f i * h i) - c * (q i * h i)) := by
        refine sum_congr rfl fun i _ => ?_
        change q i * |f i - c| = _
        rw [← ha i]
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum,hz]; ring
  have h1 := universalCeiling hq hn hs f t c
  rw [he] at h1
  linarith only [h1, gainIdentity hq hn hh hz f t]

/- Implementation bridge. The involution reverses the chosen sign orbit,
   leaving all other variables, including magnitudes, fixed. -/
def orient (σ : Equiv.Perm α) (h : α → ℝ) (i j : α) : α :=
  if h i = h j then σ j else j

theorem flipCentered {q h : α → ℝ} (σ : Equiv.Perm α)
    (pres : ∀ i, q (σ i) = q i) (odd : ∀ i, h (σ i) = -h i) : E q h = 0 := by
  have hs : ∑ i, q (σ i) * h (σ i) = E q h := Equiv.sum_comp σ (fun i => q i * h i)
  simp_rw [pres, odd, mul_neg, sum_neg_distrib] at hs
  unfold E at hs ⊢
  linarith

theorem orientLaw {q h : α → ℝ} (σ : Equiv.Perm α)
    (pres : ∀ i, q (σ i) = q i) (odd : ∀ i, h (σ i) = -h i)
    (sign : ∀ i, h i = 1 ∨ h i = -1) (T : α → α → ℝ) :
    (∑ i, ∑ j, q i * q j * T i (orient σ h i j)) =
      ∑ i, ∑ j, paired q h i j * T i j := by
  refine sum_congr rfl fun i _ => ?_
  let g := fun j => if h i = h j then 0 else q i * q j * T i j
  have he : (∑ j, g (σ j)) = ∑ j, g j := Equiv.sum_comp σ g
  calc
    _ = (∑ j, g j) + (∑ j, g (σ j)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold g orient
      rw [pres,odd]
      rcases sign i with hi|hi <;> rcases sign j with hj|hj <;>
        rw [hi,hj] <;> norm_num
    _ = _ := by
      rw [he, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold g paired
      rcases sign i with hi|hi <;> rcases sign j with hj|hj <;>
        rw [hi,hj] <;> norm_num <;> ring

theorem flipRule {q h : α → ℝ} (hq : ∀ i, 0 ≤ q i) (hn : ∑ i, q i = 1)
    (σ : Equiv.Perm α) (pres : ∀ i, q (σ i) = q i)
    (odd : ∀ i, h (σ i) = -h i) (sign : ∀ i, h i = 1 ∨ h i = -1)
    (f : α → ℝ) (t : ℝ) :
    Safe q (paired q h) ∧
    2 * (mse (iid q) f t - (∑ i, ∑ j, q i * q j *
       ((f i + f (orient σ h i j))/2 - t)^2)) = (E q (fun i => f i * h i))^2 := by
  have hh (i : α) : |h i| ≤ 1 := by
    rcases sign i with a|a <;> rw [a] <;> norm_num
  have hz := flipCentered σ pres odd
  refine ⟨pairedSafe hq hn hh hz, ?_⟩
  have hv := orientLaw σ pres odd sign (fun i j => ((f i+f j)/2-t)^2)
  rw [hv]
  exact gainIdentity hq hn hh hz f t

end Posterior.PairedRuns
