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
namespace Posterior.LogDelete

/- One spare, no endpoint or normalizing constant. The selector uses
   logarithms. A common shift of all logs cancels separately in every pool.
   D is the reverse relative entropy of the proposal against the target. -/

def gap (x : ℝ) : ℝ := Real.exp x - 1 - x

theorem gapPositive (x : ℝ) : 0 ≤ gap x := by
  unfold gap
  linarith only [Real.add_one_le_exp x]

theorem smallExp {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    2-x ≤ (2+x)*Real.exp (-x) := by
  have he := Real.exp_bound' hx h1 (show 0 < 3 from by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 2-x by linarith)
  have c : 0 ≤ x^3 := by positivity
  have d : 0 ≤ x^4 := by positivity
  linarith only [h,c,d]

theorem expBack {x : ℝ} (hx : 0 ≤ x) :
    2-x ≤ (2+x)*Real.exp (-x) := by
  by_cases hx2 : x ≤ 2
  · have h := smallExp (show 0 ≤ x/2 by positivity) (show x/2 ≤ 1 by linarith)
    have h2 := pow_le_pow_left₀ (show 0 ≤ 2-x/2 by linarith) h 2
    rw [mul_pow,← Real.exp_natCast_mul] at h2
    norm_num at h2
    rw [show -(2 * (x / 2)) = -x by ring] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2+x by positivity)
    have h4 : 0 ≤ x^3 := by positivity
    apply le_of_mul_le_mul_left _ (show 0 < (2+x/2)^2 by positivity)
    linarith only [h3,h4]
  · have := Real.exp_pos (-x)
    have : 0 ≤ (2+x)*Real.exp (-x) := by positivity
    linarith

theorem highCharge {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (x : ℝ) :
    m*x-t ≤ m^2/(2*t)*gap x := by
  by_cases hx : 0 ≤ x
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) (sq_nonneg m)
    unfold gap
    linarith only [h, sq_nonneg (m*x-2*t)]
  · have ha := mul_nonpos_of_nonneg_of_nonpos hm (le_of_not_ge hx)
    have hb := mul_nonneg (show 0 ≤ m^2/(2*t) by positivity) (gapPositive x)
    linarith

theorem lowCharge {b : ℝ} (hb : 0 < b) (y : ℝ) :
    -y-b ≤ (1+1/(2*b))*gap y := by
  by_cases hy : y ≤ 0
  · let x := -y
    have hx : 0 ≤ x := neg_nonneg.mpr hy
    have h : x^2 ≤ (2+x)*gap y := by
      have h := expBack hx
      rw [show -x = y by unfold x; ring] at h
      unfold gap
      rw [show y = -x by unfold x; ring] at *
      linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*b+1 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 2*b*(2+x) by positivity)
    change 2*b*(2+x)*(x-b) ≤ _
    have eq : 2*b*(2+x)*((1+1/(2*b))*gap y) = (2*b+1)*((2+x)*gap y) := by
      field_simp
    rw [eq]
    have h3 : 0 ≤ b^2*x := by positivity
    linarith only [h2,h3,sq_nonneg (x-2*b)]
  · have := mul_nonneg (show 0 ≤ 1+1/(2*b) by positivity) (gapPositive y)
    linarith

def fee (m t x y : ℝ) : ℝ := m^2/(2*t)*gap x + (1+1/(2*(1-t)))*gap y

theorem clipCost {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (ht1 : t < 1) (x y : ℝ) :
    max 0 (1+y-m*x) ≤ 1+y-m*x + fee m t x y := by
  have hp := sub_pos.mpr ht1
  unfold fee
  apply max_le
  · linarith only [highCharge hm ht x, lowCharge hp y]
  · exact le_add_of_nonneg_right (add_nonneg
      (mul_nonneg (by positivity) (gapPositive x))
      (mul_nonneg (by positivity) (gapPositive y)))

theorem pointCost {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (ht1 : t < 1)
    (x y v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    max 0 (1+y-m*x) * v ≤
    Real.exp y*v - m*x*v + fee m t x y := by
  have hp := sub_pos.mpr ht1
  have h : 0 ≤ fee m t x y := add_nonneg
      (mul_nonneg (by positivity) (gapPositive x))
      (mul_nonneg (by positivity) (gapPositive y))
  have a := mul_le_mul_of_nonneg_right (clipCost hm ht ht1 x y) hv.1
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) hv.1
  linarith only [a,b,mul_le_of_le_one_right h hv.2]

variable {α ι : Type*}

def density [Fintype ι] (q : α → ℝ) (x : ι → α) : ℝ :=
  ∏ i, q (x i)

def logs [Fintype ι] (l : α → ℝ) (x : ι → α) : ℝ :=
  ∑ i, l (x i)

def divergence [Fintype α] (q l : α → ℝ) : ℝ := -(∑ i, q i * l i)

def law (q l : α → ℝ) (a : α) : ℝ := q a * Real.exp (l a)

def test [Fintype ι] [DecidableEq ι] [Fintype α] (q : α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ x, density q x * f x

def M (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

def N (ι : Type*) [Fintype ι] : ℝ := M ι + 1

def score [Fintype ι] (l : α → ℝ) (x : Option ι → α) (i : Option ι) : ℝ :=
  1 + logs l x - N ι*l (x i)

def norm [Fintype ι] (l : α → ℝ) (x : Option ι → α) : ℝ :=
  ∑ i, max 0 (score l x i)

def prob [Fintype ι] (l : α → ℝ) (x : Option ι → α) (i : Option ι) : ℝ :=
  max 0 (score l x i)/norm l x

theorem shift [Fintype ι] (l : α → ℝ) (x : Option ι → α) (c : ℝ) (i : Option ι) :
    prob (fun a => l a + c) x i = prob l x i := by
  have h (j : Option ι) : score (fun a => l a + c) x j = score l x j := by
    unfold score logs N M
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
    ring
  simp only [prob,norm,h]

theorem normalization [Fintype ι] (l : α → ℝ) (x : Option ι → α) :
    ∑ i, score l x i = N ι := by
  unfold score
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ,← mul_sum]
  unfold logs N M
  ring

theorem normBound [Fintype ι] (l : α → ℝ) (x : Option ι → α) : N ι ≤ norm l x := by
  rw [← normalization l x]
  exact sum_le_sum fun _ _ => le_max_right _ _

theorem valid [Fintype ι] (l : α → ℝ) (x : Option ι → α) :
    (∀ i, 0 ≤ prob l x i) ∧ (∑ i, prob l x i) = 1 := by
  have h : 0 < N ι := by unfold N M; positivity
  have h' := lt_of_lt_of_le h (normBound l x)
  refine ⟨fun i => div_nonneg (le_max_left _ _) h'.le, ?_⟩
  simp only [prob,← sum_div]
  exact div_self h'.ne'

def turn [DecidableEq ι] (i : Option ι) (x : Option ι → α) : Option ι → α :=
  fun j => x (Equiv.swap none i j)

def output [DecidableEq ι] (i : Option ι) (x : Option ι → α) : ι → α :=
  fun j => turn i x (some j)

def select [Fintype ι] [DecidableEq ι] [Fintype α] (q l : α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ x, density q x * ∑ i, prob l x i * f (output i x)

theorem exchange [Fintype ι] [DecidableEq ι] [Fintype α]
    (q l : α → ℝ) (f : (ι → α) → ℝ) (i : Option ι) :
    (∑ x, density q x * (max 0 (score l x i) * f (output i x))) =
       ∑ x : Option ι → α, density q x * (max 0 (score l x none) * f (fun j => x (some j))) := by
  let e : (Option ι → α) ≃ (Option ι → α) :=
    ⟨turn i,turn i,fun x => by funext j; simp [turn],fun x => by funext j; simp [turn]⟩
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h : density q (e x) = density q x :=
    Equiv.prod_comp (Equiv.swap none i) (fun j => q (x j))
  have hl : logs l (e x) = logs l x :=
    Equiv.sum_comp (Equiv.swap none i) (fun j => l (x j))
  have he : e x none = x i := by simp [e,turn]
  rw [h,score,score,hl,he]
  rfl

theorem pool [Fintype ι] [DecidableEq ι] [Fintype α]
    {q : α → ℝ} (hq : ∀ i, 0 ≤ q i) (l : α → ℝ) (f : (ι → α) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    select q l f ≤
      ∑ x : Option ι → α, density q x * (max 0 (score l x none) * f (fun j => x (some j))) := by
  have hn : 0 < N ι := by unfold N M; positivity
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ∑ x, density q x * ∑ i, max 0 (score l x i) * f (output i x) := by
      unfold select
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_)
        (prod_nonneg fun _ _ => hq _)
      rw [← mul_assoc,prob,mul_div_assoc']
      apply mul_le_mul_of_nonneg_right _ (hf _)
      have hm := normBound l x
      exact (div_le_iff₀ (lt_of_lt_of_le hn hm)).mpr
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (le_max_left _ _))
    _ = _ := by
      conv_lhs => simp only [mul_sum]
      rw [sum_comm]
      simp_rw [exchange q l f]
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
      rfl

theorem dq [Fintype ι] [DecidableEq ι] [Fintype α] {q : α → ℝ}
    (hu : ∑ j, q j = 1) : ∑ x : ι → α, density q x = 1 := by
  have h := Fintype.prod_sum (κ:=fun _ : ι => α) (fun (_ : ι) a => q a)
  simp only [hu,prod_const_one] at h
  exact h.symm

theorem single [Fintype ι] [DecidableEq ι] [Fintype α] {q : α → ℝ}
    (hu : ∑ j, q j = 1) (l : α → ℝ) (i : ι) :
    (∑ x : ι → α, density q x * l (x i)) = ∑ a, q a*l a := by
  let g (j : ι) (a : α) := q a * (if i = j then l a else 1)
  have hg (j : ι) : ∑ a, g j a = if i=j then (∑ a, q a*l a) else 1 := by
    by_cases h : i = j <;> simp [g,h,hu]
  calc
    _ = ∑ x : ι → α, ∏ j, g j (x j) := by
      refine sum_congr rfl fun x _ => ?_
      unfold g density
      rw [prod_mul_distrib,prod_ite_eq _ i (fun j => l (x j))]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ : ι => α) g]
      simp_rw [hg]
      simp

theorem meanLog [Fintype ι] [DecidableEq ι] [Fintype α] {q : α → ℝ}
    (hu : ∑ j, q j = 1) (l : α → ℝ) :
    (∑ x : ι → α, density q x * logs l x) = -(M ι * divergence q l) := by
  unfold logs
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [single hu l]
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold M divergence
  ring

theorem target [Fintype ι] (q l : α → ℝ) (x : ι → α) :
    density q x * Real.exp (logs l x) = density (law q l) x := by
  unfold density logs law
  rw [prod_mul_distrib, Real.exp_sum]

theorem singleGap [Fintype α] {q l : α → ℝ}
    (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1) :
    (∑ a, q a * gap (l a)) = divergence q l := by
  unfold law at ht
  unfold gap divergence
  simp_rw [mul_sub,sum_sub_distrib,mul_one,hu,ht]
  ring

theorem productGap [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1) :
    (∑ x : ι → α, density q x * gap (logs l x)) = M ι * divergence q l := by
  unfold gap
  simp_rw [mul_sub,sum_sub_distrib,mul_one,target,dq hu,dq ht,meanLog hu l]
  ring

theorem pooledForm [Fintype ι] [DecidableEq ι] [Fintype α] (q l : α → ℝ)
    (f : (ι → α) → ℝ) :
    (∑ x : Option ι → α, density q x * (max 0 (score l x none) * f (fun j => x (some j)))) =
      ∑ y : ι → α, density q y * ∑ a, q a *
        (max 0 (1+logs l y-M ι*l a) * f y) := by
  let e : (Option ι → α) ≃ α × (ι → α) :=
    Equiv.piOptionEquivProd (β:=fun _ => α)
  let F (z : α × (ι → α)) := density q z.2*(q z.1*(max 0
    (1+logs l z.2-M ι*l z.1)*f z.2))
  calc
    _ = ∑ z, F z := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have he : e x = (x none,fun j => x (some j)) := rfl
      have h : score l x none = 1+logs l (fun j => x (some j))-M ι*l (x none) := by
        unfold score logs N
        rw [Fintype.sum_option]
        ring
      rw [he,h]
      unfold F density
      rw [Fintype.prod_option]
      dsimp
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      unfold F
      simp only [mul_sum]

theorem divergenceNonneg [Fintype α] {q l : α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1) : 0 ≤ divergence q l := by
  rw [← singleGap hu ht]
  exact sum_nonneg fun i _ => mul_nonneg (hq i) (gapPositive _)

theorem oneAverage [Fintype α] {q l : α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    {m t : ℝ} (hm : 0 ≤ m) (htp : 0 < t) (ht1 : t < 1)
    (y v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∑ a, q a * (max 0 (1+y-m*l a)*v)) ≤
      Real.exp y*v + (m+m^2/(2*t))*divergence q l + (1+1/(2*(1-t)))*gap y := by
  let c := Real.exp y*v+(1+1/(2*(1-t)))*gap y
  calc
    _ ≤ ∑ a, (q a*c - m*v*(q a*l a) + m^2/(2*t)*(q a*gap (l a))) := by
      refine sum_le_sum fun a _ => ?_
      apply le_trans (mul_le_mul_of_nonneg_left (pointCost hm htp ht1 (l a) y v hv) (hq a))
      unfold fee c
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,hu,singleGap hu ht]
      have h := mul_le_of_le_one_right (mul_nonneg hm (divergenceNonneg hq hu ht)) hv.2
      unfold c divergence at *
      linarith only [h]

def upper (m t : ℝ) : ℝ := m^2/(2*t) + m*(2+1/(2*(1-t)))

theorem over [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (htp : 0 < t) (ht1 : t < 1) :
    select q l f ≤ test (law q l) f + upper (M ι) t*divergence q l := by
  have hp := pool hq l f (fun x => (hf x).1)
  rw [pooledForm] at hp
  apply le_trans hp
  let m := M ι
  have hm : 0 ≤ m := by unfold m M; positivity
  calc
    _ ≤ ∑ y : ι → α, (density (law q l) y * f y +
       (m+m^2/(2*t))*divergence q l * density q y +
       (1+1/(2*(1-t))) * (density q y * gap (logs l y))) := by
      refine sum_le_sum fun y _ => ?_
      have hy : 0 ≤ density q y := prod_nonneg fun _ _ => hq _
      apply le_trans (mul_le_mul_of_nonneg_left
        (oneAverage hq hu ht hm htp ht1 (logs l y) (f y) (hf y)) hy)
      rw [← target]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,dq hu,productGap hu ht]
      unfold upper test m
      ring

theorem complementSel [Fintype ι] [DecidableEq ι] [Fintype α] {q : α → ℝ}
    (hu : ∑ j, q j = 1) (l : α → ℝ) (f : (ι → α) → ℝ) :
    select q l (fun y => 1-f y) = 1-select q l f := by
  unfold select
  simp_rw [mul_sub,mul_one,sum_sub_distrib,(valid l _).2]
  simp only [mul_sub,mul_one,sum_sub_distrib,dq hu]

theorem complementTest [Fintype ι] [DecidableEq ι] [Fintype α] {q : α → ℝ}
    (hu : ∑ j, q j = 1) (f : (ι → α) → ℝ) :
    test q (fun y => 1-f y) = 1-test q f := by
  unfold test
  simp only [mul_sub,mul_one,sum_sub_distrib,dq hu]

/-- Joint error for every bounded test of the entire ordered output. The
    actual simulation receives shifted logs and an arbitrary iid pool.
    The coordinate type ι has the desired output size, Option ι adds a spare. -/
theorem wholeBatch [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (shiftLog : ℝ) (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (htp : 0 < t) (ht1 : t < 1) :
    |select q (fun a => l a + shiftLog) f - test (law q l) f| ≤
       upper (M ι) t * divergence q l := by
  have hs : select q (fun a => l a + shiftLog) f = select q l f := by
    simp only [select,shift]
  have hc := over hq hu ht (fun x => 1-f x)
    (fun x => ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩) htp ht1
  rw [complementSel hu,complementTest ht] at hc
  rw [hs,abs_le]
  exact ⟨by linarith only [hc], by linarith only [over hq hu ht f hf htp ht1]⟩

theorem optimize {m : ℝ} (hm : 0 < m) :
    upper m (Real.sqrt m / (1 + Real.sqrt m)) =
       m * (2 + (1 + Real.sqrt m)^2/2) := by
  have hp := Real.sqrt_pos.mpr hm
  have eq : 1 - Real.sqrt m/(1+Real.sqrt m) = 1/(1+Real.sqrt m) := by
    field_simp
    ring
  unfold upper
  rw [eq]
  generalize he : Real.sqrt m = t at *
  have ht := Real.sq_sqrt hm.le
  rw [he] at ht
  rw [← ht]
  field_simp
  ring

theorem optimizedBatch [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (mPos : 0 < M ι)
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (shiftLog : ℝ) (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |select q (fun a => l a + shiftLog) f - test (law q l) f| ≤
       M ι * (2 + (1 + Real.sqrt (M ι))^2/2) * divergence q l := by
  rw [← optimize mPos]
  have hp := Real.sqrt_pos.mpr mPos
  exact wholeBatch hq hu ht shiftLog f hf (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))

theorem noClipUpper [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {d : ℝ} (hd : M ι * d ≤ 1) (hw : ∀ i j, l i - l j ≤ d) :
    select q l f ≤ test (law q l) f + M ι * divergence q l := by
  have hp := pool hq l f (fun x => (hf x).1)
  rw [pooledForm] at hp
  have hm : 0 ≤ M ι := by unfold M; positivity
  have h (y : ι → α) (a : α) : 0 ≤ 1+logs l y-M ι*l a := by
    have h := sum_le_sum (s:=univ) (fun i _ => hw a (y i))
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
    unfold logs M at *
    linarith only [h,hd]
  apply le_trans hp
  calc
    _ ≤ ∑ y : ι → α, (density (law q l) y * f y +
       M ι * divergence q l * density q y) := by
      refine sum_le_sum fun y _ => ?_
      have hy : 0 ≤ density q y := prod_nonneg fun _ _ => hq _
      have hh :
          (∑ a, q a * (max 0 (1+logs l y-M ι*l a)*f y)) =
            (1+logs l y)*f y + M ι*divergence q l*f y := by
        simp_rw [max_eq_right (h y _)]
        unfold divergence
        calc
          _ = ∑ a, (q a*((1+logs l y)*f y)-M ι*f y*(q a*l a)) :=
            sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [sum_sub_distrib,← sum_mul,← mul_sum,hu]; ring
      rw [hh,← target]
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (logs l y)) (hf y).1
      have h2 := mul_le_of_le_one_right (mul_nonneg hm (divergenceNonneg hq hu ht)) (hf y).2
      have e := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hy
      linarith only [e]
    _ = _ := by rw [sum_add_distrib,← mul_sum,dq hu,mul_one]; rfl

theorem noClip [Fintype ι] [DecidableEq ι] [Fintype α] {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (shiftLog : ℝ) (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {d : ℝ} (hd : M ι * d ≤ 1) (hw : ∀ i j, l i - l j ≤ d) :
    |select q (fun a => l a + shiftLog) f - test (law q l) f| ≤
       M ι * divergence q l := by
  have hs : select q (fun a => l a + shiftLog) f = select q l f := by
    simp only [select,shift]
  have hc := noClipUpper hq hu ht (fun x => 1-f x)
    (fun x => ⟨sub_nonneg.mpr (hf x).2,sub_le_self _ (hf x).1⟩) hd hw
  rw [complementSel hu,complementTest ht] at hc
  rw [hs,abs_le]
  exact ⟨by linarith only [hc], by linarith only [noClipUpper hq hu ht f hf hd hw]⟩

/- Numerical upper endpoint for m=256. This assumption on the actual
   entropy needs proof. It is not inferred from the pool. -/
def budget : ℝ := 2097151 / 9002796913262592

theorem bound256 [Fintype α] {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (shiftLog : ℝ) (f : (Fin 256 → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : divergence q l ≤ budget) :
    |select q (fun a => l a + shiftLog) f - test (law q l) f| < 873635 / 10^11 := by
  have h := wholeBatch hq hu ht shiftLog f hf
    (show (0:ℝ)<16/17 by norm_num) (show (16:ℝ)/17 < 1 by norm_num)
  apply lt_of_le_of_lt h
  have u : upper (M (Fin 256)) (16/17) = 37504 := by
    norm_num [upper,M]
  rw [u]
  have v : 37504 * budget < 873635 / 10^11 := by norm_num [budget]
  exact lt_of_le_of_lt (by gcongr) v

/- Binary input: an event of proposal mass p is marked high. The ratios
   average to one. The order-statistic integral identifying the probability
   of deleting the only high item is a separate written calculation. -/
def rare : ℝ := 1/2048
def H : ℝ := 1025/1024
def L : ℝ := 2096127/2096128
def raw (i : Bool) : ℝ := if i then rare else 1-rare
def ell (i : Bool) : ℝ := Real.log (if i then H else L)

theorem lowEntropy {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    z - 1 - Real.log z ≤ (1-z)^2/(2*z) := by
  let x := -Real.log z
  have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hz.le hu)
  have he := Real.quadratic_le_exp_of_nonneg hx
  have h2 := pow_le_pow_left₀ (show 0 ≤ 1+x^2/2 by positivity)
    (show 1+x^2/2 ≤ Real.exp x - x by linarith only [he]) 2
  have h3 : 1 ≤ Real.exp x * (Real.exp x - 2*x) := by
    linarith only [h2,show 0 ≤ x^4 by positivity]
  rw [show Real.exp x = z⁻¹ by unfold x; rw [Real.exp_neg,Real.exp_log hz]] at h3
  have h4 : 1 ≤ z⁻¹ * (z⁻¹ - 2*(-Real.log z)) := h3
  field_simp at h4 ⊢
  linarith only [h4]

theorem highEntropy {z : ℝ} (hz : 1 ≤ z) :
    z - 1 - Real.log z ≤ (z-1)^2/2 := by
  have hp := lt_of_lt_of_le zero_lt_one hz
  have h := expBack (Real.log_nonneg hz)
  rw [Real.exp_neg,Real.exp_log hp,← div_eq_mul_inv,le_div_iff₀ hp] at h
  apply le_of_mul_le_mul_left _ (show 0 < z+1 by positivity)
  have h3 : 0 ≤ (z-1)^3 := pow_nonneg (sub_nonneg.mpr hz) _
  linarith only [h3,h]

theorem witness :
    (∀ i, 0 ≤ raw i) ∧ (∑ i, raw i = 1) ∧ (∑ i, law raw ell i = 1) ∧
    divergence raw ell ≤ budget := by
  have hh : 1 ≤ H := by norm_num [H]
  have hl : 0 < L := by norm_num [L]
  have hl1 : L ≤ 1 := by norm_num [L]
  have h0 := zero_lt_one.trans_le hh
  refine ⟨fun i => by cases i <;> norm_num [raw,rare], ?_, ?_, ?_⟩
  · simp [raw]
  · simp only [Fintype.sum_bool,law,ell,raw,ite_true,Bool.false_eq_true,ite_false,
      Real.exp_log hl,Real.exp_log h0]
    norm_num [H,L,rare]
  · have a := highEntropy hh
    have b := lowEntropy hl hl1
    simp only [divergence,Fintype.sum_bool,ell,raw,ite_true,Bool.false_eq_true,ite_false]
    norm_num [L,H,rare,budget] at a b ⊢
    linarith only [a,b]

theorem rangeWitness (i j : Bool) : ell i - ell j ≤ 1/256 := by
  have hh : 0 < H := by norm_num [H]
  have hl : 0 < L := by norm_num [L]
  have hm := Real.log_le_sub_one_of_pos (div_pos hh hl)
  have hs := Real.log_le_sub_one_of_pos (div_pos hl hh)
  rw [Real.log_div hh.ne' hl.ne'] at hm
  rw [Real.log_div hl.ne' hh.ne'] at hs
  cases i <;> cases j <;> norm_num [ell,L,H] at hm hs ⊢ <;> linarith

/-- Probability deficit for the 256-output priority rule. Factoring each
power as 16 × 16 keeps reduction of real powers within Lean's default depth. -/
def priorityDeficit : ℝ :=
  ((1-rare)^16)^16 * (1-rare + rare*((L/H)^16)^16 - (L^16)^16)

theorem exactDeficit : (1245609:ℝ)/10^11 < priorityDeficit := by
  norm_num [priorityDeficit,H,L,rare]

theorem sameProblem [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 256)
    (offset : ℝ) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    208 * |select raw (fun a => ell a + offset) f - test (law raw ell) f| < priorityDeficit := by
  obtain ⟨hq, hu, ht, he⟩ := witness
  have h := noClip hq hu ht offset f hf (by norm_num [M,hc] : M ι*(1/256) ≤ 1)
    rangeWitness
  norm_num [M,hc] at h
  have a : 208*256*budget < (1245609:ℝ)/10^11 := by norm_num [budget]
  linarith only [a,exactDeficit,h,he]

/- Exact collapsed priority experiment for this two-level distribution.
   The high label always clears H. A low clears independently with
   probability L/H. Conditional on clearing, all scores are identically
   distributed, so independent random order can be sampled first.
   Any high remains unless it is the sole high, is last in that order,
   and all others clear. We take none as last by exchangeability. -/
inductive Gate
  | high
  | lowPass
  | lowFail
  deriving DecidableEq, Fintype

def gprob : Gate → ℝ
  | .high => rare
  | .lowPass => (1-rare)*(L/H)
  | .lowFail => (1-rare)*(1-L/H)

def lowIndicator : Gate → ℝ
  | .high => 0
  | _ => 1

def passes : Gate → ℝ
  | .lowPass => 1
  | _ => 0

def highIndicator : Gate → ℝ
  | .high => 1
  | _ => 0

theorem gateLaw : (∀ x, 0 ≤ gprob x) ∧ (∑ x, gprob x = 1) := by
  constructor
  · intro x
    cases x <;> norm_num [gprob,H,L,rare]
  · have allg : (Finset.univ : Finset Gate) = {.high,.lowPass,.lowFail} := by decide
    rw [allg, sum_insert (by decide),sum_insert (by decide),sum_singleton]
    norm_num [gprob,H,L,rare]

def allLow [Fintype ι] (y : ι → Bool) : ℝ :=
  ∏ i, if y i then (0:ℝ) else 1

def noHigh [Fintype ι] (x : Option ι → Gate) : ℝ :=
  (∏ i, lowIndicator (x i)) + highIndicator (x none)*(∏ j, passes (x (some j)))

theorem productTest [Fintype ι] [DecidableEq ι] [Fintype α] (q : α → ℝ)
    (f : ι → α → ℝ) :
    test q (fun x => ∏ i, f i (x i)) = ∏ i, ∑ a, q a * f i a := by
  unfold test density
  rw [Fintype.prod_sum (κ:=fun _ => α) (fun i a => q a * f i a)]
  simp_rw [prod_mul_distrib]

theorem allLowProb [Fintype ι] [DecidableEq ι] :
    test (law raw ell) (allLow (ι:=ι)) = ((1-rare)*L)^Fintype.card ι := by
  unfold allLow
  rw [productTest (law raw ell) (fun (_ : ι) i => if i then (0:ℝ) else 1)]
  have hl : 0 < L := by norm_num [L]
  simp [law,raw,ell,Real.exp_log hl]

theorem noHighProb [Fintype ι] [DecidableEq ι] :
    test gprob (noHigh (ι:=ι)) =
      (1-rare)^(Fintype.card ι+1) + rare*((1-rare)*(L/H))^Fintype.card ι := by
  let F : Option ι → Gate → ℝ := fun i =>
    match i with
    | none => highIndicator
    | some _ => passes
  have he (x : Option ι → Gate) :
      noHigh x = (∏ i, lowIndicator (x i)) + ∏ i, F i (x i) := by
    conv_rhs => rhs; rw [Fintype.prod_option]
    rfl
  have allg : (Finset.univ : Finset Gate) = {.high,.lowPass,.lowFail} := by decide
  calc
    _ = test gprob (fun x : Option ι → Gate => ∏ i, lowIndicator (x i)) +
        test gprob (fun x : Option ι → Gate => ∏ i, F i (x i)) := by
      unfold test
      simp only [he,mul_add,sum_add_distrib]
    _ = _ := by
      rw [productTest gprob (fun (_ : Option ι) a => lowIndicator a),productTest gprob F]
      conv_lhs => rhs; rw [Fintype.prod_option]
      simp [F,allg,lowIndicator,passes,highIndicator,gprob,Fintype.card_option]
      rw [← mul_add, add_sub_cancel, mul_one]

theorem comparison256 [Fintype ι] [DecidableEq ι] (hc : Fintype.card ι = 256)
    (offset : ℝ) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    208 * |select raw (fun a => ell a + offset) f - test (law raw ell) f| <
    test gprob (noHigh (ι:=ι)) - test (law raw ell) (allLow (ι:=ι)) := by
  refine (sameProblem hc offset f hf).trans_eq ?_
  have identity (p h b : ℝ) (n : ℕ) :
      (1-p)^n*(1-p+p*(b/h)^n-b^n) =
        (1-p)^(n+1)+p*((1-p)*(b/h))^n-((1-p)*b)^n := by
    rw [mul_pow,mul_pow,pow_succ]
    ring
  rw [noHighProb, allLowProb, hc]
  simpa only [priorityDeficit, ← pow_mul] using identity rare H L (16 * 16)

end Posterior.LogDelete
