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

namespace Posterior.PosteriorGrid

variable {α : Type*} [Fintype α]

def normalizer (p r : α → ℝ) : ℝ := ∑ i, p i * r i
def tilted (p r : α → ℝ) (i : α) : ℝ := p i * r i / normalizer p r
def tv (p q : α → ℝ) : ℝ := (∑ i, |p i - q i|)/2

theorem limits {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a b : ℝ} (hr : ∀ i, r i ∈ Set.Icc a b) :
    normalizer p r ∈ Set.Icc a b := by
  constructor
  · calc
      _ = ∑ i, p i * a := by rw [← sum_mul,hs,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).1 (hp i)
  · calc
      _ ≤ ∑ i, p i * b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (hp i)
      _ = _ := by rw [← sum_mul,hs,one_mul]

theorem boundedAbs {a b x u : ℝ} (hx : x ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) :
    (b-a)*|x-u| ≤ (b-x)*(u-a)+(x-a)*(b-u) := by
  rcases le_total x u with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hu.2)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hx.2)]

theorem discriminant {a b u d : ℝ} (hab : a < b)
    (test : b*(1-d)^2 ≤ a*(1+d)^2) :
    (b-u)*(u-a) ≤ d * u * (b-a) := by
  have ha := mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr test)
  have he : 4*(d*u*(b-a)-(b-u)*(u-a)) =
      (2*u-((1-d)*b+(1+d)*a))^2 + (b-a)*(a*(1+d)^2-b*(1-d)^2) := by ring
  linarith only [he,ha,sq_nonneg (2*u-((1-d)*b+(1+d)*a))]

theorem likelihoodUniform {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hr : ∀ i, r i ∈ Set.Icc a b)
    (test : b*(1-d)^2 ≤ a*(1+d)^2) :
    tv p (tilted p r) ≤ d := by
  let u := normalizer p r
  have hu : u ∈ Set.Icc a b := limits hp hs hr
  have hu0 := ha.trans_le hu.1
  have hm (i : α) : |p i - tilted p r i| = (p i * |r i - u|) / u := by
    have e : p i - tilted p r i = p i * (u-r i) / u := by
      change p i - p i * r i / u = _
      field_simp
    rw [e, abs_div, abs_mul, abs_sub_comm u, abs_of_nonneg (hp i),abs_of_pos hu0]
  have h : (b-a) * (∑ i, p i * |r i-u|) ≤ 2*(b-u)*(u-a) := by
    calc
      _ ≤ ∑ i, ((p i*b - p i*r i)*(u-a) + (p i*r i-p i*a)*(b-u)) := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (boundedAbs (hr i) hu) (hp i)
        linarith only [h1]
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
            sum_sub_distrib, ← sum_mul, ← sum_mul, hs]
        change (1*b-u)*(u-a)+(u-1*a)*(b-u) = _
        ring
  unfold tv
  simp_rw [hm]
  rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hu0]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [h,discriminant (u:=u) hab test]

/- Accepted mass is an exact scalar multiple of the requested law. -/
theorem acceptance {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a b : ℝ} (ha : 0 < a) (hr : ∀ i, r i ∈ Set.Icc a b) :
    (∀ i, a / r i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ i, tilted p r i * (a / r i) = (a / normalizer p r) * p i) ∧
    (∑ i, tilted p r i * (a / r i)) ≥ a / b := by
  have z := limits hp hs hr
  have hz := ha.trans_le z.1
  have hi (i : α) : 0 < r i := ha.trans_le (hr i).1
  have h1 (i : α) : tilted p r i * (a/r i) = (a/normalizer p r)*p i := by
    unfold tilted
    have h := hi i
    field_simp
  refine ⟨fun i => ⟨div_nonneg ha.le (hi i).le, (div_le_one (hi i)).mpr (hr i).1⟩, h1, ?_⟩
  simp_rw [h1]
  rw [← mul_sum, hs,mul_one]
  exact div_le_div_of_nonneg_left ha.le hz z.2

def lo : ℝ := 499999990617555580217900611619703544596633732758
def hi : ℝ := 500000009382444572944832384755410375240962146696

/- The grid checker supplies the premise for r = 10^48 times the raw
   likelihood-independent ratio. This file does not enumerate its nodes. -/
theorem grid6808 {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, r i ∈ Set.Icc lo hi) :
    tv p (tilted p r) ≤ 9382445 / 10^15 ∧
    (∑ i, tilted p r i * (lo/r i)) ≥ 99999996247 / 10^11 := by
  have h : 0 < lo := by norm_num [lo]
  constructor
  · exact likelihoodUniform hp hs h (by norm_num [lo,hi]) hr (by norm_num [lo,hi])
  · apply le_trans _ (acceptance hp hs h hr).2.2
    norm_num [lo,hi]

end Posterior.PosteriorGrid
