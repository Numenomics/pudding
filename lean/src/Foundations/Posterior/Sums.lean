import Foundations.Posterior.Envelope
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace Posterior.RareCorrection

/- The response arrays in the note have a fourth-moment correction.
   All variables below are real, including their empirical fluctuations.
   x and y denote deviations of the two first moments, not raw effects. -/

theorem cubic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (x-x^3/6) ≤ 1+x+x^2/2 := by
  let y := x-x^3/6
  by_cases hn : y ≤ 0
  · have hm := Real.exp_le_one_iff.mpr hn
    change Real.exp y ≤ _
    linarith only [hm, hx, sq_nonneg x]
  have hy : 0 ≤ y := by linarith
  have hyx : y ≤ x := by
    dsimp only [y]
    linarith only [show 0 ≤ x^3 by positivity]
  have hy1 : y ≤ 1 := by
    by_cases h : x ≤ 1
    · exact hyx.trans h
    · dsimp only [y]
      nlinarith only [h, show 0 ≤ (x-3/2)^2*(x+3) by positivity]
  have h := Real.exp_bound' hy hy1 (show 0 < 4 by decide)
  rw [show 4 = 1+1+1+1 from rfl] at h
  repeat rw [Finset.sum_range_succ] at h
  norm_num [Nat.factorial] at h
  have hs : y^2+x^4/6 ≤ x^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hyx) hy
    dsimp only [y] at hh ⊢
    nlinarith only [hh]
  change Real.exp y ≤ _
  linarith only [h,hs,show y = x-x^3/6 from rfl,pow_le_pow_left₀ hy hyx 3,
    pow_le_pow_left₀ hy hyx 4, show 0 ≤ x^4 by positivity]

theorem cubic_log (x : ℝ) (hx : 0 ≤ x) :
    x-x^3/6 ≤ Real.log (1+x+x^2/2) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (cubic x hx)

theorem one_sum (f g h r : ℝ) (hr : 0 ≤ r) (hf : f - g ≤ r)
    (hh : Real.exp f ≤ h) :
    Real.exp f ≤ Real.exp g + h*r := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g-f)) (Real.exp_pos f).le
  rw [← Real.exp_add, show f+(g-f)=g by ring] at e
  nlinarith only [e,mul_le_mul_of_nonneg_left hf (Real.exp_pos f).le,
    mul_le_mul_of_nonneg_right hh hr]

theorem two_sums (f g h r : ℝ) (hr : 0 ≤ r) (hf : f - g ≤ r)
    (hh : Real.exp f ≤ h) :
    Real.exp f ≤ Real.exp g * (1+r) + h*r^2/2 := by
  have hp := Real.exp_pos g
  have he : Real.exp g * Real.exp (f-g) = Real.exp f := by
    rw [← Real.exp_add, show g+(f-g)=f by ring]
  by_cases hx : f-g ≤ 0
  · have hm := Real.exp_le_exp.mpr (show f ≤ g by linarith)
    have hpos := (Real.exp_pos f).le.trans hh
    nlinarith only [hm,mul_nonneg hp.le hr, mul_nonneg hpos (sq_nonneg r)]
  have hn : 0 ≤ f-g := by linarith
  have hu : Real.exp (f-g) ≤
      1+(f-g)+Real.exp (f-g)*(f-g)^2/2 := by
    nlinarith only [CrossedRejection.positive_remainder _ hn,
      mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hn) (sq_nonneg (f-g))]
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  rw [he] at h₁
  have hf2 := mul_le_mul hh (pow_le_pow_left₀ hn hf 2) (sq_nonneg _)
    ((Real.exp_pos _).le.trans hh)
  have he₂ := congrArg (fun z : ℝ => z * (f-g)^2) he
  beta_reduce at he₂
  linarith only [h₁,he₂,hf2,mul_le_mul_of_nonneg_left hf hp.le]

theorem squares (D x y z t : ℝ) (hD : D ≤ 3/10) :
    4*(z*(y-D*(x+y))+t*(x-D*(x+y))) ≤
      (1-2*D)/2*(2*(x+y)+(z+t)/2)^2+(2*(x-y)-(z-t)/2)^2/2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1-2*D by linarith)
    (sq_nonneg (2*(x+y)-(z+t)/2)),sq_nonneg (2*(x-y)+(z-t)/2)]

theorem drift (D a s : ℝ) (hd : 0 ≤ D) (hD : D ≤ 3/10) :
    -4*D^3*s^3*(s+a)+D^4*s^4 ≤ (4*D^3*a^2/(4-D))*s^2 := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 4-D by linarith)).mpr
  nlinarith only [show 0 ≤ D^3*s^2*((4-D)*s+2*a)^2 by positivity]

theorem square_absorb (D J K M N s v : ℝ) (hd : 0 ≤ D) (hD : D ≤ 3/10)
    (hj : M^2 ≤ J) (hk : N^2 ≤ K) :
    -6*D*(1-D)*s^2*(J+K)+6*D*s*(M-N)*v+12*D^2*s^2*M*N ≤ 3*v^2 := by
  have h1 : 2*M*N ≤ J+K := by nlinarith only [hj,hk,sq_nonneg (M-N)]
  have h2 : (M-N)^2 ≤ 2*(J+K) := by nlinarith only [hj,hk,sq_nonneg (M+N)]
  have hp : 0 ≤ J+K := by nlinarith only [hj,hk,sq_nonneg M,sq_nonneg N]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D^2*s^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ D^2*s^2 by positivity)
  have h5 : 0 ≤ D*(1-3*D)*s^2*(J+K) :=
    mul_nonneg (mul_nonneg (mul_nonneg hd (by linarith)) (sq_nonneg s)) hp
  nlinarith only [h3,h4,h5,sq_nonneg (v-D*s*(M-N))]

theorem linear_parts (D a b p q x y u v : ℝ) (hd : 0 ≤ D) :
    -6*D*(x+y)*(a+b)*(u+v)+6*D*(x+y)*(x-y)*(p-q) ≤
      6*D*|a+b| * (u^2+v^2)+6*D*(|p-q|+|a+b|)*(x^2+y^2) := by
  have h1 : (x+y)*(u+v) ≤ x^2+y^2+u^2+v^2 := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (u-v),sq_nonneg (x+y-u-v)]
  have h2 : -(x+y)*(u+v) ≤ x^2+y^2+u^2+v^2 := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (u-v),sq_nonneg (x+y+u+v)]
  have hh : -(x+y)*(a+b)*(u+v) ≤ |a+b| * (x^2+y^2+u^2+v^2) := by
    rcases le_total 0 (a+b) with ha|ha
    · rw [abs_of_nonneg ha]
      nlinarith only [mul_le_mul_of_nonneg_left h2 ha]
    · rw [abs_of_nonpos ha]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr ha)]
  nlinarith only [mul_le_mul_of_nonneg_left hh hd,
    mul_le_mul_of_nonneg_left (le_abs_self (p-q)) (mul_nonneg hd (sq_nonneg x)),
    mul_le_mul_of_nonneg_left (neg_le_abs (p-q)) (mul_nonneg hd (sq_nonneg y))]

def residual (D a b p q x y u v z t : ℝ) : ℝ :=
  4*(z*(y-D*(x+y))+t*(x-D*(x+y)))+6*u*v
  -6*D*(x+y)*(a+b)*(u+v)+6*D*(x+y)*(x-y)*(p-q)
  -6*D*(1-D)*(x+y)^2*(p+u+(q+v))+6*D*(x+y)*(a+x-(b+y))*(u-v)
  +12*D^2*(x+y)^2*(a+x)*(b+y)
  -4*D^3*(x+y)^3*((x+y)+(a+b))+D^4*(x+y)^4

def correction (D a b p q x y u v z t : ℝ) : ℝ :=
  (1-2*D)/2*(2*(x+y)+(z+t)/2)^2+(2*(x-y)-(z-t)/2)^2/2 +
  (3+6*D*|a+b|)*(u^2+v^2)+
  (6*D*(|p-q|+|a+b|)+8*D^3*(a+b)^2/(4-D))*(x^2+y^2)

theorem moment_bound (D a b p q x y u v z t : ℝ) (hd : 0 ≤ D) (hD : D ≤ 3/10)
    (hj : (a+x)^2 ≤ p+u) (hk : (b+y)^2 ≤ q+v) :
    residual D a b p q x y u v z t ≤ correction D a b p q x y u v z t := by
  have h1 := squares D x y z t hD
  have h2 := square_absorb D (p+u) (q+v) (a+x) (b+y) (x+y) (u-v) hd hD hj hk
  have h3 := linear_parts D a b p q x y u v hd
  have h4 := drift D (a+b) (x+y) hd hD
  have h5 : 0 ≤ 4*D^3*(a+b)^2/(4-D) := by
    have hm : 0 < 4-D := by linarith
    positivity
  have h6 := mul_le_mul_of_nonneg_left
    (show (x+y)^2 ≤ 2*(x^2+y^2) by nlinarith [sq_nonneg (x-y)]) h5
  unfold residual correction
  rw [show 8*D^3*(a+b)^2/(4-D)=2*(4*D^3*(a+b)^2/(4-D)) by ring]
  linarith only [h1,h2,h3,h4,h6]

/- Compute the interaction term directly from the raw product moments.
   The omitted pure fourth moments cancel exactly. -/
def part (D m n j k e f s : ℝ) : ℝ :=
  4*(e*n+f*m)+6*j*k - 4*D*s*(e+f+3*j*n+3*k*m)
    + 6*D^2*s^2*(j+k+2*m*n) - 4*D^3*s^3*(m+n)+D^4*s^4

def tangent (D a b p q e f x y u v z t : ℝ) : ℝ :=
  4*(e*b+f*a)+6*p*q + 4*(a*t+b*z+e*y+f*x)+6*(p*v+q*u)
    - 4*D*(x+y)*(e+f+3*p*b+3*q*a)

theorem identity (D a b p q e f x y u v z t : ℝ) :
    part D (a+x) (b+y) (p+u) (q+v) (e+z) (f+t) (x+y) -
      tangent D a b p q e f x y u v z t = residual D a b p q x y u v z t := by
  unfold part tangent residual
  ring

theorem quartic (D a b p q e f x y u v z t : ℝ) (hd : 0 ≤ D) (hD : D ≤ 3/10)
    (hj : (a+x)^2 ≤ p+u) (hk : (b+y)^2 ≤ q+v) :
    part D (a+x) (b+y) (p+u) (q+v) (e+z) (f+t) (x+y) ≤
    tangent D a b p q e f x y u v z t + correction D a b p q x y u v z t := by
  linarith only [identity D a b p q e f x y u v z t,
    moment_bound D a b p q x y u v z t hd hD hj hk]

variable {ι : Type*} [Fintype ι]

theorem finite_square {r b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    (∑ i, r i)^2 ≤ (∑ i, b i) * ∑ i, (r i)^2/b i := by
  let R := ∑ i, r i
  let B := ∑ i, b i
  by_cases hn : Nonempty ι
  · have hB : 0 < B := sum_pos (fun i _ => hb i) univ_nonempty
    have hc : ∀ i, 2*R*r i - (R^2/B)*b i ≤ B*(r i)^2/b i := by
      intro i
      have hi := hb i
      field_simp
      nlinarith only [sq_nonneg (B*r i-R*b i)]
    have hs := sum_le_sum (s:=univ) (fun i _ => hc i)
    simp only [sum_sub_distrib, ← mul_sum] at hs
    change 2*R*R - R^2/B*B ≤ _ at hs
    rw [div_mul_cancel₀ _ (ne_of_gt hB)] at hs
    change R^2 ≤ B * ∑ i, (r i)^2/b i
    rw [mul_sum]
    simp only [← mul_div_assoc]
    linarith only [hs]
  · have : IsEmpty ι := not_nonempty_iff.mp hn
    simp

theorem dominated (f g h : ℝ) (r b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hr : ∀ i, 0 ≤ r i) (hf : f - g ≤ ∑ i, r i)
    (hh : Real.exp f ≤ h) :
    Real.exp f ≤ Real.exp g * (1+∑ i, r i) +
      (∑ i, b i) * h / 2 * ∑ i, (r i)^2/b i := by
  have ht := two_sums f g h _ (sum_nonneg fun i _ => hr i) hf hh
  have hm := mul_le_mul_of_nonneg_left (finite_square (r:=r) hb)
    ((Real.exp_pos _).le.trans hh)
  linarith only [ht,hm]

/- A common base constant is allowed. The following two claims connect
   the sum bound, scalar exponential correction and the weighted envelope. -/

def logBase (c : ℝ) (A : ι → ℝ) : ℝ :=
  c + ∑ i, Real.log (1+A i+(A i)^2/2)

theorem log_sum (c : ℝ) (A : ι → ℝ) (ha : ∀ i, 0 ≤ A i) :
    c + (∑ i, A i) - logBase c A ≤ ∑ i, (A i)^3/6 := by
  have hh := sum_le_sum (s:=univ) (fun i _ => cubic_log (A i) (ha i))
  rw [sum_sub_distrib] at hh
  unfold logBase
  linarith only [hh]

theorem log_base_product (c : ℝ) (A : ι → ℝ) (ha : ∀ i, 0 ≤ A i) :
    Real.exp (logBase c A) = Real.exp c * ∏ i, (1+A i+(A i)^2/2) := by
  unfold logBase
  rw [Real.exp_add, Real.exp_sum]
  congr 1
  apply prod_congr rfl
  intro i _
  exact Real.exp_log (by have := ha i; positivity)

theorem quartic_to_log (D a b p q e f x y u v z t R c F w : ℝ)
    (A : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hd : 0 ≤ D) (hD : D ≤ 3/10)
    (hj : (a+x)^2 ≤ p+u) (hk : (b+y)^2 ≤ q+v) (hR : 0 ≤ R)
    (hf : F ≤ R*(w + part D (a+x) (b+y) (p+u) (q+v) (e+z) (f+t) (x+y)))
    (hs : R*(w + tangent D a b p q e f x y u v z t) = c + ∑ i, A i) :
    F - logBase c A ≤ R*correction D a b p q x y u v z t + ∑ i, (A i)^3/6 := by
  have h := mul_le_mul_of_nonneg_left (quartic D a b p q e f x y u v z t hd hD hj hk) hR
  linarith only [log_sum c A ha, hf, hs, h]

theorem acceptance_gap (target large small : ℝ) (hp : 0 < target)
    (hl : 0 < large) (hs : 0 < small) (c : ℝ) (h : c*small ≤ large) :
    c*(target/large) ≤ target/small := by
  field_simp
  exact h

/- The stronger correction has only three squares, even away from
   symmetry. Its identity uses the two separate nonnegative variances. -/
def three (D a b p q x y u v z t : ℝ) : ℝ :=
  (1-2*D)/2*(2*(x+y)+(z+t)/2)^2 +
    (2*(x-y)-((z-t)/2-3*D*(p-q)*(x+y)/2))^2/2 +
    3/2*(u+v-2*D*(a+b)*(x+y))^2

def slack (D a b p q x y u v z t : ℝ) : ℝ :=
  let s := x+y
  let m := a+x
  let n := b+y
  (1-2*D)/2*(2*s-(z+t)/2)^2 +
    (2*(x-y)+((z-t)/2-3*D*(p-q)*s/2))^2/2 +
    3*(1-2*D)/2*(u-v)^2 + 3*D*(s*(m-n)-(u-v))^2 +
    6*D*(1-D)*s^2*((p+u-m^2)+(q+v-n^2)) +
    3*D*(1-2*D)*s^2*(m+n)^2 +
    D^2*s^2*(6*(a+b+D*s/3)^2+D*(4-5*D/3)*s^2)

theorem identity_three (D a b p q x y u v z t : ℝ) :
    three D a b p q x y u v z t - residual D a b p q x y u v z t =
    slack D a b p q x y u v z t := by
  unfold three residual slack
  dsimp only
  ring

theorem quartic_three (D a b p q e f x y u v z t : ℝ) (hd : 0 ≤ D) (hD : D ≤ 1/2)
    (hj : (a+x)^2 ≤ p+u) (hk : (b+y)^2 ≤ q+v) :
    part D (a+x) (b+y) (p+u) (q+v) (e+z) (f+t) (x+y) ≤
    tangent D a b p q e f x y u v z t + three D a b p q x y u v z t := by
  have ha : 0 ≤ 1-2*D := by linarith
  have hb : 0 ≤ 1-D := by linarith
  have hc : 0 ≤ 4-5*D/3 := by linarith
  have hv := sub_nonneg.mpr hj
  have hw := sub_nonneg.mpr hk
  have hu : 0 ≤ slack D a b p q x y u v z t := by
    unfold slack
    dsimp only
    positivity
  linarith only [identity D a b p q e f x y u v z t,
    identity_three D a b p q x y u v z t,hu]

theorem sixth_minorant (v y : ℝ) :
    2*v*y^4-v^2*(y^2+y^4/2) ≤ y^6/(1+y^2/2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (y^3-v*y*(1+y^2/2))]

theorem common_shift (g : ℝ) (hg : 0 < g) :
    g/(g+4) < 2*g/(2*g+4) := by
  field_simp
  linarith

end Posterior.RareCorrection
