import SymmetricEvent

/- Apply the sharp first projection to the centered sum of a positive-part
   log likelihood. All estimates are directly over finite product laws. -/
noncomputable section
namespace ProductEvents
open Finset
open scoped Classical
variable {k : ℕ} {α : Type*} [Fintype α] {q : α → ℝ}

def scalarMean (q h : α → ℝ) : ℝ := ∑ a, q a * h a
def shortfall (q h : α → ℝ) (x : Fin k → α) : ℝ :=
  (k:ℝ) * scalarMean q h - ∑ i, h (x i)
def low (q h : α → ℝ) (x : Fin k → α) : ℝ := if 0 < shortfall q h x then 1 else 0
def residual (q h : α → ℝ) (k : ℕ) : ℝ :=
  avg q (fun x : Fin k → α => max 0 (shortfall q h x))

theorem lowBit (q h : α → ℝ) : isBit (low (k:=k) q h) := by
  intro x
  unfold low
  split <;> simp

theorem lowSymmetric (q h : α → ℝ) : symmetric (low (k:=k) q h) := by
  intro e x
  have he : ∑ i, h ((x ∘ e) i) = ∑ i, h (x i) := Equiv.sum_comp e (fun i => h (x i))
  simp only [low,shortfall,he]

theorem testAt (q h : α → ℝ) {f : (Fin k → α) → ℝ} (hf : symmetric f) (i j : Fin k) :
    avg q (fun x => f x*h (x j)) = ∑ a, q a * conditional q f i a * h a := by
  have he := relabel q (Equiv.swap i j) (fun x => f x * h (x i))
  simp only [hf (Equiv.swap i j),Function.comp_apply,Equiv.swap_apply_left] at he
  rw [he,conditionalTest]

theorem conditionNonnegative (hq : ∀ a, 0 ≤ q a) {f : (Fin k → α) → ℝ}
    (hb : isBit f) (i : Fin k) (a : α) : 0 ≤ conditional q f i a := by
  unfold conditional
  apply div_nonneg _ (hq a)
  refine sum_nonneg (fun x _ => ?_)
  split
  · rcases hb x with h|h
    · simp [h]
    · simpa only [h,mul_one] using massNonneg hq x
  · exact le_rfl

theorem residualIdentity (q h : α → ℝ) (i : Fin k) :
    let f := low (k:=k) q h
    residual q h k = k * ∑ a, q a * (h a * (avg q f - conditional q f i a)) := by
  let f := low (k:=k) q h
  let b := ∑ a, q a * conditional q f i a * h a
  let p := avg q f
  have eq (x : Fin k → α) :
      max 0 (shortfall q h x) =
      (k * scalarMean q h) * f x - ∑ j, f x*h (x j) := by
    rw [← mul_sum]
    by_cases h0 : 0 < shortfall q h x
    · have h1 : f x = 1 := if_pos h0
      rw [h1,mul_one,one_mul,max_eq_right h0.le]
      rfl
    · have h1 : f x = 0 := if_neg h0
      rw [h1,mul_zero,zero_mul,sub_zero,max_eq_left (not_lt.mp h0)]
  have he : residual q h k = (k*scalarMean q h) * p - k*b := by
    unfold residual
    simp_rw [eq]
    rw [avgSub,avgScale,avgSum q _ (fun j x => f x*h (x j))]
    have hj (j : Fin k) : avg q (fun x => f x*h (x j)) = b :=
      testAt q h (lowSymmetric q h) i j
    simp_rw [hj]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change residual q h k = k * ∑ a, q a * (h a * (p - conditional q f i a))
  have hs : (∑ a, q a * (h a * (p - conditional q f i a))) =
      p*scalarMean q h - b := by
    unfold scalarMean b
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs,he]
  ring

theorem weightedCS (hq : ∀ a, 0 ≤ q a) (l u : α → ℝ) :
    (∑ a, q a * (l a*u a))^2 ≤ m2 q l * m2 q u := by
  have he (a) : (Real.sqrt (q a)*l a)*(Real.sqrt (q a)*u a) = q a * (l a*u a) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hq a)]
  have hs (g : α → ℝ) (a) : (Real.sqrt (q a)*g a)^2 = q a * (g a)^2 := by
    rw [mul_pow,Real.sq_sqrt (hq a)]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (q i)*l i)
    (fun i => Real.sqrt (q i)*u i)
  simpa only [he,hs] using hb

def information (q l : α → ℝ) : ℝ := -scalarMean q l
def hinge (v : ℝ) (l : α → ℝ) (a : α) : ℝ := max 0 (l a-v)

theorem logMoment {l : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hn : ∑ a, q a * Real.exp (l a) = 1) :
    m2 q (hinge 0 l) ≤ 2*information q l := by
  have he : ∑ a, q a * (2*(Real.exp (l a)-1-l a)) = 2*information q l := by
    calc
      _ = ∑ a, (2*(q a*Real.exp (l a)) - 2*q a - 2*(q a*l a)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,hu,hn]
        unfold information scalarMean
        ring
  rw [← he]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hq a)
  unfold hinge
  rw [sub_zero]
  rcases le_total 0 (l a) with h|h
  · rw [max_eq_right h]
    linarith only [Real.quadratic_le_exp_of_nonneg h]
  · rw [max_eq_left h]
    linarith only [Real.add_one_le_exp (l a)]

theorem envelopeParam (hk : 1 ≤ k) {b B : ℝ} (hb : 1/2 ≤ b) (hB : 0 ≤ B)
    (hu : B ≤ b^2 * (b^((-1:ℝ)/k)-1)) :
    let η := k*B/b^2
    η ∈ Set.Icc (0:ℝ) 1 ∧ b*(1+η/k)^k ≤ 1 := by
  let η := k*B/b^2
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hb' : (0:ℝ) < b := by linarith
  have hp : 0 ≤ η := by unfold η; positivity
  have ht : 1+η/k ≤ b^((-1:ℝ)/k) := by
    have hr : η/k = B/b^2 := by unfold η; field_simp
    rw [hr]
    have hx := (div_le_iff₀ (show 0 < b^2 by positivity)).mpr
      (show B ≤ (b^((-1:ℝ)/k)-1)*b^2 by rwa [mul_comm _ (b^2)])
    linarith only [hx]
  have hw : (1+η/k)^k ≤ b⁻¹ := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+η/k by positivity) ht k
    rw [← Real.rpow_mul_natCast hb'.le,div_mul_cancel₀ _ hk'.ne',Real.rpow_neg_one] at hh
    exact hh
  have hz : b*(1+η/k)^k ≤ 1 :=
    (mul_le_mul_of_nonneg_left hw hb'.le).trans (mul_inv_cancel₀ hb'.ne').le
  have hn := one_add_mul_le_pow (show (-2:ℝ) ≤ η/k from
      le_trans (b:=(0:ℝ)) (by norm_num) (by positivity)) k
  rw [mul_div_cancel₀ _ hk'.ne'] at hn
  have hx := (mul_le_mul hb hn (by linarith only [hp]) hb'.le).trans hz
  exact ⟨⟨hp,by change η ≤ 1; linarith only [hx]⟩,hz⟩

theorem scalarResidual (hk : 1 ≤ k) {b v D B J R : ℝ} (hb : 1/2 ≤ b)
    (hB : 0 ≤ B) (hB' : B ≤ b^2 * (b^((-1:ℝ)/k)-1)) (hJ : 0 ≤ J)
    (hr : R^2 ≤ 2*D*B) (ht : b*J+v*k*B ≤ k*b*R) :
    ∃ η ∈ Set.Icc (0:ℝ) 1,
      J ≤ (Real.sqrt (2*k*D*η)-v*η)/(1+η/k)^k := by
  let η := k*B/b^2
  obtain ⟨hi,he⟩ := envelopeParam hk hb hB hB'
  refine ⟨η,hi,?_⟩
  have hp : 0 ≤ η := hi.1
  have hb' : 0 < b := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hc : (k*R/b)^2 ≤ 2*k*D*η := by
    rw [div_pow,mul_pow]
    unfold η
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (k:ℝ))])
      (sq_nonneg _)
  have hy : J/b + v*η ≤ k*R/b := by
    apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    rw [mul_add,mul_left_comm _ v,show b^2*η=k*B by unfold η; field_simp]
    have hu (w : ℝ) : b^2*(w/b)=b*w := by field_simp
    rw [hu,hu]
    linarith only [ht]
  have h1 := hy.trans (Real.le_sqrt_of_sq_le hc)
  rw [le_div_iff₀ (by positivity)]
  have he' : b*(1+η/k)^k ≤ 1 := he
  refine le_trans ?_ (le_sub_iff_add_le.mpr h1)
  exact (le_div_iff₀ hb').mpr (by linarith only [mul_le_mul_of_nonneg_left he' hJ])

def gain (v : ℝ) (l : α → ℝ) (p : ℝ) (g : α → ℝ) (a : α) : ℝ :=
  if v < l a then max 0 (p-g a) else 0

theorem gainCost {v b p x g : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) (hp : p ≤ b) (hg : 0 ≤ g) :
    let u := if v < x then max 0 (p-g) else 0
    b * (max 0 (x-v) * (p-g)) + v * u^2 ≤ b * (max 0 (x-0) * u) := by
  dsimp only
  by_cases hx : v < x
  · rw [if_pos hx,max_eq_right (sub_nonneg.mpr hx.le),max_eq_right (by linarith : 0 ≤ x-0)]
    rcases le_total 0 (p-g) with h|h
    · rw [max_eq_right h]
      linarith only [mul_nonneg hv (mul_nonneg h (show 0 ≤ b-(p-g) by linarith))]
    · rw [max_eq_left h]
      have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) h
      linarith only [mul_nonpos_of_nonneg_of_nonpos hb h']
  · rw [if_neg hx,max_eq_left (sub_nonpos.mpr (not_lt.mp hx))]
    simp

theorem residualCertificate (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    {l : α → ℝ} (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hn : ∑ a, q a * Real.exp (l a) = 1) {v : ℝ} (hv : 0 ≤ v) :
    ∃ η ∈ Set.Icc (0:ℝ) 1, residual q (hinge v l) k ≤
      (Real.sqrt (2*k*information q l*η)-v*η)/(1+η/k)^k := by
  let i : Fin k := ⟨0,hk⟩
  let h := hinge v l
  let f := low (k:=k) q h
  let p := avg q f
  let b := max p (1-p)
  let g := conditional q f i
  let u := gain v l p g
  let B := m2 q u
  let R := ∑ a, q a * (hinge 0 l a * u a)
  have hbit : isBit f := lowBit q h
  have hsym : symmetric f := lowSymmetric q h
  have hb : 1/2 ≤ b := by
    unfold b
    linarith only [le_max_left p (1-p),le_max_right p (1-p)]
  have hB : 0 ≤ B := sum_nonneg fun a _ => mul_nonneg (hq a) (sq_nonneg _)
  have hp : B ≤ projectionVariance q f i := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hq a)
    change u a ^ 2 ≤ (g a - p)^2
    unfold u gain
    split
    · rcases le_total 0 (p-g a) with hh|hh
      · rw [max_eq_right hh]
        exact le_of_eq (by ring)
      · rw [max_eq_left hh,zero_pow (by decide : 2≠0)]
        exact sq_nonneg _
    · rw [zero_pow (by decide : 2≠0)]
      exact sq_nonneg _
  have hx : B ≤ b^2 * (b^((-1:ℝ)/k)-1) :=
    hp.trans (conditionalVarianceSharp hex hk hq hu hbit hsym i)
  have hr : R^2 ≤ 2*information q l*B :=
    (weightedCS hq (hinge 0 l) u).trans
      (mul_le_mul_of_nonneg_right (logMoment hq hu hn) hB)
  have hJ : 0 ≤ residual q h k :=
    sum_nonneg fun x _ => mul_nonneg (massNonneg hq x) (le_max_left _ _)
  refine scalarResidual hk hb hB hx hJ hr ?_
  have h1 (a : α) : q a * (b*(h a*(p-g a))+v*(u a)^2) ≤
      q a * (b*(hinge 0 l a * u a)) :=
    mul_le_mul_of_nonneg_left (gainCost hv (show 0 ≤ b by linarith)
      (le_max_left p (1-p)) (conditionNonnegative hq hbit i a)) (hq a)
  have h2 := sum_le_sum (s:=univ) (fun a _ => h1 a)
  simp_rw [mul_add,mul_left_comm (q _) b,mul_left_comm (q _) v] at h2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)
  have hj : residual q h k = k * ∑ a, q a * (h a * (p-g a)) := residualIdentity q h i
  change b*residual q h k + v*k*B ≤ k*b*R
  rw [hj]
  unfold B R m2
  linarith only [h3]

end ProductEvents
