import EventWitness
import EventResidual

/- Stop-loss comparison for IID sums on arbitrary finite alphabets.
   A two-symbol law suffices at each threshold. The law may depend on the
   threshold. No common maximizer of all loss functions is assumed. -/
noncomputable section
namespace ProductEvents
open Finset
open scoped Classical
variable {k : ℕ} {α : Type*} [Fintype α] {q h : α → ℝ} {f : (Fin k → α) → ℝ}

def total (h : α → ℝ) (x : Fin k → α) : ℝ := ∑ i, h (x i)
def call (q h : α → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  avg q (fun x : Fin k → α => max 0 (total h x-t))
def exercise (h : α → ℝ) (t : ℝ) (x : Fin k → α) : ℝ :=
  if t < total h x then 1 else 0
def feasible (q h : α → ℝ) (k : ℕ) : Prop :=
  (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ scalarMean q h = 0 ∧ (k:ℝ)*m2 q h ≤ 1

omit [Fintype α] in
theorem exerciseBit (h : α → ℝ) (t : ℝ) : isBit (exercise (k:=k) h t) := by
  intro x
  unfold exercise
  split <;> simp

omit [Fintype α] in
theorem exerciseSym (h : α → ℝ) (t : ℝ) : symmetric (exercise (k:=k) h t) := by
  intro e x
  have he : total h (x ∘ e) = total h x := Equiv.sum_comp e (fun i => h (x i))
  simp only [exercise,he]

theorem totalMean (hu : ∑ a, q a = 1) (h : α → ℝ) :
    avg q (total (k:=k) h) = k * scalarMean q h := by
  unfold total
  rw [avgSum q _ (fun i x => h (x i))]
  simp_rw [oneCoordinate hu h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem scoreIdentity (hm : scalarMean q h = 0) (hf : symmetric f) (i : Fin k) :
    avg q (fun x => f x * total h x) =
    k * ∑ a, q a * (h a * (conditional q f i a - avg q f)) := by
  unfold total
  conv_lhs => simp only [mul_sum]
  rw [avgSum q _ (fun j x => f x * h (x j))]
  simp_rw [testAt q h hf i]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : ∑ a, q a * h a * avg q f = 0 := by
    rw [← sum_mul]
    change scalarMean q h * _ = 0
    rw [hm,zero_mul]
  congr 1
  rw [← sub_zero (∑ a, q a * conditional q f i a * h a),← hs,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem callIdentity (q h : α → ℝ) (k : ℕ) (t : ℝ) :
    let f := exercise (k:=k) h t
    call q h k t = avg q (fun x => f x * total h x) - t * avg q f := by
  dsimp only
  rw [← avgScale,← avgSub]
  unfold call
  congr 1
  funext x
  unfold exercise
  split
  · next ht => rw [max_eq_right (sub_nonneg.mpr ht.le),one_mul,mul_one]
  · next ht => rw [max_eq_left (sub_nonpos.mpr (not_lt.mp ht)),zero_mul,mul_zero,sub_zero]

theorem scoreSquare (had : feasible q h k) (hf : symmetric f) (i : Fin k) :
    (avg q (fun x => f x * total h x))^2 ≤ k * projectionVariance q f i := by
  obtain ⟨hq,_,hm,hv⟩ := had
  rw [scoreIdentity hm hf i,mul_pow]
  have h0 : 0 ≤ projectionVariance q f i :=
    sum_nonneg fun a _ => mul_nonneg (hq a) (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left
    (weightedCS hq h (fun a => conditional q f i a - avg q f)) (sq_nonneg (k:ℝ))
  refine he.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h0)
  change (k:ℝ)^2 * (m2 q h * projectionVariance q f i) ≤ _
  linarith only [h1]

theorem callProjection (had : feasible q h k) (t : ℝ) (i : Fin k) :
    let f := exercise (k:=k) h t
    call q h k t ≤ Real.sqrt (k * projectionVariance q f i) - t * avg q f := by
  rw [callIdentity]
  exact sub_le_sub (Real.le_sqrt_of_sq_le (scoreSquare had (exerciseSym h t) i)) le_rfl

theorem callFromEvent (hq : ∀ a, 0 ≤ q a) (hu : ∑ a, q a = 1)
    (hb : isBit f) (hf : symmetric f) (t : ℝ) (i : Fin k) :
    ∃ h : α → ℝ, feasible q h k ∧
        Real.sqrt (k * projectionVariance q f i) - t * (1-avg q f) ≤ call q h k t := by
  let V := projectionVariance q f i
  let p := avg q f
  let g := conditional q f i
  let a := Real.sqrt (k*V)
  let h (x : α) := -(g x - p) / a
  have hm : scalarMean q h = 0 := by
    unfold h scalarMean
    simp_rw [← mul_div_assoc, mul_neg,mul_sub]
    rw [← sum_div, sum_neg_distrib, sum_sub_distrib,← sum_mul,hu,one_mul]
    unfold g p
    rw [conditionalMean,sub_self,neg_zero,zero_div]
  have hV : 0 ≤ V := sum_nonneg fun x _ => mul_nonneg (hq x) (sq_nonneg _)
  have he : a^2 = (k:ℝ)*V := Real.sq_sqrt (by positivity)
  have hv : k * m2 q h ≤ 1 := by
    have hc : m2 q h = V/a^2 := by
      unfold h m2
      simp_rw [div_pow,neg_sq,← mul_div_assoc]
      rw [← sum_div]
      rfl
    rw [hc,← mul_div_assoc,← he]
    rcases eq_or_ne (a^2) 0 with hz|hz
    · rw [hz,zero_div]; exact zero_le_one
    · exact (div_self hz).le
  have ha : avg q (fun x => f x * total h x) = -a := by
    rw [scoreIdentity hm hf i]
    have aux (x) : q x * (h x * (conditional q f i x - avg q f)) =
         -(q x*(g x-p)^2)/a := by
      change q x * ((-(g x-p)/a) * (g x-p)) = _
      ring
    simp_rw [aux]
    rw [← sum_div,sum_neg_distrib]
    change (k:ℝ) * (-V / a) = -a
    rw [← mul_div_assoc,mul_neg,← he,neg_div]
    rcases eq_or_ne a 0 with hz|hz
    · simp [hz]
    · rw [sq,mul_div_cancel_right₀ _ hz]
  refine ⟨h,⟨hq,hu,hm,hv⟩,?_⟩
  let F (x : Fin k → α) := (total h x - f x * total h x) - t * (1-f x)
  have hF : avg q F ≤ call q h k t := by
    apply avgMono hq
    intro x
    unfold F
    rcases hb x with hh|hh
    · rw [hh,zero_mul,sub_zero,sub_zero,mul_one]
      exact le_max_right _ _
    · rw [hh,one_mul,sub_self,sub_self,mul_zero,sub_zero]
      exact le_max_left _ _
  unfold F at hF
  rw [avgSub,avgSub,avgScale,avgSub,avgConst hu,totalMean hu,hm,ha,mul_zero,
    zero_sub,neg_neg] at hF
  exact hF

theorem binaryBoundMatch (hk : 1 ≤ k) {b : ℝ} (hb : b ∈ Set.Ioc (0:ℝ) 1) (i : Fin k) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, r^k=b ∧
      projectionVariance (binaryLaw r) allTrue i = b^2 * (b^((-1:ℝ)/k)-1) := by
  let r := b^((1:ℝ)/k)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr : r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hb.1 _, Real.rpow_le_one hb.1.le hb.2 (by positivity)⟩
  have he : r^k=b := by
    unfold r
    rw [← Real.rpow_mul_natCast hb.1.le,div_mul_cancel₀ _ hk'.ne',Real.rpow_one]
  refine ⟨r,hr,he,?_⟩
  have hi : b^((-1:ℝ)/k)=r⁻¹ := by
    unfold r
    rw [neg_div,Real.rpow_neg hb.1.le]
  have h2 : k*2 = (2*k-1)+1 := by omega
  rw [allTrueVariance i hr.1,hi,← he,← pow_mul,h2,pow_succ]
  have hp := hr.1
  field_simp

def payoff (k : ℕ) (r t : ℝ) : ℝ :=
  Real.sqrt (k*(r^(2*k-1)*(1-r))) - t*(1-r^k)

theorem callUpper (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    (had : feasible q h k) {t : ℝ} (ht : 0 ≤ t) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, call q h k t ≤ payoff k r t := by
  let i : Fin k := ⟨0,hk⟩
  let f := exercise (k:=k) h t
  let p := avg q f
  let b := max p (1-p)
  have hbit : isBit f := exerciseBit h t
  have hsym : symmetric f := exerciseSym h t
  have hrange : p ∈ Set.Icc (0:ℝ) 1 := bitRange had.1 had.2.1 hbit
  have hb : b ∈ Set.Ioc (0:ℝ) 1 := by
    constructor
    · change 0 < max p (1-p)
      linarith only [le_max_left p (1-p),le_max_right p (1-p)]
    · exact max_le hrange.2 (sub_le_self 1 hrange.1)
  obtain ⟨r,hr,he,hv⟩ := binaryBoundMatch hk hb i
  have hu : projectionVariance q f i ≤ projectionVariance (binaryLaw r) allTrue i := by
    rw [hv]
    exact conditionalVarianceSharp hex hk had.1 had.2.1 hbit hsym i
  rw [allTrueVariance i hr.1] at hu
  refine ⟨r,hr,(callProjection had t i).trans ?_⟩
  unfold payoff
  rw [he]
  refine sub_le_sub (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)))
      (mul_le_mul_of_nonneg_left ?_ ht)
  change 1 - max p (1-p) ≤ p
  linarith only [le_max_right p (1-p)]

theorem callLower (hk : 1 ≤ k) {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (t : ℝ) :
    ∃ g : Bool → ℝ, feasible (binaryLaw r) g k ∧ payoff k r t ≤ call (binaryLaw r) g k t := by
  let i : Fin k := ⟨0,hk⟩
  have hbit : isBit (@allTrue k) := allTrueBit k
  obtain ⟨g,hg,hc⟩ := callFromEvent (binaryPos ⟨hr.1.le,hr.2⟩) (binaryUnit r)
     hbit (allTrueSymmetric k) t i
  rw [allMean,allTrueVariance _ hr.1] at hc
  exact ⟨g,hg,hc⟩

theorem callDominated (hex : Overlap.MainClaim) (hk : 1 ≤ k)
    (had : feasible q h k) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (r : ℝ) (g : Bool → ℝ), feasible (binaryLaw r) g k ∧
       call q h k t ≤ call (binaryLaw r) g k t := by
  obtain ⟨r,hr,hu⟩ := callUpper hex hk had ht
  obtain ⟨g,hg,hl⟩ := callLower hk hr t
  exact ⟨r,g,hg,hu.trans hl⟩

def absMean (q h : α → ℝ) (k : ℕ) : ℝ :=
  avg q (fun x : Fin k → α => |total h x|)

theorem absIdentity (had : feasible q h k) :
    absMean q h k = 2 * call q h k 0 := by
  have he (x : Fin k → α) : |total h x| = 2 * max 0 (total h x-0) - total h x := by
    rcases le_total (total h x) 0 with ht|ht
    · rw [sub_zero,abs_of_nonpos ht,max_eq_left ht]; ring
    · rw [sub_zero,abs_of_nonneg ht,max_eq_right ht]; ring
  unfold absMean
  simp_rw [he]
  rw [avgSub,avgScale,totalMean had.2.1,had.2.2.1,mul_zero,sub_zero]
  rfl

def absEnvelope (k : ℕ) : ℝ :=
  2 * Real.sqrt ((1-1/(2*(k:ℝ)))^(2*k-1)/2)

theorem absUpper (hex : Overlap.MainClaim) (hk : 1 ≤ k) (had : feasible q h k) :
    absMean q h k ≤ absEnvelope k := by
  let i : Fin k := ⟨0,hk⟩
  have hv := conditionalVarianceUniform hex hk had.1 had.2.1
    (exerciseBit h 0) (exerciseSym h 0) i
  have hh := callProjection had 0 i
  dsimp only at hh
  rw [zero_mul,sub_zero] at hh
  rw [absIdentity had]
  exact mul_le_mul_of_nonneg_left (hh.trans (Real.sqrt_le_sqrt hv)) (by norm_num)

theorem absWitness (hex : Overlap.MainClaim) (hk : 1 ≤ k) :
    ∃ g : Bool → ℝ, let q := binaryLaw (1-1/(2*(k:ℝ))); feasible q g k ∧ absMean q g k = absEnvelope k := by
  let r := 1-1/(2*(k:ℝ))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hr : r ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)), sub_le_self _ (by positivity)⟩
  obtain ⟨g,hg,hc⟩ := callLower hk hr 0
  have he : (k:ℝ)*(r^(2*k-1)*(1-r))=r^(2*k-1)/2 := by
    rw [show 1-r=1/(2*(k:ℝ)) by unfold r; ring]
    field_simp
  unfold payoff at hc
  rw [zero_mul,sub_zero,he] at hc
  refine ⟨g,hg,le_antisymm (absUpper hex hk hg) ?_⟩
  change absEnvelope k ≤ absMean (binaryLaw r) g k
  rw [absIdentity hg]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end ProductEvents
