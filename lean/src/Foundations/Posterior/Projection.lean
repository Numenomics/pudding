import Foundations.Posterior.Deletion

open Finset Posterior.LogDelete
noncomputable section
namespace Posterior.LogProject
variable {ι α : Type*}

/- A sharper bound from the whole vector of negative masses.
   The same bound applies to proportional clipping and simplex projection.
   The signed masses are n times the actual probabilities. -/

def C (n : ℝ) : ℝ := n * (n - 1) / 2 + 1

theorem scalarCost {c s z : ℝ} (hs : 0 ≤ s) (h : s < c)
    (hz : -s ≤ z) (x : ℝ) : z*x ≤ c*gap x + z^2/(2*(c-s)) := by
  have hc := sub_pos.mpr h
  have hc0 := hs.trans h.le
  have gh := gapPositive x
  rcases lt_trichotomy z 0 with hz'|hz'|hz'
  · let t := (-z)/(2*(c-s))
    have ht : 0 < t := div_pos (neg_pos.mpr hz') (by positivity)
    have hl := mul_le_mul_of_nonneg_left (lowCharge ht x) (neg_pos.mpr hz').le
    have ha : -z*(1+1/(2*t)) = -z + (c-s) := by
      unfold t
      have h0 := hz'.ne
      field_simp
      ring
    rw [← mul_assoc,ha] at hl
    have hb := mul_le_mul_of_nonneg_right (show -z + (c-s) ≤ c by linarith) gh
    have hd : -z*(-x-t) = z*x-z^2/(2*(c-s)) := by unfold t; ring
    rw [hd] at hl
    linarith only [hl,hb]
  · subst z
    simpa using mul_nonneg hc0 gh
  · let t := z^2/(2*(c-s))
    have ht : 0 < t := by unfold t; positivity
    have ha := highCharge hz'.le ht x
    have he : z^2/(2*t) = c-s := by
      unfold t
      field_simp
    rw [he] at ha
    have hb := mul_le_mul_of_nonneg_right (show c-s ≤ c by linarith) gh
    exact sub_le_iff_le_add.mp (le_trans ha hb)

theorem scoreBudget {n s : ℝ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hsn : s < n) :
    s < C n ∧ n*s*(n-s)/(2*(C n-s)) ≤ s := by
  have h : n ≤ C n := by
    unfold C
    linarith only [mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ n-1 by linarith)]
  have hc := lt_of_lt_of_le hsn h
  refine ⟨hc, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have ht := mul_nonneg (show 0 ≤ n-2 by linarith) (show 0 ≤ s-1 by linarith)
  unfold C
  linarith only [mul_nonneg (show 0 ≤ s by linarith) ht]

theorem negativeMass [Fintype ι] (l : α → ℝ) (x : Option ι → α) (hn : 2 ≤ N ι) :
    ∑ i, max 0 (-score l x i) ≤ C (N ι)*∑ i, gap (l (x i)) := by
  let a : Option ι → ℝ := fun i => if score l x i < 0 then 1 else 0
  let n := N ι
  let s := ∑ i, a i
  have sn : s < n := by
    by_contra! h
    have eq : ∑ _ : Option ι, (1:ℝ) = n := by
      simp [n,N,M,Fintype.card_option]
    have h1 (i) : a i ≤ 1 := by unfold a; split <;> norm_num
    have h2 (i) : a i = 1 := by
      by_contra he
      have hs := sum_lt_sum (s:=univ) (fun j _ => h1 j)
        ⟨i,mem_univ _,lt_of_le_of_ne (h1 i) he⟩
      rw [eq] at hs
      exact (not_lt_of_ge h) hs
    have h3 (i) : score l x i ≤ 0 := by
      by_contra! ht
      have ha := h2 i
      simp [a,not_lt.mpr ht.le] at ha
    have h4 := sum_nonpos (s:=univ) (fun j _ => h3 j)
    rw [normalization] at h4
    linarith
  by_cases h : ∃ i, score l x i < 0
  · obtain ⟨j,hj⟩ := h
    have hs : 1 ≤ s := by
      have ha (i) : 0 ≤ a i := by unfold a; split <;> norm_num
      have h1 : a j = 1 := by simp [a,hj]
      rw [← h1]
      exact single_le_sum (f:=a) (fun i _ => ha i) (mem_univ j)
    obtain ⟨hc,hk⟩ := scoreBudget hn hs sn
    have he (i) : a i ^ 2 = a i := by unfold a; split <;> norm_num
    have hz : (∑ i, (n*a i-s)^2) = n*s*(n-s) := by
      have eq (i) : (n*a i-s)^2 = n^2*a i-2*n*s*a i + s^2 := by
        linear_combination n^2 * he i
      simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
         nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
      change n^2*s-2*n*s*s+n*s^2 = _
      ring
    have hp (i) : 0 ≤ n*a i := by
      have hn0 : 0 < n := by unfold n N M; positivity
      have ha : 0 ≤ a i := by unfold a; split <;> norm_num
      positivity
    have hb := sum_le_sum (s:=univ) fun i _ =>
      scalarCost (show 0 ≤ s by linarith) hc (show -s ≤ n*a i-s by linarith [hp i]) (l (x i))
    rw [sum_add_distrib,← mul_sum,← sum_div,hz] at hb
    have hn' (i) : max 0 (-score l x i) = (n*a i-s)*l (x i) +
        s*l (x i) - (1+logs l x)*a i := by
      by_cases hl : score l x i < 0
      · rw [max_eq_right (neg_nonneg.mpr hl.le)]
        simp only [a,ite_eq_left hl]
        unfold score n
        ring
      · rw [max_eq_left (neg_nonpos.mpr (not_lt.mp hl))]
        simp only [a,ite_eq_right hl]
        ring
    simp_rw [hn']
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    change (∑ i, (n*a i-s)*l (x i)) + s*logs l x - (1+logs l x)*s ≤ _
    linarith only [hb,hk]
  · push Not at h
    have hz (i) : max 0 (-score l x i) = 0 := max_eq_left (neg_nonpos.mpr (h i))
    simp only [hz,sum_const_zero]
    have hc : 0 ≤ C (N ι) := by
      have h1 : 0 ≤ N ι-1 := by linarith
      have h2 : 0 ≤ N ι := by linarith
      unfold C
      positivity
    exact mul_nonneg hc (sum_nonneg fun _ _ => gapPositive _)

/- Existence of the simplex threshold. Increasing the subtracted constant
   from zero to the positive mass carries the total from at least n to zero.
   The choice below depends only on centered scores. -/

variable [Fintype ι]

theorem thresholdExists (a : Option ι → ℝ) (ha : ∑ i, a i = N ι) :
    ∃ c : ℝ, 0 ≤ c ∧ (∑ i, max 0 (a i - c)) = N ι := by
  let G (t : ℝ) := ∑ i, max 0 (a i - t)
  have hc : Continuous G :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.max (continuous_const.sub continuous_id)
  have h0 : N ι ≤ G 0 := by
    unfold G
    simp only [sub_zero]
    rw [← ha]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have hn : 0 ≤ N ι := by unfold N M; positivity
  have hh (i) : a i ≤ G 0 := by
    unfold G
    simp only [sub_zero]
    exact le_trans (le_max_right _ _) (single_le_sum
      (f:=fun j => max (0:ℝ) (a j)) (fun _ _ => le_max_left _ _) (mem_univ i))
  have g : G (G 0) ≤ N ι := by
    have e (i) := max_eq_left (sub_nonpos.mpr (hh i))
    unfold G at *
    simp only [e,sum_const_zero]
    exact hn
  obtain ⟨c,hc1,hc2⟩ :=
    intermediate_value_Icc' (hn.trans h0) hc.continuousOn (show N ι ∈ Set.Icc (G (G 0)) (G 0)
      from ⟨g,h0⟩)
  exact ⟨c,hc1.1,hc2⟩

def threshold (a : Option ι → ℝ) (ha : ∑ i, a i = N ι) : ℝ :=
  (thresholdExists a ha).choose

def projection (l : α → ℝ) (x : Option ι → α) (i : Option ι) : ℝ :=
  max 0 (score l x i - threshold (score l x) (normalization l x)) / N ι

def permissible (l : α → ℝ) (p : (Option ι → α) → Option ι → ℝ) : Prop :=
  ∀ x, (∀ i, 0 ≤ p x i) ∧ (∑ i, p x i) = 1 ∧
       ∀ i, N ι * p x i ≤ max 0 (score l x i)

theorem projected (l : α → ℝ) : permissible (ι:=ι) l (projection l) := by
  intro x
  have h := (thresholdExists _ (normalization l x)).choose_spec
  have hn : 0 < N ι := by unfold N M; positivity
  refine ⟨fun _ => div_nonneg (le_max_left _ _) hn.le, ?_, ?_⟩
  · simp only [projection,threshold,← sum_div,h.2,div_self hn.ne']
  · intro i
    unfold projection threshold
    rw [mul_div_cancel₀ _ hn.ne']
    exact max_le_max le_rfl (sub_le_self _ h.1)

theorem proportional (l : α → ℝ) : permissible (ι:=ι) l (prob l) := by
  intro x
  have hn : 0 < N ι := by unfold N M; positivity
  have hm := normBound l x
  refine ⟨(valid l x).1,(valid l x).2,fun i => ?_⟩
  unfold prob
  rw [mul_div_assoc']
  exact (div_le_iff₀ (lt_of_lt_of_le hn hm)).mpr
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (le_max_left _ _))

theorem unchanged (l : α → ℝ) (x : Option ι → α) (c : ℝ) :
    projection (fun a => l a + c) x = projection l x := by
  have h : score (fun a => l a + c) x = score l x := by
    funext j
    unfold score logs N M
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
    ring
  have f (a : Option ι → ℝ) (ha : ∑ i, a i = N ι) (i : Option ι) :
      max 0 (a i - threshold a ha) / N ι = max 0 (a i - threshold a ha) / N ι := rfl
  funext i
  unfold projection
  generalize_proofs hp hp'
  revert hp
  rw [h]
  exact fun ha => f _ ha _

variable [DecidableEq ι] [Fintype α]

def estimate (q : α → ℝ) (p : (Option ι → α) → Option ι → ℝ)
    (f : (ι → α) → ℝ) : ℝ := ∑ x, density q x * ∑ i, p x i * f (output i x)

theorem swapSigned
    (q l : α → ℝ) (f : (ι → α) → ℝ) (i : Option ι) :
    (∑ x, density q x * (score l x i * f (output i x))) =
       ∑ x : Option ι → α, density q x * (score l x none * f (fun j => x (some j))) := by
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

theorem splitSigned (q l : α → ℝ)
    (f : (ι → α) → ℝ) :
    (∑ x : Option ι → α, density q x * (score l x none * f (fun j => x (some j)))) =
      ∑ y : ι → α, density q y * ∑ a, q a *
        ((1+logs l y-M ι*l a) * f y) := by
  let e : (Option ι → α) ≃ α × (ι → α) :=
    Equiv.piOptionEquivProd (β:=fun _ => α)
  let F (z : α × (ι → α)) := density q z.2*(q z.1*((1+logs l z.2-M ι*l z.1)*f z.2))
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

theorem signedUpper {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ x : Option ι → α, density q x * (score l x none * f (fun j => x (some j)))) ≤ test (law q l) f + M ι * divergence q l := by
  rw [splitSigned]
  have hm : 0 ≤ M ι := by unfold M; positivity
  calc
    _ ≤ ∑ y : ι → α, (density (law q l) y * f y +
       M ι * divergence q l * density q y) := by
      refine sum_le_sum fun y _ => ?_
      have hy : 0 ≤ density q y := prod_nonneg fun _ _ => hq _
      have hh :
          (∑ a, q a * ((1+logs l y-M ι*l a)*f y)) =
            (1+logs l y)*f y + M ι*divergence q l*f y := by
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

theorem projectedUpper {q l : α → ℝ} (hn : 2 ≤ N ι)
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    {p : (Option ι → α) → Option ι → ℝ} (hp : permissible l p)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    estimate q p f ≤ test (law q l) f + (M ι + C (N ι))*divergence q l := by
  have hn0 : 0 < N ι := by linarith
  apply le_of_mul_le_mul_left _ hn0
  have he (x : Option ι → α) :
      N ι * (∑ i, p x i*f (output i x)) ≤
      (∑ i, score l x i*f (output i x)) + C (N ι)*∑ i, gap (l (x i)) := by
    refine le_trans ?_ (add_le_add le_rfl (negativeMass l x hn))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right ((hp x).2.2 i) (hf (output i x)).1
    rw [← mul_assoc]
    apply le_trans h
    have hz : max 0 (score l x i) = score l x i + max 0 (-score l x i) := by
      rcases le_total 0 (score l x i) with h1|h1
      · rw [max_eq_right h1,max_eq_left (neg_nonpos.mpr h1),add_zero]
      · rw [max_eq_left h1,max_eq_right (neg_nonneg.mpr h1),add_neg_cancel]
    rw [hz,add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (le_max_left _ _) (hf _).2)
  calc
    _ ≤ ∑ x, density q x * ((∑ i, score l x i*f (output i x)) +
                            C (N ι)*∑ i, gap (l (x i))) := by
      unfold estimate
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he x) (prod_nonneg fun _ _ => hq _)
    _ = N ι * (∑ x : Option ι → α, density q x *
          (score l x none * f (fun j => x (some j)))) +
         C (N ι) * (N ι * divergence q l) := by
      simp only [mul_add,sum_add_distrib]
      congr 1
      · conv_lhs => simp only [mul_sum]
        rw [sum_comm]
        simp_rw [swapSigned q l f]
        rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
        rfl
      · have hall :
            (∑ x : Option ι → α, density q x * ∑ i, gap (l (x i))) =
            N ι * divergence q l := by
          simp_rw [mul_sum]
          rw [sum_comm]
          simp_rw [single hu (fun a => gap (l a)),singleGap hu ht]
          rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ]
          rfl
        rw [← hall,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_left (signedUpper hq hu ht f hf) hn0.le
      linarith only [ha]

/-- Every deletion law lying below the positive parts of the signed masses
    obeys the sharper joint-error estimate, regardless of ties. -/
theorem anyBatch {q l : α → ℝ} (hn : 2 ≤ N ι)
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    {p : (Option ι → α) → Option ι → ℝ} (hp : permissible l p)
    (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |estimate q p f - test (law q l) f| ≤
      (N ι * (N ι+1)/2)*divergence q l := by
  have e : N ι * (N ι+1)/2 = M ι + C (N ι) := by unfold C N; ring
  rw [e]
  have h := projectedUpper hn hq hu ht hp f hf
  have hf' (x) : 1-f x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (hf x).2,
       sub_le_self _ (hf x).1⟩
  have h' := projectedUpper hn hq hu ht hp (fun y => 1-f y) hf'
  have hv : estimate q p (fun y => 1-f y) = 1-estimate q p f := by
    unfold estimate
    simp_rw [mul_sub,mul_one,sum_sub_distrib,(hp _).2.1]
    simp only [mul_sub,mul_one,sum_sub_distrib,dq hu]
  rw [hv,complementTest ht] at h'
  exact abs_le.mpr ⟨by linarith only [h'],by linarith only [h]⟩

theorem projectionBound {q l : α → ℝ} (hn : 2 ≤ N ι)
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (c : ℝ) (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |estimate q (projection (fun a => l a + c)) f - test (law q l) f| ≤
      (N ι * (N ι+1)/2)*divergence q l := by
  have e : @projection ι α _ (fun a => l a + c) = projection l := by
    funext x
    exact unchanged l x c
  rw [e]
  exact anyBatch hn hq hu ht (projected l) f hf

omit [Fintype α] in
theorem uniqueIfSmall {l : α → ℝ} {d : ℝ} (hd : M ι * d ≤ 1) (hw : ∀ i j, l i - l j ≤ d)
    {p : (Option ι → α) → Option ι → ℝ} (hp : permissible l p) : p = prob l := by
  funext x i
  have hn : 0 < N ι := by unfold N M; positivity
  have h (j) : 0 ≤ score l x j := by
    have hh := sum_le_sum (s:=univ) (fun u _ => hw (x j) (output j x u))
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hh
    have hz : logs l x = l (x j) + logs l (output j x) := by
      have hh : logs l (turn j x) = logs l x :=
        Equiv.sum_comp (Equiv.swap none j) (fun k => l (x k))
      rw [← hh]
      unfold logs
      rw [Fintype.sum_option]
      simp only [output,turn,Equiv.swap_apply_left]
    rw [score,hz]
    unfold logs N M at *
    linarith only [hh,hd]
  have hw' (j) : N ι * p x j ≤ score l x j := by
    simpa only [max_eq_right (h j)] using (hp x).2.2 j
  have eq : N ι * p x i = score l x i := by
    by_contra ht
    have hz := sum_lt_sum (s:=univ) (fun j _ => hw' j)
      ⟨i,mem_univ _,lt_of_le_of_ne (hw' i) ht⟩
    rw [← mul_sum,(hp x).2.1,normalization,mul_one] at hz
    exact (lt_irrefl _ hz)
  simp only [prob,LogDelete.norm,max_eq_right (h _),normalization]
  rwa [eq_div_iff hn.ne',mul_comm]

theorem projectedNoClip {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (c : ℝ) (f : (ι → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {d : ℝ} (hd : M ι * d ≤ 1) (hw : ∀ i j, l i - l j ≤ d) :
    |estimate q (projection (fun a => l a + c)) f - test (law q l) f| ≤
       M ι * divergence q l := by
  have e : @projection ι α _ (fun a => l a + c) = prob l := by
    funext x
    rw [unchanged,uniqueIfSmall hd hw (projected l)]
  rw [e]
  simpa only [select,estimate,shift] using noClip hq hu ht c f hf hd hw

theorem finite256 {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (c : ℝ) (f : (Fin 256 → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : divergence q l ≤ budget) :
    |estimate q (projection (fun a => l a + c)) f - test (law q l) f| < 772281 / 10^11 := by
  have h := projectionBound (by norm_num [M,N]) hq hu ht c f hf
  refine lt_of_le_of_lt h ?_
  have hi : N (Fin 256) * (N (Fin 256)+1)/2 = 33153 := by norm_num [N,M]
  rw [hi]
  exact lt_of_le_of_lt (by gcongr) (show 33153 * budget < 772281/10^11 by norm_num [budget])

/-- Compare an arbitrary finite admissible input to the priority witness. -/
theorem separation {q l : α → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hu : ∑ j, q j = 1) (ht : ∑ j, law q l j = 1)
    (c : ℝ) (f : (Fin 256 → α) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : divergence q l ≤ budget) :
    (16128/10000 : ℝ) * |estimate q (projection (fun a => l a + c)) f - test (law q l) f| <
    priorityDeficit := by
  linarith only [finite256 hq hu ht c f hf he,exactDeficit]

theorem sameBinary (hc : Fintype.card ι = 256) (c : ℝ) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    208 * |estimate raw (projection (fun a => ell a + c)) f - test (law raw ell) f| <
    test gprob (noHigh (ι:=ι)) - test (law raw ell) (allLow (ι:=ι)) := by
  have e : @projection ι Bool _ (fun a => ell a + c) = prob ell := by
    funext x
    rw [unchanged,uniqueIfSmall (by norm_num [M,hc]) rangeWitness (projected ell)]
  rw [e]
  simpa only [select,estimate,shift] using comparison256 hc c f hf

/- Sensitivity to log rounding. The centering constant may depend on the
   current pool. These statements compare the conditional deletion laws. -/
omit [Fintype α] [DecidableEq ι] in
theorem form (l : α → ℝ) (x : Option ι → α) :
    ∃ t : ℝ, ∀ i, projection l x i = max 0 (t-l (x i)) := by
  let c := threshold (score l x) (normalization l x)
  have hn : 0 < N ι := by unfold N M; positivity
  refine ⟨(1+logs l x-c)/N ι, fun i => ?_⟩
  apply mul_left_cancel₀ hn.ne'
  rw [mul_max_of_nonneg _ _ hn.le,mul_zero,mul_sub,mul_div_cancel₀ _ hn.ne']
  change N ι * (max 0 (score l x i-c) / N ι) = _
  rw [mul_div_cancel₀ _ hn.ne',score]
  congr 1
  ring

theorem singleSlope (u v : ℝ) :
    (max 0 u-max 0 v)^2 ≤ (max 0 u-max 0 v)*(u-v) := by
  rcases le_total u 0 with hu|hu <;> rcases le_total v 0 with hv|hv
  · rw [max_eq_left hu,max_eq_left hv]; simp
  · rw [max_eq_left hu,max_eq_right hv]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hu hv]
  · rw [max_eq_right hu,max_eq_left hv]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hu hv]
  · rw [max_eq_right hu,max_eq_right hv,sq]

omit [Fintype α] [DecidableEq ι] in
theorem stability (l r : α → ℝ) (x : Option ι → α) (a : ℝ) :
    (∑ i, (projection l x i - projection r x i)^2) ≤
      ∑ i, (l (x i)-r (x i)-a)^2 := by
  obtain ⟨t,ht⟩ := form l x
  obtain ⟨u,hu⟩ := form r x
  let d := fun i => projection l x i - projection r x i
  have zero : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib,(projected l x).2.1,(projected r x).2.1,sub_self]
  have bound (i) : d i ^ 2 ≤ (l (x i)-r (x i)-a)^2 + (2*(t-u-a))*d i := by
    have hl := singleSlope (t-l (x i)) (u-r (x i))
    rw [← ht i,← hu i] at hl
    have hz := sq_nonneg (d i + (l (x i)-r (x i)-a))
    unfold d at *
    linarith only [hl,hz]
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,← mul_sum,zero,mul_zero,add_zero] at h
  exact h

omit [Fintype α] [DecidableEq ι] in
theorem testStability (l r : α → ℝ) (x : Option ι → α) (a : ℝ)
    (f : Option ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) :
    |∑ i, (projection l x i - projection r x i)*f i| ≤
      ((∑ i, (l (x i)-r (x i)-a)^2) + N ι*s^2/4)/(2*s) := by
  let d := fun i => projection l x i - projection r x i
  have zero : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib,(projected l x).2.1,(projected r x).2.1,sub_self]
  have h (z : ℝ) (hz : z^2 = s^2) :
      2*z*(∑ i, d i*f i) ≤ (∑ i, (l (x i)-r (x i)-a)^2) + N ι*s^2/4 := by
    have he (i) : 2*z*(d i*f i) ≤ d i^2 + s^2/4 + z*d i := by
      have ha := mul_nonneg (sq_nonneg z) (mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2))
      linarith only [ha,sq_nonneg (d i-z*(f i-1/2)),hz]
    have hb := sum_le_sum (s:=univ) (fun i _ => he i)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,zero,mul_zero,add_zero,
        sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ] at hb
    refine le_trans hb (add_le_add (stability l r x a) ?_)
    unfold N M
    exact le_of_eq (by ring)
  rw [abs_le]
  change -_ ≤ ∑ i, d i * f i ∧ (∑ i, d i * f i) ≤ _
  constructor
  · rw [neg_le,le_div_iff₀ (by positivity)]
    linarith only [h (-s) (neg_sq s)]
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact h s rfl

omit [Fintype α] [DecidableEq ι] in
theorem rangeStability (l r : α → ℝ) (x : Option ι → α) (a : ℝ)
    (f : Option ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s)
    (hr : ∀ i, |l (x i)-r (x i)-a| ≤ s/2) :
    |∑ i, (projection l x i - projection r x i)*f i| ≤ N ι*s/4 := by
  apply le_trans (testStability l r x a f hf hs)
  rw [div_le_iff₀ (by positivity)]
  have he (i) : (l (x i)-r (x i)-a)^2 ≤ s^2/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
    rw [sq_abs] at h
    linarith
  have h := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_succ] at h
  unfold N M
  linarith only [h]

end Posterior.LogProject
