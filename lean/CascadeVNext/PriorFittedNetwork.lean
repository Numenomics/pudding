import CascadeVNext.PriorFittedNetworkSpec

/-! First-principles proofs for the predictive law and its integer representation. -/

noncomputable section

namespace CascadeVNext.PriorFittedNetwork

open PriorFittedNetworkSpec MeasureTheory Finset Filter Topology

/-! ## Conditional log score and set prediction -/

private lemma score_identity {p q : ℝ} (hq : 0 < q) :
    p * -Real.log q = p * -Real.log p + p * Real.log (p / q) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.log_div hp hq.ne']
  ring

private lemma strict_kl_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using hq
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hq h)
    (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm hne))
  rw [Real.log_div hq.ne' h.ne'] at hlog
  rw [Real.log_div h.ne' hq.ne']
  have hm := mul_lt_mul_of_pos_left hlog h
  rw [mul_sub p _ 1, mul_div_cancel₀ _ h.ne'] at hm
  linarith

private lemma kl_minimum {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    0 ≤ discreteKL p q ∧ (discreteKL p q = 0 ↔ ∀ i, p i = q i) := by
  have hle : ∀ i ∈ univ, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i _
    by_cases h : p i = q i
    · simp [h, div_self (hq i).ne']
    exact (strict_kl_term (hp i) (hq i) h).le
  have hs : ∑ i, (p i - q i) = 0 := by rw [sum_sub_distrib, hp1, hq1, sub_self]
  unfold discreteKL
  refine ⟨hs ▸ sum_le_sum hle, ?_, ?_⟩
  · intro he i
    by_contra hne
    have := sum_lt_sum hle ⟨i, mem_univ _, strict_kl_term (hp i) (hq i) hne⟩
    rw [he, hs] at this
    exact lt_irrefl _ this
  · intro he
    exact sum_eq_zero fun i _ => by simp [he, div_self (hq i).ne']

theorem conditional_log_score : PriorFittedNetworkSpec.conditional_log_score := by
  intro C K ρ p q hρ _ hp hp1 hq hq1 risk base expected
  have hk := fun c => kl_minimum (p c) (q c) (hp c) (hp1 c) (hq c) (hq1 c)
  have he : risk q = base + expected := by
    unfold risk base expected
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_add]
    unfold discreteCE discreteEntropy discreteKL
    rw [← sum_add_distrib]
    exact congrArg (ρ c * ·) (sum_congr rfl fun i _ => score_identity (hq c i))
  have hnn : ∀ c ∈ univ, 0 ≤ ρ c * discreteKL (p c) (q c) :=
    fun c _ => mul_nonneg (hρ c) (hk c).1
  refine ⟨he, he.symm ▸ le_add_of_nonneg_right (sum_nonneg hnn), ?_⟩
  rw [he, add_eq_left, show expected = 0 ↔ _ from sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h c hc
    exact (hk c).2.mp ((mul_eq_zero.mp (h c (mem_univ _))).resolve_left hc.ne')
  · intro h c _
    rcases (hρ c).eq_or_lt with hc | hc
    · rw [← hc, zero_mul]
    rw [(hk c).2.mpr (h c hc), mul_zero]

theorem set_predict_equivariant : PriorFittedNetworkSpec.set_predict_equivariant := by
  intro Row X Out n R m embed score val gate emit summary attn one batch
  refine ⟨?_, fun _ _ _ => rfl, ?_⟩
  · intro D σ x r
    have hs : summary (D ∘ σ) = summary D := Equiv.sum_comp σ (fun i => embed (D i))
    unfold one attn
    rw [hs]
    simp only [Function.comp_apply, Equiv.sum_comp σ (fun i =>
      Real.exp (score (summary D) x (D i)) * val (summary D) x (D i)),
      Equiv.sum_comp σ (fun i => Real.exp (score (summary D) x (D i))), and_self]
  · intro α q xs ys τ
    exact sum_congr rfl fun r _ =>
      congrArg (α r * ·) (Equiv.prod_comp τ (fun j => q r (xs j) (ys j)))

/-! ## Finite products and epistemic moments -/

theorem epistemic_projective : PriorFittedNetworkSpec.epistemic_projective := by
  intro R m K α q hα hα1 hq hq1 joint
  have cyl (S : Finset (Fin m)) (E : Fin m → Finset (Fin K)) :
      (∑ y ∈ univ.filter (fun y : Fin m → Fin K => ∀ j ∈ S, y j ∈ E j), joint y) =
        ∑ r, α r * ∏ j ∈ S, ∑ i ∈ E j, q r j i := by
    let T (j : Fin m) := if j ∈ S then E j else univ
    have hT : univ.filter (fun y : Fin m → Fin K => ∀ j ∈ S, y j ∈ E j) =
        Fintype.piFinset T := by
      ext y
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h j => by by_cases hj : j ∈ S <;> simp [T, hj, h],
        fun h j hj => by simpa [T, hj] using h j⟩
    unfold joint
    rw [hT, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum, ← prod_univ_sum T (q r)]
    congr 1
    rw [← prod_subset (subset_univ S) (f := fun j => ∑ i ∈ T j, q r j i)
      (fun j _ hj => by simp [T, hj, hq1])]
    exact prod_congr rfl fun j hj => by simp [T, hj]
  refine ⟨⟨fun y => sum_nonneg fun r _ =>
    mul_nonneg (hα r) (prod_nonneg fun j _ => hq r j (y j)), ?_⟩, cyl, ?_⟩
  · simpa [hα1] using cyl ∅ (fun _ => ∅)
  · intro j i
    simpa using cyl {j} (fun _ => {i})

private lemma center_product {R : ℕ} (α x y : Fin R → ℝ) (ha : ∑ r, α r = 1) :
    let X := ∑ r, α r * x r
    let Y := ∑ r, α r * y r
    (∑ r, α r * (x r * y r)) - X * Y =
      ∑ r, α r * ((x r - X) * (y r - Y)) := by
  intro X Y
  conv_rhs =>
    arg 2
    ext r
    rw [show α r * ((x r - X) * (y r - Y)) =
      α r * (x r * y r) - α r * x r * Y - α r * y r * X + α r * (X * Y) by ring]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    ← sum_mul, ha]
  unfold X Y
  ring

private lemma square_sum {m : ℕ} (a x : Fin m → ℝ) :
    (∑ j, a j * x j) ^ 2 = ∑ j, ∑ k, a j * a k * (x j * x k) := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

private lemma sum_quadratic_mixture {R m : ℕ} (α : Fin R → ℝ) (a : Fin m → ℝ)
    (x : Fin R → Fin m → ℝ) :
    (∑ j, ∑ k, a j * a k * ∑ r, α r * (x r j * x r k)) =
      ∑ r, α r * (∑ j, a j * x r j) ^ 2 := by
  simp_rw [square_sum, mul_sum]
  rw [sum_comm (f := fun r j => ∑ k, α r * (a j * a k * (x r j * x r k)))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun k _ => by ring

theorem epistemic_covariance_sum : PriorFittedNetworkSpec.epistemic_covariance_sum := by
  intro R m α μ v a _ ha _ mean var cross cov total
  let centered (r : Fin R) (j : Fin m) := μ r j - mean j
  have hc (j k : Fin m) := center_product α (μ · j) (μ · k) ha
  have htotal : total = ∑ j, ∑ k, a j * a k * cov j k := by
    unfold total cov
    rw [square_sum]
    simp only [mul_sub, sum_sub_distrib]
  have hcov (j k : Fin m) : cov j k =
      (if j = k then ∑ r, α r * v r j else 0) +
      ∑ r, α r * (centered r j * centered r k) := by
    unfold centered mean
    rw [← hc j k]
    unfold cov cross mean
    by_cases h : j = k
    · subst k
      simp only [ite_true, sq, mul_add, sum_add_distrib, add_sub_assoc]
    simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro j k h
    exact ⟨by simp [cov, cross, h], by simpa [h, centered] using hcov j k⟩
  · rw [htotal]
    simp_rw [hcov, mul_add, sum_add_distrib]
    rw [sum_quadratic_mixture α a centered]
    simp [mul_ite, sq, centered]
  · rw [htotal, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_sum_erase _ _ (mem_univ j)]
    simp [var, cov, cross, sq]

/-! ## Partition regret -/

/-- A zero-mass cell contributes nothing because the nonnegative density vanishes there almost everywhere. -/
private lemma cell_kl {E : Type} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {f q g : E → ℝ} {w : ℝ} (hs : MeasurableSet s)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hkl : Integrable (fun x => f x * Real.log (f x / q x)) μ)
    (hw : 0 < w) (hq : ∀ x ∈ s, q x = w * g x) (hg : ∀ x ∈ s, f x ≠ 0 → g x ≠ 0) :
    let p := ∫ x in s, f x ∂μ
    ∫ x in s, f x * Real.log (f x / q x) ∂μ =
      p * Real.log (p / w) +
      (if p = 0 then 0 else p * ∫ x in s, (f x / p) * Real.log ((f x / p) / g x) ∂μ) := by
  intro p
  by_cases hp : p = 0
  · have hae : f =ᵐ[μ.restrict s] 0 :=
      (integral_eq_zero_iff_of_nonneg hf hi.integrableOn).mp hp
    simp only [hp, ite_true, zero_mul, add_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with x hx
    simp [hx]
  rw [ite_eq_right hp, ← integral_const_mul, ← sub_eq_iff_eq_add', show
      p * Real.log (p / w) = ∫ x in s, f x * Real.log (p / w) ∂μ from
      (integral_mul_const _ _).symm, ← integral_sub hkl.integrableOn
        (hi.integrableOn.mul_const _)]
  refine setIntegral_congr_fun hs fun x hx => ?_
  by_cases h : f x = 0
  · simp [h]
  rw [hq x hx, Real.log_div h (mul_ne_zero hw.ne' (hg x hx h)),
    Real.log_mul hw.ne' (hg x hx h), Real.log_div hp hw.ne',
    Real.log_div (div_ne_zero h hp) (hg x hx h), Real.log_div h hp]
  field_simp
  ring

theorem partition_log_regret : PriorFittedNetworkSpec.partition_log_regret := by
  intro E _ μ K cell f w g hm hd hu hf hi _ hw _ _ hg _ _ p q hres _ hce hkl hpos
  have hq (i) (x) (hx : x ∈ cell i) : q x = w i * g i x := by
    refine sum_eq_single_of_mem i (mem_univ _) fun j _ hji => ?_
    rw [hg j x (fun hj => Set.disjoint_left.mp (hd hji) hj hx), mul_zero]
  have split_cells (r : E → ℝ) (hr : Integrable r μ) :
      ∫ x, r x ∂μ = ∑ i, ∫ x in cell i, r x ∂μ := by
    simpa only [hu, setIntegral_univ] using
      integral_iUnion_fintype hm hd (fun _ => hr.integrableOn)
  constructor
  · rw [split_cells _ hce, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← score_identity (hw i), show p i * -Real.log (w i) =
      ∫ x in cell i, f x * -Real.log (w i) ∂μ from (integral_mul_const _ _).symm,
      ← integral_add (hi.integrableOn.mul_const _) (hres i)]
    refine setIntegral_congr_fun (hm i) fun x hx => ?_
    by_cases h : f x = 0
    · simp [h]
    rw [hq i x hx, Real.log_mul (hw i).ne' (hpos i x hx h)]
    ring
  · rw [split_cells _ hkl, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => cell_kl (hm i) hf hi hkl (hw i) (hq i) (hpos i)

/-! ## Integrated scores -/

theorem crps_linear_piece : PriorFittedNetworkSpec.crps_linear_piece := by
  intro a b u v ind hab F
  rcases hab.eq_or_lt with h | h
  · subst b
    simp
  let c := u - ind
  let m := (v - u) / (b - a)
  let G (z : ℝ) := c ^ 2 * (z - a) + c * m * (z - a) ^ 2 + m ^ 2 * (z - a) ^ 3 / 3
  have hd (z : ℝ) : HasDerivAt G ((F z - ind) ^ 2) z := by
    have hz := (hasDerivAt_id' z).sub_const a
    have d := ((hz.const_mul (c ^ 2)).add ((hz.pow 2).const_mul (c * m))).add
      (((hz.pow 3).const_mul (m ^ 2)).div_const 3)
    convert d using 1
    simp only [F, h.ne, ite_false, c, m]
    ring
  have hc : Continuous (fun z => (F z - ind) ^ 2) := by
    simp only [F, h.ne, ite_false]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (hc.intervalIntegrable a b)]
  simp only [G, c, m, sub_self, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private lemma surv_pos {l d : ℝ} (hl : 0 < l) (hd : 0 ≤ d) (n : ℕ) :
    0 < lomaxSurv l n d := by
  unfold lomaxSurv
  positivity

private lemma surv_deriv {l d : ℝ} {n : ℕ} (hl : 0 < l) (hn : 0 < n) (hd : 0 ≤ d) :
    HasDerivAt (fun x => -(l / n) * lomaxSurv l n x) (lomaxSurv l (n+1) d) d := by
  have hbase : 0 < 1 + d / l := by positivity
  have h := (((hasDerivAt_id' d).div_const l).const_add 1).pow n
  have hinv := h.fun_inv (by exact (pow_pos hbase n).ne')
  convert! hinv.const_mul (-(l / n)) using 1
  simp only [lomaxSurv, Pi.pow_apply]
  rw [pow_succ, show (1 + d / l) ^ n = (1 + d / l) ^ (n - 1) * (1 + d / l) from
    (pow_sub_one_mul hn.ne' (1 + d / l)).symm]
  field_simp

/-- Integrating one more power of the survival base gives a scaled survival function. -/
private lemma surv_integral {l x : ℝ} {n : ℕ} (hl : 0 < l) (hn : 0 < n) (hx : 0 ≤ x) :
    IntegrableOn (lomaxSurv l (n+1)) (Set.Ioi x) ∧
    ∫ d in Set.Ioi x, lomaxSurv l (n+1) d = l / n * lomaxSurv l n x := by
  have ht : Tendsto (fun d : ℝ => 1 + d / l) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const hl)
  have hs : Tendsto (lomaxSurv l n) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hn.ne').comp ht)
  have hlim : Tendsto (fun d => -(l / n) * lomaxSurv l n d) atTop (𝓝 0) := by
    simpa using hs.const_mul (-(l / n))
  have hd := fun d (h : d ∈ Set.Ici x) => surv_deriv hl hn (hx.trans h)
  have hp := fun d (h : d ∈ Set.Ioi x) => (surv_pos hl (hx.trans (le_of_lt h)) (n+1)).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim]
  ring

private lemma surv_moment {l x : ℝ} {n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (hx : 0 ≤ x) :
    IntegrableOn (lomaxSurv l n) (Set.Ioi x) ∧
    ∫ d in Set.Ioi x, lomaxSurv l n d = l / ((n : ℝ) - 1) * lomaxSurv l (n-1) x := by
  have h := surv_integral hl (show 0 < n - 1 by omega) hx
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h

private lemma surv_segment {l x : ℝ} {n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (hx : 0 ≤ x) :
    ∫ d in Set.Ioo 0 x, lomaxSurv l n d =
      l / ((n : ℝ) - 1) * (1 - lomaxSurv l (n-1) x) := by
  obtain ⟨hi, h0⟩ := surv_moment hl hn (le_refl 0)
  have h := integral_inter_add_sdiff (measurableSet_Ioi (a := x)) hi
  rw [Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi hx), Set.Ioi_sdiff_Ioi,
    (surv_moment hl hn hx).2, h0, integral_Ioc_eq_integral_Ioo] at h
  rw [show lomaxSurv l (n - 1) 0 = 1 by simp [lomaxSurv]] at h
  linarith

theorem crps_lomax_wing : PriorFittedNetworkSpec.crps_lomax_wing := by
  intro p l n x _ _ hl hn hx integrand
  let f (d : ℝ) := p ^ 2 * lomaxSurv l (2*n) d
  let g (d : ℝ) := 1 - 2 * p * lomaxSurv l n d
  have he : integrand = fun d => f d + (Set.Iio x).indicator g d := by
    funext d
    have hs : lomaxSurv l (2*n) d = lomaxSurv l n d ^ 2 := by
      rw [mul_comm, lomaxSurv, pow_mul, ← inv_pow, lomaxSurv]
    by_cases h : d < x <;> simp [integrand, f, g, Set.indicator, h, hs] <;> ring
  obtain ⟨hi, hs⟩ := surv_moment hl (show 2 ≤ 2*n by omega) (le_refl 0)
  have hf : IntegrableOn f (Set.Ioi 0) := hi.const_mul _
  have hg : IntegrableOn g (Set.Ioo 0 x) :=
    (integrableOn_const (by simp [Real.volume_Ioo])).sub
      (((surv_moment hl hn (le_refl 0)).1.mono_set Set.Ioo_subset_Ioi_self).const_mul _)
  have hgi : IntegrableOn ((Set.Iio x).indicator g) (Set.Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, Set.inter_comm, Set.Ioi_inter_Iio]
    exact hg
  rw [he]
  refine ⟨hf.add hgi, ?_⟩
  rw [integral_add hf hgi, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  unfold f g
  rw [integral_const_mul, hs, integral_sub (integrableOn_const (by simp [Real.volume_Ioo]))
    (((surv_moment hl hn (le_refl 0)).1.mono_set Set.Ioo_subset_Ioi_self).const_mul _),
    integral_const_mul, surv_segment hl hn hx, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hx)]
  simp only [crpsLomaxWingVal, lomaxSurv, zero_div, add_zero, one_pow, inv_one,
    smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-! ## Affine changes of response scale -/

/-- The Bochner integral of a nonintegrable function is zero. -/
private lemma integrable_of_mass {f : ℝ → ℝ} {μ : Measure ℝ} {v : ℝ}
    (h : ∫ t, f t ∂μ = v) (hv : 0 < v) : Integrable f μ := by
  by_contra hn
  exact hv.ne (by rw [← h, integral_undef hn])

theorem positive_affine_predictive : PriorFittedNetworkSpec.positive_affine_predictive := by
  intro A B hB T invT push
  have inv (u) : invT (T u) = u := by
    unfold invT T
    field_simp
    ring
  have hinv (y) : T (invT y) = y := by
    unfold invT T
    field_simp
    ring
  have hmono : StrictMono T := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h hB) _
  have change (f : ℝ → ℝ) : ∫ y, f (invT y) = B * ∫ t, f t := by
    unfold invT
    rw [integral_sub_right_eq_self (fun z => f (z / B)), Measure.integral_comp_div,
      abs_of_pos hB, smul_eq_mul]
  have mass (f : ℝ → ℝ) : ∫ y, push f y = ∫ t, f t := by
    unfold push
    rw [integral_div, change, mul_div_cancel_left₀ _ hB.ne']
  refine ⟨inv, hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f _ h
    exact ⟨integrable_of_mass ((mass f).trans h) one_pos, (mass f).trans h⟩
  · intro f u _
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← mass ((Set.Iic u).indicator f)]
    congr 1
    funext y
    have e : y ≤ T u ↔ invT y ≤ u := by
      conv_rhs => rw [← hmono.le_iff_le, hinv]
    simp [Set.indicator, push, e, ite_div]
  · intro F q p u h
    rw [inv, hmono.le_iff_le, h]
  · intro f u hu
    unfold push
    rw [inv, Real.log_div hu.ne' hB.ne']
    ring
  · intro f g _
    rw [← mass (fun u => f u * Real.log (f u / g u))]
    congr 1
    funext y
    unfold push
    rw [div_div_div_cancel_right₀ hB.ne']
    ring
  · intro F u Fpush _
    rw [← change (fun z => (F z - if u ≤ z then 1 else 0) ^ 2)]
    congr 1
    funext y
    have e : T u ≤ y ↔ u ≤ invT y := by
      conv_rhs => rw [← hmono.le_iff_le, hinv]
    simp only [Fpush, e]

/-! ## Ordered grids and ticket arithmetic -/

private lemma sum_steps (A : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → A i ≤ A (i+1)) :
    (∑ i ∈ range n, (A (i+1) - A i)) + A 0 = A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_right_comm, ih (fun i hi => h i (by omega))]
    exact Nat.add_sub_of_le (h n (by omega))

private lemma bounded_mono (A : ℕ → ℕ) {n : ℕ} (h : ∀ i, i < n → A i ≤ A (i+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : A i ≤ A j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega))

/-- The signed rounding error is the difference of the two division remainders. -/
private lemma anchor_error {M K i x y : ℕ} (hm : 0 < M) (hxy : x ≤ y)
    (ha : i + K*x/M ≤ i+1 + K*y/M) :
    |(M : ℤ) * ((i+1 + K*y/M - (i + K*x/M) : ℕ) : ℤ) -
      ((M : ℤ) + (K : ℤ) * ((y - x : ℕ) : ℤ))| < M := by
  have er (z : ℕ) : (M : ℤ) * ((K*z/M : ℕ) : ℤ) + ((K*z%M : ℕ) : ℤ) = (K : ℤ) * z := by
    exact_mod_cast Nat.div_add_mod (K*z) M
  rw [Nat.cast_sub ha, Nat.cast_sub hxy]
  simp only [Nat.cast_add, Nat.cast_one]
  have e : |((K*x%M : ℕ) : ℤ) - ((K*y%M : ℕ) : ℤ)| < (M : ℤ) := by
    rw [abs_lt]
    have := Nat.mod_lt (K*x) hm
    have := Nat.mod_lt (K*y) hm
    omega
  convert e using 2
  linear_combination er y - er x

private lemma dyadic_pos : 0 < dyadicM := by unfold dyadicM; positivity

theorem dyadic_anchor_simplex : PriorFittedNetworkSpec.dyadic_anchor_simplex := by
  intro K C _ hK h0 hM hc A d
  have a0 : A 0 = 0 := by simp [A, dyadicAnchor, h0]
  have aK : A K = dyadicM := by
    unfold A dyadicAnchor
    rw [hM, Nat.mul_div_cancel _ dyadic_pos, Nat.add_sub_of_le hK]
  have step (i : ℕ) (hi : i < K) : A i + 1 ≤ A (i+1) := by
    have h := Nat.div_le_div_right (c := dyadicM) (Nat.mul_le_mul_left (dyadicM - K) (hc i hi))
    unfold A dyadicAnchor
    omega
  have mono := fun i hi => (Nat.le_succ _).trans (step i hi)
  refine ⟨a0, aK, fun i hi => ⟨step i hi, (bounded_mono A mono hi (le_refl K)).trans_eq aK⟩,
    fun i hi => by unfold d; have := step i hi; omega, ?_, ?_⟩
  · simpa only [a0, add_zero, aK] using sum_steps A K mono
  · intro i hi
    exact anchor_error dyadic_pos (hc i hi) (mono i hi)

/-- Half-open cells work for ticket, response and cumulative probability grids alike. -/
private lemma grid_owner {α : Type} [LinearOrder α] {n : ℕ} (b : Fin (n+1) → α)
    (hb : StrictMono b) (x : α) (hl : b 0 ≤ x) (hu : x < b (Fin.last n)) :
    ∃! i : Fin n, b i.castSucc ≤ x ∧ x < b i.succ := by
  let S := univ.filter (fun j => b j ≤ x)
  have hs : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
  let k := S.max' hs
  have hk : b k ≤ x := (mem_filter.mp (S.max'_mem hs)).2
  have hkn : k < Fin.last n := hb.lt_iff_lt.mp (hk.trans_lt hu)
  let i : Fin n := ⟨k.val, hkn⟩
  have hi : x < b i.succ := by
    by_contra! h
    have e : i.succ ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (not_le_of_gt (Fin.castSucc_lt_succ (i := i))) e
  refine ⟨i, ⟨hk, hi⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  have e := hb.lt_iff_lt.mp (hj.trans_lt hi)
  have e' : i.castSucc < j.succ := hb.lt_iff_lt.mp (hk.trans_lt hj')
  change j.val < i.val + 1 at e
  change i.val < j.val + 1 at e'
  exact Fin.ext (by omega)

theorem unique_ticket : PriorFittedNetworkSpec.unique_ticket := by
  intro K A h0 hK h
  let b (i : Fin (K+1)) := A i.val
  have hb : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun i => h i i.isLt
  refine ⟨fun t ht => grid_owner b hb t ?_ ?_, fun _ => Nat.card_Ico _ _⟩
  · exact h0.trans_le (Nat.zero_le _)
  · exact ht.trans_eq hK.symm

private lemma rank_by_division (m a M : ℕ) (hm : 0 < m) (ha : a < M) :
    let k := m - m * a / M
    k = ⌈(m : ℝ) * (1 - (a : ℝ) / M)⌉₊ ∧ 1 ≤ k ∧ k ≤ m := by
  intro k
  have hM : 0 < M := by omega
  have hd : m * a / M < m := (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mul_lt_mul_of_pos_left ha hm)
  have hk : 1 ≤ k := Nat.sub_pos_of_lt hd
  refine ⟨?_, hk, Nat.sub_le _ _⟩
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have h₁ : (↑(m*a/M) : ℝ) * M ≤ (m : ℝ) * a := by
    exact_mod_cast Nat.div_mul_le_self (m*a) M
  have h₂ : (m : ℝ) * a < (M : ℝ) * (↑(m*a/M) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (m*a) hM
  symm
  rw [Nat.ceil_eq_iff (by omega : k ≠ 0), Nat.cast_sub hk, Nat.cast_one, show
    (k : ℝ) = m - (↑(m*a/M) : ℝ) from Nat.cast_sub hd.le]
  constructor <;> field_simp <;> linarith

theorem dyadic_order_rank : PriorFittedNetworkSpec.dyadic_order_rank := by
  intro n a _ _ _ ha
  simpa only [Conformal.orderRank, Nat.cast_add, Nat.cast_one] using
    rank_by_division (n+1) a dyadicM (Nat.succ_pos _) ha

/-! ## Total variation certificates -/

private lemma cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem integer_tv_iff : PriorFittedNetworkSpec.integer_tv_iff := by
  intro K N Q A B Z S D p q hz hs hb
  have hz' : (0 : ℝ) < Z := by exact_mod_cast hz
  have hs' : (0 : ℝ) < S := by exact_mod_cast hs
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have hd : (D : ℝ) = (S : ℝ) * Z * ∑ i, |p i - q i| := by
    unfold D
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [cast_dist, Nat.cast_mul, Nat.cast_mul, ← abs_of_pos (mul_pos hs' hz'), ← abs_mul]
    unfold p q
    congr 1
    field_simp
  have he : finiteTv p q = (D : ℝ) / (2 * S * Z) := by
    rw [hd, finiteTv]
    field_simp
  refine ⟨he, ?_⟩
  rw [he, div_le_div_iff₀ (by positivity) hb', mul_comm (D : ℝ),
    show (A : ℝ) * (2 * S * Z) = 2 * A * S * Z by ring]
  norm_cast

private lemma tv_at_most_one {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    finiteTv p q ≤ 1 := by
  have h : (∑ i, |p i - q i|) ≤ ∑ i, (p i + q i) := by
    refine sum_le_sum fun i _ => ?_
    simpa [abs_of_nonneg (hp i), abs_of_nonneg (hq i)] using abs_sub (p i) (q i)
  rw [sum_add_distrib, hp1, hq1] at h
  unfold finiteTv
  linarith

private lemma tv_convex {K : ℕ} (p r s q : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ i, p i = (1 - t) * r i + t * s i) :
    finiteTv p q ≤ (1 - t) * finiteTv r q + t * finiteTv s q := by
  have hsum : (∑ i, |p i - q i|) ≤ ∑ i, ((1 - t) * |r i - q i| + t * |s i - q i|) := by
    refine sum_le_sum fun i _ => ?_
    rw [h, show (1 - t) * r i + t * s i - q i =
      (1 - t) * (r i - q i) + t * (s i - q i) by ring]
    simpa only [abs_mul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht')] using
      abs_add_le ((1 - t) * (r i - q i)) (t * (s i - q i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  unfold finiteTv
  linarith

theorem omitted_family_tv : PriorFittedNetworkSpec.omitted_family_tv := by
  intro K r s q L U z u eps hr hr1 hs hs1 hq hq1 hL hz hu hU _ he htv p
  have hz' := hL.trans_le hz
  have hU' := hu.trans hU
  have hzu : 0 < z + u := by positivity
  let t := u / (z + u)
  have ht : 0 ≤ t := div_nonneg hu hzu.le
  have ht' : t ≤ 1 := (div_le_one hzu).mpr (by linarith)
  have hb : t ≤ U / (L + U) := by
    unfold t
    rw [div_le_div_iff₀ hzu (by positivity : 0 < L + U)]
    nlinarith [mul_le_mul hU hz hL.le hU']
  have hp (i) : p i = (1 - t) * r i + t * s i := by
    unfold p t
    field_simp
    ring
  have bound (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) (hg1 : ∑ i, g i = 1) :
      finiteTv p g ≤ (1 - t) * finiteTv r g + t :=
    (tv_convex p r s g ht ht' hp).trans (add_le_add le_rfl
      (mul_le_of_le_one_right ht (tv_at_most_one s g hs hs1 hg hg1)))
  refine ⟨fun i => div_nonneg (add_nonneg (mul_nonneg hz'.le (hr i)) (mul_nonneg hu (hs i)))
    hzu.le, ?_, ?_, ?_⟩
  · simp_rw [hp, sum_add_distrib, ← mul_sum, hr1, hs1]
    ring
  · have h := bound r hr hr1
    rw [show finiteTv r r = 0 by simp [finiteTv], mul_zero, zero_add] at h
    exact h.trans hb
  · apply (bound q hq hq1).trans
    linarith [mul_le_mul_of_nonneg_left htv (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)]

/-! ## Balanced coupling -/

private lemma prefix_step {α : Type} [AddCommMonoid α] {K : ℕ} (w : Fin K → α) (i : Fin K) :
    (∑ j ∈ univ.filter (fun j : Fin K => j.val < i.val + 1), w j) =
    (∑ j ∈ univ.filter (fun j : Fin K => j.val < i.val), w j) + w i := by
  have he : univ.filter (fun j : Fin K => j.val < i.val + 1) =
      insert i (univ.filter (fun j : Fin K => j.val < i.val)) := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  rw [he, sum_insert (by simp), add_comm]

/-- The overlap with a fixed interval is a difference of clipped prefix lengths. -/
private lemma overlap_sum {n : ℕ} (P : ℕ → ℕ) (h0 : P 0 = 0)
    (hp : ∀ i, i < n → P i ≤ P (i+1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P n) :
    (∑ i : Fin n, (min b (P (i.val+1)) - max a (P i.val))) = b - a := by
  let F (i : ℕ) := min b (P i) - a
  have hf (i) (hi : i < n) : F i ≤ F (i+1) :=
    Nat.sub_le_sub_right (min_le_min_left _ (hp i hi)) _
  calc
    _ = ∑ i : Fin n, (F (i.val+1) - F i.val) := by
      refine sum_congr rfl fun i _ => ?_
      unfold F
      have := hp i i.isLt
      omega
    _ = b - a := by
      rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1) - F i)]
      simpa [F, h0, min_eq_left hb] using sum_steps F n hf

theorem balanced_coupling_preserves_marginals :
    PriorFittedNetworkSpec.balanced_coupling_preserves_marginals := by
  intro R K M d w σ _ hd hM hw W B D
  have h0 : B 0 = 0 := by simp [B]
  have hK : B K = R * W := by simp [B, W, Finset.filter_true_of_mem]
  have hs (i : Fin K) : B (i.val+1) = B i.val + R * w i := by
    unfold B
    rw [prefix_step, Nat.mul_add]
  have hm (i : ℕ) (hi : i < K) : B i ≤ B (i+1) :=
    (Nat.le_add_right _ _).trans_eq (hs ⟨i, hi⟩).symm
  have hdw (i) : d i - w i + w i = d i := by have := hw i; omega
  refine ⟨fun r i => ?_, fun r => ?_, fun i => ?_⟩
  · have := hd i
    have := hw i
    unfold D
    omega
  · have hr := Nat.mul_le_mul_right W (show (σ r).val + 1 ≤ R from (σ r).isLt)
    have ho := overlap_sum B h0 hm (Nat.mul_le_mul_right W (Nat.le_succ (σ r).val))
      (hr.trans_eq hK.symm)
    conv_rhs at ho => rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    unfold D balancedOverlap
    rw [sum_add_distrib, ho, ← hM]
    unfold W
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => hdw i
  · have hb := (bounded_mono B hm (show i.val+1 ≤ K from i.isLt) le_rfl).trans_eq hK
    have ho := overlap_sum (n := R) (fun s => s * W) (zero_mul _)
      (fun s _ => Nat.mul_le_mul_right W (Nat.le_succ s)) (hm i i.isLt) hb
    conv_rhs at ho => rw [hs, Nat.add_sub_cancel_left]
    unfold D
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Equiv.sum_comp σ (fun s => balancedOverlap W s.val (B i.val) (B (i.val+1)))]
    have hov : (∑ s : Fin R, balancedOverlap W s.val (B i.val) (B (i.val+1))) = R * w i := by
      simpa only [balancedOverlap, min_comm, max_comm] using ho
    rw [hov, ← Nat.mul_add, hdw]

/-! ## The continuous bar law

Use the same half-open grid twice, first for responses and then for probability levels.
The two exterior cells are handled by reflection and translation of the same tail.
-/

section Bar
variable {J : ℕ} (B : BarSpec J)

private lemma cell_cases {P : Fin (J+2) → Prop} (left : P 0)
    (mid : ∀ i : Fin J, P i.castSucc.succ) (right : P (Fin.last (J+1))) : ∀ k, P k :=
  Fin.cases left (Fin.lastCases right mid)

private lemma cell_left : barCell B 0 = Set.Iio (B.b 0) := by
  simp [barCell]

private lemma cell_right : barCell B (Fin.last (J+1)) = Set.Ici (B.b (Fin.last J)) := by
  simp [barCell, Fin.last]

private lemma cell_middle (i : Fin J) :
    barCell B i.castSucc.succ = Set.Ico (B.b i.castSucc) (B.b i.succ) := by
  have h : i.val ≠ J := i.isLt.ne
  simp [barCell, h, Fin.castSucc, Fin.succ]
  rfl

private lemma bar_measurable (k : Fin (J+2)) : MeasurableSet (barCell B k) := by
  revert k
  apply cell_cases
  · rw [cell_left]; exact measurableSet_Iio
  · intro i; rw [cell_middle]; exact measurableSet_Ico
  · rw [cell_right]; exact measurableSet_Ici

private lemma middle_bounds {i : Fin J} {u : ℝ} (h : B.b i.castSucc ≤ u ∧ u < B.b i.succ) :
    B.b 0 ≤ u ∧ u < B.b (Fin.last J) :=
  ⟨(B.hb.monotone (Fin.zero_le _)).trans h.1,
    h.2.trans_le (B.hb.monotone (Fin.le_last _))⟩

private lemma bar_partition (u : ℝ) : ∃! k, u ∈ barCell B k := by
  have hends := B.hb.monotone (Fin.zero_le (Fin.last J))
  by_cases hl : u < B.b 0
  · refine ⟨0, by simpa only [cell_left, Set.mem_Iio] using hl, ?_⟩
    apply cell_cases
    · exact fun _ => rfl
    · intro i hi
      rw [cell_middle] at hi
      exact (hl.not_ge (middle_bounds B hi).1).elim
    · simp only [cell_right, Set.mem_Ici]
      exact fun hu => (hl.not_ge (hends.trans hu)).elim
  by_cases hr : B.b (Fin.last J) ≤ u
  · refine ⟨Fin.last (J+1), by simpa only [cell_right, Set.mem_Ici] using hr, ?_⟩
    apply cell_cases
    · simp only [cell_left, Set.mem_Iio]; exact fun hu => (hl hu).elim
    · intro i hi
      rw [cell_middle] at hi
      exact (hr.not_gt (middle_bounds B hi).2).elim
    · exact fun _ => rfl
  obtain ⟨i, hi, huniq⟩ := grid_owner B.b B.hb u (le_of_not_gt hl) (lt_of_not_ge hr)
  refine ⟨i.castSucc.succ, by simpa only [cell_middle, Set.mem_Ico] using hi, ?_⟩
  apply cell_cases
  · simp only [cell_left, Set.mem_Iio]; exact fun hu => (hl hu).elim
  · intro j hj
    rw [cell_middle] at hj
    rw [huniq j hj]
  · simp only [cell_right, Set.mem_Ici]; exact fun hu => (hr hu).elim

private lemma grid_sum {b : Fin (J+1) → ℝ} (hb : StrictMono b) (v : Fin J → ℝ)
    {i : Fin J} {u : ℝ} (hi : b i.castSucc ≤ u ∧ u < b i.succ) :
    (∑ j, if b j.castSucc ≤ u ∧ u < b j.succ then v j else 0) = v i := by
  obtain ⟨k, _, hk⟩ := grid_owner b hb u ((hb.monotone (Fin.zero_le _)).trans hi.1)
    (hi.2.trans_le (hb.monotone (Fin.le_last _)))
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
  intro j _ hji
  exact ite_eq_right (fun hj => hji ((hk j hj).trans (hk i hi).symm))

private lemma middle_values {i : Fin J} {u : ℝ} (hi : B.b i.castSucc ≤ u ∧ u < B.b i.succ) :
    barDensity B u = B.w i.castSucc.succ / (B.b i.succ - B.b i.castSucc) ∧
    barCdf B u = barPrefix B (i.val+1) + B.w i.castSucc.succ * (u - B.b i.castSucc) /
      (B.b i.succ - B.b i.castSucc) := by
  obtain ⟨hl, hr⟩ := middle_bounds B hi
  constructor
  · unfold barDensity
    dsimp only
    erw [ite_eq_right hl.not_gt, dite_eq_right hr.not_ge]
    exact grid_sum B.hb (fun j => B.w j.castSucc.succ / (B.b j.succ - B.b j.castSucc)) hi
  · unfold barCdf
    dsimp only
    erw [ite_eq_right hl.not_gt, ite_eq_right hr.not_ge]
    exact grid_sum B.hb (fun j => barPrefix B (j.val+1) + B.w j.castSucc.succ *
      (u - B.b j.castSucc) / (B.b j.succ - B.b j.castSucc)) hi

private lemma density_left {u : ℝ} (h : u < B.b 0) :
    barDensity B u = B.w 0 * lomaxPdf B.lamL B.nuL (B.b 0 - u) := by
  unfold barDensity
  exact ite_eq_left h

private lemma density_right {u : ℝ} (h : B.b (Fin.last J) ≤ u) :
    barDensity B u = B.w (Fin.last (J+1)) * lomaxPdf B.lamR B.nuR (u - B.b (Fin.last J)) := by
  have hl := (B.hb.monotone (Fin.zero_le _)).trans h
  unfold barDensity
  dsimp only
  erw [ite_eq_right hl.not_gt, dite_eq_left h]
  rfl

private lemma pdf_pos {l d : ℝ} {n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (hd : 0 ≤ d) :
    0 < lomaxPdf l n d := by
  have hn' : 0 < n := by omega
  exact mul_pos (div_pos (by positivity) hl) (surv_pos hl hd (n+1))

private lemma density_pos (u : ℝ) : 0 < barDensity B u := by
  obtain ⟨k, hk⟩ := (bar_partition B u).exists
  revert k
  apply cell_cases
  · rw [cell_left]
    intro h
    rw [density_left B h]
    exact mul_pos (B.hw_pos _) (pdf_pos B.hlamL B.hnuL (sub_nonneg.mpr (le_of_lt h)))
  · intro i
    rw [cell_middle]
    intro h
    rw [(middle_values B h).1]
    exact div_pos (B.hw_pos _) (sub_pos.mpr (B.hb Fin.castSucc_lt_succ))
  · rw [cell_right]
    intro h
    rw [density_right B h]
    exact mul_pos (B.hw_pos _) (pdf_pos B.hlamR B.hnuR (sub_nonneg.mpr h))

private lemma pdf_integral {l d : ℝ} {n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (hd : 0 ≤ d) :
    ∫ t in Set.Ioi d, lomaxPdf l n t = lomaxSurv l n d := by
  have hn' : 0 < n := by omega
  change ∫ t in Set.Ioi d, ((n : ℝ) / l) * lomaxSurv l (n+1) t = _
  rw [integral_const_mul, (surv_integral hl hn' hd).2]
  field_simp

private lemma left_mass {u : ℝ} (hu : u ≤ B.b 0) :
    ∫ t in Set.Iio u, barDensity B t = B.w 0 * lomaxSurv B.lamL B.nuL (B.b 0 - u) := by
  rw [← pdf_integral B.hlamL B.hnuL (sub_nonneg.mpr hu),
    ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self _ volume (B.b 0), ← integral_const_mul,
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t < u
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show B.b 0 - t ∈ Set.Ioi (B.b 0 - u)
      from sub_lt_sub_left h _), density_left B (h.trans_le hu)]
  simp [Set.indicator, h]

private lemma right_mass {u : ℝ} (hu : B.b (Fin.last J) ≤ u) :
    ∫ t in Set.Ioi u, barDensity B t =
      B.w (Fin.last (J+1)) * lomaxSurv B.lamR B.nuR (u - B.b (Fin.last J)) := by
  conv_rhs =>
    rw [← pdf_integral B.hlamR B.hnuR (sub_nonneg.mpr hu),
      ← integral_indicator measurableSet_Ioi, ← integral_sub_right_eq_self _ (B.b (Fin.last J)),
      ← integral_const_mul]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : u < t
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem
      (show t - B.b (Fin.last J) ∈ Set.Ioi (u - B.b (Fin.last J)) from sub_lt_sub_right h _),
      density_right B (hu.trans h.le)]
  simp [Set.indicator, h]

private lemma middle_mass (i : Fin J) {u : ℝ}
    (hl : B.b i.castSucc ≤ u) (hr : u ≤ B.b i.succ) :
    ∫ t in Set.Ico (B.b i.castSucc) u, barDensity B t =
      B.w i.castSucc.succ * (u - B.b i.castSucc) / (B.b i.succ - B.b i.castSucc) := by
  rw [setIntegral_congr_fun (g := fun _ => B.w i.castSucc.succ / (B.b i.succ - B.b i.castSucc))
    measurableSet_Ico (fun _ ht => (middle_values B ⟨ht.1, ht.2.trans_le hr⟩).1),
    setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hl), smul_eq_mul]
  ring

private lemma cell_mass (k : Fin (J+2)) : ∫ t in barCell B k, barDensity B t = B.w k := by
  revert k
  apply cell_cases
  · rw [cell_left, left_mass B le_rfl]
    simp [lomaxSurv]
  · intro i
    have h := B.hb (Fin.castSucc_lt_succ (i := i))
    rw [cell_middle, middle_mass B i h.le le_rfl, mul_div_cancel_right₀ _ (sub_pos.mpr h).ne']
  · rw [cell_right, integral_Ici_eq_integral_Ioi, right_mass B le_rfl]
    simp [lomaxSurv]

private lemma unit_mass : ∫ t, barDensity B t = 1 := by
  have hu : ⋃ k, barCell B k = Set.univ := by
    exact Set.eq_univ_of_forall (fun t => Set.mem_iUnion.mpr (bar_partition B t).exists)
  have hd : Pairwise (fun i j => Disjoint (barCell B i) (barCell B j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun t hi hj => h ((bar_partition B t).unique hi hj)
  have hi (k) : IntegrableOn (barDensity B) (barCell B k) :=
    integrable_of_mass (cell_mass B k) (B.hw_pos k)
  simpa only [hu, setIntegral_univ, cell_mass, B.hw_sum] using
    integral_iUnion_fintype (bar_measurable B) hd hi

private def level (i : Fin (J+1)) := barPrefix B (i.val+1)

private lemma level_zero : level B 0 = B.w 0 := by
  have h := prefix_step B.w 0
  simpa [level, barPrefix] using h

private lemma level_last : level B (Fin.last J) = 1 - B.w (Fin.last (J+1)) := by
  rw [eq_sub_iff_add_eq]
  have h := prefix_step B.w (Fin.last (J+1))
  simp only [Fin.val_last] at h
  have he : univ.filter (fun j : Fin (J+2) => j.val < J+2) = univ :=
    filter_true_of_mem fun j _ => j.isLt
  change barPrefix B (J+1) + B.w (Fin.last (J+1)) = 1
  unfold barPrefix
  rw [← h, he, B.hw_sum]

private lemma level_step (i : Fin J) :
    level B i.succ = level B i.castSucc + B.w i.castSucc.succ :=
  prefix_step B.w i.castSucc.succ

private lemma level_mono : StrictMono (level B) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [level_step]
  exact lt_add_of_pos_right _ (B.hw_pos _)

private lemma cumulative_diff {f : ℝ → ℝ} (hf : Integrable f) {a b : ℝ} (h : a ≤ b) :
    ∫ t in Set.Iic b, f t = (∫ t in Set.Iic a, f t) + ∫ t in Set.Ico a b, f t := by
  rw [← sub_eq_iff_eq_add', intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le h, integral_Ico_eq_integral_Ioc]

private lemma mass_at_grid (hf : Integrable (barDensity B)) (i : Fin (J+1)) :
    ∫ t in Set.Iic (B.b i), barDensity B t = level B i := by
  induction i using Fin.induction with
  | zero =>
    rw [level_zero, integral_Iic_eq_integral_Iio, ← cell_left, cell_mass]
  | succ i ih =>
    rw [cumulative_diff hf (B.hb (Fin.castSucc_lt_succ (i := i))).le, ih,
      ← cell_middle, cell_mass, level_step]

private lemma cdf_left {u : ℝ} (h : u < B.b 0) :
    barCdf B u = B.w 0 * lomaxSurv B.lamL B.nuL (B.b 0 - u) := by
  unfold barCdf
  exact ite_eq_left h

private lemma cdf_right {u : ℝ} (h : B.b (Fin.last J) ≤ u) :
    barCdf B u = 1 - B.w (Fin.last (J+1)) * lomaxSurv B.lamR B.nuR (u - B.b (Fin.last J)) := by
  have hl := (B.hb.monotone (Fin.zero_le _)).trans h
  unfold barCdf
  dsimp only
  erw [ite_eq_right hl.not_gt, ite_eq_left h]
  rfl

private lemma cdf_integral (hf : Integrable (barDensity B)) (u : ℝ) :
    barCdf B u = ∫ t in Set.Iic u, barDensity B t := by
  by_cases hl : u < B.b 0
  · rw [cdf_left B hl, integral_Iic_eq_integral_Iio, left_mass B hl.le]
  by_cases hr : B.b (Fin.last J) ≤ u
  · rw [cdf_right B hr, ← right_mass B hr, sub_eq_iff_eq_add, ← unit_mass B]
    exact (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
  obtain ⟨i, hi⟩ := (grid_owner B.b B.hb u (le_of_not_gt hl) (lt_of_not_ge hr)).exists
  rw [(middle_values B hi).2, cumulative_diff hf hi.1, mass_at_grid B hf, middle_mass B i hi.1 hi.2.le]
  rfl

private lemma cdf_regular {f F : ℝ → ℝ} (hf : Integrable f) (hp : ∀ t, 0 < f t)
    (he : ∀ u, F u = ∫ t in Set.Iic u, f t) : StrictMono F ∧ Continuous F := by
  constructor
  · intro a b hab
    rw [he, he, cumulative_diff hf hab.le]
    apply lt_add_of_pos_right
    apply (integral_pos_iff_support_of_nonneg (fun t => (hp t).le) hf.integrableOn).mpr
    have hu : Function.support f = Set.univ :=
      Set.eq_univ_of_forall (fun t => (hp t).ne')
    rw [hu, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  · have eq : F = fun b => (∫ t in (0 : ℝ)..b, f t) + F 0 := by
      funext b
      rw [he, he, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
        sub_add_cancel]
    rw [eq]
    exact (hf.continuous_primitive 0).add continuous_const

private lemma invert_tail {l w p : ℝ} {n : ℕ} (hl : 0 < l) (hn : 2 ≤ n) (hp : 0 < p)
    (hw : p ≤ w) :
    let d := l * ((w / p) ^ ((1 : ℝ) / n) - 1)
    0 ≤ d ∧ (p < w → 0 < d) ∧ w * lomaxSurv l n d = p := by
  intro d
  have hn' : 0 < n := by omega
  have hw' := hp.trans_le hw
  have he : 0 < (1 : ℝ) / n := by positivity
  refine ⟨mul_nonneg hl.le (sub_nonneg.mpr (Real.one_le_rpow
    ((one_le_div hp).mpr hw) he.le)), ?_, ?_⟩
  · intro h
    exact mul_pos hl (sub_pos.mpr (Real.one_lt_rpow ((one_lt_div hp).mpr h) he))
  · unfold d lomaxSurv
    rw [mul_div_cancel_left₀ _ hl.ne', add_sub_cancel, one_div,
      Real.rpow_inv_natCast_pow (div_pos hw' hp).le hn'.ne', inv_div, mul_div_cancel₀ _ hw'.ne']

private lemma invert_middle {u v w a p : ℝ} (hu : u < v) (hw : 0 < w)
    (ha : a ≤ p) (hp : p < a + w) :
    let x := u + (v - u) * (p - a) / w
    (u ≤ x ∧ x < v) ∧ a + w * (x - u) / (v - u) = p := by
  intro x
  have hd := sub_pos.mpr hu
  refine ⟨⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hd.le (sub_nonneg.mpr ha)) hw.le),
    ?_⟩, ?_⟩
  · unfold x
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hw]
    exact mul_lt_mul_of_pos_left (by linarith) hd
  · unfold x
    rw [add_sub_cancel_left]
    field_simp
    ring

private lemma quantile_middle {p : ℝ} (hl : B.w 0 ≤ p) (hr : p < 1 - B.w (Fin.last (J+1))) :
    barCdf B (barQuantile B p) = p := by
  obtain ⟨i, hi⟩ := (grid_owner (level B) (level_mono B) p
    (by rwa [level_zero]) (by rwa [level_last])).exists
  let x (j : Fin J) := B.b j.castSucc + (B.b j.succ - B.b j.castSucc) *
    (p - level B j.castSucc) / B.w j.castSucc.succ
  have hq : barQuantile B p = x i := by
    unfold barQuantile
    dsimp only
    erw [ite_eq_right hl.not_gt, ite_eq_right hr.not_ge]
    exact grid_sum (level_mono B) x hi
  have hv := invert_middle (B.hb (Fin.castSucc_lt_succ (i := i))) (B.hw_pos i.castSucc.succ)
    hi.1 (by rw [← level_step]; exact hi.2)
  rw [hq, (middle_values B hv.1).2]
  exact hv.2

private lemma quantile_inverse (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    barCdf B (barQuantile B p) = p := by
  by_cases hl : p < B.w 0
  · obtain ⟨_, hd, he⟩ := invert_tail B.hlamL B.hnuL hp hl.le
    unfold barQuantile
    dsimp only
    erw [ite_eq_left hl, cdf_left B (sub_lt_self _ (hd hl)), sub_sub_cancel]
    exact he
  by_cases hr : 1 - B.w (Fin.last (J+1)) ≤ p
  · have hw : 1 - p ≤ B.w (Fin.last (J+1)) := sub_le_comm.mp hr
    obtain ⟨hd, _, he⟩ := invert_tail B.hlamR B.hnuR (sub_pos.mpr hp') hw
    unfold barQuantile
    dsimp only
    erw [ite_eq_right hl, ite_eq_left hr, cdf_right B (le_add_of_nonneg_right hd),
      add_sub_cancel_left, he, sub_sub_cancel]
  exact quantile_middle B (le_of_not_gt hl) (lt_of_not_ge hr)

end Bar

theorem bar_law : PriorFittedNetworkSpec.bar_law := by
  intro J B
  have hi := integrable_of_mass (unit_mass B) one_pos
  have hc := cdf_integral B hi
  obtain ⟨hm, hcont⟩ := cdf_regular hi (density_pos B) hc
  refine ⟨bar_partition B, density_pos B, hi, cell_mass B, unit_mass B, hc, hm, hcont, ?_⟩
  intro p hp hp'
  have he := quantile_inverse B p hp hp'
  exact ⟨he, fun u => by rw [← hm.le_iff_le, he]⟩

end CascadeVNext.PriorFittedNetwork

