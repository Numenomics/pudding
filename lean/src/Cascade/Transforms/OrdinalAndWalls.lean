import Cascade.Specs.EnginePhase1Spec

/-!
# Wall charts, ordered cutpoints and interval enclosures
(`numenomics-ir/src/planner/{walls,ordinal}.rs`, `numenomics-ir/src/interval.rs`,
`numenomics-cert-pdmp/src/enclosure.rs`)

Proves the frozen `CascadeVNext.Spec` statements of section 3: the sigmoid support chart
that removes the non-decision-time wall (bijection, exact Jacobian, change of variables),
the ordered-simplex prefix recursion behind the ordinal cutpoint collapse (positivity,
monotonicity, the fundamental-theorem identity that makes the backward sampler exact, the
telescoping normalisation), and soundness of the outward-rounded interval primitives.
-/

noncomputable section

namespace CascadeVNext.OrdinalAndWalls

open CascadeVNext Real MeasureTheory
open scoped BigOperators

/-! ## Wall charts -/

theorem wall_chart_deriv : Spec.wall_chart_deriv := by
  intro m h hm
  refine ⟨?_, mul_pos (mul_pos hm (Real.sigmoid_pos h)) (Real.sigmoid_pos (-h))⟩
  have hd : HasDerivAt (fun y : ℝ => m * Real.sigmoid y)
      (m * (Real.sigmoid h * (1 - Real.sigmoid h))) h :=
    (Real.hasDerivAt_sigmoid h).const_mul m
  have hval : m * (Real.sigmoid h * (1 - Real.sigmoid h))
      = m * Real.sigmoid h * Real.sigmoid (-h) := by
    rw [Real.sigmoid_neg]
    ring
  exact hval ▸ hd

theorem wall_chart_support : Spec.wall_chart_support := by
  intro m h rt hm hrt
  refine ⟨mul_pos hm (Real.sigmoid_pos h), lt_of_lt_of_le ?_ hrt⟩
  have := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one h) hm
  rwa [mul_one] at this

theorem wall_chart_bijection : Spec.wall_chart_bijection := by
  intro m hm
  refine ⟨fun h _ => ?_, fun a _ b _ hab => ?_, fun y hy => ?_⟩
  · exact wall_chart_support m h m hm le_rfl
  · exact Real.sigmoid_injective (mul_left_cancel₀ hm.ne' hab)
  · have hmem : y / m ∈ Set.range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos hy.1 hm, (div_lt_one hm).mpr hy.2⟩
    obtain ⟨h, hh⟩ := hmem
    refine ⟨h, Set.mem_univ _, ?_⟩
    show m * Real.sigmoid h = y
    rw [hh, mul_div_cancel₀ _ hm.ne']

theorem wall_chart_subst : Spec.wall_chart_subst := by
  intro m c0 c1 h hm hc
  have harg : c0 + c1 * Walls.zOf m c0 c1 h = Real.log m + Real.log (Real.sigmoid h) := by
    unfold Walls.zOf
    rw [mul_div_cancel₀ _ hc]
    ring
  rw [harg, Real.exp_add, Real.exp_log hm, Real.exp_log (Real.sigmoid_pos h)]
  rfl

theorem wall_chart_log_jacobian : Spec.wall_chart_log_jacobian := by
  intro m c0 c1 h _ hc
  have hs : Real.sigmoid h ≠ 0 := (Real.sigmoid_pos h).ne'
  refine ⟨?_, ?_⟩
  · have hlog : HasDerivAt (fun y : ℝ => Real.log (Real.sigmoid y))
        (Real.sigmoid h * (1 - Real.sigmoid h) / Real.sigmoid h) h :=
      (Real.hasDerivAt_sigmoid h).log hs
    have hz : HasDerivAt (fun y : ℝ => (Real.log m + Real.log (Real.sigmoid y) - c0) / c1)
        (Real.sigmoid h * (1 - Real.sigmoid h) / Real.sigmoid h / c1) h :=
      ((hlog.const_add (Real.log m)).sub_const c0).div_const c1
    have hval : Real.sigmoid h * (1 - Real.sigmoid h) / Real.sigmoid h / c1
        = Real.sigmoid (-h) / c1 := by
      rw [Real.sigmoid_neg, mul_div_assoc, mul_div_cancel₀ _ hs]
    exact hval ▸ hz
  · unfold Walls.logJac
    rw [Real.log_abs, Real.log_div (Real.sigmoid_pos (-h)).ne' hc, Real.log_pow]
    push_cast
    ring

theorem wall_chart_pullback : Spec.wall_chart_pullback := by
  intro m f hm
  have hbij := wall_chart_bijection m hm
  have key := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    (f := Walls.ndt m) (f' := fun h => m * Real.sigmoid h * Real.sigmoid (-h))
    MeasurableSet.univ (fun x _ => (wall_chart_deriv m x hm).1.hasDerivWithinAt) hbij.injOn f
  rw [hbij.image_eq, Measure.restrict_univ] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, abs_of_pos (wall_chart_deriv m x hm).2]

/-! ## Ordered-cutpoint prefix recursion -/

section Prefix

variable (w : ℕ → ℝ → ℝ) (lo : ℝ)

private lemma prefixH_succ (j : ℕ) (t : ℝ) :
    Ordinal.prefixH w lo (j + 1) t = ∫ s in lo..t, w j s * Ordinal.prefixH w lo j s := rfl

/-- Continuity of every prefix integral, and the fundamental-theorem derivative. -/
private lemma prefix_continuous (hw : ∀ j, Continuous (w j)) :
    ∀ j, Continuous (Ordinal.prefixH w lo j) := by
  intro j
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have hg : Continuous fun s => w j s * Ordinal.prefixH w lo j s := (hw j).mul ih
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : HasDerivAt (fun u => ∫ s in lo..u, w j s * Ordinal.prefixH w lo j s)
        (w j t * Ordinal.prefixH w lo j t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    exact hd.continuousAt

private lemma integrand_continuous (hw : ∀ j, Continuous (w j)) (j : ℕ) :
    Continuous fun s => w j s * Ordinal.prefixH w lo j s :=
  (hw j).mul (prefix_continuous w lo hw j)

end Prefix

theorem prefix_hasDerivAt : Spec.prefix_hasDerivAt := by
  intro w lo hw j t
  have hg := integrand_continuous w lo hw j
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem prefix_nonneg : Spec.prefix_nonneg := by
  intro w lo _ hpos j
  induction j with
  | zero => exact fun _ _ => zero_le_one
  | succ j ih =>
    intro t ht
    rw [prefixH_succ]
    exact intervalIntegral.integral_nonneg ht fun u hu => mul_nonneg (hpos j u) (ih u hu.1)

theorem prefix_mono : Spec.prefix_mono := by
  intro w lo hw hpos j
  cases j with
  | zero => exact fun _ _ _ _ _ => le_rfl
  | succ j =>
    intro a ha b _ hab
    have hg := integrand_continuous w lo hw j
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := MeasureTheory.volume) lo a)
      (hg.intervalIntegrable (μ := MeasureTheory.volume) a b)
    have hnn : 0 ≤ ∫ s in a..b, w j s * Ordinal.prefixH w lo j s :=
      intervalIntegral.integral_nonneg hab fun u hu =>
        mul_nonneg (hpos j u) (prefix_nonneg w lo hw hpos j u (le_trans ha hu.1))
    show Ordinal.prefixH w lo (j + 1) a ≤ Ordinal.prefixH w lo (j + 1) b
    rw [prefixH_succ, prefixH_succ]
    linarith

theorem prefix_pos : Spec.prefix_pos := by
  intro w lo hw hpos j
  induction j with
  | zero => exact fun _ _ => one_pos
  | succ j ih =>
    intro t ht
    rw [prefixH_succ]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((integrand_continuous w lo hw j).intervalIntegrable _ _)
      (fun u hu => mul_pos (hpos j u) (ih u hu.1)) ht

theorem prefix_backward_normalized : Spec.prefix_backward_normalized := by
  intro w lo hw hpos j u hu
  rw [intervalIntegral.integral_div, ← prefixH_succ]
  exact div_self (prefix_pos w lo hw hpos (j + 1) u hu).ne'

theorem prefix_telescoping : Spec.prefix_telescoping := by
  intro w lo m s
  induction m with
  | zero =>
    intro _
    simp [Ordinal.prefixH]
  | succ m ih =>
    intro h
    have h1 := h m (Nat.le_succ m)
    have h2 := h (m + 1) le_rfl
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      ih fun j hj => h j (Nat.le_succ_of_le hj)]
    field_simp

theorem prefix_uniform : Spec.prefix_uniform := by
  intro lo j
  induction j with
  | zero =>
    intro t
    simp [Ordinal.prefixH]
  | succ j ih =>
    intro t
    have hfact : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hrew : Ordinal.prefixH (fun _ _ => 1) lo (j + 1) t
        = ∫ s in lo..t, (s - lo) ^ j / (j.factorial : ℝ) := by
      rw [prefixH_succ]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [ih s, one_mul]
    have hderiv : ∀ s ∈ Set.uIcc lo t,
        HasDerivAt (fun s : ℝ => (s - lo) ^ (j + 1) / ((j + 1).factorial : ℝ))
          ((s - lo) ^ j / (j.factorial : ℝ)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => s - lo) 1 s := (hasDerivAt_id' s).sub_const lo
      have h2 := (h1.fun_pow (j + 1)).div_const ((j + 1).factorial : ℝ)
      refine h2.congr_deriv ?_
      rw [hfact, Nat.add_sub_cancel]
      push_cast
      field_simp
    have hint : IntervalIntegrable (fun s : ℝ => (s - lo) ^ j / (j.factorial : ℝ))
        MeasureTheory.volume lo t :=
      (by fun_prop : Continuous fun s : ℝ => (s - lo) ^ j / (j.factorial : ℝ)).intervalIntegrable
        _ _
    rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

/-! ## Interval enclosures -/

theorem interval_add_sound : Spec.interval_add_sound := by
  intro R I J a b ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  exact And.intro ((R.dn_le _).trans (add_le_add ha1 hb1))
    ((add_le_add ha2 hb2).trans (R.le_up _))

theorem interval_sub_sound : Spec.interval_sub_sound := by
  intro R I J a b ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  exact And.intro ((R.dn_le _).trans (sub_le_sub ha1 hb2))
    ((sub_le_sub ha2 hb1).trans (R.le_up _))

theorem interval_neg_sound : Spec.interval_neg_sound := by
  intro I a ha
  obtain ⟨ha1, ha2⟩ := ha
  exact And.intro (neg_le_neg ha2) (neg_le_neg ha1)

/-- A product with one factor in `[l, h]` lies between the two endpoint products. -/
private lemma mul_between {l h x : ℝ} (c : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    min (l * c) (h * c) ≤ x * c ∧ x * c ≤ max (l * c) (h * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_iff.mpr (Or.inl (mul_le_mul_of_nonneg_right hl hc)),
      le_max_iff.mpr (Or.inr (mul_le_mul_of_nonneg_right hh hc))⟩
  · exact ⟨min_le_iff.mpr (Or.inr (mul_le_mul_of_nonpos_right hh hc)),
      le_max_iff.mpr (Or.inl (mul_le_mul_of_nonpos_right hl hc))⟩

theorem interval_mul_sound : Spec.interval_mul_sound := by
  intro R I J a b ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hab1, hab2⟩ := mul_between b ha1 ha2
  obtain ⟨hl1, hl2⟩ := mul_between I.lo hb1 hb2
  obtain ⟨hh1, hh2⟩ := mul_between I.hi hb1 hb2
  have m1 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
      ≤ I.lo * J.lo :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
      ≤ I.lo * J.hi :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have m3 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
      ≤ I.hi * J.lo :=
    (min_le_left _ _).trans (min_le_right _ _)
  have m4 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
      ≤ I.hi * J.hi :=
    min_le_right _ _
  have M1 : I.lo * J.lo
      ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have M2 : I.lo * J.hi
      ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have M3 : I.hi * J.lo
      ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have M4 : I.hi * J.hi
      ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
    le_max_right _ _
  have hlow : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
      ≤ a * b := by
    rcases min_le_iff.mp hab1 with h | h
    · have h3 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
          ≤ min (J.lo * I.lo) (J.hi * I.lo) := le_min (by linarith) (by linarith)
      linarith
    · have h3 : min (min (min (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi)
          ≤ min (J.lo * I.hi) (J.hi * I.hi) := le_min (by linarith) (by linarith)
      linarith
  have hupp : a * b
      ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) := by
    rcases le_max_iff.mp hab2 with h | h
    · have h3 : max (J.lo * I.lo) (J.hi * I.lo)
          ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
        max_le (by linarith) (by linarith)
      linarith
    · have h3 : max (J.lo * I.hi) (J.hi * I.hi)
          ≤ max (max (max (I.lo * J.lo) (I.lo * J.hi)) (I.hi * J.lo)) (I.hi * J.hi) :=
        max_le (by linarith) (by linarith)
      linarith
  exact And.intro ((R.dn_le _).trans hlow) (hupp.trans (R.le_up _))

theorem interval_sq_sound : Spec.interval_sq_sound := by
  intro R I a ha
  obtain ⟨ha1, ha2⟩ := ha
  refine And.intro ?_ ?_
  · show (if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else max (R.dn (min (I.lo * I.lo) (I.hi * I.hi))) 0)
        ≤ a * a
    split_ifs with h
    · exact mul_self_nonneg a
    · refine max_le ((R.dn_le _).trans ?_) (mul_self_nonneg a)
      rw [not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact min_le_iff.mpr (Or.inl (mul_self_le_mul_self h.le ha1))
      · exact min_le_iff.mpr (Or.inr (by nlinarith))
  · show a * a ≤ R.up (max (I.lo * I.lo) (I.hi * I.hi))
    refine le_trans ?_ (R.le_up _)
    rcases le_total 0 a with h | h
    · exact le_max_iff.mpr (Or.inr (mul_self_le_mul_self h ha2))
    · exact le_max_iff.mpr (Or.inl (by nlinarith))

theorem interval_exp_sound : Spec.interval_exp_sound := by
  intro R I a ha
  obtain ⟨ha1, ha2⟩ := ha
  exact And.intro (max_le ((R.dn_le _).trans (Real.exp_le_exp.mpr ha1)) (Real.exp_pos a).le)
    ((Real.exp_le_exp.mpr ha2).trans (R.le_up _))

end CascadeVNext.OrdinalAndWalls
