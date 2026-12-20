import Cascade.Specs.Milestone4Spec
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Milestone 4, Slice 2 — CROWN-OS* Certified Evidence Verifier (`cert.rs:29–1191`)

Proves all 8 Slice 2 target statements of `Cascade.Milestone4Spec`:
- `intervalArithSound`
- `affineBoxMaxSound`
- `quadraticMinusAffineMaxSound`
- `millsRatioTailBound`
- `gaussianExteriorTailBound`
- `bspBoxCoverageSound`
- `crownCellIntegralBounds`
- `crownOsVerifierSound`
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Cascade.CrownCert

open Cascade

/-! ## Target 9: Interval arithmetic soundness -/

theorem intervalArithSound : Cascade.intervalArithSound := by
  intro a b x y hx hy
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- add
    unfold RealInterval.mem RealInterval.add
    exact ⟨by linarith, by linarith⟩
  · -- sub
    unfold RealInterval.mem RealInterval.sub
    exact ⟨by linarith, by linarith⟩
  · -- mul
    unfold RealInterval.mem RealInterval.mul
    dsimp only
    constructor
    · rcases le_total 0 y with hy0 | hy0
      · have hxy : a.lo * y ≤ x * y := by nlinarith
        rcases le_total 0 a.lo with ha0 | ha0
        · have h1 : a.lo * b.lo ≤ a.lo * y := by nlinarith
          exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans h1 hxy))
        · have h2 : a.lo * b.hi ≤ a.lo * y := by nlinarith
          exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans h2 hxy))
      · have hxy : a.hi * y ≤ x * y := by nlinarith
        rcases le_total 0 a.hi with ha0 | ha0
        · have h3 : a.hi * b.lo ≤ a.hi * y := by nlinarith
          exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans h3 hxy))
        · have h4 : a.hi * b.hi ≤ a.hi * y := by nlinarith
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans h4 hxy))
    · rcases le_total 0 y with hy0 | hy0
      · have hxy : x * y ≤ a.hi * y := by nlinarith
        rcases le_total 0 a.hi with ha0 | ha0
        · have h4 : a.hi * y ≤ a.hi * b.hi := by nlinarith
          exact le_trans hxy (le_trans h4 (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have h3 : a.hi * y ≤ a.hi * b.lo := by nlinarith
          exact le_trans hxy (le_trans h3 (le_trans (le_max_left _ _) (le_max_right _ _)))
      · have hxy : x * y ≤ a.lo * y := by nlinarith
        rcases le_total 0 a.lo with ha0 | ha0
        · have h2 : a.lo * y ≤ a.lo * b.hi := by nlinarith
          exact le_trans hxy (le_trans h2 (le_trans (le_max_right _ _) (le_max_left _ _)))
        · have h1 : a.lo * y ≤ a.lo * b.lo := by nlinarith
          exact le_trans hxy (le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  · -- sq
    unfold RealInterval.mem RealInterval.sq
    dsimp only
    constructor
    · split_ifs with h0
      · positivity
      · by_cases hlo : a.lo ≤ 0
        · have hhi : a.hi < 0 := by
            by_contra hc
            exact h0 ⟨hlo, le_of_not_gt hc⟩
          exact le_trans (min_le_right _ _) (by nlinarith)
        · have hlo' : 0 < a.lo := lt_of_not_ge hlo
          exact le_trans (min_le_left _ _) (by nlinarith)
    · rcases le_total 0 x with hx0 | hx0
      · exact le_trans (by nlinarith : x ^ 2 ≤ a.hi * a.hi) (le_max_right _ _)
      · exact le_trans (by nlinarith : x ^ 2 ≤ a.lo * a.lo) (le_max_left _ _)

/-! ## Target 10: Affine box maximization soundness -/

theorem affineBoxMaxSound : Cascade.affineBoxMaxSound := by
  intro d lo hi slope intercept x hx
  unfold vecDot
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  have hxj := hx j
  split_ifs with hs
  · nlinarith
  · nlinarith

/-! ## Target 11: Concave quadratic-minus-affine maximum on `[lo, hi]` -/

theorem quadraticMinusAffineMaxSound : Cascade.quadraticMinusAffineMaxSound := by
  intro q b a lo hi x hq hlo hhi
  dsimp only
  by_cases hq0 : 0 < q
  · set xs : ℝ := (b - a) / q
    have hsq : ∀ t : ℝ,
        (b - a) * t - (1 / 2 : ℝ) * q * t ^ 2 =
          (b - a) ^ 2 / (2 * q) - (1 / 2 : ℝ) * q * (t - xs) ^ 2 := by
      intro t
      have hqne : q ≠ 0 := ne_of_gt hq0
      simp only [xs]
      field_simp
      ring
    by_cases hmem : lo ≤ xs ∧ xs ≤ hi
    · split_ifs with hcond
      · refine le_trans ?_ (le_max_right _ _)
        rw [hsq x]
        have hnn : 0 ≤ (1 / 2 : ℝ) * q * (x - xs) ^ 2 := by positivity
        linarith
      · exact absurd ⟨hq0, hmem.1, hmem.2⟩ hcond
    · split_ifs with hcond
      · exact absurd ⟨hcond.2.1, hcond.2.2⟩ hmem
      · rw [not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · refine le_trans ?_ (le_max_left _ _)
          rw [hsq x, hsq lo]
          have h1 : 0 ≤ lo - xs := by linarith
          have h2 : lo - xs ≤ x - xs := by linarith
          have hsqle : (lo - xs) ^ 2 ≤ (x - xs) ^ 2 := by nlinarith
          nlinarith
        · refine le_trans ?_ (le_max_right _ _)
          rw [hsq x, hsq hi]
          have h1 : 0 ≤ xs - hi := by linarith
          have h2 : xs - hi ≤ xs - x := by linarith
          have hsqle : (hi - xs) ^ 2 ≤ (x - xs) ^ 2 := by nlinarith
          nlinarith
  · have hqeq : q = 0 := le_antisymm (le_of_not_gt hq0) hq
    split_ifs with hcond
    · exact absurd hcond.1 hq0
    · rw [hqeq]
      simp only [mul_zero, zero_mul, sub_zero]
      rcases le_total 0 (b - a) with hba | hba
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

/-! ## Target 12: 1D Gaussian Mills ratio upper bound -/

theorem millsRatioTailBound : Cascade.millsRatioTailBound := by
  intro q r hq hr
  let g : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * q * t ^ 2)
  let h : ℝ → ℝ := fun t => (t / r) * g t
  let F : ℝ → ℝ := fun t => -(g t) / (q * r)
  have hpoint : ∀ t ∈ Set.Ioi r,
      ENNReal.ofReal (g t) ≤ ENNReal.ofReal (h t) := by
    intro t ht
    have hrt : r < t := ht
    have h1 : (1 : ℝ) ≤ t / r := (one_le_div hr).mpr hrt.le
    have hgpos : 0 ≤ g t := (Real.exp_pos _).le
    exact ENNReal.ofReal_le_ofReal (by dsimp only [h]; nlinarith)
  have hstep1 :
      ∫⁻ t in Set.Ioi r, ENNReal.ofReal (g t) ∂volume ≤
        ∫⁻ t in Set.Ioi r, ENNReal.ofReal (h t) ∂volume := by
    exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
  refine hstep1.trans ?_
  have hcont_g : Continuous g := by
    dsimp only [g]
    fun_prop
  have hcont_h : Continuous h := by
    dsimp only [h]
    exact (continuous_id.div_const r).mul hcont_g
  have hmeas_h : Measurable (fun t => ENNReal.ofReal (h t)) :=
    ENNReal.measurable_ofReal.comp hcont_h.measurable
  have hEqInd : (Set.Ioi r).indicator (fun t => ENNReal.ofReal (h t)) =
      fun t => ⨆ n : ℕ, (Set.Ioc r (r + (n : ℝ))).indicator (fun t => ENNReal.ofReal (h t)) t := by
    funext t
    by_cases ht : r < t
    · rw [Set.indicator_of_mem ht]
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
        have hmem : t ∈ Set.Ioc r (r + (n : ℝ)) := ⟨ht, by linarith⟩
        refine le_iSup_of_le n ?_
        rw [Set.indicator_of_mem hmem]
      · refine iSup_le fun n => ?_
        by_cases hmem : t ∈ Set.Ioc r (r + (n : ℝ))
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          exact zero_le
    · rw [Set.indicator_of_notMem ht]
      symm
      refine le_antisymm (iSup_le fun n => ?_) zero_le
      have hnot : t ∉ Set.Ioc r (r + (n : ℝ)) := fun hm => ht hm.1
      rw [Set.indicator_of_notMem hnot]
  have hmono : Monotone (fun n : ℕ =>
      (Set.Ioc r (r + (n : ℝ))).indicator (fun t => ENNReal.ofReal (h t))) := by
    intro m n hmn t
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) t
    intro x hx
    exact ⟨hx.1, hx.2.trans (by gcongr)⟩
  rw [← lintegral_indicator measurableSet_Ioi, hEqInd,
      lintegral_iSup (fun n => hmeas_h.indicator measurableSet_Ioc) hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc r (r + (n : ℝ)))] h := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have htpos : 0 ≤ t := by linarith [ht.1]
    have hgpos : 0 ≤ g t := (Real.exp_pos _).le
    exact mul_nonneg (div_nonneg htpos hr.le) hgpos
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_h.integrableOn_Ioc hnn]
  have hrle : r ≤ r + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← intervalIntegral.integral_of_le hrle]
  have hderiv : ∀ t : ℝ, HasDerivAt F (h t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * q * s ^ 2) (-(1 / 2 : ℝ) * q * (2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      simpa [pow_one] using hp.const_mul (-(1 / 2 : ℝ) * q)
    have hd2 : HasDerivAt g (g t * (-(1 / 2 : ℝ) * q * (2 * t))) t := hd1.exp
    have hd3 : HasDerivAt F (-(g t * (-(1 / 2 : ℝ) * q * (2 * t))) / (q * r)) t :=
      hd2.neg.div_const (q * r)
    convert hd3 using 1
    dsimp only [h]
    have hqne : q ≠ 0 := ne_of_gt hq
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont_h.intervalIntegrable r (r + (n : ℝ)))]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [F, g]
  have hqr : 0 < q * r := mul_pos hq hr
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * q * (r + (n : ℝ)) ^ 2) := Real.exp_pos _
  have hsub :
      -(Real.exp (-(1 / 2 : ℝ) * q * (r + (n : ℝ)) ^ 2)) / (q * r) -
          -(Real.exp (-(1 / 2 : ℝ) * q * r ^ 2)) / (q * r) =
        (Real.exp (-(1 / 2 : ℝ) * q * r ^ 2) -
          Real.exp (-(1 / 2 : ℝ) * q * (r + (n : ℝ)) ^ 2)) / (q * r) := by
    ring
  rw [hsub]
  exact div_le_div_of_nonneg_right (by linarith) hqr.le

/-! ## Target 13: `d`-dimensional `QuadraticLogTarget` exterior tail upper bound -/

private lemma lintegral_pi_prod_eq_prod :
    ∀ {d : ℕ} (h : Fin d → ℝ → ℝ≥0∞), (∀ k, Measurable (h k)) →
      ∫⁻ x : Vec d, (∏ k : Fin d, h k (x k)) ∂volume =
        ∏ k : Fin d, ∫⁻ t : ℝ, h k t ∂volume
  | 0, h, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have huniv : (Set.univ : Set (Vec 0)) = Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
        ext x; simp
      rw [huniv]
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) _ = 1
      rw [Measure.pi_pi]
      simp
  | d + 1, h, hmeas => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hmp : MeasurePreserving e (volume : Measure (Vec (d + 1)))
          ((volume : Measure ℝ).prod (volume : Measure (Vec d))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      let F : ℝ × Vec d → ℝ≥0∞ := fun p => h 0 p.1 * ∏ k : Fin d, h k.succ (p.2 k)
      have hcomp : (fun x : Vec (d + 1) => ∏ k : Fin (d + 1), h k (x k)) = fun x => F (e x) := by
        funext x
        rw [Fin.prod_univ_succ]
        rfl
      have hFmeas : Measurable F := by
        have h1 : Measurable (fun p : ℝ × Vec d => h 0 p.1) := (hmeas 0).comp measurable_fst
        have h2 : Measurable (fun p : ℝ × Vec d => ∏ k : Fin d, h k.succ (p.2 k)) :=
          Finset.measurable_prod Finset.univ fun k _ =>
            (hmeas k.succ).comp ((measurable_pi_apply k).comp measurable_snd)
        exact h1.mul h2
      rw [hcomp]
      have h1 : ∫⁻ x : Vec (d + 1), F (e x) ∂volume =
          ∫⁻ p : ℝ × Vec d, F p ∂((volume : Measure ℝ).prod (volume : Measure (Vec d))) := by
        rw [← hmp.map_eq, lintegral_map hFmeas e.measurable]
      rw [h1, lintegral_prod F hFmeas.aemeasurable]
      have hinner : ∀ t : ℝ,
          ∫⁻ y : Vec d, F (t, y) ∂volume =
            h 0 t * ∏ k : Fin d, ∫⁻ s : ℝ, h k.succ s ∂volume := by
        intro t
        dsimp only [F]
        have hprod_meas : Measurable (fun y : Vec d => ∏ k : Fin d, h k.succ (y k)) :=
          Finset.measurable_prod Finset.univ fun k _ =>
            (hmeas k.succ).comp (measurable_pi_apply k)
        rw [lintegral_const_mul _ hprod_meas]
        rw [lintegral_pi_prod_eq_prod (fun k : Fin d => h k.succ) (fun k => hmeas k.succ)]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (hmeas 0), Fin.prod_univ_succ]

private lemma lintegral_gaussian_1d (q μ : ℝ) (hq : 0 < q) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / q)) := by
  have htr :
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)) ∂volume =
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(q / 2) * t ^ 2)) ∂volume := by
    have heq := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * t ^ 2))) μ
    convert heq using 2
    ext t
    congr 2
    ring
  rw [htr]
  have hq2 : 0 < q / 2 := half_pos hq
  have hint := integrable_exp_neg_mul_sq hq2
  have hnn : 0 ≤ᵐ[volume] fun t : ℝ => Real.exp (-(q / 2) * t ^ 2) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_gaussian (q / 2)]
  congr 2
  field_simp

private lemma lintegral_gaussian_right_tail (q μ hi : ℝ) (hq : 0 < q) (hhi : μ < hi) :
    ∫⁻ t in Set.Ioi hi, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)) ∂volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (hi - μ) ^ 2) / (q * (hi - μ))) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    ((Set.Ioi hi).indicator (fun t : ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)))) μ
  rw [← htr]
  have hind : (fun t : ℝ =>
      (Set.Ioi hi).indicator (fun s => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (s - μ) ^ 2))) (t + μ)) =
      (Set.Ioi (hi - μ)).indicator (fun t => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * t ^ 2))) := by
    funext t
    by_cases ht : hi - μ < t
    · have h1 : hi < t + μ := by linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem ht]
      simp [add_sub_cancel_right]
    · have h1 : ¬ hi < t + μ := by linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem ht]
  rw [hind, lintegral_indicator measurableSet_Ioi]
  exact millsRatioTailBound q (hi - μ) hq (sub_pos.mpr hhi)

private lemma lintegral_gaussian_left_tail (q μ lo : ℝ) (hq : 0 < q) (hlo : lo < μ) :
    ∫⁻ t in Set.Iio lo, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)) ∂volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (μ - lo) ^ 2) / (q * (μ - lo))) := by
  rw [← lintegral_indicator measurableSet_Iio]
  have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    ((Set.Iio lo).indicator (fun t : ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (t - μ) ^ 2)))) μ
  rw [← htr]
  have hneg := lintegral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ =>
      (Set.Iio lo).indicator (fun s => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (s - μ) ^ 2))) (t + μ))
  rw [← hneg]
  have hind : (fun t : ℝ =>
      (Set.Iio lo).indicator (fun s => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * (s - μ) ^ 2))) (-t + μ)) =
      (Set.Ioi (μ - lo)).indicator (fun t => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q * t ^ 2))) := by
    funext t
    by_cases ht : μ - lo < t
    · have h1 : -t + μ < lo := by linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem ht]
      congr 3
      ring
    · have h1 : ¬ -t + μ < lo := by linarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem ht]
  rw [hind, lintegral_indicator measurableSet_Ioi]
  exact millsRatioTailBound q (μ - lo) hq (sub_pos.mpr hlo)

private lemma lintegral_pi_coord_set {d : ℕ} (g : Fin d → ℝ → ℝ≥0∞)
    (hg : ∀ k, Measurable (g k)) (j : Fin d) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ x in {x : Vec d | x j ∈ S}, (∏ k : Fin d, g k (x k)) ∂volume =
      (∏ k ∈ Finset.univ.erase j, ∫⁻ t : ℝ, g k t ∂volume) * (∫⁻ t in S, g j t ∂volume) := by
  have hmeasSet : MeasurableSet {x : Vec d | x j ∈ S} :=
    hS.preimage (measurable_pi_apply j)
  rw [← lintegral_indicator hmeasSet]
  let h : Fin d → ℝ → ℝ≥0∞ := fun k => if k = j then S.indicator (g k) else g k
  have hhmeas : ∀ k, Measurable (h k) := by
    intro k
    dsimp only [h]
    split_ifs
    · exact (hg k).indicator hS
    · exact hg k
  have hind : ({x : Vec d | x j ∈ S}).indicator (fun x => ∏ k : Fin d, g k (x k)) =
      fun x => ∏ k : Fin d, h k (x k) := by
    funext x
    by_cases hx : x j ∈ S
    · have hx' : x ∈ {x : Vec d | x j ∈ S} := hx
      rw [Set.indicator_of_mem hx']
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [h]
      split_ifs with hkj
      · subst hkj
        rw [Set.indicator_of_mem hx]
      · rfl
    · have hx' : x ∉ {x : Vec d | x j ∈ S} := hx
      rw [Set.indicator_of_notMem hx']
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [h, Set.indicator_of_notMem hx]
  rw [hind, lintegral_pi_prod_eq_prod h hhmeas]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∫⁻ t : ℝ, h k t ∂volume) (Finset.mem_univ j)]
  rw [mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    simp [h, hne]
  · simp [h, lintegral_indicator hS]

theorem gaussianExteriorTailBound : Cascade.gaussianExteriorTailBound := by
  intro d c0 b q lo hi hq hmid
  dsimp only
  let μ : Vec d := fun j => b j / q j
  let C : ℝ := Real.exp (c0 + ∑ j : Fin d, (b j) ^ 2 / (2 * q j))
  let rLo : Vec d := fun j => b j / q j - lo j
  let rHi : Vec d := fun j => hi j - b j / q j
  let g : Fin d → ℝ → ℝ≥0∞ := fun k t =>
    ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * q k * (t - μ k) ^ 2))
  have hgmeas : ∀ k, Measurable (g k) := by
    intro k
    dsimp only [g]
    exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun t =>
      Real.exp (-(1 / 2 : ℝ) * q k * (t - μ k) ^ 2)).measurable
  have hfactor : ∀ x : Vec d,
      ENNReal.ofReal (Real.exp (c0 + ∑ j : Fin d, (b j * x j - (1 / 2 : ℝ) * q j * (x j) ^ 2))) =
        ENNReal.ofReal C * ∏ j : Fin d, g j (x j) := by
    intro x
    have hexp_sum :
        c0 + ∑ j : Fin d, (b j * x j - (1 / 2 : ℝ) * q j * (x j) ^ 2) =
          (c0 + ∑ j : Fin d, (b j) ^ 2 / (2 * q j)) +
            ∑ j : Fin d, (-(1 / 2 : ℝ) * q j * (x j - μ j) ^ 2) := by
      have hterm : ∀ j : Fin d,
          b j * x j - (1 / 2 : ℝ) * q j * (x j) ^ 2 =
            (b j) ^ 2 / (2 * q j) + (-(1 / 2 : ℝ) * q j * (x j - μ j) ^ 2) := by
        intro j
        have hqne : q j ≠ 0 := ne_of_gt (hq j)
        dsimp only [μ]
        field_simp
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      ring
    rw [hexp_sum, Real.exp_add, Real.exp_sum,
        ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  simp_rw [hfactor]
  rw [lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  have hsub : (boxSet lo hi)ᶜ ⊆
      ⋃ j : Fin d, ({x : Vec d | x j ∈ Set.Iio (lo j)} ∪ {x : Vec d | x j ∈ Set.Ioi (hi j)}) := by
    intro x hx
    simp only [Set.mem_compl_iff, boxSet, Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hx
    rcases hx with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have h1 :
      ∫⁻ x in (boxSet lo hi)ᶜ, (∏ k : Fin d, g k (x k)) ∂volume ≤
        ∑ j : Fin d,
          (∫⁻ x in {x : Vec d | x j ∈ Set.Iio (lo j)}, (∏ k : Fin d, g k (x k)) ∂volume +
           ∫⁻ x in {x : Vec d | x j ∈ Set.Ioi (hi j)}, (∏ k : Fin d, g k (x k)) ∂volume) := by
    calc ∫⁻ x in (boxSet lo hi)ᶜ, (∏ k : Fin d, g k (x k)) ∂volume
        ≤ ∫⁻ x in ⋃ j : Fin d,
            ({x : Vec d | x j ∈ Set.Iio (lo j)} ∪ {x : Vec d | x j ∈ Set.Ioi (hi j)}),
            (∏ k : Fin d, g k (x k)) ∂volume := lintegral_mono_set hsub
      _ ≤ ∑' j : Fin d, ∫⁻ x in
            ({x : Vec d | x j ∈ Set.Iio (lo j)} ∪ {x : Vec d | x j ∈ Set.Ioi (hi j)}),
            (∏ k : Fin d, g k (x k)) ∂volume := lintegral_iUnion_le _ _
      _ = ∑ j : Fin d, ∫⁻ x in
            ({x : Vec d | x j ∈ Set.Iio (lo j)} ∪ {x : Vec d | x j ∈ Set.Ioi (hi j)}),
            (∏ k : Fin d, g k (x k)) ∂volume := tsum_fintype _
      _ ≤ ∑ j : Fin d,
            (∫⁻ x in {x : Vec d | x j ∈ Set.Iio (lo j)}, (∏ k : Fin d, g k (x k)) ∂volume +
             ∫⁻ x in {x : Vec d | x j ∈ Set.Ioi (hi j)}, (∏ k : Fin d, g k (x k)) ∂volume) :=
          Finset.sum_le_sum fun j _ => lintegral_union_le _ _ _
  have hterm_le : ∀ j : Fin d,
      ∫⁻ x in {x : Vec d | x j ∈ Set.Iio (lo j)}, (∏ k : Fin d, g k (x k)) ∂volume +
      ∫⁻ x in {x : Vec d | x j ∈ Set.Ioi (hi j)}, (∏ k : Fin d, g k (x k)) ∂volume ≤
        ENNReal.ofReal
          ((∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
            (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
             Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j))) := by
    intro j
    rw [lintegral_pi_coord_set g hgmeas j measurableSet_Iio,
        lintegral_pi_coord_set g hgmeas j measurableSet_Ioi,
        ← mul_add]
    have hprod_eq :
        ∏ k ∈ Finset.univ.erase j, ∫⁻ t : ℝ, g k t ∂volume =
          ENNReal.ofReal (∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.sqrt_nonneg _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      exact lintegral_gaussian_1d (q k) (μ k) (hq k)
    rw [hprod_eq]
    have hlo_le := lintegral_gaussian_left_tail (q j) (μ j) (lo j) (hq j) (hmid j).1
    have hhi_le := lintegral_gaussian_right_tail (q j) (μ j) (hi j) (hq j) (hmid j).2
    have hnn_lo : 0 ≤ Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) :=
      div_nonneg (Real.exp_pos _).le (mul_pos (hq j) (sub_pos.mpr (hmid j).1)).le
    have hnn_hi : 0 ≤ Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j) :=
      div_nonneg (Real.exp_pos _).le (mul_pos (hq j) (sub_pos.mpr (hmid j).2)).le
    have hnn_prod : 0 ≤ ∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k) :=
      Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _
    rw [ENNReal.ofReal_mul hnn_prod, ENNReal.ofReal_add hnn_lo hnn_hi]
    exact mul_le_mul_right (add_le_add hlo_le hhi_le) _
  have hsum_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
            (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
             Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j)) := by
    intro j _
    refine mul_nonneg (Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _) ?_
    exact add_nonneg
      (div_nonneg (Real.exp_pos _).le (mul_pos (hq j) (sub_pos.mpr (hmid j).1)).le)
      (div_nonneg (Real.exp_pos _).le (mul_pos (hq j) (sub_pos.mpr (hmid j).2)).le)
  calc ENNReal.ofReal C * ∫⁻ x in (boxSet lo hi)ᶜ, (∏ k : Fin d, g k (x k)) ∂volume
      ≤ ENNReal.ofReal C * ∑ j : Fin d,
          (∫⁻ x in {x : Vec d | x j ∈ Set.Iio (lo j)}, (∏ k : Fin d, g k (x k)) ∂volume +
           ∫⁻ x in {x : Vec d | x j ∈ Set.Ioi (hi j)}, (∏ k : Fin d, g k (x k)) ∂volume) :=
        mul_le_mul_right h1 _
    _ ≤ ENNReal.ofReal C * ∑ j : Fin d,
          ENNReal.ofReal
            ((∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
              (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
               Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j))) :=
        mul_le_mul_right (Finset.sum_le_sum fun j _ => hterm_le j) _
    _ = ENNReal.ofReal C * ENNReal.ofReal (∑ j : Fin d,
          (∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
            (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
             Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j))) := by
        rw [ENNReal.ofReal_sum_of_nonneg hsum_nn]
    _ = ENNReal.ofReal (C * ∑ j : Fin d,
          (∏ k ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / q k)) *
            (Real.exp (-(1 / 2 : ℝ) * q j * (rLo j) ^ 2) / (q j * rLo j) +
             Real.exp (-(1 / 2 : ℝ) * q j * (rHi j) ^ 2) / (q j * rHi j))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ## Target 14: Recursive axis-aligned BSP coverage soundness -/

theorem bspBoxCoverageSound : Cascade.bspBoxCoverageSound := by
  intro d cells lo hi hcov
  induction hcov with
  | leaf bLo bHi c hc hsub =>
      intro x hx
      exact ⟨c, hc, fun j => ⟨(hsub j).1.trans (hx j).1, (hx j).2.trans (hsub j).2⟩⟩
  | split bLo bHi j s _ _ _ _ ihL ihR =>
      intro x hx
      rcases le_total (x j) s with hle | hge
      · refine ihL x fun k => ?_
        by_cases hkj : k = j
        · subst hkj
          simp [(hx k).1, hle]
        · simp [Function.update_of_ne hkj, hx k]
      · refine ihR x fun k => ?_
        by_cases hkj : k = j
        · subst hkj
          simp [hge, (hx k).2]
        · simp [Function.update_of_ne hkj, hx k]

/-! ## Target 15: Per-cell integral lower and upper enclosure -/

private lemma boxSet_eq_pi {d : ℕ} (lo hi : Vec d) :
    boxSet lo hi = Set.univ.pi (fun j => Set.Icc (lo j) (hi j)) := by
  ext x
  simp [boxSet, Pi.le_def]
  exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩⟩

private lemma measurableSet_boxSet {d : ℕ} (lo hi : Vec d) :
    MeasurableSet (boxSet lo hi) := by
  rw [boxSet_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma volume_boxSet {d : ℕ} {lo hi : Vec d} (h : ∀ j, lo j ≤ hi j) :
    volume (boxSet lo hi) = ENNReal.ofReal (boxVol lo hi) := by
  rw [boxSet_eq_pi]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  rw [boxVol, ENNReal.ofReal_prod_of_nonneg (fun j _ => sub_nonneg.mpr (h j))]

theorem crownCellIntegralBounds : Cascade.crownCellIntegralBounds := by
  intro d lo hi slope intercept logLo logTarget hle hbound
  dsimp only
  set linMax : ℝ := intercept + ∑ j : Fin d, slope j * (if 0 ≤ slope j then hi j else lo j)
  have hvol : volume (boxSet lo hi) = ENNReal.ofReal (boxVol lo hi) := volume_boxSet hle
  constructor
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hvol, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_boxSet lo hi) fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hbound x hx).1))
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← hvol, ← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_boxSet lo hi) fun x hx => ?_)
    have hup : logTarget x ≤ linMax :=
      (hbound x hx).2.trans (affineBoxMaxSound lo hi slope intercept x hx)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hup)

/-! ## Target 16: End-to-end `CrownOsVerifier` soundness -/

private lemma volume_boxSet_inter_eq_zero {d : ℕ} {aLo aHi bLo bHi : Vec d}
    (hdisj : ¬ boxesOverlapStrictly aLo aHi bLo bHi) :
    volume (boxSet aLo aHi ∩ boxSet bLo bHi) = 0 := by
  unfold boxesOverlapStrictly at hdisj
  push Not at hdisj
  rcases hdisj with ⟨j, hj⟩
  have hinter : boxSet aLo aHi ∩ boxSet bLo bHi =
      Set.univ.pi (fun k => Set.Icc (max (aLo k) (bLo k)) (min (aHi k) (bHi k))) := by
    ext x
    simp [boxSet, Pi.le_def]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun k => ⟨(h1 k).1, (h2 k).1⟩, fun k => ⟨(h1 k).2, (h2 k).2⟩⟩,
      fun ⟨h1, h2⟩ => ⟨fun k => ⟨(h1 k).1, (h2 k).1⟩, fun k => ⟨(h1 k).2, (h2 k).2⟩⟩⟩
  rw [hinter]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hj)

private lemma restrict_biUnion_finset_eq_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (μ : Measure α) (s : Finset ι) (A : ι → Set α)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → AEDisjoint μ (A i) (A j)) :
    μ.restrict (⋃ i ∈ s, A i) = ∑ i ∈ s, μ.restrict (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hmeas_s : MeasurableSet (⋃ i ∈ s, A i) :=
        Finset.measurableSet_biUnion s fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
      have hae : AEDisjoint μ (A a) (⋃ i ∈ s, A i) := by
        unfold AEDisjoint
        rw [Set.inter_iUnion₂]
        refine le_antisymm ?_ zero_le
        calc μ (⋃ i ∈ s, A a ∩ A i)
            ≤ ∑ i ∈ s, μ (A a ∩ A i) := measure_biUnion_finset_le s _
          _ = 0 := Finset.sum_eq_zero fun i hi =>
              hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
                (fun h => ha (h ▸ hi))
      rw [Measure.restrict_union₀ hae hmeas_s.nullMeasurableSet]
      rw [ih (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

theorem crownOsVerifierSound : Cascade.crownOsVerifierSound := by
  intro d K domLo domHi cellLo cellHi massLo massHi tailHi claimedLo claimedHi logTarget
    hcont hdisj hcov hmlo hmhi htail hcell htail_int hclo hchi
  let f : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (logTarget x))
  have hdom_eq : boxSet domLo domHi = ⋃ k ∈ (Finset.univ : Finset (Fin K)), boxSet (cellLo k) (cellHi k) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := bspBoxCoverageSound _ domLo domHi hcov x hx
      rw [List.mem_ofFn] at hc
      rcases hc with ⟨k, rfl⟩
      exact Set.mem_biUnion (Finset.mem_univ k) hxc
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
      intro j
      exact ⟨(hcont k j).1.trans (hxk j).1, (hxk j).2.trans (hcont k j).2.2⟩
  have hrestrict_dom :
      (volume : Measure (Vec d)).restrict (boxSet domLo domHi) =
        ∑ k : Fin K, (volume : Measure (Vec d)).restrict (boxSet (cellLo k) (cellHi k)) := by
    rw [hdom_eq]
    exact restrict_biUnion_finset_eq_sum volume Finset.univ
      (fun k => boxSet (cellLo k) (cellHi k))
      (fun k _ => measurableSet_boxSet (cellLo k) (cellHi k))
      (fun i _ j _ hij => volume_boxSet_inter_eq_zero (hdisj i j hij))
  have hdom_int :
      ∫⁻ x in boxSet domLo domHi, f x ∂volume =
        ∑ k : Fin K, ∫⁻ x in boxSet (cellLo k) (cellHi k), f x ∂volume := by
    rw [hrestrict_dom]
    exact lintegral_finset_sum_measure Finset.univ
      (fun k => (volume : Measure (Vec d)).restrict (boxSet (cellLo k) (cellHi k))) f
  have htotal :
      ∫⁻ x, f x ∂volume =
        (∫⁻ x in boxSet domLo domHi, f x ∂volume) +
        (∫⁻ x in (boxSet domLo domHi)ᶜ, f x ∂volume) := by
    have hmu := Measure.restrict_add_restrict_compl (μ := (volume : Measure (Vec d)))
      (measurableSet_boxSet domLo domHi)
    conv_lhs => rw [← hmu]
    exact lintegral_add_measure f _ _
  constructor
  · calc ENNReal.ofReal claimedLo
        ≤ ENNReal.ofReal (∑ k : Fin K, massLo k) := ENNReal.ofReal_le_ofReal hclo
      _ = ∑ k : Fin K, ENNReal.ofReal (massLo k) :=
          ENNReal.ofReal_sum_of_nonneg fun k _ => hmlo k
      _ ≤ ∑ k : Fin K, ∫⁻ x in boxSet (cellLo k) (cellHi k), f x ∂volume :=
          Finset.sum_le_sum fun k _ => (hcell k).1
      _ = ∫⁻ x in boxSet domLo domHi, f x ∂volume := hdom_int.symm
      _ ≤ (∫⁻ x in boxSet domLo domHi, f x ∂volume) +
          (∫⁻ x in (boxSet domLo domHi)ᶜ, f x ∂volume) := le_self_add
      _ = ∫⁻ x, f x ∂volume := htotal.symm
  · calc ∫⁻ x, f x ∂volume
        = (∫⁻ x in boxSet domLo domHi, f x ∂volume) +
          (∫⁻ x in (boxSet domLo domHi)ᶜ, f x ∂volume) := htotal
      _ = (∑ k : Fin K, ∫⁻ x in boxSet (cellLo k) (cellHi k), f x ∂volume) +
          (∫⁻ x in (boxSet domLo domHi)ᶜ, f x ∂volume) := by rw [hdom_int]
      _ ≤ (∑ k : Fin K, ENNReal.ofReal (massHi k)) + ENNReal.ofReal tailHi :=
          add_le_add (Finset.sum_le_sum fun k _ => (hcell k).2) htail_int
      _ = ENNReal.ofReal (∑ k : Fin K, massHi k) + ENNReal.ofReal tailHi := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hmhi k]
      _ = ENNReal.ofReal ((∑ k : Fin K, massHi k) + tailHi) := by
          rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => hmhi k) htail]
      _ ≤ ENNReal.ofReal claimedHi := ENNReal.ofReal_le_ofReal hchi

end Cascade.CrownCert
