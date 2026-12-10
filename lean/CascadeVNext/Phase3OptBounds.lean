import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Notation

import CascadeVNext.Phase3OptBoundsSpec

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext

/-! ## B1. Posterior mean minimizes squared-error Bayes risk -/

theorem posterior_mean_minimizes_mse : Phase3OptBoundsSpec.posterior_mean_minimizes_mse := by
  intro Ω _ μ _ X c hX
  dsimp
  let m : ℝ := ∫ x, X x ∂μ
  change (∫ x, (X x - c) ^ 2 ∂μ) = (∫ x, (X x - m) ^ 2 ∂μ) + (m - c) ^ 2 ∧
    (∫ x, (X x - m) ^ 2 ∂μ) ≤ (∫ x, (X x - c) ^ 2 ∂μ)
  have hXint : Integrable X μ := hX.integrable (by norm_num)
  have hY : MemLp (fun x => X x - m) 2 μ := by
    convert hX.sub (memLp_const m : MemLp (fun _ : Ω => m) 2 μ) using 1
  have hYint : Integrable (fun x => X x - m) μ := hY.integrable (by norm_num)
  have hYsq : Integrable (fun x => (X x - m) ^ 2) μ := by
    have hmul := hY.integrable_mul hY
    refine hmul.congr ?_
    filter_upwards with x
    simp [pow_two]
  have hcross : Integrable (fun x => 2 * (m - c) * (X x - m)) μ :=
    hYint.const_mul (2 * (m - c))
  have hconst : Integrable (fun _ : Ω => (m - c) ^ 2) μ := integrable_const _
  have hpoint : (fun x => (X x - c) ^ 2) =ᵐ[μ]
      (fun x => (X x - m) ^ 2 + 2 * (m - c) * (X x - m) + (m - c) ^ 2) := by
    filter_upwards with x
    ring
  have hYmean : (∫ x, X x - m ∂μ) = 0 := by
    rw [integral_sub hXint (integrable_const m)]
    have h1 : (∫ x, X x ∂μ) = m := rfl
    have h2 : (∫ x, m ∂μ) = m := by simp
    rw [h1, h2]
    ring
  have hcrossInt : (∫ x, 2 * (m - c) * (X x - m) ∂μ) = 0 := by
    rw [integral_const_mul, hYmean]
    simp
  have hsum1 : Integrable (fun x => (X x - m) ^ 2 + 2 * (m - c) * (X x - m)) μ := by
    convert hYsq.add hcross using 1
  have hmain : (∫ x, (X x - c) ^ 2 ∂μ) = (∫ x, (X x - m) ^ 2 ∂μ) + (m - c) ^ 2 := by
    rw [integral_congr_ae hpoint]
    rw [integral_add hsum1 hconst]
    rw [integral_add hYsq hcross]
    rw [hcrossInt]
    simp
  constructor
  · exact hmain
  · rw [hmain]
    exact le_add_of_nonneg_right (sq_nonneg (m - c))

/-! ## B2. Posterior median minimizes L1 Bayes risk -/

theorem posterior_median_minimizes_mae : Phase3OptBoundsSpec.posterior_median_minimizes_mae := by
  intro Ω _ μ _ X m c hXmeas hXint hle hge
  have habsM : Integrable (fun x => |X x - m|) μ := by
    have h := (hXint.sub (integrable_const m)).norm
    simpa using h
  have habsC : Integrable (fun x => |X x - c|) μ := by
    have h := (hXint.sub (integrable_const c)).norm
    simpa using h
  have hdiffEq : (∫ x, |X x - c| - |X x - m| ∂μ) =
      (∫ x, |X x - c| ∂μ) - (∫ x, |X x - m| ∂μ) := by
    exact integral_sub habsC habsM
  rcases le_total m c with hmc | hcm
  · let s : Set Ω := {x | X x ≤ m}
    have hs : MeasurableSet s := by
      dsimp [s]
      exact measurableSet_le hXmeas measurable_const
    let ind : Ω → ℝ := s.indicator (fun _ : Ω => (1 : ℝ))
    have hindInt : Integrable ind μ := by
      dsimp [ind]
      rw [integrable_indicator_iff hs]
      exact integrableOn_const
    have hindIntegral : (∫ x, ind x ∂μ) = μ.real s := by
      dsimp [ind]
      simpa using (integral_indicator_const (1 : ℝ) hs)
    let g : Ω → ℝ := fun x => (c - m) * (2 * ind x - 1)
    have hgInt : Integrable g μ := by
      dsimp [g]
      exact ((hindInt.const_mul 2).sub (integrable_const (1 : ℝ))).const_mul (c - m)
    have hgIntegral : (∫ x, g x ∂μ) = (c - m) * (2 * μ.real s - 1) := by
      dsimp [g]
      rw [integral_const_mul]
      rw [integral_sub (hindInt.const_mul 2) (integrable_const (1 : ℝ))]
      rw [integral_const_mul, hindIntegral]
      simp
    have hpoint : g ≤ (fun x => |X x - c| - |X x - m|) := by
      intro x
      change g x ≤ |X x - c| - |X x - m|
      by_cases hx : X x ≤ m
      · have hxc : X x ≤ c := le_trans hx hmc
        have h_abs : |X x - c| - |X x - m| = c - m := by
          rw [abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr hx)]
          ring
        rw [h_abs]
        dsimp [g, ind]
        rw [Set.indicator_of_mem hx]
        change (c - m) * (2 * 1 - 1) ≤ c - m
        ring_nf
        exact le_rfl
      · have hmx : m ≤ X x := le_of_lt (lt_of_not_ge hx)
        have h_absM : |X x - m| = X x - m := abs_of_nonneg (sub_nonneg.mpr hmx)
        have h_absC : X x - c ≤ |X x - c| := le_abs_self (X x - c)
        dsimp [g, ind]
        rw [Set.indicator_of_notMem hx, h_absM]
        rw [show (c - m) * (2 * 0 - 1) = m - c by ring]
        linarith
    have hmono : (∫ x, g x ∂μ) ≤ (∫ x, |X x - c| - |X x - m| ∂μ) :=
      integral_mono hgInt (habsC.sub habsM) hpoint
    have hnonneg : 0 ≤ (c - m) * (2 * μ.real s - 1) := by
      exact mul_nonneg (sub_nonneg.mpr hmc) (by linarith)
    rw [hgIntegral, hdiffEq] at hmono
    linarith
  · let t : Set Ω := {x | m ≤ X x}
    have ht : MeasurableSet t := by
      dsimp [t]
      exact measurableSet_le measurable_const hXmeas
    let ind : Ω → ℝ := t.indicator (fun _ : Ω => (1 : ℝ))
    have hindInt : Integrable ind μ := by
      dsimp [ind]
      rw [integrable_indicator_iff ht]
      exact integrableOn_const
    have hindIntegral : (∫ x, ind x ∂μ) = μ.real t := by
      dsimp [ind]
      simpa using (integral_indicator_const (1 : ℝ) ht)
    let g : Ω → ℝ := fun x => (m - c) * (2 * ind x - 1)
    have hgInt : Integrable g μ := by
      dsimp [g]
      exact ((hindInt.const_mul 2).sub (integrable_const (1 : ℝ))).const_mul (m - c)
    have hgIntegral : (∫ x, g x ∂μ) = (m - c) * (2 * μ.real t - 1) := by
      dsimp [g]
      rw [integral_const_mul]
      rw [integral_sub (hindInt.const_mul 2) (integrable_const (1 : ℝ))]
      rw [integral_const_mul, hindIntegral]
      simp
    have hpoint : g ≤ (fun x => |X x - c| - |X x - m|) := by
      intro x
      change g x ≤ |X x - c| - |X x - m|
      by_cases hx : m ≤ X x
      · have h_absM : |X x - m| = X x - m := abs_of_nonneg (sub_nonneg.mpr hx)
        have h_absC : X x - c ≤ |X x - c| := le_abs_self (X x - c)
        dsimp [g, ind]
        rw [Set.indicator_of_mem hx, h_absM]
        rw [show (m - c) * (2 * 1 - 1) = m - c by ring]
        linarith
      · have hxlt : X x < m := lt_of_not_ge hx
        have h_absM : |X x - m| = m - X x := by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxlt))]
          ring
        have h_absC : c - X x ≤ |X x - c| := by
          have := neg_le_abs (X x - c)
          linarith
        dsimp [g, ind]
        rw [Set.indicator_of_notMem hx, h_absM]
        rw [show (m - c) * (2 * 0 - 1) = c - m by ring]
        linarith
    have hmono : (∫ x, g x ∂μ) ≤ (∫ x, |X x - c| - |X x - m| ∂μ) :=
      integral_mono hgInt (habsC.sub habsM) hpoint
    have hnonneg : 0 ≤ (m - c) * (2 * μ.real t - 1) := by
      exact mul_nonneg (sub_nonneg.mpr hcm) (by linarith)
    rw [hgIntegral, hdiffEq] at hmono
    linarith

/-! ## B3. Gibbs' inequality for integrable densities -/

theorem kl_nonneg_densities : Phase3OptBoundsSpec.kl_nonneg_densities := by
  intro Ω _ μ p q hp hq hpInt hqInt hpOne hqOne hlogInt
  have hpoint : (fun x => p x - q x) ≤ (fun x => p x * Real.log (p x / q x)) := by
    intro x
    have hlog_le : Real.log (q x / p x) ≤ q x / p x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq x) (hp x))
    have hlogpq : Real.log (p x / q x) = - Real.log (q x / p x) := by
      rw [Real.log_div (ne_of_gt (hp x)) (ne_of_gt (hq x)),
          Real.log_div (ne_of_gt (hq x)) (ne_of_gt (hp x))]
      ring
    have hineq : 1 - q x / p x ≤ Real.log (p x / q x) := by
      rw [hlogpq]
      linarith
    calc
      p x - q x = p x * (1 - q x / p x) := by
        field_simp [ne_of_gt (hp x)]
      _ ≤ p x * Real.log (p x / q x) :=
        mul_le_mul_of_nonneg_left hineq (le_of_lt (hp x))
  have hmono : (∫ x, p x - q x ∂μ) ≤ (∫ x, p x * Real.log (p x / q x) ∂μ) :=
    integral_mono (hpInt.sub hqInt) hlogInt hpoint
  have hzero : (∫ x, p x - q x ∂μ) = 0 := by
    rw [integral_sub hpInt hqInt, hpOne, hqOne]
    ring
  rw [hzero] at hmono
  exact hmono

/-! ## B4. ELBO plus KL equals log evidence -/

theorem elbo_plus_kl_eq_log_evidence : Phase3OptBoundsSpec.elbo_plus_kl_eq_log_evidence := by
  intro Ω _ μ q pTilde Z hZ hqpos hppos hqInt hqOne hrInt hrOne hELBOint hKLint
  let r : Ω → ℝ := fun x => pTilde x / Z
  have hrpos : ∀ x, 0 < r x := by
    intro x
    exact div_pos (hppos x) hZ
  have hlogId : ∀ x, Real.log (q x / r x) = - Real.log (pTilde x / q x) + Real.log Z := by
    intro x
    dsimp [r]
    rw [Real.log_div (ne_of_gt (hqpos x)) (div_ne_zero (ne_of_gt (hppos x)) (ne_of_gt hZ)),
        Real.log_div (ne_of_gt (hppos x)) (ne_of_gt (hqpos x)),
        Real.log_div (ne_of_gt (hppos x)) (ne_of_gt hZ)]
    ring
  have hpoint : (fun x => q x * Real.log (q x / r x)) =ᵐ[μ]
      (fun x => -(q x * Real.log (pTilde x / q x)) + q x * Real.log Z) := by
    filter_upwards with x
    rw [hlogId x]
    ring
  have hnegInt : Integrable (fun x => -(q x * Real.log (pTilde x / q x))) μ := hELBOint.neg
  have hqLogZ : Integrable (fun x => q x * Real.log Z) μ := by
    have h := hqInt.const_mul (Real.log Z)
    refine h.congr ?_
    filter_upwards with x
    ring
  have hsumInt : Integrable (fun x => -(q x * Real.log (pTilde x / q x)) + q x * Real.log Z) μ := by
    convert hnegInt.add hqLogZ using 1
  have hKLeq : (∫ x, q x * Real.log (q x / r x) ∂μ) =
      -(∫ x, q x * Real.log (pTilde x / q x) ∂μ) + Real.log Z := by
    rw [integral_congr_ae hpoint]
    rw [integral_add hnegInt hqLogZ]
    rw [integral_neg (fun x => q x * Real.log (pTilde x / q x))]
    rw [integral_mul_const, hqOne]
    ring
  have hKLnonneg : 0 ≤ ∫ x, q x * Real.log (q x / r x) ∂μ := by
    exact kl_nonneg_densities μ q r hqpos hrpos hqInt hrInt hqOne hrOne hKLint
  constructor
  · change (∫ x, q x * Real.log (pTilde x / q x) ∂μ) +
        (∫ x, q x * Real.log (q x / r x) ∂μ) = Real.log Z
    rw [hKLeq]
    ring
  · linarith

/-! ## B5. Kish ESS deterministic bounds -/

theorem kish_ess_bounds : Phase3OptBoundsSpec.kish_ess_bounds := by
  intro M w hM hw hSpos
  dsimp
  let S : ℝ := ∑ i, w i
  let Q : ℝ := ∑ i, w i ^ 2
  change 1 ≤ S ^ 2 / Q ∧ S ^ 2 / Q ≤ (M : ℝ) ∧
    ((∀ i j, w i = w j) → S ^ 2 / Q = (M : ℝ))
  have hex : ∃ i : Fin M, 0 < w i := by
    by_contra hn
    push Not at hn
    have hSzero : (∑ i, w i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact le_antisymm (hn i) (hw i)
    linarith
  have hQpos : 0 < Q := by
    dsimp [Q]
    apply Finset.sum_pos'
    · intro i hi
      exact sq_nonneg (w i)
    · rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, sq_pos_of_pos hi⟩
  have hQ_le_Ssq : Q ≤ S ^ 2 := by
    have h_each : ∀ i, w i ^ 2 ≤ S * w i := by
      intro i
      have hleS : w i ≤ S := by
        dsimp [S]
        exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      simpa [pow_two] using mul_le_mul_of_nonneg_right hleS (hw i)
    calc
      Q ≤ ∑ i, S * w i := by
        dsimp [Q]
        exact Finset.sum_le_sum (by intro i hi; exact h_each i)
      _ = S * S := by rw [Finset.mul_sum]
      _ = S ^ 2 := by ring
  have hSsq_le : S ^ 2 ≤ (M : ℝ) * Q := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M)) w
      (fun _ : Fin M => (1 : ℝ))
    dsimp [S, Q]
    simpa [Finset.sum_const, mul_comm] using hcs
  constructor
  · rw [le_div_iff₀ hQpos]
    simpa using hQ_le_Ssq
  constructor
  · rw [div_le_iff₀ hQpos]
    exact hSsq_le
  · intro hall
    let i0 : Fin M := ⟨0, hM⟩
    have h_all_a : ∀ i, w i = w i0 := by
      intro i
      exact hall i i0
    have hS_eq : S = (M : ℝ) * w i0 := by
      dsimp [S]
      simp [h_all_a]
    have hQ_eq : Q = (M : ℝ) * (w i0) ^ 2 := by
      dsimp [Q]
      simp [h_all_a]
    have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
    have ha_pos : 0 < w i0 := by
      nlinarith [hSpos]
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMreal
    have hane : w i0 ≠ 0 := ne_of_gt ha_pos
    rw [hS_eq, hQ_eq]
    field_simp [hMne, hane]

/-! ## B6. Optimal control-variate coefficient -/

theorem control_variate_optimal_beta : Phase3OptBoundsSpec.control_variate_optimal_beta := by
  intro Ω _ μ _ X Y β hX hY
  dsimp
  intro hvarYpos
  let mX : ℝ := ∫ x, X x ∂μ
  let mY : ℝ := ∫ x, Y x ∂μ
  let varX : ℝ := ∫ x, (X x - mX) ^ 2 ∂μ
  let varY : ℝ := ∫ x, (Y x - mY) ^ 2 ∂μ
  let covXY : ℝ := ∫ x, (X x - mX) * (Y x - mY) ∂μ
  let βStar : ℝ := covXY / varY
  let varAdj : ℝ → ℝ := fun b => ∫ x, ((X x - b * Y x) - (mX - b * mY)) ^ 2 ∂μ
  have hvYP : 0 < varY := by
    simpa [varY, mY] using hvarYpos
  change varAdj βStar = varX - covXY ^ 2 / varY ∧
    varAdj βStar ≤ varAdj β ∧ varAdj βStar ≤ varX
  have hXm : MemLp (fun x => X x - mX) 2 μ := by
    convert hX.sub (memLp_const mX : MemLp (fun _ : Ω => mX) 2 μ) using 1
  have hYm : MemLp (fun x => Y x - mY) 2 μ := by
    convert hY.sub (memLp_const mY : MemLp (fun _ : Ω => mY) 2 μ) using 1
  have hXmInt : Integrable (fun x => X x - mX) μ := hXm.integrable (by norm_num)
  have hXmSq : Integrable (fun x => (X x - mX) ^ 2) μ := by
    have hmul := hXm.integrable_mul hXm
    refine hmul.congr ?_
    filter_upwards with x
    simp [pow_two]
  have hYmInt : Integrable (fun x => Y x - mY) μ := hYm.integrable (by norm_num)
  have hYmSq : Integrable (fun x => (Y x - mY) ^ 2) μ := by
    have hmul := hYm.integrable_mul hYm
    refine hmul.congr ?_
    filter_upwards with x
    simp [pow_two]
  have hprod : Integrable (fun x => (X x - mX) * (Y x - mY)) μ := by
    convert hXm.integrable_mul hYm using 1
  have hvarAdj : ∀ b : ℝ, varAdj b = varX - 2 * b * covXY + b ^ 2 * varY := by
    intro b
    dsimp [varAdj, varX, covXY, varY]
    have hpoint : (fun x => ((X x - b * Y x) - (mX - b * mY)) ^ 2) =ᵐ[μ]
        (fun x => (X x - mX) ^ 2 - 2 * b * ((X x - mX) * (Y x - mY)) +
          b ^ 2 * (Y x - mY) ^ 2) := by
      filter_upwards with x
      ring
    have hcrossb : Integrable (fun x => 2 * b * ((X x - mX) * (Y x - mY))) μ :=
      hprod.const_mul (2 * b)
    have hb2 : Integrable (fun x => b ^ 2 * (Y x - mY) ^ 2) μ :=
      hYmSq.const_mul (b ^ 2)
    have hsub : Integrable (fun x => (X x - mX) ^ 2 - 2 * b * ((X x - mX) * (Y x - mY))) μ := by
      convert hXmSq.sub hcrossb using 1
    have hsum : Integrable (fun x => (X x - mX) ^ 2 - 2 * b * ((X x - mX) * (Y x - mY)) +
        b ^ 2 * (Y x - mY) ^ 2) μ := by
      convert hsub.add hb2 using 1
    rw [integral_congr_ae hpoint]
    rw [integral_add hsub hb2]
    rw [integral_sub hXmSq hcrossb]
    rw [integral_const_mul, integral_const_mul]
  have hmain : varAdj βStar = varX - covXY ^ 2 / varY := by
    rw [hvarAdj]
    dsimp [βStar]
    field_simp [ne_of_gt hvYP]
    ring
  have hcomplete : ∀ b : ℝ, varAdj b = varAdj βStar + varY * (b - βStar) ^ 2 := by
    intro b
    rw [hvarAdj, hmain]
    dsimp [βStar]
    field_simp [ne_of_gt hvYP]
    ring
  constructor
  · exact hmain
  constructor
  · rw [hcomplete β]
    exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hvYP) (sq_nonneg (β - βStar)))
  · rw [hmain]
    have hnonneg : 0 ≤ covXY ^ 2 / varY :=
      div_nonneg (sq_nonneg covXY) (le_of_lt hvYP)
    linarith

/-! ## B7. Antithetic variates variance reduction -/

theorem antithetic_variance_reduction : Phase3OptBoundsSpec.antithetic_variance_reduction := by
  intro Ω _ μ _ X Y hX hY
  dsimp
  intro hvarEq hcovNonpos
  let mX : ℝ := ∫ x, X x ∂μ
  let mY : ℝ := ∫ x, Y x ∂μ
  let varX : ℝ := ∫ x, (X x - mX) ^ 2 ∂μ
  let varY : ℝ := ∫ x, (Y x - mY) ^ 2 ∂μ
  let covXY : ℝ := ∫ x, (X x - mX) * (Y x - mY) ∂μ
  have hvEq : varX = varY := by
    simpa [varX, varY, mX, mY] using hvarEq
  have hcov : covXY ≤ 0 := by
    simpa [covXY, mX, mY] using hcovNonpos
  change (∫ x, ((X x + Y x) / 2 - (mX + mY) / 2) ^ 2 ∂μ) ≤ varX / 2
  have hXm : MemLp (fun x => X x - mX) 2 μ := by
    convert hX.sub (memLp_const mX : MemLp (fun _ : Ω => mX) 2 μ) using 1
  have hYm : MemLp (fun x => Y x - mY) 2 μ := by
    convert hY.sub (memLp_const mY : MemLp (fun _ : Ω => mY) 2 μ) using 1
  have hXmSq : Integrable (fun x => (X x - mX) ^ 2) μ := by
    have hmul := hXm.integrable_mul hXm
    refine hmul.congr ?_
    filter_upwards with x
    simp [pow_two]
  have hYmSq : Integrable (fun x => (Y x - mY) ^ 2) μ := by
    have hmul := hYm.integrable_mul hYm
    refine hmul.congr ?_
    filter_upwards with x
    simp [pow_two]
  have hprod : Integrable (fun x => (X x - mX) * (Y x - mY)) μ := by
    convert hXm.integrable_mul hYm using 1
  have hpoint : (fun x => ((X x + Y x) / 2 - (mX + mY) / 2) ^ 2) =ᵐ[μ]
      (fun x => (1 / 4 : ℝ) * ((X x - mX) ^ 2 + (Y x - mY) ^ 2 +
        2 * ((X x - mX) * (Y x - mY)))) := by
    filter_upwards with x
    ring
  have hsum1 : Integrable (fun x => (X x - mX) ^ 2 + (Y x - mY) ^ 2) μ := by
    convert hXmSq.add hYmSq using 1
  have hcross2 : Integrable (fun x => 2 * ((X x - mX) * (Y x - mY))) μ :=
    hprod.const_mul 2
  have hsum2 : Integrable (fun x => (X x - mX) ^ 2 + (Y x - mY) ^ 2 +
      2 * ((X x - mX) * (Y x - mY))) μ := by
    convert hsum1.add hcross2 using 1
  have hmain : (∫ x, ((X x + Y x) / 2 - (mX + mY) / 2) ^ 2 ∂μ) =
      (1 / 4 : ℝ) * (varX + varY + 2 * covXY) := by
    rw [integral_congr_ae hpoint]
    rw [integral_const_mul]
    rw [integral_add hsum1 hcross2]
    rw [integral_add hXmSq hYmSq]
    rw [integral_const_mul]
  rw [hmain, ← hvEq]
  nlinarith [hcov]

/-! ## B8. χ² data processing inequality on finite state spaces -/

theorem chi2_dpi_finite : Phase3OptBoundsSpec.chi2_dpi_finite := by
  intro n m p q K hqpos hKnonneg hKrow hdenpos
  have hj : ∀ j : Fin m,
      (∑ i, p i * K i j) ^ 2 / (∑ i, q i * K i j) ≤
        ∑ i, (p i) ^ 2 / q i * K i j := by
    intro j
    have hdenj : 0 < ∑ i, q i * K i j := hdenpos j
    have hsqrtPos : ∀ i : Fin n, 0 < Real.sqrt (q i) := by
      intro i
      exact Real.sqrt_pos.2 (hqpos i)
    have hfg : ∀ i : Fin n,
        Real.sqrt (q i * K i j) * (p i * Real.sqrt (K i j) / Real.sqrt (q i)) =
          p i * K i j := by
      intro i
      have hqile : 0 ≤ q i := le_of_lt (hqpos i)
      have hkij : 0 ≤ K i j := hKnonneg i j
      have hsne : Real.sqrt (q i) ≠ 0 := ne_of_gt (hsqrtPos i)
      rw [Real.sqrt_mul hqile]
      field_simp [hsne]
      rw [Real.sq_sqrt hkij]
      ring
    have hf2 : ∀ i : Fin n,
        (p i * Real.sqrt (K i j) / Real.sqrt (q i)) ^ 2 =
          (p i) ^ 2 / q i * K i j := by
      intro i
      have hqile : 0 ≤ q i := le_of_lt (hqpos i)
      have hkij : 0 ≤ K i j := hKnonneg i j
      rw [div_pow, mul_pow, Real.sq_sqrt hkij, Real.sq_sqrt hqile]
      field_simp [ne_of_gt (hqpos i)]
    have hg2 : ∀ i : Fin n, (Real.sqrt (q i * K i j)) ^ 2 = q i * K i j := by
      intro i
      exact Real.sq_sqrt (mul_nonneg (le_of_lt (hqpos i)) (hKnonneg i j))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => Real.sqrt (q i * K i j))
      (fun i => p i * Real.sqrt (K i j) / Real.sqrt (q i))
    have hleft : (∑ i, p i * K i j) =
        ∑ i, Real.sqrt (q i * K i j) * (p i * Real.sqrt (K i j) / Real.sqrt (q i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hfg i).symm
    have hright1 : (∑ i, (p i) ^ 2 / q i * K i j) =
        ∑ i, (p i * Real.sqrt (K i j) / Real.sqrt (q i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hf2 i).symm
    have hright2 : (∑ i, q i * K i j) =
        ∑ i, (Real.sqrt (q i * K i j)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hg2 i).symm
    have hcs' : (∑ i, p i * K i j) ^ 2 ≤
        (∑ i, (p i) ^ 2 / q i * K i j) * (∑ i, q i * K i j) := by
      rw [hleft, hright1, hright2]
      simpa [mul_comm] using hcs
    rw [div_le_iff₀ hdenj]
    exact hcs'
  calc
    (∑ j, (∑ i, p i * K i j) ^ 2 / (∑ i, q i * K i j))
        ≤ ∑ j, ∑ i, (p i) ^ 2 / q i * K i j := by
          exact Finset.sum_le_sum (fun j _ => hj j)
    _ = ∑ i, ∑ j, (p i) ^ 2 / q i * K i j := by
          rw [Finset.sum_comm]
    _ = ∑ i, (p i) ^ 2 / q i * (∑ j, K i j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_sum]
    _ = ∑ i, (p i) ^ 2 / q i := by
          simp [hKrow]

#print axioms posterior_mean_minimizes_mse
#print axioms posterior_median_minimizes_mae
#print axioms kl_nonneg_densities
#print axioms elbo_plus_kl_eq_log_evidence
#print axioms kish_ess_bounds
#print axioms control_variate_optimal_beta
#print axioms antithetic_variance_reduction
#print axioms chi2_dpi_finite

end CascadeVNext
