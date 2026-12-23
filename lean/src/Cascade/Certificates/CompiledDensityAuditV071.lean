import Cascade.Certificates.SharpTruncatedTvV06
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.7.1: Compiled-Density Audit Certificates

Formalizes the divergence, perturbation, conditional-shift, Richardson extrapolation,
and arbitration soundness certificates for the compiled-density audit:

1. **Compiled Total Variation (`compiled_tv`)**: finite-support wrapper around
   `SharpTruncatedTvV06.sharp_truncated_tv_bound` / `sharp_truncated_tv_no_trunc`,
   giving `TV(q / Z_q, p / Z_p) ≤ tanh(ε / 2)`.
2. **Compiled KL Divergence (`compiled_kl`)**: Hoeffding's lemma under bounded
   log-ratio oscillation `log(p_i / q_i) - log(p_j / q_j) ≤ 2 ε`, giving
   `KL(p ‖ q) ≤ ε^2 / 2` (and symmetrically `KL(q ‖ p) ≤ ε^2 / 2` by reversing inputs).
3. **Compiled Hellinger Distance (`compiled_hellinger`)**: sharp Hellinger bound
   `1 - ∑ √(p_i q_i) ≤ 1 - 1 / cosh(ε / 2)` from log-ratio oscillation `≤ 2 ε`.
4. **Local Discrepancy Screen (`local_discrepancy`)**: linearized posterior-displacement
   screen with remainder budget.
5. **Conditional Mean Shift (`conditional_shift`, `conditional_shift_bound`)**:
   precision-norm identity `mᵀ H m = eᵀ H⁻¹ e` for `H m = e` with `H ≻ 0`, and
   coordinate-SD quadratic upper bound `eᵀ C e ≤ ε^2`.
6. **Central-Difference Taylor Error, Richardson Extrapolation, Optimal Step & Arbitration**
   (`central_diff_taylor_error`, `central_diff_perturbed_error`, `richardson_error`,
   `richardson_central_diff_error`, `arbitration_sound`, `richardson_opt_step_le`,
   `richardson_opt_step_hasDerivAt_zero`, `richardson_half_step_bound_eq`,
   `richardson_half_step_deriv_zero_iff`, `richardson_half_step_opt_le`).
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace Cascade.Certificates.CompiledDensityAuditV071

/-! ### 1. Compiled Total Variation (`compiled_tv`) -/

/-- Finite-support total variation bound under two-sided multiplicative density error
`exp(-ε) p_i ≤ q_i ≤ exp(ε) p_i`: `TV(q / Z_q, p / Z_p) ≤ tanh(ε / 2)`. -/
theorem compiled_tv {n : ℕ} (p q : Fin n → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hp : ∀ i, 0 ≤ p i)
    (hz : 0 < ∑ i, p i)
    (hb : ∀ i, Real.exp (-ε) * p i ≤ q i ∧ q i ≤ Real.exp ε * p i) :
    (1 / 2 : ℝ) * ∑ i, |q i / (∑ j, q j) - p i / (∑ j, p j)| ≤ Real.tanh (ε / 2) := by
  have hc_eq : (∑ i ∈ (Finset.univ : Finset (Fin n)), p i) / (∑ i, p i) = 1 :=
    div_self hz.ne'
  have hc_pos : 0 < (∑ i ∈ (Finset.univ : Finset (Fin n)), p i) / (∑ i, p i) := by
    rw [hc_eq]; exact zero_lt_one
  have hbound := Cascade.Certificates.SharpTruncatedTvV06.sharp_truncated_tv_bound
    (S := (Finset.univ : Finset (Fin n))) (l := -ε) (h := ε)
    hp hz hc_pos (fun i hi => (hi (Finset.mem_univ i)).elim) (by linarith)
    (fun i _ => hb i)
  dsimp only at hbound
  rw [hc_eq, sub_neg_eq_add, ← two_mul,
    Cascade.Certificates.SharpTruncatedTvV06.sharp_truncated_tv_no_trunc hε] at hbound
  exact hbound

/-! ### 2. Compiled KL Divergence (`compiled_kl`, Hoeffding's Lemma) -/

/-- Scalar Hoeffding cumulant bound: for `θ ∈ [0, 1]` and `h ≥ 0`,
`-θ h + log(1 - θ + θ exp h) ≤ h^2 / 8`. -/
private lemma hoeffding_cgf_le {θ h : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 0 ≤ h) :
    -θ * h + Real.log (1 - θ + θ * Real.exp h) ≤ h ^ 2 / 8 := by
  let denom : ℝ → ℝ := fun t => 1 - θ + θ * Real.exp t
  have hdenom_pos : ∀ t : ℝ, 0 < denom t := fun t => by
    dsimp only [denom]
    rcases hθ0.eq_or_lt with rfl | hθ_pos
    · norm_num
    · have : 0 < θ * Real.exp t := mul_pos hθ_pos (Real.exp_pos t)
      linarith
  let g : ℝ → ℝ := fun t => t ^ 2 / 8 - (-θ * t + Real.log (denom t))
  let g' : ℝ → ℝ := fun t => t / 4 + θ - θ * Real.exp t / denom t
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hd1 : HasDerivAt (fun s => s ^ 2 / 8) (t / 4) t := by
      have hpow := (hasDerivAt_pow 2 t).div_const (8 : ℝ)
      convert hpow using 1
      ring
    have hd2 : HasDerivAt (fun s => -θ * s) (-θ) t := by
      simpa using (hasDerivAt_id t).const_mul (-θ)
    have hdenom_deriv : HasDerivAt denom (θ * Real.exp t) t := by
      have h1 := (Real.hasDerivAt_exp t).const_mul θ
      simpa [denom] using h1.const_add (1 - θ)
    have hd3 : HasDerivAt (fun s => Real.log (denom s)) (θ * Real.exp t / denom t) t :=
      hdenom_deriv.log (hdenom_pos t).ne'
    have hd := hd1.sub (hd2.add hd3)
    convert hd using 1
    dsimp only [g']
    ring
  have hg''_deriv : ∀ t : ℝ,
      HasDerivAt g' (1 / 4 - θ * (1 - θ) * Real.exp t / denom t ^ 2) t := fun t => by
    have hd1 : HasDerivAt (fun s => s / 4 + θ) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const (4 : ℝ)).add_const θ
    have hnum : HasDerivAt (fun s => θ * Real.exp s) (θ * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul θ
    have hden : HasDerivAt denom (θ * Real.exp t) t := by
      have h1 := (Real.hasDerivAt_exp t).const_mul θ
      simpa [denom] using h1.const_add (1 - θ)
    have hquot : HasDerivAt (fun s => θ * Real.exp s / denom s)
        ((θ * Real.exp t * denom t - θ * Real.exp t * (θ * Real.exp t)) / denom t ^ 2) t :=
      hnum.div hden (hdenom_pos t).ne'
    have hd := hd1.sub hquot
    convert hd using 1
    dsimp only [denom]
    ring
  have hg'_mono : MonotoneOn g' (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg''_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg''_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hg''_deriv t).deriv]
      have hden_ne : 1 - θ + θ * Real.exp t ≠ 0 := (hdenom_pos t).ne'
      have hdiff : 1 / 4 - θ * (1 - θ) * Real.exp t / denom t ^ 2 =
          ((1 - θ) - θ * Real.exp t) ^ 2 / (4 * denom t ^ 2) := by
        dsimp only [denom]
        field_simp [hden_ne]
        ring
      rw [hdiff]
      positivity
  have hg'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t := fun t ht => by
    have hg'0 : g' 0 = 0 := by
      dsimp only [g', denom]
      simp
    rw [← hg'0]
    exact hg'_mono (Set.mem_Ici.mpr le_rfl) ht ht
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg'_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg'_deriv t).deriv]
      exact hg'_nonneg t (interior_subset ht)
  have hg0 : g 0 = 0 := by
    dsimp only [g, denom]
    simp
  have hgh : 0 ≤ g h := by
    rw [← hg0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) hh hh
  dsimp only [g, denom] at hgh
  linarith

/-- Hoeffding's lemma for finite-support KL divergence under bounded log-ratio oscillation
`log(p_i / q_i) - log(p_j / q_j) ≤ 2 ε`: `KL(p ‖ q) ≤ ε^2 / 2`.
Reversing `p` and `q` immediately yields the reverse KL bound `KL(q ‖ p) ≤ ε^2 / 2`. -/
theorem compiled_kl {n : ℕ} (p q : Fin n → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hZp : ∑ i, p i = 1) (hZq : ∑ i, q i = 1)
    (hosc : ∀ i j, Real.log (p i / q i) - Real.log (p j / q j) ≤ 2 * ε) :
    ∑ i, p i * Real.log (p i / q i) ≤ ε ^ 2 / 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : ∑ i : Fin n, p i = 0 := by
      rw [← Finset.sum_empty (f := p), ← hempty]
    linarith
  let Y : Fin n → ℝ := fun i => Real.log (q i / p i)
  have hY_neg : ∀ i, Y i = -Real.log (p i / q i) := fun i => by
    dsimp only [Y]
    rw [← Real.log_inv, inv_div]
  have hY_osc : ∀ i j, Y i - Y j ≤ 2 * ε := fun i j => by
    rw [hY_neg i, hY_neg j]
    linarith [hosc j i]
  have hsum_exp : ∑ i, p i * Real.exp (Y i) = 1 := by
    have hterm : ∀ i, p i * Real.exp (Y i) = q i := fun i => by
      dsimp only [Y]
      rw [Real.exp_log (div_pos (hq i) (hp i))]
      exact mul_div_cancel₀ (q i) (hp i).ne'
    simp_rw [hterm]
    exact hZq
  set S := Finset.univ.image Y
  have hS : S.Nonempty := hne.image Y
  set a := S.min' hS
  set b := S.max' hS
  have ha_le : ∀ i, a ≤ Y i := fun i =>
    Finset.min'_le S (Y i) (Finset.mem_image_of_mem Y (Finset.mem_univ i))
  have hle_b : ∀ i, Y i ≤ b := fun i =>
    Finset.le_max' S (Y i) (Finset.mem_image_of_mem Y (Finset.mem_univ i))
  have ha_mem : ∃ i, Y i = a := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨i, hi⟩
  have hb_mem : ∃ j, Y j = b := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    exact ⟨j, hj⟩
  have hba_le : b - a ≤ 2 * ε := by
    obtain ⟨i, hi⟩ := ha_mem
    obtain ⟨j, hj⟩ := hb_mem
    rw [← hi, ← hj]
    exact hY_osc j i
  have hab : a ≤ b := by
    obtain ⟨i, _⟩ := hne
    exact (ha_le i).trans (hle_b i)
  set μ := ∑ i, p i * Y i
  have hkl_eq : ∑ i, p i * Real.log (p i / q i) = -μ := by
    dsimp only [μ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hY_neg i]
    ring
  rw [hkl_eq]
  rcases hab.eq_or_lt with h_eq | hab_lt
  · have hY_const : ∀ i, Y i = a := fun i =>
      le_antisymm (h_eq ▸ hle_b i) (ha_le i)
    have hμ_eq : μ = a := by
      dsimp only [μ]
      simp_rw [hY_const, ← Finset.sum_mul, hZp, one_mul]
    have hexp_a : Real.exp a = 1 := by
      have : ∑ i, p i * Real.exp (Y i) = Real.exp a := by
        simp_rw [hY_const, ← Finset.sum_mul, hZp, one_mul]
      linarith
    have ha0 : a = 0 := by
      have hlog := congr_arg Real.log hexp_a
      simpa [Real.log_exp, Real.log_one] using hlog
    rw [hμ_eq, ha0, neg_zero]
    positivity
  · set h := b - a
    have hh_pos : 0 < h := sub_pos.mpr hab_lt
    have hμ_ge : a ≤ μ := by
      calc
        a = (∑ i, p i) * a := by rw [hZp, one_mul]
        _ = ∑ i, p i * a := Finset.sum_mul _ _ _
        _ ≤ ∑ i, p i * Y i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha_le i) (hp i).le
    have hμ_le : μ ≤ b := by
      calc
        μ = ∑ i, p i * Y i := rfl
        _ ≤ ∑ i, p i * b :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_b i) (hp i).le
        _ = (∑ i, p i) * b := (Finset.sum_mul _ _ _).symm
        _ = b := by rw [hZp, one_mul]
    set θ := (μ - a) / h
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hh_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
    have hexp_pt : ∀ i,
        Real.exp (Y i) ≤ (1 - (Y i - a) / h) * Real.exp a + ((Y i - a) / h) * Real.exp b := by
      intro i
      set t := (Y i - a) / h
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (ha_le i)) hh_pos.le
      have ht1 : t ≤ 1 := (div_le_one hh_pos).mpr (by linarith [hle_b i])
      have hconv : (1 - t) * a + t * b = Y i := by
        dsimp only [t, h]
        field_simp [hh_pos.ne']
        ring
      have hc := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : 0 ≤ 1 - t) ht0
        (by ring : (1 - t) + t = 1)
      simpa only [smul_eq_mul, hconv] using hc
    have hsum_t : ∑ i, p i * ((Y i - a) / h) = θ := by
      dsimp only [θ, μ]
      have : ∀ i, p i * ((Y i - a) / h) = (p i * Y i - p i * a) / h := fun i => by ring
      simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hZp, one_mul]
    have hmgf_le : 1 ≤ Real.exp a * (1 - θ + θ * Real.exp h) := by
      have h1 : 1 ≤ ∑ i, p i * ((1 - (Y i - a) / h) * Real.exp a +
          ((Y i - a) / h) * Real.exp b) := by
        calc
          1 = ∑ i, p i * Real.exp (Y i) := hsum_exp.symm
          _ ≤ ∑ i, p i * ((1 - (Y i - a) / h) * Real.exp a +
              ((Y i - a) / h) * Real.exp b) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hexp_pt i) (hp i).le
      have h2 : ∑ i, p i * ((1 - (Y i - a) / h) * Real.exp a +
          ((Y i - a) / h) * Real.exp b) =
          (1 - θ) * Real.exp a + θ * Real.exp b := by
        have hrew : ∀ i, p i * ((1 - (Y i - a) / h) * Real.exp a +
            ((Y i - a) / h) * Real.exp b) =
            (p i - p i * ((Y i - a) / h)) * Real.exp a +
              (p i * ((Y i - a) / h)) * Real.exp b := fun i => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          hZp, hsum_t]
      have h3 : (1 - θ) * Real.exp a + θ * Real.exp b =
          Real.exp a * (1 - θ + θ * Real.exp h) := by
        have hba_exp : Real.exp b = Real.exp a * Real.exp h := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [h]
          ring
        rw [hba_exp]
        ring
      linarith
    have hdenom_pos : 0 < 1 - θ + θ * Real.exp h := by
      have hexp_ge : 1 ≤ Real.exp h := Real.one_le_exp hh_pos.le
      nlinarith
    have hlog_le : 0 ≤ a + Real.log (1 - θ + θ * Real.exp h) := by
      have hlog1 := Real.log_le_log zero_lt_one hmgf_le
      rw [Real.log_one, Real.log_mul (Real.exp_pos a).ne' hdenom_pos.ne', Real.log_exp] at hlog1
      exact hlog1
    have hμ_eq : μ = a + θ * h := by
      dsimp only [θ]
      field_simp [hh_pos.ne']
      ring
    have hkl_le_cgf : -μ ≤ -θ * h + Real.log (1 - θ + θ * Real.exp h) := by
      rw [hμ_eq]
      linarith
    have hcgf_le : -θ * h + Real.log (1 - θ + θ * Real.exp h) ≤ h ^ 2 / 8 :=
      hoeffding_cgf_le hθ0 hθ1 hh_pos.le
    have hh_sq : h ^ 2 / 8 ≤ ε ^ 2 / 2 := by
      nlinarith [hh_pos, hba_le]
    linarith

/-! ### 3. Compiled Hellinger Distance (`compiled_hellinger`) -/

/-- Sharp Hellinger distance bound under bounded log-ratio oscillation
`log(p_i / q_i) - log(p_j / q_j) ≤ 2 ε`:
`1 - ∑ √(p_i q_i) ≤ 1 - 1 / cosh(ε / 2)`. -/
theorem compiled_hellinger {n : ℕ} (p q : Fin n → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hZp : ∑ i, p i = 1) (hZq : ∑ i, q i = 1)
    (hosc : ∀ i j, Real.log (p i / q i) - Real.log (p j / q j) ≤ 2 * ε) :
    1 - ∑ i, Real.sqrt (p i * q i) ≤ 1 - 1 / Real.cosh (ε / 2) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : ∑ i : Fin n, p i = 0 := by
      rw [← Finset.sum_empty (f := p), ← hempty]
    linarith
  let w : Fin n → ℝ := fun i => Real.sqrt (p i / q i)
  have hw_pos : ∀ i, 0 < w i := fun i => Real.sqrt_pos.mpr (div_pos (hp i) (hq i))
  have hw_sq : ∀ i, q i * w i ^ 2 = p i := fun i => by
    dsimp only [w]
    rw [Real.sq_sqrt (div_pos (hp i) (hq i)).le]
    exact mul_div_cancel₀ (p i) (hq i).ne'
  have hw_mul : ∀ i, q i * w i = Real.sqrt (p i * q i) := fun i => by
    dsimp only [w]
    calc
      q i * Real.sqrt (p i / q i)
          = Real.sqrt (q i ^ 2) * Real.sqrt (p i / q i) := by rw [Real.sqrt_sq (hq i).le]
      _ = Real.sqrt (q i ^ 2 * (p i / q i)) := (Real.sqrt_mul (sq_nonneg (q i)) _).symm
      _ = Real.sqrt (p i * q i) := by congr 1; field_simp [(hq i).ne']
  set S := Finset.univ.image w
  have hS : S.Nonempty := hne.image w
  set m := S.min' hS
  set M := S.max' hS
  obtain ⟨i₀, _, hi₀_raw⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  obtain ⟨j₀, _, hj₀_raw⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  have hi₀ : w i₀ = m := hi₀_raw
  have hj₀ : w j₀ = M := hj₀_raw
  have hm_pos : 0 < m := hi₀ ▸ hw_pos i₀
  have hM_pos : 0 < M := hj₀ ▸ hw_pos j₀
  have hm_le : ∀ i, m ≤ w i := fun i =>
    Finset.min'_le S (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hle_M : ∀ i, w i ≤ M := fun i =>
    Finset.le_max' S (w i) (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hmM_le : m ≤ M := hi₀ ▸ hle_M i₀
  have hratio_le : M / m ≤ Real.exp ε := by
    have hsq_ratio : (M / m) ^ 2 ≤ (Real.exp ε) ^ 2 := by
      have hM_sq : M ^ 2 = p j₀ / q j₀ := by
        rw [← hj₀]; exact Real.sq_sqrt (div_pos (hp j₀) (hq j₀)).le
      have hm_sq : m ^ 2 = p i₀ / q i₀ := by
        rw [← hi₀]; exact Real.sq_sqrt (div_pos (hp i₀) (hq i₀)).le
      have hexp_sq : (Real.exp ε) ^ 2 = Real.exp (2 * ε) := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [div_pow, hM_sq, hm_sq, hexp_sq]
      have hlog_eq : Real.log ((p j₀ / q j₀) / (p i₀ / q i₀)) =
          Real.log (p j₀ / q j₀) - Real.log (p i₀ / q i₀) :=
        Real.log_div (div_pos (hp j₀) (hq j₀)).ne' (div_pos (hp i₀) (hq i₀)).ne'
      have hpos_div : 0 < (p j₀ / q j₀) / (p i₀ / q i₀) :=
        div_pos (div_pos (hp j₀) (hq j₀)) (div_pos (hp i₀) (hq i₀))
      rw [← Real.exp_log hpos_div, hlog_eq]
      exact Real.exp_le_exp.mpr (hosc j₀ i₀)
    have hnonneg : 0 ≤ M / m := div_nonneg hM_pos.le hm_pos.le
    nlinarith [Real.exp_pos ε]
  have hquad_sum : 1 + m * M ≤ (m + M) * ∑ i, Real.sqrt (p i * q i) := by
    have hpt : ∀ i, q i * (w i ^ 2 + m * M) ≤ q i * ((m + M) * w i) := fun i => by
      have hfac : 0 ≤ (w i - m) * (M - w i) :=
        mul_nonneg (sub_nonneg.mpr (hm_le i)) (sub_nonneg.mpr (hle_M i))
      have hlin : w i ^ 2 + m * M ≤ (m + M) * w i := by nlinarith
      exact mul_le_mul_of_nonneg_left hlin (hq i).le
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs : ∑ i, q i * (w i ^ 2 + m * M) = 1 + m * M := by
      have hrew : ∀ i, q i * (w i ^ 2 + m * M) = q i * w i ^ 2 + q i * (m * M) := fun i => by ring
      simp_rw [hrew, Finset.sum_add_distrib, hw_sq, ← Finset.sum_mul, hZp, hZq, one_mul]
    have hrhs : ∑ i, q i * ((m + M) * w i) = (m + M) * ∑ i, Real.sqrt (p i * q i) := by
      have hrew : ∀ i, q i * ((m + M) * w i) = (m + M) * (q i * w i) := fun i => by ring
      simp_rw [hrew, ← Finset.mul_sum, hw_mul]
    linarith
  -- Compare `(1 + m * M) / (m + M)` against `1 / cosh (ε / 2)`.
  set R := Real.sqrt (M / m)
  have hR_ge : 1 ≤ R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr hmM_le)
  have hR_le : R ≤ Real.exp (ε / 2) := by
    have hexp_sq : Real.exp ε = Real.exp (ε / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hexp_sq] at hratio_le
    calc
      R = Real.sqrt (M / m) := rfl
      _ ≤ Real.sqrt (Real.exp (ε / 2) ^ 2) := Real.sqrt_le_sqrt hratio_le
      _ = Real.exp (ε / 2) := Real.sqrt_sq (Real.exp_pos (ε / 2)).le
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
  have he_ge : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
  have hR_sym_le : R + R⁻¹ ≤ 2 * Real.cosh (ε / 2) := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(ε / 2)) = (Real.exp (ε / 2))⁻¹ := Real.exp_neg (ε / 2)
    rw [hneg]
    have hdiff : (Real.exp (ε / 2) + (Real.exp (ε / 2))⁻¹) - (R + R⁻¹) =
        (Real.exp (ε / 2) - R) * (R * Real.exp (ε / 2) - 1) / (R * Real.exp (ε / 2)) := by
      field_simp [hR_pos.ne', (Real.exp_pos (ε / 2)).ne']
      ring
    have hnum_nn : 0 ≤ (Real.exp (ε / 2) - R) * (R * Real.exp (ε / 2) - 1) := by
      apply mul_nonneg (by linarith)
      nlinarith
    have hnn : 0 ≤ (Real.exp (ε / 2) + (Real.exp (ε / 2))⁻¹) - (R + R⁻¹) := by
      rw [hdiff]
      exact div_nonneg hnum_nn (mul_pos hR_pos (Real.exp_pos (ε / 2))).le
    linarith
  have hmM_eq : m + M = Real.sqrt (m * M) * (R + R⁻¹) := by
    have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hsM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_pos.le
    have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hR_eq : R = Real.sqrt M / Real.sqrt m := Real.sqrt_div hM_pos.le m
    have hprod_eq : Real.sqrt (m * M) = Real.sqrt m * Real.sqrt M := Real.sqrt_mul hm_pos.le M
    rw [hR_eq, hprod_eq]
    field_simp [hsm_pos.ne', hsM_pos.ne']
    nlinarith [hsm, hsM]
  have ham_gm : 2 * Real.sqrt (m * M) ≤ 1 + m * M := by
    have hsq : Real.sqrt (m * M) ^ 2 = m * M := Real.sq_sqrt (mul_pos hm_pos hM_pos).le
    nlinarith [sq_nonneg (Real.sqrt (m * M) - 1), hsq]
  have hcosh_pos : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hmM_cosh : m + M ≤ (1 + m * M) * Real.cosh (ε / 2) := by
    calc
      m + M = Real.sqrt (m * M) * (R + R⁻¹) := hmM_eq
      _ ≤ Real.sqrt (m * M) * (2 * Real.cosh (ε / 2)) :=
        mul_le_mul_of_nonneg_left hR_sym_le (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt (m * M)) * Real.cosh (ε / 2) := by ring
      _ ≤ (1 + m * M) * Real.cosh (ε / 2) :=
        mul_le_mul_of_nonneg_right ham_gm hcosh_pos.le
  have hbc_ge : 1 / Real.cosh (ε / 2) ≤ ∑ i, Real.sqrt (p i * q i) := by
    rw [div_le_iff₀ hcosh_pos]
    have h1 : (m + M) * 1 ≤ (m + M) * ((∑ i, Real.sqrt (p i * q i)) * Real.cosh (ε / 2)) := by
      calc
        (m + M) * 1 = m + M := mul_one _
        _ ≤ (1 + m * M) * Real.cosh (ε / 2) := hmM_cosh
        _ ≤ ((m + M) * ∑ i, Real.sqrt (p i * q i)) * Real.cosh (ε / 2) :=
          mul_le_mul_of_nonneg_right hquad_sum hcosh_pos.le
        _ = (m + M) * ((∑ i, Real.sqrt (p i * q i)) * Real.cosh (ε / 2)) := by ring
    exact le_of_mul_le_mul_left h1 (add_pos hm_pos hM_pos)
  linarith

/-! ### 4. Local Discrepancy Screen (`local_discrepancy`) -/

/-- Linearized posterior-displacement screen: bounding a perturbed scalar discrepancy `δ'`
from base discrepancy `δ`, linear sensitivity `e`, coordinate bounds `|z_i| ≤ s_i`,
and Taylor/linearization remainder `r`. -/
theorem local_discrepancy {d : ℕ}
    (e s z : Fin d → ℝ) (δ δ' r ε : ℝ)
    (hs : ∀ i, |z i| ≤ s i)
    (hrem : |δ' - δ - dotProduct e z| ≤ r)
    (hbudget : |δ| + (∑ i, |e i| * s i) + r ≤ ε) :
    |δ'| ≤ ε := by
  have hsplit : δ' = δ + dotProduct e z + (δ' - δ - dotProduct e z) := by ring
  have hdot : |dotProduct e z| ≤ ∑ i, |e i| * s i := by
    calc
      |dotProduct e z| = |∑ i, e i * z i| := rfl
      _ ≤ ∑ i, |e i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |e i| * |z i| := Finset.sum_congr rfl fun i _ => abs_mul (e i) (z i)
      _ ≤ ∑ i, |e i| * s i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (abs_nonneg (e i))
  calc
    |δ'| = |δ + dotProduct e z + (δ' - δ - dotProduct e z)| := by rw [← hsplit]
    _ ≤ |δ + dotProduct e z| + |δ' - δ - dotProduct e z| := abs_add_le _ _
    _ ≤ (|δ| + |dotProduct e z|) + |δ' - δ - dotProduct e z| := by
      linarith [abs_add_le δ (dotProduct e z)]
    _ ≤ |δ| + (∑ i, |e i| * s i) + r := by linarith
    _ ≤ ε := hbudget

/-! ### 5. Conditional Mean Shift (`conditional_shift`, `conditional_shift_bound`) -/

/-- Precision-norm identity for a collapsed/Schur conditional mean shift `H m = e`
with `H` symmetric positive definite: `mᵀ H m = eᵀ H⁻¹ e`. -/
theorem conditional_shift {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (e m : Fin d → ℝ)
    (hH : H.PosDef) (hsolve : H *ᵥ m = e) :
    dotProduct m (H *ᵥ m) = dotProduct e (H⁻¹ *ᵥ e) := by
  have hdet_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hinv_m : H⁻¹ *ᵥ e = m := by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet_unit, Matrix.one_mulVec]
  rw [hinv_m, hsolve, dotProduct_comm]

/-- Coordinate-SD upper bound on the quadratic form `eᵀ C e`:
if `|C_{ij}| ≤ s_i s_j` and `∑ |e_i| s_i ≤ ε`, then `eᵀ C e ≤ ε^2`. -/
theorem conditional_shift_bound {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) (e s : Fin d → ℝ) (ε : ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (hc : ∀ i j, |C i j| ≤ s i * s j)
    (hb : ∑ i, |e i| * s i ≤ ε) :
    dotProduct e (C *ᵥ e) ≤ ε ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i, |e i| * s i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg (e i)) (hs i)
  have hquad : dotProduct e (C *ᵥ e) = ∑ i, ∑ j, e i * (C i j * e j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hle_abs : ∑ i, ∑ j, e i * (C i j * e j) ≤ ∑ i, ∑ j, (|e i| * s i) * (|e j| * s j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc
      e i * (C i j * e j) ≤ |e i * (C i j * e j)| := le_abs_self _
      _ = |e i| * (|C i j| * |e j|) := by rw [abs_mul, abs_mul]
      _ ≤ |e i| * ((s i * s j) * |e j|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg (e j))) (abs_nonneg (e i))
      _ = (|e i| * s i) * (|e j| * s j) := by ring
  have hprod : ∑ i, ∑ j, (|e i| * s i) * (|e j| * s j) = (∑ i, |e i| * s i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  calc
    dotProduct e (C *ᵥ e) = ∑ i, ∑ j, e i * (C i j * e j) := hquad
    _ ≤ ∑ i, ∑ j, (|e i| * s i) * (|e j| * s j) := hle_abs
    _ = (∑ i, |e i| * s i) ^ 2 := hprod
    _ ≤ ε ^ 2 := by nlinarith

/-! ### 6. Central-Difference Taylor Error, Richardson Extrapolation & Arbitration -/

/-- Exact 4th-order Taylor polynomial evaluation at `y` around `x` for a `C^5` function `f`,
using the global `iteratedDeriv` values on `uIcc x y`. -/
private lemma taylorWithinEval_four_eq
    {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y) (hf : ContDiff ℝ 5 f) :
    taylorWithinEval f 4 (Set.uIcc x y) x y =
      f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f x +
        (y - x) ^ 3 / 6 * iteratedDeriv 3 f x + (y - x) ^ 4 / 24 * iteratedDeriv 4 f x := by
  have hu : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hxy
  have hx_mem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
  have hiter : ∀ k ≤ 4, iteratedDerivWithin k f (Set.uIcc x y) x = iteratedDeriv k f x := by
    intro k hk
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by exact_mod_cast (show k ≤ 5 by omega))).contDiffAt) hx_mem
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    smul_eq_mul, Nat.factorial]
  rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega), hiter 3 (by omega),
    hiter 4 (by omega), iteratedDeriv_zero, iteratedDeriv_one]
  norm_num
  ring

/-- Central-difference Taylor remainder bound for `f ∈ C^5(ℝ)` with `|f⁽⁵⁾| ≤ M` on
`[x - h, x + h]`:
`|(f(x + h) - f(x - h)) / (2 h) - (f'(x) + f'''(x) / 6 * h^2)| ≤ M h^4 / 120`. -/
theorem central_diff_taylor_error
    (f : ℝ → ℝ) (x h M : ℝ)
    (hh : 0 < h)
    (hf : ContDiff ℝ 5 f)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 5 f t| ≤ M) :
    |(f (x + h) - f (x - h)) / (2 * h) - (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2)| ≤
      M * h ^ 4 / 120 := by
  have hne_pos : x ≠ x + h := by linarith
  have hne_neg : x ≠ x - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_pos hf.contDiffOn
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_neg hf.contDiffOn
  rw [taylorWithinEval_four_eq hne_pos hf] at hξ₁_eq
  rw [taylorWithinEval_four_eq hne_neg hf] at hξ₂_eq
  have hξ₁_Icc : ξ₁ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_lt (by linarith : x < x + h)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], hξ₁_mem.2.le⟩
  have hξ₂_Icc : ξ₂ ∈ Set.Icc (x - h) (x + h) := by
    rw [Set.uIoo_of_gt (by linarith : x - h < x)] at hξ₂_mem
    exact ⟨hξ₂_mem.1.le, by linarith [hξ₂_mem.2]⟩
  have hM₁ : |iteratedDeriv 5 f ξ₁| ≤ M := hM ξ₁ hξ₁_Icc
  have hM₂ : |iteratedDeriv 5 f ξ₂| ≤ M := hM ξ₂ hξ₂_Icc
  have h5fact : ((4 + 1).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  have hf_pos : f (x + h) =
      f x + h * deriv f x + h ^ 2 / 2 * iteratedDeriv 2 f x +
        h ^ 3 / 6 * iteratedDeriv 3 f x + h ^ 4 / 24 * iteratedDeriv 4 f x +
        iteratedDeriv 5 f ξ₁ * h ^ 5 / 120 := by
    have hsub : x + h - x = h := by ring
    rw [hsub, h5fact] at hξ₁_eq
    linarith
  have hf_neg : f (x - h) =
      f x + (-h) * deriv f x + (-h) ^ 2 / 2 * iteratedDeriv 2 f x +
        (-h) ^ 3 / 6 * iteratedDeriv 3 f x + (-h) ^ 4 / 24 * iteratedDeriv 4 f x +
        iteratedDeriv 5 f ξ₂ * (-h) ^ 5 / 120 := by
    have hsub : x - h - x = -h := by ring
    rw [hsub, h5fact] at hξ₂_eq
    linarith
  have hdiff : (f (x + h) - f (x - h)) / (2 * h) -
      (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2) =
      (iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂) * h ^ 4 / 240 := by
    rw [hf_pos, hf_neg]
    field_simp [hh.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 240),
    abs_of_pos (pow_pos hh 4)]
  calc
    |iteratedDeriv 5 f ξ₁ + iteratedDeriv 5 f ξ₂| * h ^ 4 / 240
        ≤ (|iteratedDeriv 5 f ξ₁| + |iteratedDeriv 5 f ξ₂|) * h ^ 4 / 240 := by
          gcongr
          exact abs_add_le _ _
    _ ≤ (M + M) * h ^ 4 / 240 := by gcongr
    _ = M * h ^ 4 / 120 := by ring

/-- Perturbed central-difference error bound combining the 5th-derivative Taylor remainder
with pointwise evaluation error `|f_hat - f| ≤ η` at `x ± h`. -/
theorem central_diff_perturbed_error
    (f f_hat : ℝ → ℝ) (x h M η : ℝ)
    (hh : 0 < h)
    (hf : ContDiff ℝ 5 f)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 5 f t| ≤ M)
    (hη_pos : |f_hat (x + h) - f (x + h)| ≤ η)
    (hη_neg : |f_hat (x - h) - f (x - h)| ≤ η) :
    |(f_hat (x + h) - f_hat (x - h)) / (2 * h) - (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2)| ≤
      M * h ^ 4 / 120 + η / h := by
  have htaylor := central_diff_taylor_error f x h M hh hf hM
  have hpert : |(f_hat (x + h) - f_hat (x - h)) / (2 * h) -
      (f (x + h) - f (x - h)) / (2 * h)| ≤ η / h := by
    have hrew : (f_hat (x + h) - f_hat (x - h)) / (2 * h) -
        (f (x + h) - f (x - h)) / (2 * h) =
        ((f_hat (x + h) - f (x + h)) - (f_hat (x - h) - f (x - h))) / (2 * h) := by ring
    rw [hrew, abs_div, abs_of_pos (by linarith : 0 < 2 * h)]
    calc
      |(f_hat (x + h) - f (x + h)) - (f_hat (x - h) - f (x - h))| / (2 * h)
          ≤ (|f_hat (x + h) - f (x + h)| + |f_hat (x - h) - f (x - h)|) / (2 * h) := by
            gcongr
            exact abs_sub _ _
      _ ≤ (η + η) / (2 * h) := by gcongr
      _ = η / h := by ring
  have hsplit : (f_hat (x + h) - f_hat (x - h)) / (2 * h) -
      (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2) =
      ((f_hat (x + h) - f_hat (x - h)) / (2 * h) - (f (x + h) - f (x - h)) / (2 * h)) +
      ((f (x + h) - f (x - h)) / (2 * h) - (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2)) := by
    ring
  rw [hsplit]
  calc
    |((f_hat (x + h) - f_hat (x - h)) / (2 * h) - (f (x + h) - f (x - h)) / (2 * h)) +
        ((f (x + h) - f (x - h)) / (2 * h) - (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2))|
        ≤ |(f_hat (x + h) - f_hat (x - h)) / (2 * h) - (f (x + h) - f (x - h)) / (2 * h)| +
          |(f (x + h) - f (x - h)) / (2 * h) - (deriv f x + iteratedDeriv 3 f x / 6 * h ^ 2)| :=
          abs_add_le _ _
    _ ≤ η / h + M * h ^ 4 / 120 := add_le_add hpert htaylor
    _ = M * h ^ 4 / 120 + η / h := add_comm _ _

/-- Richardson extrapolation error bound cancelling the `O(h^2)` term between `D₁` (step `h`)
and `D₂` (step `h / 2`): `|(4 D₂ - D₁) / 3 - a| ≤ M h^4 / 288 + 3 η / h`. -/
theorem richardson_error
    (D₁ D₂ a b h M η : ℝ)
    (hh : 0 < h) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (h₁ : |D₁ - (a + b * h ^ 2)| ≤ M * h ^ 4 / 120 + η / h)
    (h₂ : |D₂ - (a + b * (h / 2) ^ 2)| ≤ M * (h / 2) ^ 4 / 120 + η / (h / 2)) :
    |(4 * D₂ - D₁) / 3 - a| ≤ M * h ^ 4 / 288 + 3 * η / h := by
  have _ : 0 ≤ M ∧ 0 ≤ η := ⟨hM, hη⟩
  set e₁ := D₁ - (a + b * h ^ 2)
  set e₂ := D₂ - (a + b * (h / 2) ^ 2)
  have hrew : (4 * D₂ - D₁) / 3 - a = (4 * e₂ - e₁) / 3 := by
    dsimp only [e₁, e₂]
    ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |4 * e₂ - e₁| ≤ 4 * |e₂| + |e₁| := by
    calc
      |4 * e₂ - e₁| ≤ |4 * e₂| + |e₁| := abs_sub _ _
      _ = 4 * |e₂| + |e₁| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hcomb : (4 * (M * (h / 2) ^ 4 / 120 + η / (h / 2)) + (M * h ^ 4 / 120 + η / h)) / 3 =
      M * h ^ 4 / 288 + 3 * η / h := by
    field_simp [hh.ne']
    ring
  calc
    |4 * e₂ - e₁| / 3 ≤ (4 * |e₂| + |e₁|) / 3 := by gcongr
    _ ≤ (4 * (M * (h / 2) ^ 4 / 120 + η / (h / 2)) + (M * h ^ 4 / 120 + η / h)) / 3 := by
      gcongr
    _ = M * h ^ 4 / 288 + 3 * η / h := hcomb

/-- End-to-end Richardson central-difference error bound from `f ∈ C^5(ℝ)`,
`|f⁽⁵⁾| ≤ M` on `[x - h, x + h]`, and pointwise evaluation error `|f_hat - f| ≤ η`. -/
theorem richardson_central_diff_error
    (f f_hat : ℝ → ℝ) (x h M η : ℝ)
    (hh : 0 < h) (hM_nonneg : 0 ≤ M) (hη_nonneg : 0 ≤ η)
    (hf : ContDiff ℝ 5 f)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 5 f t| ≤ M)
    (hη : ∀ t ∈ Set.Icc (x - h) (x + h), |f_hat t - f t| ≤ η) :
    let D₁ := (f_hat (x + h) - f_hat (x - h)) / (2 * h)
    let D₂ := (f_hat (x + h / 2) - f_hat (x - h / 2)) / (2 * (h / 2))
    |(4 * D₂ - D₁) / 3 - deriv f x| ≤ M * h ^ 4 / 288 + 3 * η / h := by
  dsimp only
  have h1 := central_diff_perturbed_error f f_hat x h M η hh hf hM
    (hη (x + h) ⟨by linarith, le_rfl⟩)
    (hη (x - h) ⟨le_rfl, by linarith⟩)
  have hsub : Set.Icc (x - h / 2) (x + h / 2) ⊆ Set.Icc (x - h) (x + h) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have h2 := central_diff_perturbed_error f f_hat x (h / 2) M η (half_pos hh) hf
    (fun t ht => hM t (hsub ht))
    (hη (x + h / 2) (hsub ⟨by linarith, le_rfl⟩))
    (hη (x - h / 2) (hsub ⟨le_rfl, by linarith⟩))
  exact richardson_error _ _ (deriv f x) (iteratedDeriv 3 f x / 6) h M η
    hh hM_nonneg hη_nonneg h1 h2

/-- Soundness of thresholded arbitration: if `|estimate - a| ≤ U` and
`|estimate - claimed| + U ≤ ε`, then `|a - claimed| ≤ ε`. -/
theorem arbitration_sound
    (a estimate claimed U ε : ℝ)
    (herr : |estimate - a| ≤ U)
    (hpass : |estimate - claimed| + U ≤ ε) :
    |a - claimed| ≤ ε := by
  have hsplit : a - claimed = (estimate - claimed) - (estimate - a) := by ring
  calc
    |a - claimed| = |(estimate - claimed) - (estimate - a)| := by rw [hsplit]
    _ ≤ |estimate - claimed| + |estimate - a| := abs_sub _ _
    _ ≤ |estimate - claimed| + U := by linarith
    _ ≤ ε := hpass

/-- Global optimality of `hOpt = (216 η / M)^(1/5)` for the Richardson error bound
`h ↦ M h^4 / 288 + 3 η / h` over all `h > 0`. -/
theorem richardson_opt_step_le
    (M η h : ℝ)
    (hM : 0 < M) (hη : 0 < η) (hh : 0 < h) :
    let hOpt := (216 * η / M) ^ ((1 : ℝ) / 5)
    M * hOpt ^ 4 / 288 + 3 * η / hOpt ≤ M * h ^ 4 / 288 + 3 * η / h := by
  dsimp only
  set hOpt := (216 * η / M) ^ ((1 : ℝ) / 5)
  have hratio_pos : 0 < 216 * η / M := by positivity
  have hhOpt_pos : 0 < hOpt := Real.rpow_pos_of_pos hratio_pos _
  have hhOpt5 : hOpt ^ 5 = 216 * η / M := by
    dsimp only [hOpt]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    norm_num
  have hM_hOpt5 : M * hOpt ^ 5 = 216 * η := by
    rw [hhOpt5]
    exact mul_div_cancel₀ _ hM.ne'
  set t := h / hOpt
  have ht_pos : 0 < t := div_pos hh hhOpt_pos
  have hh_eq : h = t * hOpt := (div_mul_cancel₀ h hhOpt_pos.ne').symm
  have hdiff : (M * h ^ 4 / 288 + 3 * η / h) - (M * hOpt ^ 4 / 288 + 3 * η / hOpt) =
      3 * η / (4 * hOpt) * ((t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) / t) := by
    rw [hh_eq]
    have hM_hOpt4 : M * hOpt ^ 4 / 288 = 3 * η / (4 * hOpt) := by
      field_simp [hhOpt_pos.ne']
      linarith [hM_hOpt5]
    have h1 : M * (t * hOpt) ^ 4 / 288 = t ^ 4 * (M * hOpt ^ 4 / 288) := by ring
    rw [h1, hM_hOpt4]
    field_simp [hhOpt_pos.ne', ht_pos.ne']
    ring
  have hnn : 0 ≤ 3 * η / (4 * hOpt) * ((t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) / t) := by
    positivity
  linarith

/-- The derivative of `h ↦ M h^4 / 288 + 3 η / h` vanishes at `hOpt = (216 η / M)^(1/5)`. -/
theorem richardson_opt_step_hasDerivAt_zero
    (M η : ℝ) (hM : 0 < M) (hη : 0 < η) :
    let hOpt := (216 * η / M) ^ ((1 : ℝ) / 5)
    HasDerivAt (fun h => M * h ^ 4 / 288 + 3 * η / h) 0 hOpt := by
  dsimp only
  set hOpt := (216 * η / M) ^ ((1 : ℝ) / 5)
  have hratio_pos : 0 < 216 * η / M := by positivity
  have hhOpt_pos : 0 < hOpt := Real.rpow_pos_of_pos hratio_pos _
  have hhOpt5 : hOpt ^ 5 = 216 * η / M := by
    dsimp only [hOpt]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    norm_num
  have hM_hOpt5 : M * hOpt ^ 5 = 216 * η := by
    rw [hhOpt5]
    exact mul_div_cancel₀ _ hM.ne'
  have hd1 : HasDerivAt (fun t => M * t ^ 4 / 288) (M * (4 * hOpt ^ 3) / 288) hOpt := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 4) (4 * hOpt ^ 3) hOpt := by
      simpa using hasDerivAt_pow 4 hOpt
    exact (hpow.const_mul M).div_const 288
  have hd2 : HasDerivAt (fun t => 3 * η / t) (-(3 * η) / hOpt ^ 2) hOpt := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(hOpt ^ 2)⁻¹) hOpt :=
      hasDerivAt_inv hhOpt_pos.ne'
    simpa [div_eq_mul_inv] using hinv.const_mul (3 * η)
  have hd := hd1.add hd2
  convert hd using 1
  field_simp [hhOpt_pos.ne']
  linarith [hM_hOpt5]

/-- Exact simplification of the half-step Richardson bound `R_{h/2}`:
`M (h / 2)^4 / 288 + 3 η / (h / 2) = M h^4 / 4608 + 6 η / h`. -/
theorem richardson_half_step_bound_eq (M η h : ℝ) :
    M * (h / 2) ^ 4 / 288 + 3 * η / (h / 2) = M * h ^ 4 / 4608 + 6 * η / h := by
  ring

/-- The derivative of the half-step Richardson bound `h ↦ M (h/2)^4 / 288 + 3 η / (h/2)`
vanishes at `h > 0` if and only if `h^5 = 6912 η / M`. -/
theorem richardson_half_step_deriv_zero_iff
    (M η h : ℝ) (hM : 0 < M) (hh : 0 < h) :
    HasDerivAt (fun t => M * (t / 2) ^ 4 / 288 + 3 * η / (t / 2)) 0 h ↔
      h ^ 5 = 6912 * η / M := by
  have heq : (fun t => M * (t / 2) ^ 4 / 288 + 3 * η / (t / 2)) =
      (fun t => M * t ^ 4 / 4608 + 6 * η / t) :=
    funext (richardson_half_step_bound_eq M η)
  rw [heq]
  have hd1 : HasDerivAt (fun t => M * t ^ 4 / 4608) (M * (4 * h ^ 3) / 4608) h := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 4) (4 * h ^ 3) h := by
      simpa using hasDerivAt_pow 4 h
    exact (hpow.const_mul M).div_const 4608
  have hd2 : HasDerivAt (fun t => 6 * η / t) (-(6 * η) / h ^ 2) h := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(h ^ 2)⁻¹) h :=
      hasDerivAt_inv hh.ne'
    simpa [div_eq_mul_inv] using hinv.const_mul (6 * η)
  have hd : HasDerivAt (fun t => M * t ^ 4 / 4608 + 6 * η / t)
      (M * (4 * h ^ 3) / 4608 + -(6 * η) / h ^ 2) h := hd1.add hd2
  constructor
  · intro hzero
    have hval : M * (4 * h ^ 3) / 4608 + -(6 * η) / h ^ 2 = 0 := hd.unique hzero
    have hM5 : M * h ^ 5 = 6912 * η := by
      have hmul := congr_arg (· * (1152 * h ^ 2)) hval
      field_simp [hh.ne'] at hmul
      linarith
    exact (eq_div_iff hM.ne').mpr (by linarith)
  · intro h5
    have hM5 : M * h ^ 5 = 6912 * η := by
      rw [h5]
      exact mul_div_cancel₀ _ hM.ne'
    convert hd using 1
    field_simp [hh.ne']
    linarith

/-- Global optimality of `hOpt = (6912 η / M)^(1/5)` for the half-step Richardson bound
`R_{h/2}`: `M (hOpt / 2)^4 / 288 + 3 η / (hOpt / 2) ≤ M (h / 2)^4 / 288 + 3 η / (h / 2)`. -/
theorem richardson_half_step_opt_le
    (M η h : ℝ) (hM : 0 < M) (hη : 0 < η) (hh : 0 < h) :
    let hOpt := (6912 * η / M) ^ ((1 : ℝ) / 5)
    M * (hOpt / 2) ^ 4 / 288 + 3 * η / (hOpt / 2) ≤ M * (h / 2) ^ 4 / 288 + 3 * η / (h / 2) := by
  dsimp only
  have hhalf_eq : (6912 * η / M) ^ ((1 : ℝ) / 5) / 2 = (216 * η / M) ^ ((1 : ℝ) / 5) := by
    have hratio : 6912 * η / M = (2 : ℝ) ^ 5 * (216 * η / M) := by ring
    rw [hratio, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hhalf_eq]
  exact richardson_opt_step_le M η (h / 2) hM hη (half_pos hh)

end Cascade.Certificates.CompiledDensityAuditV071
