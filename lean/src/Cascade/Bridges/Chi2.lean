import Cascade.Specs.PilotSpec
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Route A: exact `0.50` Gaussian ESS floor and `χ²` finiteness

All results here are unconditional: they need neither `components_normalized`
nor `q0_density`. The only normalising constant used is the 1D Gaussian one,
which Mathlib provides (`integral_gaussianPDFReal_eq_one`).

The proofs only use *lower* bounds on `q0` coming from single mixture
components (every component is nonnegative), so measurability of `q0` is never
needed for the `lintegral` statements.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators ENNReal

namespace Cascade.Chi2

open Cascade

/-! ### Elementary facts about `sqn` and `euclNorm` -/

lemma sqn_nonneg {d : ℕ} (x : Vec d) : 0 ≤ sqn x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma euclNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

lemma euclNorm_sq {d : ℕ} (x : Vec d) : euclNorm x ^ 2 = sqn x :=
  Real.sq_sqrt (sqn_nonneg x)

lemma continuous_euclNorm (d : ℕ) : Continuous (euclNorm : Vec d → ℝ) := by
  unfold euclNorm sqn; fun_prop

/-- The sup norm is bounded by the Euclidean norm. -/
lemma norm_le_euclNorm {d : ℕ} (x : Vec d) : ‖x‖ ≤ euclNorm x := by
  refine (pi_norm_le_iff_of_nonneg (euclNorm_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

/-- Cauchy–Schwarz on each row: `‖M v‖² ≤ ‖M‖_F² ‖v‖²`. -/
lemma sqn_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    sqn (M *ᵥ v) ≤ (∑ i, ∑ j, M i j ^ 2) * sqn v := by
  unfold sqn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma sqn_sub_le {d : ℕ} (x y : Vec d) : sqn (x - y) ≤ 2 * sqn x + 2 * sqn y := by
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

/-- Affine control of the whitened coordinates: `‖M (z - μ)‖² ≤ A (1 + ‖z‖²)`. -/
lemma sqn_affine_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (μ : Vec d) :
    ∃ A, 0 ≤ A ∧ ∀ z, sqn (M *ᵥ (z - μ)) ≤ A * (1 + sqn z) := by
  set F := ∑ i, ∑ j, M i j ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hμ := sqn_nonneg μ
  refine ⟨2 * F * (1 + sqn μ), by positivity, fun z => ?_⟩
  have hz := sqn_nonneg z
  calc sqn (M *ᵥ (z - μ)) ≤ F * sqn (z - μ) := sqn_mulVec_le M _
    _ ≤ F * (2 * sqn z + 2 * sqn μ) := mul_le_mul_of_nonneg_left (sqn_sub_le z μ) hF
    _ ≤ 2 * F * (1 + sqn μ) * (1 + sqn z) := by nlinarith [mul_nonneg hF (mul_nonneg hz hμ)]

/-! ### Positivity of the mixture components -/

lemma gaussStd_pos (d : ℕ) (ε : Vec d) : 0 < gaussStd d ε := by
  unfold gaussStd; positivity

lemma studentT_pos (d : ℕ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (ε : Vec d) :
    0 < studentT d ν s ε := by
  unfold studentT
  have hq := sqn_nonneg ε
  have h1 : 0 < 1 + sqn ε / (ν * s ^ 2) := by positivity
  have := Real.Gamma_pos_of_pos (show 0 < (ν + d) / 2 by positivity)
  have := Real.Gamma_pos_of_pos (show 0 < ν / 2 by positivity)
  positivity

lemma cauchyProd_pos (d : ℕ) {s : ℝ} (hs : 0 < s) (ε : Vec d) : 0 < cauchyProd d s ε :=
  Finset.prod_pos fun j _ => by positivity

lemma comp5_pos (d : ℕ) (ε : Vec d) : 0 < comp5 d ε := by
  have := gaussStd_pos d ε
  have := studentT_pos d (ν := 7) (s := 1.15) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 3) (s := 1.5) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 1) (s := 2) (by norm_num) (by norm_num) ε
  have := cauchyProd_pos d (s := 2) (by norm_num) ε
  unfold comp5; positivity

lemma gauss_le_comp5 (d : ℕ) (ε : Vec d) : 0.50 * gaussStd d ε ≤ comp5 d ε := by
  have := studentT_pos d (ν := 7) (s := 1.15) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 3) (s := 1.5) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 1) (s := 2) (by norm_num) (by norm_num) ε
  have := cauchyProd_pos d (s := 2) (by norm_num) ε
  unfold comp5; linarith

lemma t1_le_comp5 (d : ℕ) (ε : Vec d) : 0.05 * studentT d 1 2 ε ≤ comp5 d ε := by
  have := gaussStd_pos d ε
  have := studentT_pos d (ν := 7) (s := 1.15) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 3) (s := 1.5) (by norm_num) (by norm_num) ε
  have := cauchyProd_pos d (s := 2) (by norm_num) ε
  unfold comp5; linarith

lemma cauchy_le_comp5 (d : ℕ) (ε : Vec d) : 0.05 * cauchyProd d 2 ε ≤ comp5 d ε := by
  have := gaussStd_pos d ε
  have := studentT_pos d (ν := 7) (s := 1.15) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 3) (s := 1.5) (by norm_num) (by norm_num) ε
  have := studentT_pos d (ν := 1) (s := 2) (by norm_num) (by norm_num) ε
  unfold comp5; linarith

/-- Every chart term is a lower bound for `q0` (all terms are nonnegative). -/
lemma term_le_q0 {d K : ℕ} (charts : Fin K → Chart d) (hw : ∀ k, 0 ≤ (charts k).weight)
    (k : Fin K) (z : Vec d) :
    (charts k).weight * |(charts k).L.det|⁻¹ * comp5 d ((charts k).eps z) ≤ q0 charts z := by
  unfold q0
  refine Finset.single_le_sum
    (f := fun k => (charts k).weight * |(charts k).L.det|⁻¹ * comp5 d ((charts k).eps z))
    (fun j _ => ?_) (Finset.mem_univ k)
  have := hw j
  have := (comp5_pos d ((charts j).eps z)).le
  positivity

lemma nonempty_of_mixtureValid {d K : ℕ} {charts : Fin K → Chart d} (hv : MixtureValid charts) :
    Nonempty (Fin K) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hv.weight_sum
  simp at this

/-! ### The standardized `K = 1` chart -/

lemma eps_stdChart (d : ℕ) (z : Vec d) : (stdChart d).eps z = z := by
  simp [Chart.eps, stdChart]

lemma q0_stdChart (d : ℕ) (z : Vec d) : q0 (fun _ : Fin 1 => stdChart d) z = comp5 d z := by
  simp [q0, stdChart, Chart.eps]

lemma mixtureValid_stdChart (d : ℕ) : MixtureValid (fun _ : Fin 1 => stdChart d) :=
  ⟨fun _ => by simp [stdChart], by simp [stdChart], fun _ => by simp [stdChart]⟩

/-! ### Gaussian normalisation -/

lemma gaussStd_eq_prod (d : ℕ) (ε : Vec d) :
    gaussStd d ε = ∏ i, gaussianPDFReal 0 1 (ε i) := by
  simp only [gaussStd, sqn, gaussianPDFReal]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  · rw [NNReal.coe_one, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul_natCast (by positivity)]
    congr 1; ring
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [NNReal.coe_one, sub_zero]
    ring

lemma integrable_gaussStd (d : ℕ) : Integrable (gaussStd d) := by
  have : gaussStd d = fun ε : Vec d => ∏ i, gaussianPDFReal 0 1 (ε i) :=
    funext (gaussStd_eq_prod d)
  rw [this]
  exact Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 1)

lemma lintegral_gaussStd (d : ℕ) : ∫⁻ ε, ENNReal.ofReal (gaussStd d ε) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussStd d)
    (Filter.Eventually.of_forall fun ε => (gaussStd_pos d ε).le)]
  have : gaussStd d = fun ε : Vec d => ∏ i, gaussianPDFReal 0 1 (ε i) :=
    funext (gaussStd_eq_prod d)
  rw [this]
  show ENNReal.ofReal (∫ x : Fin d → ℝ, ∏ i, gaussianPDFReal 0 1 (x i)) = 1
  rw [integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  simp

/-! ### Exact `0.50` Gaussian ESS floor -/

theorem ess_floor_gaussian : Cascade.Spec.ess_floor_gaussian := by
  intro d
  set f : Vec d → ℝ := fun z => gaussStd d z ^ 2 / q0 (fun _ : Fin 1 => stdChart d) z with hfdef
  have hq : ∀ z, q0 (fun _ : Fin 1 => stdChart d) z = comp5 d z := q0_stdChart d
  have hpos : ∀ z, 0 < f z := fun z => by
    simp only [hfdef, hq]
    have := gaussStd_pos d z
    have := comp5_pos d z
    positivity
  have hle : ∀ z, f z ≤ 2 * gaussStd d z := fun z => by
    simp only [hfdef, hq]
    have hp := gaussStd_pos d z
    have hc := gauss_le_comp5 d z
    have hc' := comp5_pos d z
    rw [div_le_iff₀ hc']
    nlinarith
  have hlint : ∫⁻ z, ENNReal.ofReal (f z) ≤ 2 := by
    calc ∫⁻ z, ENNReal.ofReal (f z) ≤ ∫⁻ z, 2 * ENNReal.ofReal (gaussStd d z) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hle z)
      _ = 2 := by rw [lintegral_const_mul' _ _ (by simp), lintegral_gaussStd, mul_one]
  have hmeas : AEStronglyMeasurable f := by
    have : f = fun z => gaussStd d z ^ 2 / comp5 d z := funext fun z => by simp only [hfdef, hq]
    rw [this]
    apply Measurable.aestronglyMeasurable
    unfold comp5 gaussStd studentT cauchyProd sqn
    fun_prop
  have hint : Integrable f :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => (hpos z).le)).2
      (lt_of_le_of_lt hlint (by norm_num))⟩
  refine ⟨hlint, hint, ?_⟩
  have hI2 : ∫ z, f z ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (hpos z).le)
      hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hlint)
  have hIpos : 0 < ∫ z, f z := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) hint]
    have : Function.support f = Set.univ := Set.eq_univ_of_forall fun z => (hpos z).ne'
    rw [this]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  unfold essFrac
  exact one_div_le_one_div_of_le hIpos hI2

/-! ### `χ²` finiteness (a): elliptical tails -/

/-- Global polynomial lower bound on `q0` from the `0.05 t_1^ell` component of any chart:
`q0 z ≥ c₁ (1 + ‖z‖²)^{-(d+1)/2}`. -/
lemma q0_ge_poly {d K : ℕ} (charts : Fin K → Chart d) (hv : MixtureValid charts) :
    ∃ c₁ > 0, ∀ z, c₁ * (1 + sqn z) ^ (-(1 + (d : ℝ)) / 2) ≤ q0 charts z := by
  obtain ⟨k⟩ := nonempty_of_mixtureValid hv
  obtain ⟨A, hA, hAz⟩ := sqn_affine_le (charts k).L⁻¹ (charts k).center
  have hw := hv.weight_pos k
  have ha : 0 < |(charts k).L.det|⁻¹ := inv_pos.2 (abs_pos.2 (hv.det_ne k))
  have hG1 := Real.Gamma_pos_of_pos (show 0 < (1 + (d : ℝ)) / 2 by positivity)
  have hG2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  set Kd : ℝ := Real.Gamma ((1 + d) / 2) / (Real.Gamma (1 / 2) * (1 * π) ^ ((d : ℝ) / 2) * 2 ^ d)
    with hKd
  have hKd0 : 0 < Kd := by positivity
  have hA' : 0 < 1 + A / 4 := by positivity
  refine ⟨(charts k).weight * |(charts k).L.det|⁻¹ * 0.05 * Kd *
      (1 + A / 4) ^ (-(1 + (d : ℝ)) / 2), by positivity, fun z => ?_⟩
  have hz := sqn_nonneg z
  set ε := (charts k).eps z
  have hε := sqn_nonneg ε
  have hεz : sqn ε ≤ A * (1 + sqn z) := hAz z
  have hbase : 1 + sqn ε / (1 * 2 ^ 2) ≤ (1 + A / 4) * (1 + sqn z) := by
    nlinarith [mul_nonneg hA hz]
  have hexp : -(1 + (d : ℝ)) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hrp : ((1 + A / 4) * (1 + sqn z)) ^ (-(1 + (d : ℝ)) / 2) ≤
      (1 + sqn ε / (1 * 2 ^ 2)) ^ (-(1 + (d : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase hexp
  rw [Real.mul_rpow hA'.le (by positivity)] at hrp
  have hT : Kd * ((1 + A / 4) ^ (-(1 + (d : ℝ)) / 2) * (1 + sqn z) ^ (-(1 + (d : ℝ)) / 2)) ≤
      studentT d 1 2 ε := by
    unfold studentT
    rw [← hKd]
    exact mul_le_mul_of_nonneg_left hrp hKd0.le
  have hterm := term_le_q0 charts (fun j => (hv.weight_pos j).le) k z
  have hc5 := t1_le_comp5 d ε
  have hwa : 0 < (charts k).weight * |(charts k).L.det|⁻¹ := mul_pos hw ha
  calc (charts k).weight * |(charts k).L.det|⁻¹ * 0.05 * Kd * (1 + A / 4) ^ (-(1 + (d : ℝ)) / 2) *
        (1 + sqn z) ^ (-(1 + (d : ℝ)) / 2)
      = (charts k).weight * |(charts k).L.det|⁻¹ * (0.05 *
          (Kd * ((1 + A / 4) ^ (-(1 + (d : ℝ)) / 2) * (1 + sqn z) ^ (-(1 + (d : ℝ)) / 2)))) := by
        ring
    _ ≤ (charts k).weight * |(charts k).L.det|⁻¹ * (0.05 * studentT d 1 2 ε) := by
        gcongr
    _ ≤ (charts k).weight * |(charts k).L.det|⁻¹ * comp5 d ε := by gcongr
    _ ≤ q0 charts z := hterm

theorem chi2_finite_elliptical : Cascade.Spec.chi2_finite_elliptical := by
  intro d K charts hv p hp hp0 R C ν hR hν hloc htail
  obtain ⟨c₁, hc₁, hq⟩ := q0_ge_poly charts hv
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hexp : -(1 + (d : ℝ)) / 2 ≤ 0 := by linarith
  set S : Set (Vec d) := {z | euclNorm z ≤ R} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_euclNorm d).measurable measurable_const
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂, c₂ = c₁ * (1 + R ^ 2) ^ (-(1 + (d : ℝ)) / 2) := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂def]; positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 + 1 / R := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (d : ℝ) + 2 * ν - 1 := ⟨_, rfl⟩
  have hr : (d : ℝ) < r := by rw [hrdef]; linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C ^ 2 * κ ^ (1 + (d : ℝ)) / c₁ * κ ^ r := ⟨_, rfl⟩
  -- inside the ball: `q0 ≥ c₂`
  have hin : ∀ z ∈ S, p z ^ 2 / q0 charts z ≤ p z ^ 2 / c₂ := by
    intro z hz
    have hz' : sqn z ≤ R ^ 2 := by
      rw [← euclNorm_sq]
      exact pow_le_pow_left₀ (euclNorm_nonneg z) hz 2
    have h1 : (1 + R ^ 2) ^ (-(1 + (d : ℝ)) / 2) ≤ (1 + sqn z) ^ (-(1 + (d : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [sqn_nonneg z]) (by linarith) hexp
    have h2 : c₂ ≤ q0 charts z := by
      rw [hc₂def]
      exact le_trans (mul_le_mul_of_nonneg_left h1 hc₁.le) (hq z)
    exact div_le_div_of_nonneg_left (sq_nonneg _) hc₂ h2
  -- outside the ball: polynomial decay `≤ M (1 + ‖z‖)^{-r}`
  have hout : ∀ z ∉ S, p z ^ 2 / q0 charts z ≤ M * (1 + ‖z‖) ^ (-r) := by
    intro z hz
    have hRt : R < euclNorm z := lt_of_not_ge hz
    set t := euclNorm z with htdef
    have ht : 0 < t := hR.trans hRt
    have h1R : 1 ≤ t / R := (one_le_div hR).2 hRt.le
    have hκt : κ * t = t + t / R := by rw [hκdef]; field_simp
    have hsq : 1 + sqn z ≤ (κ * t) ^ 2 := by
      rw [← euclNorm_sq, ← htdef, hκt]; nlinarith
    have hq0 : c₁ * (κ * t) ^ (-(1 + (d : ℝ))) ≤ q0 charts z := by
      refine le_trans ?_ (hq z)
      refine mul_le_mul_of_nonneg_left ?_ hc₁.le
      have h := Real.rpow_le_rpow_of_nonpos (by linarith [sqn_nonneg z]) hsq hexp
      have he : ((κ * t) ^ 2) ^ (-(1 + (d : ℝ)) / 2) = (κ * t) ^ (-(1 + (d : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rwa [he] at h
    have hpsq : p z ^ 2 ≤ (C * t ^ (-((d : ℝ) + ν))) ^ 2 :=
      pow_le_pow_left₀ (hp0 z) (htail z hRt.le) 2
    have hstep : p z ^ 2 / q0 charts z ≤
        (C * t ^ (-((d : ℝ) + ν))) ^ 2 / (c₁ * (κ * t) ^ (-(1 + (d : ℝ)))) :=
      div_le_div₀ (sq_nonneg _) hpsq (by positivity) hq0
    have key : (C * t ^ (-((d : ℝ) + ν))) ^ 2 / (c₁ * (κ * t) ^ (-(1 + (d : ℝ)))) =
        C ^ 2 * κ ^ (1 + (d : ℝ)) / c₁ * t ^ (-r) := by
      have h1 : t ^ (-r) = t ^ (-((d : ℝ) + ν)) * t ^ (-((d : ℝ) + ν)) * t ^ (1 + (d : ℝ)) := by
        rw [← Real.rpow_add ht, ← Real.rpow_add ht, hrdef]; congr 1; ring
      rw [h1, Real.mul_rpow hκ.le ht.le, Real.rpow_neg hκ.le (1 + (d : ℝ)),
        Real.rpow_neg ht.le (1 + (d : ℝ))]
      have : 0 < κ ^ (1 + (d : ℝ)) := by positivity
      have : 0 < t ^ (1 + (d : ℝ)) := by positivity
      field_simp
    have hnorm : 1 + ‖z‖ ≤ κ * t := by
      have := norm_le_euclNorm z
      rw [hκt]; linarith
    have htr : t ^ (-r) ≤ κ ^ r * (1 + ‖z‖) ^ (-r) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith : -r ≤ 0)
      rw [Real.mul_rpow hκ.le ht.le, Real.rpow_neg hκ.le r] at h
      have hκr : 0 < κ ^ r := by positivity
      calc t ^ (-r) = κ ^ r * ((κ ^ r)⁻¹ * t ^ (-r)) := by field_simp
        _ ≤ κ ^ r * (1 + ‖z‖) ^ (-r) := mul_le_mul_of_nonneg_left h hκr.le
    calc p z ^ 2 / q0 charts z ≤ C ^ 2 * κ ^ (1 + (d : ℝ)) / c₁ * t ^ (-r) := key ▸ hstep
      _ ≤ C ^ 2 * κ ^ (1 + (d : ℝ)) / c₁ * (κ ^ r * (1 + ‖z‖) ^ (-r)) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = M * (1 + ‖z‖) ^ (-r) := by rw [hMdef]; ring
  have hbound : ∀ z, ENNReal.ofReal (p z ^ 2 / q0 charts z) ≤
      S.indicator (fun z => ENNReal.ofReal (p z ^ 2 / c₂)) z +
        ENNReal.ofReal (M * (1 + ‖z‖) ^ (-r)) := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact le_trans (ENNReal.ofReal_le_ofReal (hin z hz)) le_self_add
    · rw [Set.indicator_of_notMem hz, zero_add]
      exact ENNReal.ofReal_le_ofReal (hout z hz)
  have hmeas : Measurable (S.indicator fun z => ENNReal.ofReal (p z ^ 2 / c₂)) :=
    (((hp.pow_const 2).div_const c₂).ennreal_ofReal).indicator hS
  have hball : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (p z ^ 2 / c₂)) z < ∞ := by
    rw [lintegral_indicator hS]
    exact (hloc.div_const c₂).lintegral_lt_top
  have htailI : ∫⁻ z : Vec d, ENNReal.ofReal (M * (1 + ‖z‖) ^ (-r)) < ∞ := by
    refine ((integrable_one_add_norm (E := Vec d) (μ := volume) ?_).const_mul M).lintegral_lt_top
    simpa using hr
  calc ∫⁻ z, ENNReal.ofReal (p z ^ 2 / q0 charts z)
      ≤ ∫⁻ z, (S.indicator (fun z => ENNReal.ofReal (p z ^ 2 / c₂)) z +
          ENNReal.ofReal (M * (1 + ‖z‖) ^ (-r))) := lintegral_mono hbound
    _ = (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (p z ^ 2 / c₂)) z) +
          ∫⁻ z : Vec d, ENNReal.ofReal (M * (1 + ‖z‖) ^ (-r)) := lintegral_add_left hmeas _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hball, htailI⟩

/-! ### `χ²` finiteness (b): product tails -/

/-- `(1 + x²)^{-s}` is integrable on `ℝ` for `s > 1/2`. -/
lemma integrable_one_add_sq_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-s)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * s)
    (by simp; linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Affine change of variables keeps a `lintegral` finite:
`∫⁻ G(M (z - μ)) dz = |det M|⁻¹ ∫⁻ G`. -/
lemma lintegral_comp_affine_lt_top {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (μ : Vec d) {G : Vec d → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ x, G x < ∞) :
    ∫⁻ z, G (M *ᵥ (z - μ)) < ∞ := by
  rw [lintegral_sub_right_eq_self (fun z => G (M *ᵥ z)) μ]
  have h2 : ∫⁻ z, G (M *ᵥ z) = ∫⁻ x, G x ∂(Measure.map M.mulVecLin volume) := by
    rw [lintegral_map hG (LinearMap.continuous_on_pi _).measurable]
    rfl
  rw [h2, Real.map_matrix_volume_pi_eq_smul_volume_pi hM, lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

lemma cauchy_factor_ge (e : ℝ) : 1 / (2 * π * (1 + e ^ 2)) ≤ 1 / (π * 2 * (1 + (e / 2) ^ 2)) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg pi_pos.le (sq_nonneg e)]

lemma factor_eq {h ν : ℝ} (hh : 0 < h) :
    (h ^ (-(1 + ν) / 2)) ^ 2 / (1 / (2 * π * h)) = 2 * π * h ^ (-ν) := by
  have : h ^ (-ν) = (h ^ (-(1 + ν) / 2)) ^ 2 * h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add_one hh.ne']
    congr 1; push_cast; ring
  rw [this]
  field_simp

theorem chi2_finite_product : Cascade.Spec.chi2_finite_product := by
  intro d K charts hv k p hp hp0 C ν hν hbd
  have hdet : (charts k).L.det ≠ 0 := hv.det_ne k
  have ha : 0 < |(charts k).L.det|⁻¹ := inv_pos.2 (abs_pos.2 hdet)
  have hw := hv.weight_pos k
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (charts k).weight * |(charts k).L.det|⁻¹ * 0.05 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  let G : Vec d → ℝ := fun x => ∏ j, (2 * π * (1 + x j ^ 2) ^ (-ν j))
  have hG : Integrable G := by
    have h := Integrable.fintype_prod (ι := Fin d) (E := ℝ) (μ := fun _ => volume)
      (f := fun j y => 2 * π * (1 + y ^ 2) ^ (-ν j))
      (fun j => (integrable_one_add_sq_rpow (hν j)).const_mul (2 * π))
    exact h
  have hbound : ∀ z, p z ^ 2 / q0 charts z ≤ C ^ 2 / c * G ((charts k).eps z) := by
    intro z
    set ε := (charts k).eps z
    set A := ∏ j, (1 + ε j ^ 2) ^ (-(1 + ν j) / 2)
    set B := ∏ j, 1 / (2 * π * (1 + ε j ^ 2))
    have hB : 0 < B := Finset.prod_pos fun j _ => by positivity
    have hBc : B ≤ cauchyProd d 2 ε :=
      Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => cauchy_factor_ge (ε j)
    have hq : c * B ≤ q0 charts z := by
      have hterm := term_le_q0 charts (fun j => (hv.weight_pos j).le) k z
      have hc5 := cauchy_le_comp5 d ε
      calc c * B ≤ (charts k).weight * |(charts k).L.det|⁻¹ * (0.05 * cauchyProd d 2 ε) := by
            rw [hcdef, mul_assoc]; gcongr
        _ ≤ (charts k).weight * |(charts k).L.det|⁻¹ * comp5 d ε := by gcongr
        _ ≤ q0 charts z := hterm
    have hpsq : p z ^ 2 ≤ (C * A) ^ 2 := pow_le_pow_left₀ (hp0 z) (hbd z) 2
    calc p z ^ 2 / q0 charts z ≤ (C * A) ^ 2 / (c * B) :=
          div_le_div₀ (sq_nonneg _) hpsq (by positivity) hq
      _ = C ^ 2 / c * (A ^ 2 / B) := by rw [mul_pow, mul_div_mul_comm]
      _ = C ^ 2 / c * G ε := by
          congr 1
          rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun j _ => factor_eq (by positivity)
  have hGm : Measurable fun x => ENNReal.ofReal (C ^ 2 / c * G x) :=
    (measurable_const.mul (Finset.measurable_prod _ fun j _ => measurable_const.mul
      ((measurable_const.add ((measurable_pi_apply j).pow_const 2)).pow_const _))).ennreal_ofReal
  have hfin : ∫⁻ x, ENNReal.ofReal (C ^ 2 / c * G x) < ∞ :=
    (hG.const_mul (C ^ 2 / c)).lintegral_lt_top
  have hdetinv : (charts k).L⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  calc ∫⁻ z, ENNReal.ofReal (p z ^ 2 / q0 charts z)
      ≤ ∫⁻ z, ENNReal.ofReal (C ^ 2 / c * G ((charts k).L⁻¹ *ᵥ (z - (charts k).center))) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hbound z)
    _ < ∞ := lintegral_comp_affine_lt_top hdetinv (charts k).center hGm hfin

theorem chi2_finite_product_std : Cascade.Spec.chi2_finite_product_std := by
  intro d p hp hp0 C ν hν hbd
  exact chi2_finite_product d 1 (fun _ => stdChart d) (mixtureValid_stdChart d) 0 p hp hp0 C ν hν
    (fun z => by simpa [eps_stdChart] using hbd z)

end Cascade.Chi2
