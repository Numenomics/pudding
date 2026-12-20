import Cascade.Specs.PilotSpec
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Normalising constants of the defensive mixture `q_0`

* `components_normalized`: the standard Gaussian, the elliptical Student-`t_ν` with scale `s·I`
  and the product Cauchy with scale `s` are probability densities on `ℝ^d`.
* `q0_density`: `q_0` is a continuous, strictly positive probability density.

The Student-`t` normalisation uses the Gamma scale-mixture identity
`(1 + βq)^{-a} Γ(a) = ∫_{w>0} w^{a-1} e^{-w} e^{-wβq} dw`, Tonelli, and the Gaussian integral,
so no polar coordinates are needed.
-/

noncomputable section

open Real MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace Cascade.Normalization

open Cascade

/-! ## Generic helpers -/

/-- A nonnegative real function whose Bochner integral is a nonzero `r` has lower Lebesgue
integral `ofReal r` (integrability is automatic from `∫ f ≠ 0`). -/
theorem lintegral_ofReal_of_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) {r : ℝ} (h : ∫ x, f x ∂μ = r) (hr : r ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal r := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (h ▸ hr)) hf, h]

/-- Mixtures of probability densities: if each `f i` is a nonnegative density with total
mass `1`, then `Σ c_i f_i` has total mass `Σ c_i`. -/
theorem lintegral_ofReal_sum_mul {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (c : ι → ℝ) (f : ι → α → ℝ) (hc : ∀ i, 0 ≤ c i) (hf : ∀ i x, 0 ≤ f i x)
    (hm : ∀ i, Measurable (f i)) (h1 : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ = 1) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * f i x) ∂μ = ENNReal.ofReal (∑ i ∈ s, c i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc i) (hf i _)),
    ENNReal.ofReal_mul (hc _)]
  rw [lintegral_finsetSum _ (fun i _ => (hm i).ennreal_ofReal.const_mul _),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i)]
  simp_rw [lintegral_const_mul _ (hm _).ennreal_ofReal, h1, mul_one]

/-- `√x ^ d = x ^ (d/2)` for `x ≥ 0`. -/
theorem sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : √x ^ d = x ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

/-- Affine change of variables `z ↦ A⁻¹ (z - μ)` on `ℝ^d`. -/
theorem lintegral_comp_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (m : Vec d) {g : Vec d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (A⁻¹ *ᵥ (z - m)) = ENNReal.ofReal |A.det| * ∫⁻ ε, g ε := by
  rw [lintegral_sub_right_eq_self (fun z => g (A⁻¹ *ᵥ z)) m]
  have hinv : A⁻¹.mulVecLin.det = A.det⁻¹ := by
    rw [Matrix.det_mulVecLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet : A⁻¹.mulVecLin.det ≠ 0 := by rw [hinv]; exact inv_ne_zero hA
  change ∫⁻ z, g (A⁻¹.mulVecLin z) = _
  rw [← lintegral_map hg (LinearMap.continuous_of_finiteDimensional _).measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, lintegral_smul_measure, hinv,
    inv_inv, smul_eq_mul]

/-! ## Gaussian integral on `ℝ^d` -/

theorem sqn_nonneg {d : ℕ} (x : Vec d) : 0 ≤ sqn x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem continuous_sqn (d : ℕ) : Continuous (sqn : Vec d → ℝ) := by
  unfold sqn; fun_prop

theorem integral_exp_neg_mul_sqn (d : ℕ) (c : ℝ) :
    ∫ ε : Vec d, Real.exp (-(c * sqn ε)) = √(π / c) ^ d := by
  have : ∀ ε : Vec d, Real.exp (-(c * sqn ε)) = ∏ i, Real.exp (-c * ε i ^ 2) := by
    intro ε
    rw [sqn, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp [neg_mul]
  simp_rw [this]
  rw [volume_pi, integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-c * x ^ 2)),
    integral_gaussian, Fintype.card_fin]

theorem lintegral_exp_neg_mul_sqn (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ε : Vec d, ENNReal.ofReal (Real.exp (-(c * sqn ε))) =
      ENNReal.ofReal ((π / c) ^ ((d : ℝ) / 2)) := by
  rw [lintegral_ofReal_of_integral_eq (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (integral_exp_neg_mul_sqn d c) (by positivity), sqrt_pow_eq_rpow (by positivity)]

/-! ## Gaussian component -/

theorem gaussStd_pos (d : ℕ) (ε : Vec d) : 0 < gaussStd d ε := by
  unfold gaussStd; positivity

theorem continuous_gaussStd (d : ℕ) : Continuous (gaussStd d) := by
  unfold gaussStd; have := continuous_sqn d; fun_prop

theorem lintegral_gaussStd (d : ℕ) : ∫⁻ ε, ENNReal.ofReal (gaussStd d ε) = 1 := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hint : ∫ ε : Vec d, gaussStd d ε = 1 := by
    have : ∀ ε : Vec d, gaussStd d ε =
        (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-((1 / 2) * sqn ε)) := by
      intro ε; unfold gaussStd; congr 2; ring
    simp_rw [this]
    rw [integral_const_mul, integral_exp_neg_mul_sqn, sqrt_pow_eq_rpow (by positivity),
      div_div_eq_mul_div, div_one, mul_comm π 2, neg_div, Real.rpow_neg h2.le,
      inv_mul_cancel₀ (by positivity)]
  rw [lintegral_ofReal_of_integral_eq (ae_of_all _ fun ε => (gaussStd_pos d ε).le) hint
    one_ne_zero, ENNReal.ofReal_one]

/-! ## Product Cauchy component -/

theorem integral_cauchy1 {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, 1 / (π * s * (1 + (x / s) ^ 2)) = 1 := by
  have : ∀ x : ℝ, 1 / (π * s * (1 + (x / s) ^ 2)) = (π * s)⁻¹ * (1 + (x / s) ^ 2)⁻¹ := by
    intro x; rw [one_div, mul_inv]
  simp_rw [this]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
  field_simp

theorem cauchyProd_pos (d : ℕ) {s : ℝ} (hs : 0 < s) (ε : Vec d) : 0 < cauchyProd d s ε := by
  unfold cauchyProd; exact Finset.prod_pos fun j _ => by positivity

theorem continuous_cauchyProd (d : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (cauchyProd d s) := by
  unfold cauchyProd
  refine continuous_finsetProd _ fun j _ => ?_
  have hg : Continuous fun ε : Vec d => π * s * (1 + (ε j / s) ^ 2) := by fun_prop
  exact continuous_const.div hg fun ε => (by positivity : π * s * (1 + (ε j / s) ^ 2) ≠ 0)

theorem lintegral_cauchyProd (d : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ ε, ENNReal.ofReal (cauchyProd d s ε) = 1 := by
  have hint : ∫ ε : Vec d, cauchyProd d s ε = 1 := by
    unfold cauchyProd
    rw [volume_pi, integral_fintype_prod_eq_pow (fun x : ℝ => 1 / (π * s * (1 + (x / s) ^ 2))),
      integral_cauchy1 hs, one_pow]
  rw [lintegral_ofReal_of_integral_eq (ae_of_all _ fun ε => (cauchyProd_pos d hs ε).le) hint
    one_ne_zero, ENNReal.ofReal_one]

/-! ## Student-`t` component via the Gamma scale mixture -/

/-- `∫_{w>0} w^{a-1} e^{-rw} dw = r^{-a} Γ(a)` as a lower Lebesgue integral. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ w in Ioi 0, ENNReal.ofReal (w ^ (a - 1) * Real.exp (-(r * w))) =
      ENNReal.ofReal (r ^ (-a) * Real.Gamma a) := by
  have hG := Real.Gamma_pos_of_pos ha
  rw [lintegral_ofReal_of_integral_eq ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun w (hw : 0 < w) => by positivity))
    (Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr) (by positivity),
    Real.rpow_neg hr.le, one_div, Real.inv_rpow hr.le]

theorem studentT_nonneg (d : ℕ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (ε : Vec d) :
    0 ≤ studentT d ν s ε := by
  have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < (ν + d) / 2)
  have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν / 2)
  have h3 := sqn_nonneg ε
  unfold studentT; positivity

theorem continuous_studentT (d : ℕ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    Continuous (studentT d ν s) := by
  unfold studentT
  have := continuous_sqn d
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun ε => Or.inl ?_)
  have := sqn_nonneg ε
  positivity

theorem lintegral_studentT (d : ℕ) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    ∫⁻ ε, ENNReal.ofReal (studentT d ν s ε) = 1 := by
  set a : ℝ := (ν + d) / 2 with ha_def
  set β : ℝ := ν * s ^ 2 with hβ_def
  have ha : 0 < a := by positivity
  have hβ : 0 < β := by positivity
  have hGa := Real.Gamma_pos_of_pos ha
  have hGν := Real.Gamma_pos_of_pos (by positivity : 0 < ν / 2)
  set K : ℝ := 1 / (Real.Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * s ^ d) with hK_def
  have hK : 0 ≤ K := by positivity
  -- Step 1: Gamma scale-mixture representation of the Student-t kernel.
  have step1 : ∀ ε : Vec d, ENNReal.ofReal (studentT d ν s ε) = ENNReal.ofReal K *
      ∫⁻ w in Ioi 0, ENNReal.ofReal (w ^ (a - 1) * Real.exp (-((1 + sqn ε / β) * w))) := by
    intro ε
    have hr : 0 < 1 + sqn ε / β := by have := sqn_nonneg ε; positivity
    rw [lintegral_rpow_mul_exp_neg_mul_Ioi ha hr, ← ENNReal.ofReal_mul hK]
    congr 1
    simp only [studentT, hK_def, ha_def, hβ_def, neg_div]
    ring
  simp_rw [step1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 2: Tonelli.
  rw [lintegral_lintegral_swap (by
    have := continuous_sqn d
    exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable)]
  -- Step 3: inner Gaussian integral for fixed `w > 0`.
  have step3 : ∀ w ∈ Ioi (0 : ℝ),
      ∫⁻ ε : Vec d, ENNReal.ofReal (w ^ (a - 1) * Real.exp (-((1 + sqn ε / β) * w))) =
        ENNReal.ofReal ((π * β) ^ ((d : ℝ) / 2) *
          (w ^ (ν / 2 - 1) * Real.exp (-(1 * w)))) := by
    intro w (hw : 0 < w)
    have hsplit : ∀ ε : Vec d, w ^ (a - 1) * Real.exp (-((1 + sqn ε / β) * w)) =
        (w ^ (a - 1) * Real.exp (-w)) * Real.exp (-((w / β) * sqn ε)) := by
      intro ε; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have hc0 : 0 ≤ w ^ (a - 1) * Real.exp (-w) := by positivity
    simp_rw [hsplit, ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exp_neg_mul_sqn d (by positivity : 0 < w / β), ← ENNReal.ofReal_mul
        (by positivity)]
    congr 1
    have e : w ^ (ν / 2 - 1) = w ^ (a - 1) / w ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_sub hw]; congr 1; rw [ha_def]; ring
    rw [e, div_div_eq_mul_div, Real.div_rpow (by positivity) hw.le, one_mul]
    have : 0 < w ^ ((d : ℝ) / 2) := by positivity
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi step3]
  -- Step 4: remaining Gamma integral.
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (π * β) ^ ((d : ℝ) / 2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_exp_neg_mul_Ioi (by positivity) one_pos, Real.one_rpow, one_mul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_one]
  congr 1
  have hM : (π * β) ^ ((d : ℝ) / 2) = (ν * π) ^ ((d : ℝ) / 2) * s ^ d := by
    rw [hβ_def, show π * (ν * s ^ 2) = (ν * π) * s ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← sqrt_pow_eq_rpow (sq_nonneg s),
      Real.sqrt_sq hs.le]
  rw [hM, hK_def]
  have : 0 < (ν * π) ^ ((d : ℝ) / 2) := by positivity
  have : 0 < s ^ d := by positivity
  field_simp

/-! ## Target: the component families are probability densities -/

theorem components_normalized : Cascade.Spec.components_normalized := fun d =>
  ⟨lintegral_gaussStd d, fun _ _ hν hs => lintegral_studentT d hν hs,
    fun _ hs => lintegral_cauchyProd d hs⟩

/-! ## The 5-component whitened density `comp5` -/

/-- Mixture weights `MIX_WEIGHTS`. -/
def mixW : Fin 5 → ℝ := ![0.50, 0.25, 0.15, 0.05, 0.05]

/-- Mixture components `[N, t_7(1.15), t_3(1.5), t_1(2.0), t_1^prod(2.0)]`. -/
def mixF (d : ℕ) : Fin 5 → Vec d → ℝ :=
  ![gaussStd d, studentT d 7 1.15, studentT d 3 1.5, studentT d 1 2, cauchyProd d 2]

theorem comp5_eq_sum (d : ℕ) (ε : Vec d) : comp5 d ε = ∑ j, mixW j * mixF d j ε := by
  simp [comp5, mixW, mixF, Fin.sum_univ_five]

theorem mixF_nonneg (d : ℕ) (j : Fin 5) (ε : Vec d) : 0 ≤ mixF d j ε := by
  fin_cases j
  · exact (gaussStd_pos d ε).le
  · exact studentT_nonneg d (by norm_num) (by norm_num) ε
  · exact studentT_nonneg d (by norm_num) (by norm_num) ε
  · exact studentT_nonneg d (by norm_num) (by norm_num) ε
  · exact (cauchyProd_pos d (by norm_num) ε).le

theorem continuous_mixF (d : ℕ) (j : Fin 5) : Continuous (mixF d j) := by
  fin_cases j
  · exact continuous_gaussStd d
  · exact continuous_studentT d (by norm_num) (by norm_num)
  · exact continuous_studentT d (by norm_num) (by norm_num)
  · exact continuous_studentT d (by norm_num) (by norm_num)
  · exact continuous_cauchyProd d (by norm_num)

theorem lintegral_mixF (d : ℕ) (j : Fin 5) : ∫⁻ ε, ENNReal.ofReal (mixF d j ε) = 1 := by
  fin_cases j
  · exact lintegral_gaussStd d
  · exact lintegral_studentT d (by norm_num) (by norm_num)
  · exact lintegral_studentT d (by norm_num) (by norm_num)
  · exact lintegral_studentT d (by norm_num) (by norm_num)
  · exact lintegral_cauchyProd d (by norm_num)

theorem mixW_nonneg (j : Fin 5) : 0 ≤ mixW j := by
  fin_cases j <;> simp [mixW] <;> norm_num

theorem continuous_comp5 (d : ℕ) : Continuous (comp5 d) := by
  have : comp5 d = fun ε => ∑ j, mixW j * mixF d j ε := funext (comp5_eq_sum d)
  rw [this]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_mixF d j)

theorem comp5_pos (d : ℕ) (ε : Vec d) : 0 < comp5 d ε := by
  have h0 := gaussStd_pos d ε
  have h1 := studentT_nonneg d (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 1.15) ε
  have h2 := studentT_nonneg d (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1.5) ε
  have h3 := studentT_nonneg d (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) ε
  have h4 := (cauchyProd_pos d (by norm_num : (0 : ℝ) < 2) ε).le
  unfold comp5; positivity

theorem lintegral_comp5 (d : ℕ) : ∫⁻ ε, ENNReal.ofReal (comp5 d ε) = 1 := by
  simp_rw [comp5_eq_sum]
  rw [lintegral_ofReal_sum_mul _ _ _ mixW_nonneg (mixF_nonneg d)
    (fun j => (continuous_mixF d j).measurable) (lintegral_mixF d), ← ENNReal.ofReal_one]
  congr 1
  simp [mixW, Fin.sum_univ_five]
  norm_num

/-! ## Target: `q_0` is a continuous, strictly positive probability density -/

theorem continuous_eps {d : ℕ} (ch : Chart d) : Continuous ch.eps :=
  Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const)

/-- One chart component `|det L|⁻¹ comp5(L⁻¹(z - μ))` of `q_0`. -/
def chartDensity {d : ℕ} (ch : Chart d) (z : Vec d) : ℝ := |ch.L.det|⁻¹ * comp5 d (ch.eps z)

theorem continuous_chartDensity {d : ℕ} (ch : Chart d) : Continuous (chartDensity ch) :=
  continuous_const.mul ((continuous_comp5 d).comp (continuous_eps ch))

theorem chartDensity_pos {d : ℕ} (ch : Chart d) (h : ch.L.det ≠ 0) (z : Vec d) :
    0 < chartDensity ch z :=
  mul_pos (inv_pos.mpr (abs_pos.mpr h)) (comp5_pos d _)

theorem lintegral_chartDensity {d : ℕ} (ch : Chart d) (h : ch.L.det ≠ 0) :
    ∫⁻ z, ENNReal.ofReal (chartDensity ch z) = 1 := by
  have h0 : 0 ≤ |ch.L.det|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  simp_rw [chartDensity, ENNReal.ofReal_mul h0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [show (fun z => ENNReal.ofReal (comp5 d (ch.eps z))) =
      fun z => (fun ε => ENNReal.ofReal (comp5 d ε)) (ch.L⁻¹ *ᵥ (z - ch.center)) from rfl,
    lintegral_comp_affine ch.L h ch.center (continuous_comp5 d).measurable.ennreal_ofReal,
    lintegral_comp5, mul_one, ← ENNReal.ofReal_mul h0, inv_mul_cancel₀ (abs_pos.mpr h).ne',
    ENNReal.ofReal_one]

theorem q0_eq_sum {d K : ℕ} (charts : Fin K → Chart d) (z : Vec d) :
    q0 charts z = ∑ k, (charts k).weight * chartDensity (charts k) z := by
  simp only [q0, chartDensity, mul_assoc]

theorem q0_density : Cascade.Spec.q0_density := by
  intro d K charts hv
  have hq : q0 charts = fun z => ∑ k, (charts k).weight * chartDensity (charts k) z :=
    funext (q0_eq_sum charts)
  refine ⟨?_, fun z => ?_, ?_⟩
  · rw [hq]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_chartDensity _)
  · rw [q0_eq_sum]
    have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (hv.weight_sum ▸ one_ne_zero)
    exact Finset.sum_pos (fun k _ => mul_pos (hv.weight_pos k)
      (chartDensity_pos _ (hv.det_ne k) z)) hne
  · simp_rw [q0_eq_sum]
    rw [lintegral_ofReal_sum_mul _ _ _ (fun k => (hv.weight_pos k).le)
      (fun k z => (chartDensity_pos _ (hv.det_ne k) z).le)
      (fun k => (continuous_chartDensity _).measurable)
      (fun k => lintegral_chartDensity _ (hv.det_ne k)), hv.weight_sum, ENNReal.ofReal_one]

end Cascade.Normalization
