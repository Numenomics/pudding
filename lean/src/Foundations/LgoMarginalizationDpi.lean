import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginalized-vs-Conditional LGO χ²-Divergence DPI & Normal-Normal Witness

Formalizes the variance-reduction and finite-vs-infinite variance separation between
conditional and marginalized leave-group-out (LGO) importance sampling in hierarchical Bayesian
models (Han & Gelman 2025, `arXiv:2501.07685`):
1. `lgo_marginalization_chi2_dpi`: finite-kernel χ²-DPI, strict variance reduction on
   non-constant fibers, and weak/strict population Kish/IS ESS dominance.
2. `normal_lgo_precision_threshold`, `normal_lgo_conjugate_likelihood_ratio`,
   `normal_lgo_conditional_infinite_vs_marginal_finite`, and
   `normal_lgo_conditional_finite_below_threshold`:
   1D Normal-Normal witness where conditional LGO is unbiased yet has infinite second moment
   iff `v_prior ≥ 2 * v_post` (`τ_lik ≥ τ_prior`), while marginalized LGO eliminates the fiber
   factor (constant `1` on the fiber) with unit finite second moment. This is the fixed-φ factor
   only; finiteness of the joint marginalized second moment additionally requires
   `∫ (qΦ/pΦ)² pΦ < ∞`, which is not proved here.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Foundations.LgoMarginalizationDpi

/-! ## 1. Finite-Kernel LGO χ²-Divergence DPI & Kish/IS ESS Dominance -/

/-- Conditional LGO importance weight `w_cond(φ, θ) = (qΦ φ * k' φ θ) / (pΦ φ * k φ θ)`. -/
def condWeight {Φ Θ : ℕ} (pΦ qΦ : Fin Φ → ℝ) (k k' : Fin Φ → Fin Θ → ℝ)
    (φ : Fin Φ) (θ : Fin Θ) : ℝ :=
  (qΦ φ * k' φ θ) / (pΦ φ * k φ θ)

/-- Marginalized LGO importance weight `w_marg(φ) = qΦ φ / pΦ φ`. -/
def margWeight {Φ : ℕ} (pΦ qΦ : Fin Φ → ℝ) (φ : Fin Φ) : ℝ :=
  qΦ φ / pΦ φ

/-- Population Kish / importance-sampling effective sample size `(E_p[w])^2 / E_p[w^2]`. -/
def isEss {ι : Type*} [Fintype ι] (p w : ι → ℝ) : ℝ :=
  (∑ x, p x * w x) ^ 2 / (∑ x, p x * (w x) ^ 2)

private lemma isEss_eq_inv_one_add_var {ι : Type*} [Fintype ι] (p w : ι → ℝ)
    (hp : ∑ x, p x = 1) (hw : ∑ x, p x * w x = 1) :
    isEss p w = 1 / (1 + ∑ x, p x * (w x - 1) ^ 2) := by
  have hexp : ∀ x, p x * (w x - 1) ^ 2 = p x * (w x) ^ 2 - 2 * (p x * w x) + p x :=
    fun x => by ring
  have hsq : ∑ x, p x * (w x) ^ 2 = 1 + ∑ x, p x * (w x - 1) ^ 2 := by
    have hv : ∑ x, p x * (w x - 1) ^ 2 =
        (∑ x, p x * (w x) ^ 2) - 2 * (∑ x, p x * w x) + ∑ x, p x := by
      rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hw, hp] at hv; linarith
  dsimp only [isEss]; rw [hw, one_pow, hsq]

/-- **Discrete / Finite-Kernel LGO χ²-Divergence Data Processing Inequality.**
The χ²-divergence reading assumes nonnegative target weights `qΦ, k' ≥ 0` (the algebraic
decomposition and strict inequality on non-constant fibers hold more generally). -/
theorem lgo_marginalization_chi2_dpi {Φ Θ : ℕ}
    (pΦ qΦ : Fin Φ → ℝ) (k k' : Fin Φ → Fin Θ → ℝ)
    (hpΦ : ∀ φ, 0 < pΦ φ) (hpΦ_sum : ∑ φ, pΦ φ = 1)
    (hk : ∀ φ θ, 0 < k φ θ) (hk_sum : ∀ φ, ∑ θ, k φ θ = 1)
    (hqΦ_sum : ∑ φ, qΦ φ = 1) (hk'_sum : ∀ φ, ∑ θ, k' φ θ = 1) :
    let wCond := condWeight pΦ qΦ k k'
    let wMarg := margWeight pΦ qΦ
    let varMarg := ∑ φ, pΦ φ * (wMarg φ - 1) ^ 2
    let varCond := ∑ φ, ∑ θ, pΦ φ * k φ θ * (wCond φ θ - 1) ^ 2
    let essMarg := isEss pΦ wMarg
    let essCond := isEss (fun x : Fin Φ × Fin Θ => pΦ x.1 * k x.1 x.2) (fun x => wCond x.1 x.2)
    (∀ φ, ∑ θ, k φ θ * wCond φ θ = wMarg φ) ∧
    (varCond = varMarg + ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2) ∧
    varMarg ≤ varCond ∧
    ((∃ φ θ₁ θ₂, wCond φ θ₁ ≠ wCond φ θ₂) → varMarg < varCond) ∧
    essCond ≤ essMarg ∧
    ((∃ φ θ₁ θ₂, wCond φ θ₁ ≠ wCond φ θ₂) → essCond < essMarg) := by
  intro wCond wMarg varMarg varCond essMarg essCond
  have hproj : ∀ φ, ∑ θ, k φ θ * wCond φ θ = wMarg φ := fun φ => by
    have ht : ∀ θ, k φ θ * wCond φ θ = wMarg φ * k' φ θ := fun θ => by
      dsimp only [wCond, wMarg, condWeight, margWeight]
      have := (hpΦ φ).ne'; have := (hk φ θ).ne'; field_simp
    rw [Finset.sum_congr rfl (fun θ _ => ht θ), ← Finset.mul_sum, hk'_sum φ, mul_one]
  have hdecomp : varCond = varMarg + ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2 := by
    have hfiber : ∀ φ, ∑ θ, k φ θ * (wCond φ θ - 1) ^ 2 =
        (wMarg φ - 1) ^ 2 + ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2 := fun φ => by
      have hexp : ∀ θ, k φ θ * (wCond φ θ - 1) ^ 2 =
          k φ θ * (wCond φ θ - wMarg φ) ^ 2 + 2 * (wMarg φ - 1) * (k φ θ * wCond φ θ) -
          2 * (wMarg φ - 1) * wMarg φ * k φ θ + (wMarg φ - 1) ^ 2 * k φ θ := fun θ => by ring
      rw [Finset.sum_congr rfl (fun θ _ => hexp θ), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hproj φ, hk_sum φ]; ring
    calc varCond
        = ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - 1) ^ 2 :=
            Finset.sum_congr rfl fun φ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ => by ring
      _ = varMarg + ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2 := by
            simp_rw [hfiber, mul_add, Finset.sum_add_distrib, varMarg]
  have hgap_nn : 0 ≤ ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2 :=
    Finset.sum_nonneg fun φ _ => mul_nonneg (hpΦ φ).le
      (Finset.sum_nonneg fun θ _ => mul_nonneg (hk φ θ).le (sq_nonneg _))
  have hstrict : (∃ φ θ₁ θ₂, wCond φ θ₁ ≠ wCond φ θ₂) → varMarg < varCond := by
    rintro ⟨φ₀, θ₁, θ₂, hne⟩
    have ⟨θ₀, hθ₀⟩ : ∃ θ, wCond φ₀ θ ≠ wMarg φ₀ := by
      by_cases h1 : wCond φ₀ θ₁ = wMarg φ₀
      · exact ⟨θ₂, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨θ₁, h1⟩
    have hgap_pos : 0 < ∑ φ, pΦ φ * ∑ θ, k φ θ * (wCond φ θ - wMarg φ) ^ 2 :=
      Finset.sum_pos' (fun φ _ => mul_nonneg (hpΦ φ).le
          (Finset.sum_nonneg fun θ _ => mul_nonneg (hk φ θ).le (sq_nonneg _)))
        ⟨φ₀, Finset.mem_univ _, mul_pos (hpΦ φ₀)
          (Finset.sum_pos' (fun θ _ => mul_nonneg (hk φ₀ θ).le (sq_nonneg _))
            ⟨θ₀, Finset.mem_univ _,
              mul_pos (hk φ₀ θ₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hθ₀))⟩)⟩
    linarith
  have hmean_marg : ∑ φ, pΦ φ * wMarg φ = 1 := by
    have ht : ∀ φ, pΦ φ * wMarg φ = qΦ φ := fun φ => mul_div_cancel₀ _ (hpΦ φ).ne'
    rw [Finset.sum_congr rfl (fun φ _ => ht φ), hqΦ_sum]
  have hp_joint : ∑ x : Fin Φ × Fin Θ, pΦ x.1 * k x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hk_sum, mul_one]; exact hpΦ_sum
  have hmean_cond : ∑ x : Fin Φ × Fin Θ, (pΦ x.1 * k x.1 x.2) * wCond x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ φ θ, (pΦ φ * k φ θ) * wCond φ θ = qΦ φ * k' φ θ from
      fun φ θ => mul_div_cancel₀ _ (mul_pos (hpΦ φ) (hk φ θ)).ne',
      ← Finset.mul_sum, hk'_sum, mul_one]
    exact hqΦ_sum
  have hvarMarg_nn : 0 ≤ varMarg :=
    Finset.sum_nonneg fun φ _ => mul_nonneg (hpΦ φ).le (sq_nonneg _)
  have hessM : essMarg = 1 / (1 + varMarg) := isEss_eq_inv_one_add_var pΦ wMarg hpΦ_sum hmean_marg
  have hessC : essCond = 1 / (1 + varCond) := by
    simpa only [varCond, Fintype.sum_prod_type] using
      isEss_eq_inv_one_add_var (fun x : Fin Φ × Fin Θ => pΦ x.1 * k x.1 x.2)
        (fun x => wCond x.1 x.2) hp_joint hmean_cond
  refine ⟨hproj, hdecomp, by linarith, hstrict, ?_, fun hne => ?_⟩
  · rw [hessC, hessM]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [hessC, hessM]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith [hstrict hne])

/-! ## 2. Normal-Normal LGO Conditional Infinite vs. Marginalized Finite Variance Witness -/

/-- 1D Gaussian probability density with mean `μ` and variance `v > 0`. -/
def gaussianDensity (μ v θ : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(θ - μ) ^ 2 / (2 * v))

private lemma gaussianDensity_pos (μ v θ : ℝ) (hv : 0 < v) : 0 < gaussianDensity μ v θ := by
  unfold gaussianDensity; positivity

private lemma gaussianDensity_eq (μ v : ℝ) :
    gaussianDensity μ v =
      fun θ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * (θ - μ) ^ 2) :=
  funext fun θ => by unfold gaussianDensity; congr 2; ring

private lemma gaussianDensity_integrable (μ v : ℝ) (hv : 0 < v) :
    Integrable (gaussianDensity μ v) volume := by
  rw [gaussianDensity_eq]
  exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * v))).comp_sub_right μ).const_mul _

private lemma integral_gaussianDensity (μ v : ℝ) (hv : 0 < v) :
    ∫ θ, gaussianDensity μ v θ ∂volume = 1 := by
  rw [gaussianDensity_eq, integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ => Real.exp (-(1 / (2 * v)) * x ^ 2)) μ
  beta_reduce at hshift
  rw [hshift, integral_gaussian, show Real.pi / (1 / (2 * v)) = 2 * Real.pi * v by field_simp]
  have : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
  field_simp

private lemma lintegral_eq_top_of_halfline {f : ℝ → ℝ} (s : Set ℝ) {c0 : ℝ}
    (hs : MeasurableSet s) (hvol : volume s = ⊤) (hc0 : 0 < c0) (hbound : ∀ θ ∈ s, c0 ≤ f θ) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂volume = ⊤ := by
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞)
      = ENNReal.ofReal c0 * volume s := by
          rw [hvol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0).ne']
    _ = ∫⁻ _ in s, ENNReal.ofReal c0 ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ θ in s, ENNReal.ofReal (f θ) ∂volume :=
          setLIntegral_mono' hs fun θ hθ => ENNReal.ofReal_le_ofReal (hbound θ hθ)
    _ ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂volume := setLIntegral_le_lintegral _ _

/-- Precision-ratio equivalence for the Normal-Normal variance-explosion boundary:
`2 * (τ_prior + τ_lik)⁻¹ ≤ τ_prior⁻¹ ↔ τ_prior ≤ τ_lik`. -/
theorem normal_lgo_precision_threshold {τ_prior τ_lik : ℝ}
    (h_prior : 0 < τ_prior) (h_lik : 0 < τ_lik) :
    2 * (τ_prior + τ_lik)⁻¹ ≤ τ_prior⁻¹ ↔ τ_prior ≤ τ_lik := by
  rw [show 2 * (τ_prior + τ_lik)⁻¹ = 2 / (τ_prior + τ_lik) by ring,
    inv_eq_one_div, div_le_div_iff₀ (by linarith) h_prior]
  constructor <;> intro h <;> linarith

/-- **Continuous Normal-Normal LGO Finite-vs-Infinite Variance Witness.**
Whenever `v_prior ≥ 2 * v_post` (`τ_lik ≥ τ_prior`), the conditional LGO weight
`w_cond(θ) = p_prior(θ) / p_post(θ)` is unbiased (`∫ w_cond * p_post = 1`) yet its second
moment diverges to `+∞` (`lintegral = ⊤`, `¬ Integrable`), whereas Pass-4 marginalized LGO
replaces the fiber factor with `1`, yielding finite unit second moment (`∫⁻ = 1`, `∫ = 1`).
This is the fixed-φ factor only; finiteness of the joint marginalized second moment additionally
requires `∫ (qΦ/pΦ)² pΦ < ∞`, which is not proved here. -/
theorem normal_lgo_conditional_infinite_vs_marginal_finite
    (μ_prior μ_post v_prior v_post : ℝ)
    (hv_post : 0 < v_post) (h_ratio : 2 * v_post ≤ v_prior) :
    let pPrior := gaussianDensity μ_prior v_prior
    let pPost := gaussianDensity μ_post v_post
    let wCond := fun θ => pPrior θ / pPost θ
    (∫ θ, wCond θ * pPost θ ∂volume = 1) ∧
    (∫⁻ θ, ENNReal.ofReal (wCond θ ^ 2 * pPost θ) ∂volume = ⊤) ∧
    (¬ Integrable (fun θ => wCond θ ^ 2 * pPost θ) volume) ∧
    (Integrable (fun θ => (1 : ℝ) ^ 2 * pPost θ) volume ∧
      ∫⁻ θ, ENNReal.ofReal ((1 : ℝ) ^ 2 * pPost θ) ∂volume = 1 ∧
      ∫ θ, (1 : ℝ) ^ 2 * pPost θ ∂volume = 1) := by
  intro pPrior pPost wCond
  have hv_prior : 0 < v_prior := by linarith
  have hunbiased : ∫ θ, wCond θ * pPost θ ∂volume = 1 := by
    rw [show (fun θ => wCond θ * pPost θ) = pPrior from
      funext fun θ => div_mul_cancel₀ _ (gaussianDensity_pos μ_post v_post θ hv_post).ne']
    exact integral_gaussianDensity μ_prior v_prior hv_prior
  set C : ℝ := Real.sqrt (2 * Real.pi * v_post) / (2 * Real.pi * v_prior)
  set A : ℝ := 1 / (2 * v_post) - 1 / v_prior
  set B : ℝ := 2 * μ_prior / v_prior - μ_post / v_post
  set D : ℝ := μ_post ^ 2 / (2 * v_post) - μ_prior ^ 2 / v_prior
  have hC_pos : 0 < C := by positivity
  have hA_nn : 0 ≤ A := by
    have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < 2 * v_post) h_ratio; linarith
  have hquad_eq : ∀ θ, wCond θ ^ 2 * pPost θ = C * Real.exp (A * θ ^ 2 + B * θ + D) := fun θ => by
    have hpp := (gaussianDensity_pos μ_post v_post θ hv_post).ne'
    have hsq : Real.sqrt (2 * Real.pi * v_prior) ^ 2 = 2 * Real.pi * v_prior :=
      Real.sq_sqrt (by positivity)
    rw [show wCond θ ^ 2 * pPost θ = pPrior θ ^ 2 / pPost θ by dsimp only [wCond]; field_simp]
    dsimp only [pPrior, pPost, gaussianDensity, C, A, B, D]
    rw [mul_pow, one_div_pow, hsq,
      show Real.exp (-(θ - μ_prior) ^ 2 / (2 * v_prior)) ^ 2 =
        Real.exp (-(θ - μ_prior) ^ 2 / v_prior) by
        rw [sq, ← Real.exp_add]; congr 1; field_simp; ring]
    have : Real.sqrt (2 * Real.pi * v_post) ≠ 0 := by positivity
    have : Real.exp (-(θ - μ_post) ^ 2 / (2 * v_post)) ≠ 0 := (Real.exp_pos _).ne'
    rw [show (1 / (2 * Real.pi * v_prior) * Real.exp (-(θ - μ_prior) ^ 2 / v_prior)) /
        (1 / Real.sqrt (2 * Real.pi * v_post) * Real.exp (-(θ - μ_post) ^ 2 / (2 * v_post))) =
        (Real.sqrt (2 * Real.pi * v_post) / (2 * Real.pi * v_prior)) *
        (Real.exp (-(θ - μ_prior) ^ 2 / v_prior) /
          Real.exp (-(θ - μ_post) ^ 2 / (2 * v_post))) by field_simp, ← Real.exp_sub]
    congr 2; field_simp; ring
  have hlint_top : ∫⁻ θ, ENNReal.ofReal (wCond θ ^ 2 * pPost θ) ∂volume = ⊤ := by
    by_cases hB : 0 ≤ B
    · refine lintegral_eq_top_of_halfline (Set.Ici (0 : ℝ)) measurableSet_Ici Real.volume_Ici
        (mul_pos hC_pos (Real.exp_pos D)) fun θ hθ => ?_
      rw [hquad_eq θ]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg θ, mul_nonneg hB (Set.mem_Ici.mp hθ)])) hC_pos.le
    · refine lintegral_eq_top_of_halfline (Set.Iic (0 : ℝ)) measurableSet_Iic Real.volume_Iic
        (mul_pos hC_pos (Real.exp_pos D)) fun θ hθ => ?_
      rw [hquad_eq θ]
      have hBθ : 0 ≤ B * θ := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hB) (Set.mem_Iic.mp hθ)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ])) hC_pos.le
  have hnot_int : ¬ Integrable (fun θ => wCond θ ^ 2 * pPost θ) volume := fun hint => by
    have hfin := hint.2
    have heq : (∫⁻ θ, ‖wCond θ ^ 2 * pPost θ‖ₑ ∂volume) =
        ∫⁻ θ, ENNReal.ofReal (wCond θ ^ 2 * pPost θ) ∂volume :=
      lintegral_congr fun θ =>
        Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (gaussianDensity_pos μ_post v_post θ hv_post).le)
    rw [HasFiniteIntegral, heq, hlint_top] at hfin
    exact lt_irrefl ⊤ hfin
  have hmarg_int : Integrable (fun θ => (1 : ℝ) ^ 2 * pPost θ) volume := by
    simpa only [one_pow, one_mul] using gaussianDensity_integrable μ_post v_post hv_post
  have hmarg_bochner : ∫ θ, (1 : ℝ) ^ 2 * pPost θ ∂volume = 1 := by
    simpa only [one_pow, one_mul] using integral_gaussianDensity μ_post v_post hv_post
  have hmarg_lint : ∫⁻ θ, ENNReal.ofReal ((1 : ℝ) ^ 2 * pPost θ) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmarg_int (Filter.Eventually.of_forall fun θ =>
      mul_nonneg (sq_nonneg _) (gaussianDensity_pos μ_post v_post θ hv_post).le),
      hmarg_bochner, ENNReal.ofReal_one]
  exact ⟨hunbiased, hlint_top, hnot_int, hmarg_int, hmarg_lint, hmarg_bochner⟩

/-- Conjugate Normal-Normal likelihood-ratio identity: the conditional LGO density ratio
`p_prior(θ) / p_post(θ)` equals the marginal evidence divided by the group likelihood,
`N(y; μ_prior, v_prior + v_lik) / N(y; θ, v_lik)`. -/
theorem normal_lgo_conjugate_likelihood_ratio
    (μ_prior y v_prior v_lik θ : ℝ) (hv_prior : 0 < v_prior) (hv_lik : 0 < v_lik) :
    gaussianDensity μ_prior v_prior θ /
      gaussianDensity ((μ_prior * v_lik + y * v_prior) / (v_prior + v_lik))
        (v_prior * v_lik / (v_prior + v_lik)) θ =
    gaussianDensity μ_prior (v_prior + v_lik) y / gaussianDensity θ v_lik y := by
  have p1 : gaussianDensity ((μ_prior * v_lik + y * v_prior) / (v_prior + v_lik))
      (v_prior * v_lik / (v_prior + v_lik)) θ ≠ 0 :=
    (gaussianDensity_pos _ _ θ (by positivity)).ne'
  have p2 : gaussianDensity θ v_lik y ≠ 0 := (gaussianDensity_pos θ v_lik y hv_lik).ne'
  rw [div_eq_div_iff p1 p2]
  unfold gaussianDensity
  have hs : Real.sqrt (2 * Real.pi * v_prior) * Real.sqrt (2 * Real.pi * v_lik) =
      Real.sqrt (2 * Real.pi * (v_prior + v_lik)) *
      Real.sqrt (2 * Real.pi * (v_prior * v_lik / (v_prior + v_lik))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have he : Real.exp (-(θ - μ_prior) ^ 2 / (2 * v_prior)) *
        Real.exp (-(y - θ) ^ 2 / (2 * v_lik)) =
      Real.exp (-(y - μ_prior) ^ 2 / (2 * (v_prior + v_lik))) *
      Real.exp (-(θ - (μ_prior * v_lik + y * v_prior) / (v_prior + v_lik)) ^ 2 /
        (2 * (v_prior * v_lik / (v_prior + v_lik)))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  calc
    (1 / Real.sqrt (2 * Real.pi * v_prior) * Real.exp (-(θ - μ_prior) ^ 2 / (2 * v_prior))) *
        (1 / Real.sqrt (2 * Real.pi * v_lik) * Real.exp (-(y - θ) ^ 2 / (2 * v_lik)))
      = (1 / (Real.sqrt (2 * Real.pi * v_prior) * Real.sqrt (2 * Real.pi * v_lik))) *
        (Real.exp (-(θ - μ_prior) ^ 2 / (2 * v_prior)) *
          Real.exp (-(y - θ) ^ 2 / (2 * v_lik))) := by field_simp
    _ = _ := by rw [hs, he]; field_simp

/-- Converse finiteness strictly below the threshold (`v_prior < 2 * v_post`):
when `0 < v_prior < 2 * v_post`, the conditional LGO second moment is integrable,
making `2 * v_post ≤ v_prior` an exact sharp boundary. -/
theorem normal_lgo_conditional_finite_below_threshold
    (μ_prior μ_post v_prior v_post : ℝ)
    (hv_prior : 0 < v_prior) (hv_post : 0 < v_post) (h_lt : v_prior < 2 * v_post) :
    Integrable (fun θ =>
      (gaussianDensity μ_prior v_prior θ / gaussianDensity μ_post v_post θ) ^ 2 *
        gaussianDensity μ_post v_post θ) volume := by
  set c := 1 / v_prior - 1 / (2 * v_post) with hc
  have hc0 : 0 < c := sub_pos.mpr (one_div_lt_one_div_of_lt hv_prior h_lt)
  set s := (μ_prior / v_prior - μ_post / (2 * v_post)) / c with hs
  have hi := ((integrable_exp_neg_mul_sq hc0).comp_sub_right s).const_mul
    ((Real.sqrt (2 * Real.pi * v_post) / (2 * Real.pi * v_prior)) *
      Real.exp (c * s ^ 2 + μ_post ^ 2 / (2 * v_post) - μ_prior ^ 2 / v_prior))
  refine hi.congr (Filter.Eventually.of_forall fun θ => ?_)
  have hsq : Real.sqrt (2 * Real.pi * v_prior) ^ 2 = 2 * Real.pi * v_prior :=
    Real.sq_sqrt (by positivity)
  have hcs : c * s = μ_prior / v_prior - μ_post / (2 * v_post) := by rw [hs]; field_simp
  have hE : Real.exp (c * s ^ 2 + μ_post ^ 2 / (2 * v_post) - μ_prior ^ 2 / v_prior) *
        Real.exp (-c * (θ - s) ^ 2) =
      Real.exp (-(θ - μ_prior) ^ 2 / (2 * v_prior)) ^ 2 /
        Real.exp (-(θ - μ_post) ^ 2 / (2 * v_post)) := by
    rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add, ← Real.exp_sub]
    congr 1
    have hlin : c * s ^ 2 + μ_post ^ 2 / (2 * v_post) - μ_prior ^ 2 / v_prior + -c * (θ - s) ^ 2 =
        μ_post ^ 2 / (2 * v_post) - μ_prior ^ 2 / v_prior - c * θ ^ 2 + 2 * (c * s) * θ := by ring
    rw [hlin, hcs, hc]; field_simp; ring
  beta_reduce
  rw [mul_assoc, hE]
  unfold gaussianDensity
  have he : Real.exp (-(θ - μ_post) ^ 2 / (2 * v_post)) ≠ 0 := (Real.exp_pos _).ne'
  have ha' : Real.sqrt (2 * Real.pi * v_prior) ≠ 0 := by positivity
  have hb' : Real.sqrt (2 * Real.pi * v_post) ≠ 0 := by positivity
  rw [show Real.sqrt (2 * Real.pi * v_post) / (2 * Real.pi * v_prior) =
    Real.sqrt (2 * Real.pi * v_post) / Real.sqrt (2 * Real.pi * v_prior) ^ 2 by rw [hsq]]
  field_simp

end Foundations.LgoMarginalizationDpi

#print axioms Foundations.LgoMarginalizationDpi.lgo_marginalization_chi2_dpi
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_precision_threshold
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conditional_infinite_vs_marginal_finite
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conjugate_likelihood_ratio
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conditional_finite_below_threshold
