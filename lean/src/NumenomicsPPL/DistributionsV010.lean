import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import NumenomicsPPL.BijectorStability
import NumenomicsPPL.BijectorsV010
import NumenomicsPPL.DependentBijector

/-!
# `NumenomicsPPL.DistributionsV010` — Tier 1 v0.10.0 Distribution Soundness (`T1.6`)

Formalizes exact density normalizations, CDFs, CCDFs, Cholesky/moment parameterizations,
tail-stable log-densities, and zero-inflated/hurdle mixture identities for the v0.10.0
distribution family:

## Section 1 — `MvStudentT` / `MvStudentTChol` (`ν > 0`)
* `chol_cov_det_eq`, `chol_cov_det_pos`, `chol_cov_log_det_eq` — for lower-triangular `L`
  with strictly positive diagonal and `Σ = L * Lᵀ`, `det Σ = (∏ i, L i i)^2 > 0` and
  `log (det Σ) = 2 * ∑ i, log (L i i)`.
* `chol_mahalanobis_eq` — exact Mahalanobis equivalence
  `(x - μ) ⬝ᵥ (Σ⁻¹ *ᵥ (x - μ)) = ∑ i, ((L⁻¹ *ᵥ (x - μ)) i)^2`.
* `mvStudentTLogPdf`, `mvStudentTCholLogPdf`, `mvStudentT_log_args_pos`,
  `mvStudentT_chol_logPdf_eq` — positivity of all `log` arguments and exact pointwise equality
  of covariance and Cholesky-factor multivariate Student-t log-densities for `0 < ν`.

## Section 2 — `BetaProportion` (`μ ∈ (0, 1), κ > 0, x ∈ (0, 1)`)
* `betaLogPdf`, `betaProportionLogPdf`, `betaProportion_shapes_pos`,
  `betaProportion_shape_sum`, `betaProportion_logGamma_sum`, `betaProportion_log_args_pos`,
  `betaProportion_logPdf_eq`, `betaProportion_mean`, `betaProportion_variance`.

## Section 3 — `Logistic(μ, s)` (`s > 0`)
* `logisticPdf`, `logisticPdf_pos`, `logisticPdf_eq_exp_form`, `hasDerivAt_logisticCdf`.
* `logistic_cdf_eq`, `logistic_integral_eq_one`, `logistic_ccdf_eq`,
  `logistic_ccdf_integral_eq`.
* `logisticLogPdfNaive`, `logisticLogPdfSymm`, `logisticLogPdfAbs`,
  `log_logisticPdf_eq_naive`, `logisticLogPdf_naive_eq_symm`, `logisticLogPdf_symm_eq_abs`.

## Section 4 — `Gumbel(μ, β)` (`β > 0`)
* `gumbelPdf`, `gumbelPdf_pos`, `hasDerivAt_gumbelCdf`, `gumbel_cdf_eq`,
  `gumbel_integral_eq_one`, `gumbel_log_cdf_eq`.

## Section 5 — `Pareto(x_m, α)` (`x_m > 0, α > 0, x ≥ x_m`)
* `paretoPdf`, `paretoPdf_pos`, `hasDerivAt_paretoCdf`, `pareto_cdf_eq`,
  `pareto_integral_eq_one`, `pareto_ccdf_eq`, `pareto_log_ccdf_eq`.

## Section 6 — Declarative Zero-Inflated & Hurdle Mixtures
* Zero-inflated (`ziPmf`, `ziPmf_nonneg`, `ziPmf_summable`, `ziPmf_tsum_eq_one`,
  `ziMeasure_univ_eq_one`, `ziPmf_zero_log_sum_exp`).
* Hurdle (`hurdlePmf`, `hurdlePmf_nonneg`, `hurdlePmf_summable`, `hurdlePmf_tsum_eq_one`)
  and explicit untruncated-hurdle counterexample (`untruncatedHurdlePmf`,
  `untruncatedHurdlePmf_tsum`, `untruncatedHurdlePmf_tsum_lt_one`,
  `untruncatedHurdlePmf_tsum_ne_one`).
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Internal FTC Helpers for Smooth Monotone CDFs -/

private theorem integral_Iic_of_hasDerivAt_nonneg {F f : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ x, HasDerivAt F (f x) x)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hbot : Tendsto F atBot (𝓝 0)) :
    IntegrableOn f (Set.Iic a) volume ∧ ∫ t in Set.Iic a, f t = F a := by
  let G : ℝ → ℝ := fun u => -F (-u)
  let g : ℝ → ℝ := fun u => f (-u)
  have hg_deriv : ∀ u ∈ Set.Ici (-a), HasDerivAt G (g u) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => F (-t)) (-f (-u)) u := by
      simpa [Function.comp_def] using (hderiv (-u)).comp u (hasDerivAt_neg u)
    simpa [G, g] using h1.fun_neg
  have hg_nn : ∀ u ∈ Set.Ioi (-a), 0 ≤ g u := fun u _ => hf_nn (-u)
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => F (-u)) atTop (𝓝 0) :=
      hbot.comp tendsto_neg_atTop_atBot
    simpa [G] using h1.neg
  have hg_int : IntegrableOn g (Set.Ioi (-a)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg_nn hG_top
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (-a) = Set.Iio a := by
    ext t
    simp
  have hf_int_Iio : IntegrableOn f (Set.Iio a) volume := by
    have hcomp : IntegrableOn (g ∘ fun t : ℝ => -t) ((fun t : ℝ => -t) ⁻¹' Set.Ioi (-a)) volume :=
      (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hg_int
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp [g]
  have hf_int : IntegrableOn f (Set.Iic a) volume :=
    hf_int_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  refine ⟨hf_int, ?_⟩
  have hint := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hf_int hbot
  simpa using hint

private theorem integral_univ_of_hasDerivAt_nonneg {F f : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt F (f x) x)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) :
    Integrable f volume ∧ ∫ x : ℝ, f x = 1 := by
  have hleft : IntegrableOn f (Set.Iic (0 : ℝ)) volume :=
    (integral_Iic_of_hasDerivAt_nonneg (a := 0) hderiv hf_nn hbot).1
  have hright : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hderiv x) (fun x _ => hf_nn x) htop
  have hint : Integrable f volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hleft.union hright
  refine ⟨hint, ?_⟩
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  simpa using h

/-! ## Section 1: `MvStudentT` / `MvStudentTChol` -/

/-- Multivariate Student-t log-density in covariance parameterization `S`. -/
def mvStudentTLogPdf {D : ℕ} (ν : ℝ) (μ : Fin D → ℝ)
    (S : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) : ℝ :=
  Real.log (Real.Gamma ((ν + D) / 2)) - Real.log (Real.Gamma (ν / 2)) -
    (D : ℝ) / 2 * Real.log (ν * Real.pi) - (1 / 2 : ℝ) * Real.log S.det -
    ((ν + D) / 2) * Real.log (1 + ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / ν)

/-- Multivariate Student-t log-density in lower-triangular Cholesky factor parameterization `L`. -/
def mvStudentTCholLogPdf {D : ℕ} (ν : ℝ) (μ : Fin D → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) : ℝ :=
  Real.log (Real.Gamma ((ν + D) / 2)) - Real.log (Real.Gamma (ν / 2)) -
    (D : ℝ) / 2 * Real.log (ν * Real.pi) - (∑ i : Fin D, Real.log (L i i)) -
    ((ν + D) / 2) * Real.log (1 + (∑ i : Fin D, ((L⁻¹ *ᵥ (x - μ)) i) ^ 2) / ν)

/-- For lower-triangular `L`, `det (L * Lᵀ) = (∏ i, L i i)^2`. -/
theorem chol_cov_det_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0) :
    (L * Lᵀ).det = (∏ i : Fin D, L i i) ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, lower_triangular_det_eq_prod L hlow, sq]

theorem chol_cov_det_pos {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i) :
    0 < (L * Lᵀ).det := by
  rw [chol_cov_det_eq L hlow]
  exact sq_pos_of_pos (Finset.prod_pos fun i _ => hdiag i)

/-- For lower-triangular `L` with strictly positive diagonal,
`log (det (L * Lᵀ)) = 2 * ∑ i, log (L i i)`. -/
theorem chol_cov_log_det_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i) :
    Real.log (L * Lᵀ).det = 2 * ∑ i : Fin D, Real.log (L i i) := by
  rw [chol_cov_det_eq L hlow, Real.log_pow,
    Real.log_prod fun i _ => (hdiag i).ne']
  norm_num

/-- Exact Mahalanobis equivalence for lower-triangular `L` with positive diagonal:
`v ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ v) = ∑ i, ((L⁻¹ *ᵥ v) i)^2`. -/
theorem chol_mahalanobis_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i)
    (v : Fin D → ℝ) :
    v ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ v) = ∑ i : Fin D, ((L⁻¹ *ᵥ v) i) ^ 2 := by
  have hdet_pos : 0 < L.det := by
    rw [lower_triangular_det_eq_prod L hlow]
    exact Finset.prod_pos fun i _ => hdiag i
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have huT : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hu
  have hinv_eq : (L * Lᵀ)⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = L * (L⁻¹ * L)ᵀ * L⁻¹ := by rw [Matrix.transpose_mul]
      _ = L * (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * L⁻¹ := by rw [Matrix.nonsing_inv_mul L hu]
      _ = L * L⁻¹ := by rw [Matrix.transpose_one, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv L hu
  rw [hinv_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- On the valid Student-t domain (`0 < ν`, lower-triangular `L` with `0 < L i i`), every
argument to `Real.log` in `mvStudentTLogPdf` and `mvStudentTCholLogPdf` is strictly positive. -/
theorem mvStudentT_log_args_pos {D : ℕ} {ν : ℝ} (hν : 0 < ν) (μ : Fin D → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i)
    (x : Fin D → ℝ) :
    0 < Real.Gamma ((ν + D) / 2) ∧
      0 < Real.Gamma (ν / 2) ∧
      0 < ν * Real.pi ∧
      0 < (L * Lᵀ).det ∧
      0 < 1 + ((x - μ) ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ (x - μ))) / ν := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hquad_nn : 0 ≤ (x - μ) ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ (x - μ)) := by
    rw [chol_mahalanobis_eq L hlow hdiag (x - μ)]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨Real.Gamma_pos_of_pos (by linarith), Real.Gamma_pos_of_pos (by linarith),
    mul_pos hν Real.pi_pos, chol_cov_det_pos L hlow hdiag, ?_⟩
  have hdiv_nn : 0 ≤ ((x - μ) ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ (x - μ))) / ν := div_nonneg hquad_nn hν.le
  linarith

/-- Exact pointwise equality between `mvStudentTLogPdf ν μ (L * Lᵀ) x` and
`mvStudentTCholLogPdf ν μ L x` on the valid Student-t domain (`0 < ν`, lower-triangular `L`
with strictly positive diagonal). -/
theorem mvStudentT_chol_logPdf_eq {D : ℕ} {ν : ℝ} (hν : 0 < ν) (μ : Fin D → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i)
    (x : Fin D → ℝ) :
    mvStudentTLogPdf ν μ (L * Lᵀ) x = mvStudentTCholLogPdf ν μ L x := by
  have _ := hν
  unfold mvStudentTLogPdf mvStudentTCholLogPdf
  rw [chol_cov_log_det_eq L hlow hdiag, chol_mahalanobis_eq L hlow hdiag (x - μ)]
  ring

/-! ## Section 2: `BetaProportion` (`μ ∈ (0, 1), κ > 0, x ∈ (0, 1)`) -/

/-- Standard `Beta(α, β)` log-density on `(0, 1)`. -/
def betaLogPdf (α β x : ℝ) : ℝ :=
  Real.log (Real.Gamma (α + β)) - Real.log (Real.Gamma α) - Real.log (Real.Gamma β) +
    (α - 1) * Real.log x + (β - 1) * Real.log (1 - x)

/-- Mean-precision `BetaProportion(μ, κ)` log-density with `α = μ * κ`, `β = (1 - μ) * κ`
and cancelled `log Γ(α + β) = log Γ(κ)`. -/
def betaProportionLogPdf (μ κ x : ℝ) : ℝ :=
  Real.log (Real.Gamma κ) - Real.log (Real.Gamma (μ * κ)) - Real.log (Real.Gamma ((1 - μ) * κ)) +
    (μ * κ - 1) * Real.log x + ((1 - μ) * κ - 1) * Real.log (1 - x)

theorem betaProportion_shapes_pos {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    0 < μ * κ ∧ 0 < (1 - μ) * κ :=
  ⟨mul_pos hμ0 hκ, mul_pos (sub_pos.mpr hμ1) hκ⟩

theorem betaProportion_shape_sum (μ κ : ℝ) :
    μ * κ + (1 - μ) * κ = κ := by
  ring

theorem betaProportion_logGamma_sum {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    Real.log (Real.Gamma (μ * κ + (1 - μ) * κ)) = Real.log (Real.Gamma κ) := by
  have _ := betaProportion_shapes_pos hμ0 hμ1 hκ
  rw [betaProportion_shape_sum]

/-- On the valid `BetaProportion` domain (`0 < μ < 1`, `0 < κ`, `0 < x < 1`), every argument
to `Real.log` in `betaProportionLogPdf` and `betaLogPdf` is strictly positive. -/
theorem betaProportion_log_args_pos {μ κ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.Gamma κ ∧
      0 < Real.Gamma (μ * κ) ∧
      0 < Real.Gamma ((1 - μ) * κ) ∧
      0 < x ∧
      0 < 1 - x := by
  have ⟨hα, hβ⟩ := betaProportion_shapes_pos hμ0 hμ1 hκ
  exact ⟨Real.Gamma_pos_of_pos hκ, Real.Gamma_pos_of_pos hα, Real.Gamma_pos_of_pos hβ,
    hx0, sub_pos.mpr hx1⟩

/-- Exact equivalence `betaProportionLogPdf μ κ x = betaLogPdf (μ * κ) ((1 - μ) * κ) x`
on the valid `BetaProportion` domain (`0 < μ < 1`, `0 < κ`, `0 < x < 1`). -/
theorem betaProportion_logPdf_eq {μ κ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) (hx0 : 0 < x) (hx1 : x < 1) :
    betaProportionLogPdf μ κ x = betaLogPdf (μ * κ) ((1 - μ) * κ) x := by
  have _ := betaProportion_log_args_pos hμ0 hμ1 hκ hx0 hx1
  unfold betaProportionLogPdf betaLogPdf
  rw [betaProportion_shape_sum]

theorem betaProportion_mean {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    (μ * κ) / (μ * κ + (1 - μ) * κ) = μ := by
  have _ := betaProportion_shapes_pos hμ0 hμ1 hκ
  rw [betaProportion_shape_sum]
  exact mul_div_cancel_right₀ μ hκ.ne'

theorem betaProportion_variance {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    (μ * κ) * ((1 - μ) * κ) /
      ((μ * κ + (1 - μ) * κ) ^ 2 * (μ * κ + (1 - μ) * κ + 1)) =
      μ * (1 - μ) / (κ + 1) := by
  have _ := betaProportion_shapes_pos hμ0 hμ1 hκ
  rw [betaProportion_shape_sum]
  have hκ1 : κ + 1 ≠ 0 := by linarith
  field_simp [hκ.ne', hκ1]

/-! ## Section 3: `Logistic(μ, s)` (`s > 0`) -/

/-- `Logistic(μ, s)` probability density function. -/
def logisticPdf (μ s x : ℝ) : ℝ :=
  sigmoid ((x - μ) / s) * (1 - sigmoid ((x - μ) / s)) / s

/-- Naive log-density of `Logistic(μ, s)`: `-z - log s - 2 * log (1 + exp (-z))`. -/
def logisticLogPdfNaive (μ s x : ℝ) : ℝ :=
  -((x - μ) / s) - Real.log s - 2 * Real.log (1 + Real.exp (-((x - μ) / s)))

/-- Symmetric tail-stable log-density of `Logistic(μ, s)`:
`-log s + logSigmoid z + logSigmoid (-z)`. -/
def logisticLogPdfSymm (μ s x : ℝ) : ℝ :=
  -Real.log s + logSigmoid ((x - μ) / s) + logSigmoid (-((x - μ) / s))

/-- Magnitude-branch tail-stable log-density of `Logistic(μ, s)`:
`-log s - |z| - 2 * log (1 + exp (-|z|))`. -/
def logisticLogPdfAbs (μ s x : ℝ) : ℝ :=
  -Real.log s - |(x - μ) / s| - 2 * Real.log (1 + Real.exp (-|(x - μ) / s|))

theorem logisticPdf_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < logisticPdf μ s x := by
  unfold logisticPdf
  have h1 : 0 < sigmoid ((x - μ) / s) := sigmoid_pos ((x - μ) / s)
  have h2 : 0 < 1 - sigmoid ((x - μ) / s) := by
    rw [one_sub_sigmoid]
    exact sigmoid_pos (-((x - μ) / s))
  exact div_pos (mul_pos h1 h2) hs

theorem logisticPdf_eq_exp_form (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticPdf μ s x =
      Real.exp (-((x - μ) / s)) / (s * (1 + Real.exp (-((x - μ) / s))) ^ 2) := by
  have _ := hs
  set z := (x - μ) / s
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  simp only [logisticPdf, sigmoid]
  field_simp [hpos.ne']
  ring

theorem hasDerivAt_logisticCdf (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t : ℝ => sigmoid ((t - μ) / s)) (logisticPdf μ s x) x := by
  have _ := hs
  have hlin : HasDerivAt (fun t : ℝ => (t - μ) / s) (1 / s) x :=
    ((hasDerivAt_id x).sub_const μ).div_const s
  have hcomp : HasDerivAt (fun t : ℝ => sigmoid ((t - μ) / s))
      (sigmoid ((x - μ) / s) * (1 - sigmoid ((x - μ) / s)) * (1 / s)) x :=
    HasDerivAt.comp (h₂ := sigmoid) x (hasDerivAt_sigmoid ((x - μ) / s)) hlin
  refine hcomp.congr_deriv ?_
  unfold logisticPdf
  ring

private theorem tendsto_logisticCdf_atBot (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => sigmoid ((x - μ) / s)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -((x - μ) / s)) atBot atTop := by
    have hsub : Tendsto (fun x : ℝ => x - μ) atBot atBot :=
      tendsto_id.atBot_add (tendsto_const_nhds (x := -μ))
    have hdiv : Tendsto (fun x : ℝ => (x - μ) / s) atBot atBot :=
      Tendsto.atBot_div_const hs hsub
    exact tendsto_neg_atBot_atTop.comp hdiv
  have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-((x - μ) / s))) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp h1)
  simpa [sigmoid, Function.comp_def] using tendsto_inv_atTop_zero.comp h2

private theorem tendsto_logisticCdf_atTop (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => sigmoid ((x - μ) / s)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => -((x - μ) / s)) atTop atBot := by
    have hsub : Tendsto (fun x : ℝ => x - μ) atTop atTop :=
      tendsto_id.atTop_add (tendsto_const_nhds (x := -μ))
    have hdiv : Tendsto (fun x : ℝ => (x - μ) / s) atTop atTop :=
      Tendsto.atTop_div_const hs hsub
    exact tendsto_neg_atTop_atBot.comp hdiv
  have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-((x - μ) / s))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp h1)
  have h3 : Tendsto (fun x : ℝ => (1 + Real.exp (-((x - μ) / s)))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
    h2.inv₀ (by norm_num)
  simpa [sigmoid] using h3

/-- Exact CDF of `Logistic(μ, s)` (`s > 0`): `∫ t in Iic x, logisticPdf μ s t = sigmoid ((x - μ) / s)`. -/
theorem logistic_cdf_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t in Set.Iic x, logisticPdf μ s t = sigmoid ((x - μ) / s) :=
  (integral_Iic_of_hasDerivAt_nonneg (a := x)
    (fun t => hasDerivAt_logisticCdf μ hs t)
    (fun t => (logisticPdf_pos μ hs t).le)
    (tendsto_logisticCdf_atBot μ hs)).2

/-- Exact normalization of `Logistic(μ, s)` (`s > 0`): `∫ x : ℝ, logisticPdf μ s x = 1`. -/
theorem logistic_integral_eq_one (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, logisticPdf μ s x = 1 :=
  (integral_univ_of_hasDerivAt_nonneg
    (fun t => hasDerivAt_logisticCdf μ hs t)
    (fun t => (logisticPdf_pos μ hs t).le)
    (tendsto_logisticCdf_atBot μ hs)
    (tendsto_logisticCdf_atTop μ hs)).2

/-- Exact CCDF algebraic identity `1 - sigmoid z = sigmoid (-z)`. -/
theorem logistic_ccdf_eq (z : ℝ) :
    1 - sigmoid z = sigmoid (-z) :=
  one_sub_sigmoid z

/-- Exact CCDF integral of `Logistic(μ, s)` (`s > 0`):
`∫ t in Ioi x, logisticPdf μ s t = sigmoid (-((x - μ) / s))`. -/
theorem logistic_ccdf_integral_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t in Set.Ioi x, logisticPdf μ s t = sigmoid (-((x - μ) / s)) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x)
    (fun t _ => hasDerivAt_logisticCdf μ hs t)
    (fun t _ => (logisticPdf_pos μ hs t).le)
    (tendsto_logisticCdf_atTop μ hs)
  rw [h, one_sub_sigmoid]

theorem log_logisticPdf_eq_naive (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.log (logisticPdf μ s x) = logisticLogPdfNaive μ s x := by
  rw [logisticPdf_eq_exp_form μ hs x]
  set z := (x - μ) / s
  have hexp : 0 < Real.exp (-z) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-z) := by positivity
  rw [Real.log_div hexp.ne' (mul_pos hs (sq_pos_of_pos hden)).ne',
    Real.log_exp, Real.log_mul hs.ne' (sq_pos_of_pos hden).ne', Real.log_pow]
  unfold logisticLogPdfNaive
  push_cast
  ring

theorem logisticLogPdf_naive_eq_symm (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticLogPdfNaive μ s x = logisticLogPdfSymm μ s x := by
  have _ := hs
  set z := (x - μ) / s
  unfold logisticLogPdfNaive logisticLogPdfSymm logSigmoid
  have h1 : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  have hlog : Real.log (1 + Real.exp z) = z + Real.log (1 + Real.exp (-z)) := by
    rw [h1, Real.log_mul (Real.exp_pos z).ne' (by positivity), Real.log_exp]
  rw [neg_neg, hlog]
  ring

theorem logisticLogPdf_symm_eq_abs (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticLogPdfSymm μ s x = logisticLogPdfAbs μ s x := by
  rw [← logisticLogPdf_naive_eq_symm μ hs x]
  unfold logisticLogPdfNaive logisticLogPdfAbs
  set z := (x - μ) / s
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    ring
  · rw [abs_of_nonpos hz]
    have h1 : 1 + Real.exp (-z) = Real.exp (-z) * (1 + Real.exp z) := by
      rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
    have hlog : Real.log (1 + Real.exp (-z)) = -z + Real.log (1 + Real.exp z) := by
      rw [h1, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    rw [neg_neg, hlog]
    ring

/-! ## Section 4: `Gumbel(μ, β)` (`β > 0`) -/

/-- `Gumbel(μ, β)` probability density function: `(1 / β) * exp(-(z + exp(-z)))` where
`z = (x - μ) / β`. -/
def gumbelPdf (μ β x : ℝ) : ℝ :=
  (1 / β) * Real.exp (-((x - μ) / β + Real.exp (-((x - μ) / β))))

theorem gumbelPdf_pos (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < gumbelPdf μ β x := by
  unfold gumbelPdf
  positivity

theorem hasDerivAt_gumbelCdf (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-Real.exp (-((t - μ) / β)))) (gumbelPdf μ β x) x := by
  have _ := hβ
  have h1 : HasDerivAt (fun t : ℝ => -((t - μ) / β)) (-(1 / β)) x :=
    (((hasDerivAt_id x).sub_const μ).div_const β).neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-((t - μ) / β)))
      (Real.exp (-((x - μ) / β)) * (-(1 / β))) x :=
    (Real.hasDerivAt_exp _).comp x h1
  have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-((t - μ) / β)))
      (-(Real.exp (-((x - μ) / β)) * (-(1 / β)))) x :=
    h2.neg
  have h4 : HasDerivAt (fun t : ℝ => Real.exp (-Real.exp (-((t - μ) / β))))
      (Real.exp (-Real.exp (-((x - μ) / β))) * (-(Real.exp (-((x - μ) / β)) * (-(1 / β))))) x :=
    (Real.hasDerivAt_exp _).comp x h3
  refine h4.congr_deriv ?_
  unfold gumbelPdf
  set z := (x - μ) / β
  have hexp : Real.exp (-(z + Real.exp (-z))) = Real.exp (-Real.exp (-z)) * Real.exp (-z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private theorem tendsto_gumbelCdf_atBot (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.exp (-Real.exp (-((x - μ) / β)))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -((x - μ) / β)) atBot atTop := by
    have hsub : Tendsto (fun x : ℝ => x - μ) atBot atBot :=
      tendsto_id.atBot_add (tendsto_const_nhds (x := -μ))
    exact tendsto_neg_atBot_atTop.comp (Tendsto.atBot_div_const hβ hsub)
  have h2 : Tendsto (fun x : ℝ => -Real.exp (-((x - μ) / β))) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
  exact Real.tendsto_exp_atBot.comp h2

private theorem tendsto_gumbelCdf_atTop (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => Real.exp (-Real.exp (-((x - μ) / β)))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => -((x - μ) / β)) atTop atBot := by
    have hsub : Tendsto (fun x : ℝ => x - μ) atTop atTop :=
      tendsto_id.atTop_add (tendsto_const_nhds (x := -μ))
    exact tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const hβ hsub)
  have h2 : Tendsto (fun x : ℝ => -Real.exp (-((x - μ) / β))) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp h1).neg
  have h3 : Tendsto (fun x : ℝ => Real.exp (-Real.exp (-((x - μ) / β)))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto _).comp h2
  simpa using h3

/-- Exact CDF of `Gumbel(μ, β)` (`β > 0`):
`∫ t in Iic x, gumbelPdf μ β t = exp (-exp (-((x - μ) / β)))`. -/
theorem gumbel_cdf_eq (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    ∫ t in Set.Iic x, gumbelPdf μ β t = Real.exp (-Real.exp (-((x - μ) / β))) :=
  (integral_Iic_of_hasDerivAt_nonneg (a := x)
    (fun t => hasDerivAt_gumbelCdf μ hβ t)
    (fun t => (gumbelPdf_pos μ hβ t).le)
    (tendsto_gumbelCdf_atBot μ hβ)).2

/-- Exact normalization of `Gumbel(μ, β)` (`β > 0`): `∫ x : ℝ, gumbelPdf μ β x = 1`. -/
theorem gumbel_integral_eq_one (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, gumbelPdf μ β x = 1 :=
  (integral_univ_of_hasDerivAt_nonneg
    (fun t => hasDerivAt_gumbelCdf μ hβ t)
    (fun t => (gumbelPdf_pos μ hβ t).le)
    (tendsto_gumbelCdf_atBot μ hβ)
    (tendsto_gumbelCdf_atTop μ hβ)).2

/-- Exact `log CDF` of `Gumbel(μ, β)` (`β > 0`): `-exp (-((x - μ) / β))`. -/
theorem gumbel_log_cdf_eq (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Real.log (Real.exp (-Real.exp (-((x - μ) / β)))) = -Real.exp (-((x - μ) / β)) := by
  have _ := hβ
  exact Real.log_exp _

/-! ## Section 5: `Pareto(x_m, α)` (`x_m > 0, α > 0, x ≥ x_m`) -/

/-- `Pareto(x_m, α)` probability density function on `[x_m, ∞)`: `α * x_m^α / x^(α + 1)`. -/
def paretoPdf (x_m α x : ℝ) : ℝ :=
  α * x_m ^ α / x ^ (α + 1)

theorem paretoPdf_pos {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : 0 < x) :
    0 < paretoPdf x_m α x := by
  unfold paretoPdf
  exact div_pos (mul_pos hα (Real.rpow_pos_of_pos hxm α)) (Real.rpow_pos_of_pos hx (α + 1))

theorem hasDerivAt_paretoCdf {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 1 - (x_m / t) ^ α) (paretoPdf x_m α x) x := by
  have _ := hα
  have hdiv : HasDerivAt (fun t : ℝ => x_m / t) (-x_m / x ^ 2) x := by
    have hinv := (hasDerivAt_inv hx.ne').const_mul x_m
    have hfun : (fun t : ℝ => x_m * t⁻¹) = fun t => x_m / t := funext fun t => (div_eq_mul_inv _ _).symm
    rw [hfun] at hinv
    convert hinv using 1
    ring
  have hrpow := hdiv.rpow_const (p := α) (Or.inl (div_pos hxm hx).ne')
  have hsub := hrpow.const_sub 1
  refine hsub.congr_deriv ?_
  unfold paretoPdf
  rw [Real.div_rpow hxm.le hx.le, Real.rpow_sub hxm, Real.rpow_one,
    Real.rpow_sub hx, Real.rpow_one, Real.rpow_add hx, Real.rpow_one]
  have hxm_ne : x_m ≠ 0 := hxm.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hxa_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx α).ne'
  field_simp [hxm_ne, hx_ne, hxa_ne]

private theorem tendsto_paretoCdf_atTop (x_m : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => 1 - (x_m / t) ^ α) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => x_m / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun t : ℝ => (x_m / t) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα.le).tendsto 0 |>.comp h1
  rw [Real.zero_rpow hα.ne'] at h2
  simpa using tendsto_const_nhds.sub h2

/-- Exact normalization of `Pareto(x_m, α)` on `[x_m, ∞)` (`x_m > 0, α > 0`):
`∫ x in Ici x_m, paretoPdf x_m α x = 1`. -/
theorem pareto_integral_eq_one {x_m α : ℝ} (hxm : 0 < x_m) (hα : 0 < α) :
    ∫ x in Set.Ici x_m, paretoPdf x_m α x = 1 := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => hasDerivAt_paretoCdf hxm hα (lt_of_lt_of_le hxm ht))
    (fun t ht => (paretoPdf_pos hxm hα (lt_trans hxm ht)).le)
    (tendsto_paretoCdf_atTop x_m hα)
  rw [h, div_self hxm.ne', Real.one_rpow]
  ring

/-- Exact CDF of `Pareto(x_m, α)` on `[x_m, x]` (`0 < x_m ≤ x`, `0 < α`):
`∫ t in Icc x_m x, paretoPdf x_m α t = 1 - (x_m / x)^α`. -/
theorem pareto_cdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    ∫ t in Set.Icc x_m x, paretoPdf x_m α t = 1 - (x_m / x) ^ α := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx]
  have hcont : ContinuousOn (paretoPdf x_m α) (Set.Icc x_m x) := by
    unfold paretoPdf
    refine continuousOn_const.div ?_ fun t ht => (Real.rpow_pos_of_pos (lt_of_lt_of_le hxm ht.1) _).ne'
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hxm ht.1).ne'
  have hint : IntervalIntegrable (paretoPdf x_m α) volume x_m x :=
    hcont.intervalIntegrable_of_Icc hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_paretoCdf hxm hα (lt_of_lt_of_le hxm (by
      rw [Set.uIcc_of_le hx] at ht; exact ht.1)))
    hint
  rw [hftc, div_self hxm.ne', Real.one_rpow]
  ring

/-- Exact CCDF of `Pareto(x_m, α)` on `(x, ∞)` (`0 < x_m ≤ x`, `0 < α`):
`∫ t in Ioi x, paretoPdf x_m α t = (x_m / x)^α`. -/
theorem pareto_ccdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    ∫ t in Set.Ioi x, paretoPdf x_m α t = (x_m / x) ^ α := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => hasDerivAt_paretoCdf hxm hα (lt_of_lt_of_le hxm (le_trans hx ht)))
    (fun t ht => (paretoPdf_pos hxm hα (lt_of_lt_of_le hxm (le_trans hx ht.le))).le)
    (tendsto_paretoCdf_atTop x_m hα)
  rw [h]
  ring

/-- Exact log-CCDF of `Pareto(x_m, α)` on its support (`0 < x_m ≤ x`, `0 < α`):
`log ((x_m / x)^α) = α * (log x_m - log x)`. -/
theorem pareto_log_ccdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    Real.log ((x_m / x) ^ α) = α * (Real.log x_m - Real.log x) := by
  have _ := hα
  have hx_pos : 0 < x := lt_of_lt_of_le hxm hx
  rw [Real.log_rpow (div_pos hxm hx_pos), Real.log_div hxm.ne' hx_pos.ne']

/-! ## Section 6: Declarative Zero-Inflated & Hurdle Mixtures -/

/-! ### 6A. Zero-Inflated Mixture (`ZI(θ, p)`) -/

/-- Zero-inflated PMF `ZI(θ, p)` on `ℕ`:
`ziPmf θ p 0 = θ + (1 - θ) * p 0`, `ziPmf θ p (n + 1) = (1 - θ) * p (n + 1)`. -/
def ziPmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ + (1 - θ) * p 0
  | n + 1 => (1 - θ) * p (n + 1)

theorem ziPmf_nonneg {θ : ℝ} {p : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (n : ℕ) :
    0 ≤ ziPmf θ p n := by
  cases n with
  | zero =>
    unfold ziPmf
    have : 0 ≤ (1 - θ) * p 0 := mul_nonneg (sub_nonneg.mpr hθ1) (hp 0)
    linarith
  | succ n =>
    unfold ziPmf
    exact mul_nonneg (sub_nonneg.mpr hθ1) (hp (n + 1))

theorem ziPmf_summable (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) :
    Summable (ziPmf θ p) := by
  have hshift : Summable (fun n : ℕ => (1 - θ) * p (n + 1)) :=
    (hsum.comp_injective Nat.succ_injective).mul_left (1 - θ)
  exact (summable_nat_add_iff 1).mp (by simpa [ziPmf] using hshift)

/-- Exact normalization of `ziPmf θ p`: `∑' n, ziPmf θ p n = 1` whenever `p` sums to `1`. -/
theorem ziPmf_tsum_eq_one (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) (hp1 : ∑' n, p n = 1) :
    ∑' n : ℕ, ziPmf θ p n = 1 := by
  have hzi : Summable (ziPmf θ p) := ziPmf_summable θ hsum
  rw [hzi.tsum_eq_zero_add]
  have hp_split : p 0 + ∑' n : ℕ, p (n + 1) = 1 := by
    rw [← hsum.tsum_eq_zero_add, hp1]
  simp only [ziPmf, tsum_mul_left]
  linear_combination (1 - θ) * hp_split

/-- General measure-level normalization of a zero-inflated mixture
`θ • δ_0 + (1 - θ) • μ` for any probability measure `μ` and `θ ∈ [0, 1]`. -/
theorem ziMeasure_univ_eq_one {X : Type*} [MeasurableSpace X] [Zero X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (ENNReal.ofReal θ • Measure.dirac (0 : X) + ENNReal.ofReal (1 - θ) • μ) Set.univ = 1 := by
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
    measure_univ, mul_one, ← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1), add_sub_cancel,
    ENNReal.ofReal_one]

/-- Exact `log_sum_exp` identity for the zero-inflated atom `y = 0` when `θ ∈ (0, 1)` and
`p 0 > 0`. -/
theorem ziPmf_zero_log_sum_exp {θ : ℝ} {p : ℕ → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    Real.log (ziPmf θ p 0) =
      Real.log (Real.exp (Real.log θ) + Real.exp (Real.log (1 - θ) + Real.log (p 0))) := by
  unfold ziPmf
  rw [Real.exp_log hθ0, Real.exp_add, Real.exp_log (sub_pos.mpr hθ1), Real.exp_log hp0]

/-! ### 6B. Hurdle Mixture (`Hurdle(θ, p)`) & Untruncated Counterexample -/

/-- Hurdle PMF `Hurdle(θ, p)` on `ℕ`:
`hurdlePmf θ p 0 = θ`, `hurdlePmf θ p (n + 1) = (1 - θ) * p (n + 1) / (1 - p 0)`. -/
def hurdlePmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => (1 - θ) * p (n + 1) / (1 - p 0)

theorem hurdlePmf_nonneg {θ : ℝ} {p : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (hp0 : p 0 < 1) (n : ℕ) :
    0 ≤ hurdlePmf θ p n := by
  cases n with
  | zero => exact hθ0
  | succ n =>
    unfold hurdlePmf
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hp (n + 1))) (sub_pos.mpr hp0).le

theorem hurdlePmf_summable (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) :
    Summable (hurdlePmf θ p) := by
  have hshift : Summable (fun n : ℕ => ((1 - θ) / (1 - p 0)) * p (n + 1)) :=
    (hsum.comp_injective Nat.succ_injective).mul_left ((1 - θ) / (1 - p 0))
  have hshift' : Summable (fun n : ℕ => hurdlePmf θ p (n + 1)) := by
    refine hshift.congr fun n => ?_
    unfold hurdlePmf
    ring
  exact (summable_nat_add_iff 1).mp hshift'

/-- Exact normalization of `hurdlePmf θ p`: `∑' n, hurdlePmf θ p n = 1` whenever `p` sums to `1`
and `p 0 < 1`. -/
theorem hurdlePmf_tsum_eq_one (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hp0 : p 0 < 1) :
    ∑' n : ℕ, hurdlePmf θ p n = 1 := by
  have hh : Summable (hurdlePmf θ p) := hurdlePmf_summable θ hsum
  rw [hh.tsum_eq_zero_add]
  have hp_tail : ∑' n : ℕ, p (n + 1) = 1 - p 0 := by
    have := hsum.tsum_eq_zero_add
    linarith
  have hrew : (fun n : ℕ => hurdlePmf θ p (n + 1)) =
      fun n => ((1 - θ) / (1 - p 0)) * p (n + 1) := funext fun n => by
    unfold hurdlePmf
    ring
  rw [hrew, tsum_mul_left, hp_tail]
  have hne : 1 - p 0 ≠ 0 := (sub_pos.mpr hp0).ne'
  unfold hurdlePmf
  field_simp [hne]
  ring

/-- Untruncated hurdle PMF (buggy omission of the zero-truncation factor `1 / (1 - p 0)`). -/
def untruncatedHurdlePmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => (1 - θ) * p (n + 1)

/-- Exact total mass of the untruncated hurdle PMF: `1 - (1 - θ) * p 0`. -/
theorem untruncatedHurdlePmf_tsum (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n = 1 - (1 - θ) * p 0 := by
  have hshift : Summable (fun n : ℕ => (1 - θ) * p (n + 1)) :=
    (hsum.comp_injective Nat.succ_injective).mul_left (1 - θ)
  have hu : Summable (untruncatedHurdlePmf θ p) :=
    (summable_nat_add_iff 1).mp (by simpa [untruncatedHurdlePmf] using hshift)
  rw [hu.tsum_eq_zero_add]
  have hp_tail : ∑' n : ℕ, p (n + 1) = 1 - p 0 := by
    have := hsum.tsum_eq_zero_add
    linarith
  simp only [untruncatedHurdlePmf, tsum_mul_left, hp_tail]
  ring

/-- **Explicit Untruncated-Hurdle Counterexample:**
omitting `/ (1 - p 0)` strictly loses mass (`∑' n, untruncatedHurdlePmf θ p n < 1`)
whenever `θ < 1` and `0 < p 0`. -/
theorem untruncatedHurdlePmf_tsum_lt_one {θ : ℝ} {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n < 1 := by
  rw [untruncatedHurdlePmf_tsum θ hsum hp1]
  have hpos : 0 < (1 - θ) * p 0 := mul_pos (sub_pos.mpr hθ1) hp0
  linarith

theorem untruncatedHurdlePmf_tsum_ne_one {θ : ℝ} {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n ≠ 1 :=
  (untruncatedHurdlePmf_tsum_lt_one hsum hp1 hθ1 hp0).ne

end NumenomicsPPL
