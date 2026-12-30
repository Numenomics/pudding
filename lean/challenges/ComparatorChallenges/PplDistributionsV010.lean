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
Statement-only comparator challenge for `NumenomicsPPL.DistributionsV010`.
Keep proof bodies as `sorry` here; solutions live in `lean/src/`.
Uses legacy `import` to match `lean/src/` `ReducibilityHints` under `lake comparator`.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace NumenomicsPPL

/-! ## Section 1: `MvStudentT` / `MvStudentTChol` -/

def mvStudentTLogPdf {D : ℕ} (ν : ℝ) (μ : Fin D → ℝ)
    (S : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) : ℝ :=
  Real.log (Real.Gamma ((ν + D) / 2)) - Real.log (Real.Gamma (ν / 2)) -
    (D : ℝ) / 2 * Real.log (ν * Real.pi) - (1 / 2 : ℝ) * Real.log S.det -
    ((ν + D) / 2) * Real.log (1 + ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / ν)

def mvStudentTCholLogPdf {D : ℕ} (ν : ℝ) (μ : Fin D → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ) : ℝ :=
  Real.log (Real.Gamma ((ν + D) / 2)) - Real.log (Real.Gamma (ν / 2)) -
    (D : ℝ) / 2 * Real.log (ν * Real.pi) - (∑ i : Fin D, Real.log (L i i)) -
    ((ν + D) / 2) * Real.log (1 + (∑ i : Fin D, ((L⁻¹ *ᵥ (x - μ)) i) ^ 2) / ν)

theorem chol_cov_det_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0) :
    (L * Lᵀ).det = (∏ i : Fin D, L i i) ^ 2 := by
  sorry

theorem chol_cov_det_pos {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i) :
    0 < (L * Lᵀ).det := by
  sorry

theorem chol_cov_log_det_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i) :
    Real.log (L * Lᵀ).det = 2 * ∑ i : Fin D, Real.log (L i i) := by
  sorry

theorem chol_mahalanobis_eq {D : ℕ} (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i)
    (v : Fin D → ℝ) :
    v ⬝ᵥ ((L * Lᵀ)⁻¹ *ᵥ v) = ∑ i : Fin D, ((L⁻¹ *ᵥ v) i) ^ 2 := by
  sorry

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
  sorry

theorem mvStudentT_chol_logPdf_eq {D : ℕ} {ν : ℝ} (hν : 0 < ν) (μ : Fin D → ℝ)
    (L : Matrix (Fin D) (Fin D) ℝ)
    (hlow : ∀ i j : Fin D, i < j → L i j = 0)
    (hdiag : ∀ i : Fin D, 0 < L i i)
    (x : Fin D → ℝ) :
    mvStudentTLogPdf ν μ (L * Lᵀ) x = mvStudentTCholLogPdf ν μ L x := by
  sorry

/-! ## Section 2: `BetaProportion` (`μ ∈ (0, 1), κ > 0, x ∈ (0, 1)`) -/

def betaLogPdf (α β x : ℝ) : ℝ :=
  Real.log (Real.Gamma (α + β)) - Real.log (Real.Gamma α) - Real.log (Real.Gamma β) +
    (α - 1) * Real.log x + (β - 1) * Real.log (1 - x)

def betaProportionLogPdf (μ κ x : ℝ) : ℝ :=
  Real.log (Real.Gamma κ) - Real.log (Real.Gamma (μ * κ)) - Real.log (Real.Gamma ((1 - μ) * κ)) +
    (μ * κ - 1) * Real.log x + ((1 - μ) * κ - 1) * Real.log (1 - x)

theorem betaProportion_shapes_pos {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    0 < μ * κ ∧ 0 < (1 - μ) * κ := by
  sorry

theorem betaProportion_shape_sum (μ κ : ℝ) :
    μ * κ + (1 - μ) * κ = κ := by
  sorry

theorem betaProportion_logGamma_sum {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    Real.log (Real.Gamma (μ * κ + (1 - μ) * κ)) = Real.log (Real.Gamma κ) := by
  sorry

theorem betaProportion_log_args_pos {μ κ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.Gamma κ ∧
      0 < Real.Gamma (μ * κ) ∧
      0 < Real.Gamma ((1 - μ) * κ) ∧
      0 < x ∧
      0 < 1 - x := by
  sorry

theorem betaProportion_logPdf_eq {μ κ x : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) (hx0 : 0 < x) (hx1 : x < 1) :
    betaProportionLogPdf μ κ x = betaLogPdf (μ * κ) ((1 - μ) * κ) x := by
  sorry

theorem betaProportion_mean {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    (μ * κ) / (μ * κ + (1 - μ) * κ) = μ := by
  sorry

theorem betaProportion_variance {μ κ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hκ : 0 < κ) :
    (μ * κ) * ((1 - μ) * κ) /
      ((μ * κ + (1 - μ) * κ) ^ 2 * (μ * κ + (1 - μ) * κ + 1)) =
      μ * (1 - μ) / (κ + 1) := by
  sorry

/-! ## Section 3: `Logistic(μ, s)` (`s > 0`) -/

def logisticPdf (μ s x : ℝ) : ℝ :=
  sigmoid ((x - μ) / s) * (1 - sigmoid ((x - μ) / s)) / s

def logisticLogPdfNaive (μ s x : ℝ) : ℝ :=
  -((x - μ) / s) - Real.log s - 2 * Real.log (1 + Real.exp (-((x - μ) / s)))

def logisticLogPdfSymm (μ s x : ℝ) : ℝ :=
  -Real.log s + logSigmoid ((x - μ) / s) + logSigmoid (-((x - μ) / s))

def logisticLogPdfAbs (μ s x : ℝ) : ℝ :=
  -Real.log s - |(x - μ) / s| - 2 * Real.log (1 + Real.exp (-|(x - μ) / s|))

theorem logisticPdf_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < logisticPdf μ s x := by
  sorry

theorem logisticPdf_eq_exp_form (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticPdf μ s x =
      Real.exp (-((x - μ) / s)) / (s * (1 + Real.exp (-((x - μ) / s))) ^ 2) := by
  sorry

theorem hasDerivAt_logisticCdf (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t : ℝ => sigmoid ((t - μ) / s)) (logisticPdf μ s x) x := by
  sorry

theorem logistic_cdf_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t in Set.Iic x, logisticPdf μ s t = sigmoid ((x - μ) / s) := by
  sorry

theorem logistic_integral_eq_one (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, logisticPdf μ s x = 1 := by
  sorry

theorem logistic_ccdf_eq (z : ℝ) :
    1 - sigmoid z = sigmoid (-z) := by
  sorry

theorem logistic_ccdf_integral_eq (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ t in Set.Ioi x, logisticPdf μ s t = sigmoid (-((x - μ) / s)) := by
  sorry

theorem log_logisticPdf_eq_naive (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.log (logisticPdf μ s x) = logisticLogPdfNaive μ s x := by
  sorry

theorem logisticLogPdf_naive_eq_symm (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticLogPdfNaive μ s x = logisticLogPdfSymm μ s x := by
  sorry

theorem logisticLogPdf_symm_eq_abs (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    logisticLogPdfSymm μ s x = logisticLogPdfAbs μ s x := by
  sorry

/-! ## Section 4: `Gumbel(μ, β)` (`β > 0`) -/

def gumbelPdf (μ β x : ℝ) : ℝ :=
  (1 / β) * Real.exp (-((x - μ) / β + Real.exp (-((x - μ) / β))))

theorem gumbelPdf_pos (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 < gumbelPdf μ β x := by
  sorry

theorem hasDerivAt_gumbelCdf (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-Real.exp (-((t - μ) / β)))) (gumbelPdf μ β x) x := by
  sorry

theorem gumbel_cdf_eq (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    ∫ t in Set.Iic x, gumbelPdf μ β t = Real.exp (-Real.exp (-((x - μ) / β))) := by
  sorry

theorem gumbel_integral_eq_one (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, gumbelPdf μ β x = 1 := by
  sorry

theorem gumbel_log_cdf_eq (μ : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Real.log (Real.exp (-Real.exp (-((x - μ) / β)))) = -Real.exp (-((x - μ) / β)) := by
  sorry

/-! ## Section 5: `Pareto(x_m, α)` (`x_m > 0, α > 0, x ≥ x_m`) -/

def paretoPdf (x_m α x : ℝ) : ℝ :=
  α * x_m ^ α / x ^ (α + 1)

theorem paretoPdf_pos {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : 0 < x) :
    0 < paretoPdf x_m α x := by
  sorry

theorem hasDerivAt_paretoCdf {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => 1 - (x_m / t) ^ α) (paretoPdf x_m α x) x := by
  sorry

theorem pareto_integral_eq_one {x_m α : ℝ} (hxm : 0 < x_m) (hα : 0 < α) :
    ∫ x in Set.Ici x_m, paretoPdf x_m α x = 1 := by
  sorry

theorem pareto_cdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    ∫ t in Set.Icc x_m x, paretoPdf x_m α t = 1 - (x_m / x) ^ α := by
  sorry

theorem pareto_ccdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    ∫ t in Set.Ioi x, paretoPdf x_m α t = (x_m / x) ^ α := by
  sorry

theorem pareto_log_ccdf_eq {x_m α x : ℝ} (hxm : 0 < x_m) (hα : 0 < α) (hx : x_m ≤ x) :
    Real.log ((x_m / x) ^ α) = α * (Real.log x_m - Real.log x) := by
  sorry

/-! ## Section 6: Declarative Zero-Inflated & Hurdle Mixtures -/

def ziPmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ + (1 - θ) * p 0
  | n + 1 => (1 - θ) * p (n + 1)

theorem ziPmf_nonneg {θ : ℝ} {p : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (n : ℕ) :
    0 ≤ ziPmf θ p n := by
  sorry

theorem ziPmf_summable (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) :
    Summable (ziPmf θ p) := by
  sorry

theorem ziPmf_tsum_eq_one (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) (hp1 : ∑' n, p n = 1) :
    ∑' n : ℕ, ziPmf θ p n = 1 := by
  sorry

theorem ziMeasure_univ_eq_one {X : Type*} [MeasurableSpace X] [Zero X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (ENNReal.ofReal θ • Measure.dirac (0 : X) + ENNReal.ofReal (1 - θ) • μ) Set.univ = 1 := by
  sorry

theorem ziPmf_zero_log_sum_exp {θ : ℝ} {p : ℕ → ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    Real.log (ziPmf θ p 0) =
      Real.log (Real.exp (Real.log θ) + Real.exp (Real.log (1 - θ) + Real.log (p 0))) := by
  sorry

def hurdlePmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => (1 - θ) * p (n + 1) / (1 - p 0)

theorem hurdlePmf_nonneg {θ : ℝ} {p : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (hp0 : p 0 < 1) (n : ℕ) :
    0 ≤ hurdlePmf θ p n := by
  sorry

theorem hurdlePmf_summable (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p) :
    Summable (hurdlePmf θ p) := by
  sorry

theorem hurdlePmf_tsum_eq_one (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hp0 : p 0 < 1) :
    ∑' n : ℕ, hurdlePmf θ p n = 1 := by
  sorry

def untruncatedHurdlePmf (θ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ
  | n + 1 => (1 - θ) * p (n + 1)

theorem untruncatedHurdlePmf_tsum (θ : ℝ) {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n = 1 - (1 - θ) * p 0 := by
  sorry

theorem untruncatedHurdlePmf_tsum_lt_one {θ : ℝ} {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n < 1 := by
  sorry

theorem untruncatedHurdlePmf_tsum_ne_one {θ : ℝ} {p : ℕ → ℝ} (hsum : Summable p)
    (hp1 : ∑' n, p n = 1) (hθ1 : θ < 1) (hp0 : 0 < p 0) :
    ∑' n : ℕ, untruncatedHurdlePmf θ p n ≠ 1 := by
  sorry

end NumenomicsPPL
