import Cascade.Transforms.CollapsedCore
import Cascade.Transforms.PriorWarps
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Exact Hierarchical Log-Evidence Bridge and Zero-Slack Certified Enclosures

Closes the exact `log Z` formalization gap noted in `CollapsedCore.lean` and establishes the
formal foundation for Lean-certified zero-slack `[log Z_lb, log Z_ub]` enclosures:

1. **Exact Hierarchical Gaussian-Marginal Integral Bridge & Centered/Non-Centered Equality:**
   * `hierarchical_mu_marginal_integral` / `hierarchical_mu_marginal_integral_explicit` — exact
     Gaussian marginalization over the common mean `μ ∈ ℝ` with prior `μ ~ N(m₀, p⁻¹)` (`p > 0`)
     and observations `y_j | μ, τ ~ N(μ, σ_j² + τ²)`.
   * `centered_school_marginal_integral` & `nonCentered_school_marginal_integral` — exact
     single-school marginalization over `θ_j ~ N(μ, τ²)` (centered) and `η_j ~ N(0, 1)` with
     `θ_j = μ + τ * η_j` (non-centered) yield the identical marginal density `N(y_j | μ, σ_j² + τ²)`.
   * `centered_eq_nonCentered_plate_marginal` — exact `J`-school plate equality over `ι → ℝ`.
   * `hierarchical_full_evidence_lintegral_eq`, `hierarchical_full_evidence_real_eq`, and
     `centered_eq_nonCentered_logZ` — exact full hierarchical evidence equality deriving the
     exact constant `evidenceLogConst J p = log (2 / π) + (1 / 2) * log p - (J / 2) * log (2 * π)`
     after applying the half-Cauchy tangent substitution `τ = s * tan u` on `u ∈ (0, π / 2)`.

2. **Zero-Slack Certified Enclosure Theorems (exact real-arithmetic bounds):**
   * `enclosure_sound` — exact real-arithmetic zero-slack linear-space and log-space enclosure
     soundness on any finite measurable partition covering `(0, π / 2)` (up to null sets, covering
     both `Ioo` and `Ico` partitions), including zero lower bound on the terminal bin. Accepts
     outward-rounded `L`/`U` given exact widths `w`; floating-point evaluation of `w`, `L`, `U`,
     `log`, and `C` is outside scope.
   * `collapsedCore_enclosure_sound` — end-to-end exact real-arithmetic zero-slack certified
     `[log Z_lb, log Z_ub]` enclosure for the full hierarchical model (`centered` and
     `non-centered`).
   * `enclosure_width_bound` — certified gap bound
     `log Z_ub - log Z_lb ≤ (∑ w_k * (U_k - L_k)) / (∑ w_k * L_k)` via `log(1 + x) ≤ x`.
   * `enclosure_refinement_monotone` & `collapsedCore_split_bounds_tighten` — splitting any bin
     `[a, b]` at `c ∈ (a, b)` yields non-strict (`≤`) monotonic tightening (`log Z_lb` is
     non-decreasing, `log Z_ub` is non-increasing, and the enclosure width does not widen), with
     `collapsedCore_split_bounds_tighten` discharging the four bound-tightening hypotheses.

3. **Concrete 2-School Non-Vacuity Witness:**
   * `witness_two_school_enclosure` — instantiates the full hierarchical bridge and zero-slack
     enclosure on a concrete heteroscedastic 2-school model (`J = 2`, `σ = ![1, 2]`, `y = ![0, 1]`,
     `p = 1`, `m₀ = 0`, `s = 1`) with 2 bins `[0, π / 4)` and `[π / 4, π / 2)`, proving strict
     positivity, exact zero-slack containment, and finite non-trivial enclosure width.
-/

noncomputable section

namespace Cascade.Transforms.CollapsedCoreEvidence

open Real Set Filter MeasureTheory ProbabilityTheory
open Cascade.Transforms.CollapsedCore Cascade.Transforms.PriorWarps
open Cascade.Transforms.SqueezeRejection
open scoped ENNReal NNReal Topology BigOperators

/-! ## Part 1: Gaussian PDF Helpers and Exact Hierarchical Marginal Bridge -/

/-- Real-valued univariate Gaussian probability density `N(x | m, v)` for variance `v > 0`. -/
def normalPDF (m v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v))

/-- Normalized half-Cauchy density on `(0, ∞)` with scale `s > 0`. -/
def halfCauchyPDF (s τ : ℝ) : ℝ :=
  2 / (Real.pi * s * (1 + (τ / s) ^ 2))

/-- Exact log-evidence constant restoring `log Z_full` from `log ∫_{(0, π/2)} exp(ell u) du`
for `J` observations and prior precision `p > 0`:
`log(2 / π) + (1 / 2) * log p - (J / 2) * log(2 * π)`. -/
def evidenceLogConst (J : ℕ) (p : ℝ) : ℝ :=
  Real.log (2 / Real.pi) + (1 / 2) * Real.log p - (J : ℝ) / 2 * Real.log (2 * Real.pi)

private lemma inv_sqrt_eq_exp_neg_half_log {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ = Real.exp (-(1 / 2) * Real.log a) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, ← Real.exp_neg]
  congr 1
  ring

theorem normalPDF_eq_gaussianPDFReal {m v x : ℝ} (hv : 0 < v) :
    normalPDF m v x = gaussianPDFReal m ⟨v, hv.le⟩ x := by
  rfl

theorem normalPDF_pos {m v x : ℝ} (hv : 0 < v) : 0 < normalPDF m v x := by
  unfold normalPDF
  positivity

theorem normalPDF_nonneg {m v x : ℝ} (hv : 0 < v) : 0 ≤ normalPDF m v x :=
  (normalPDF_pos hv).le

theorem normalPDF_eq_exp {m v x : ℝ} (hv : 0 < v) :
    normalPDF m v x =
      Real.exp (-(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log v -
        (x - m) ^ 2 / (2 * v)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  unfold normalPDF
  rw [inv_sqrt_eq_exp_neg_half_log (mul_pos h2pi hv), ← Real.exp_add,
    Real.log_mul h2pi.ne' hv.ne']
  congr 1
  ring

theorem normalPDF_prior_precision {p m₀ μ : ℝ} (hp : 0 < p) :
    normalPDF m₀ p⁻¹ μ =
      Real.sqrt (p / (2 * Real.pi)) * Real.exp (-(p / 2) * (μ - m₀) ^ 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  unfold normalPDF
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · congr 1
    field_simp

theorem integral_normalPDF_eq_one {m v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, normalPDF m v x = 1 := by
  simp_rw [normalPDF_eq_gaussianPDFReal hv]
  exact integral_gaussianPDFReal_eq_one m (by
    intro h
    exact hv.ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) h))

theorem integrable_normalPDF {m v : ℝ} (hv : 0 < v) :
    Integrable (normalPDF m v) := by
  have heq : normalPDF m v = gaussianPDFReal m ⟨v, hv.le⟩ := funext fun _ => rfl
  rw [heq]
  exact integrable_gaussianPDFReal m ⟨v, hv.le⟩

private lemma precision_pos {ι : Type*} [Fintype ι] {p : ℝ} {σ : ι → ℝ} {t : ℝ}
    (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (ht : 0 ≤ t) :
    0 < precision p σ t := by
  unfold precision
  have hsum : 0 ≤ ∑ j : ι, (σ j ^ 2 + t)⁻¹ :=
    Finset.sum_nonneg fun j _ => by have := hσ j; positivity
  linarith

/-- Completing the square for `CollapsedCore.loss`:
`loss p σ y t μ = residual p σ y t + precision p σ t * (μ - mode p σ y t) ^ 2`. -/
theorem loss_complete_square {ι : Type*} [Fintype ι] (p : ℝ) (σ y : ι → ℝ)
    (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {t : ℝ} (ht : 0 ≤ t) (μ : ℝ) :
    loss p σ y t μ = residual p σ y t + precision p σ t * (μ - mode p σ y t) ^ 2 := by
  let m := mode p σ y t
  have hP := precision_pos hp hσ ht
  have he : precision p σ t * m = ∑ j, (σ j ^ 2 + t)⁻¹ * y j :=
    mul_div_cancel₀ _ hP.ne'
  have expand (x : ℝ) : loss p σ y t x =
      (∑ j, (σ j ^ 2 + t)⁻¹ * y j ^ 2) + precision p σ t * x ^ 2 -
      2 * x * (precision p σ t * m) := by
    rw [he, loss, precision, add_mul, Finset.sum_mul, Finset.mul_sum]
    rw [add_left_comm, add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold CollapsedCore.residual
  change loss p σ y t μ = loss p σ y t m + precision p σ t * (μ - m) ^ 2
  rw [expand μ, expand m]
  ring

/-- Pointwise Gaussian factorization of the `μ`-integrand into the collapsed marginal factor
times the normalized conditional posterior density `N(μ | m₀ + mode, precision⁻¹)`. -/
theorem hierarchical_mu_integrand_factorization {ι : Type*} [Fintype ι]
    (p m₀ : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {t : ℝ} (ht : 0 ≤ t) (μ : ℝ) :
    let y' : ι → ℝ := fun j => y j - m₀
    normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j) =
      Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
        Real.exp (rising p σ y' t + falling σ t) *
        normalPDF (m₀ + mode p σ y' t) (precision p σ t)⁻¹ μ := by
  intro y'
  have hP := precision_pos hp hσ ht
  have hv (j : ι) : 0 < σ j ^ 2 + t := by have := hσ j; positivity
  rw [normalPDF_eq_exp (inv_pos.mpr hp), normalPDF_eq_exp (inv_pos.mpr hP)]
  have hprod :
      ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j) =
        Real.exp (∑ j : ι, (-(1 / 2) * Real.log (2 * Real.pi) -
          (1 / 2) * Real.log (σ j ^ 2 + t) - (y j - μ) ^ 2 / (2 * (σ j ^ 2 + t)))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => normalPDF_eq_exp (hv j)
  rw [hprod, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hquad_sum :
      (∑ j : ι, (-(1 / 2) * Real.log (2 * Real.pi) -
          (1 / 2) * Real.log (σ j ^ 2 + t) - (y j - μ) ^ 2 / (2 * (σ j ^ 2 + t)))) =
        -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + falling σ t -
          (1 / 2) * ∑ j : ι, (σ j ^ 2 + t)⁻¹ * (y' j - (μ - m₀)) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hlog_sum :
        ∑ j : ι, (1 / 2) * Real.log (σ j ^ 2 + t) = -falling σ t := by
      unfold falling
      rw [← Finset.mul_sum]
      ring
    have hterm :
        ∑ j : ι, (y j - μ) ^ 2 / (2 * (σ j ^ 2 + t)) =
          (1 / 2) * ∑ j : ι, (σ j ^ 2 + t)⁻¹ * (y' j - (μ - m₀)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : σ j ^ 2 + t ≠ 0 := (hv j).ne'
      dsimp only [y']
      field_simp [hne]
      ring
    rw [hlog_sum, hterm]
    ring
  rw [hquad_sum, Real.log_inv, Real.log_inv]
  have hsq := loss_complete_square p σ y' hp hσ ht (μ - m₀)
  have hprior_term : (μ - m₀) ^ 2 / (2 * p⁻¹) = (1 / 2) * (p * (μ - m₀) ^ 2) := by
    field_simp [hp.ne']
  have hpost_term :
      (μ - (m₀ + mode p σ y' t)) ^ 2 / (2 * (precision p σ t)⁻¹) =
        (1 / 2) * (precision p σ t * ((μ - m₀) - mode p σ y' t) ^ 2) := by
    field_simp [hP.ne']
    ring
  unfold rising
  have hloss_def :
      p * (μ - m₀) ^ 2 + ∑ j : ι, (σ j ^ 2 + t)⁻¹ * (y' j - (μ - m₀)) ^ 2 =
        loss p σ y' t (μ - m₀) := rfl
  rw [hprior_term, hpost_term]
  linarith [hsq, hloss_def]

/-- Exact Gaussian marginalization over the common mean `μ ∈ ℝ` with normal prior
`μ ~ N(m₀, p⁻¹)` (`p > 0`), observations `y_j`, noise variances `σ_j² > 0`, and variance
offset `t ≥ 0` (in particular `t = τ²`). -/
theorem hierarchical_mu_marginal_integral {ι : Type*} [Fintype ι]
    (p m₀ : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {t : ℝ} (ht : 0 ≤ t) :
    ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j) =
      Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
        Real.exp (rising p σ (fun j => y j - m₀) t + falling σ t) := by
  have hP := precision_pos hp hσ ht
  simp_rw [hierarchical_mu_integrand_factorization p m₀ σ y hp hσ ht]
  rw [integral_const_mul, integral_normalPDF_eq_one (inv_pos.mpr hP), mul_one]

/-- Explicit square-root / exponential form of `hierarchical_mu_marginal_integral` for `t = τ²`:
integrating `√(p / (2π)) * exp(-(p/2)(μ - m₀)²) * ∏_j (2π(σ_j² + τ²))^{-1/2} exp(-(y_j - μ)² / (2(σ_j² + τ²)))`
over `μ ∈ ℝ` equals `exp((1/2) log p - (J/2) log(2π)) * exp(rising + falling)`. -/
theorem hierarchical_mu_marginal_integral_explicit {ι : Type*} [Fintype ι]
    (p m₀ τ : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) :
    ∫ μ : ℝ,
      (Real.sqrt (p / (2 * Real.pi)) * Real.exp (-(p / 2) * (μ - m₀) ^ 2)) *
        ∏ j : ι, ((Real.sqrt (2 * Real.pi * (σ j ^ 2 + τ ^ 2)))⁻¹ *
          Real.exp (-(y j - μ) ^ 2 / (2 * (σ j ^ 2 + τ ^ 2)))) =
      Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
        Real.exp (rising p σ (fun j => y j - m₀) (τ ^ 2) + falling σ (τ ^ 2)) := by
  have heq :
      (fun μ : ℝ =>
        (Real.sqrt (p / (2 * Real.pi)) * Real.exp (-(p / 2) * (μ - m₀) ^ 2)) *
          ∏ j : ι, ((Real.sqrt (2 * Real.pi * (σ j ^ 2 + τ ^ 2)))⁻¹ *
            Real.exp (-(y j - μ) ^ 2 / (2 * (σ j ^ 2 + τ ^ 2))))) =
      (fun μ : ℝ => normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + τ ^ 2) (y j)) := by
    funext μ
    rw [normalPDF_prior_precision hp]
    rfl
  rw [heq]
  exact hierarchical_mu_marginal_integral p m₀ σ y hp hσ (sq_nonneg τ)

/-- `ENNReal` Lebesgue integral version of `hierarchical_mu_marginal_integral`. -/
theorem hierarchical_mu_marginal_lintegral {ι : Type*} [Fintype ι]
    (p m₀ : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ μ : ℝ, ENNReal.ofReal (normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j)) =
      ENNReal.ofReal
        (Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
          Real.exp (rising p σ (fun j => y j - m₀) t + falling σ t)) := by
  have hP := precision_pos hp hσ ht
  have hint :
      Integrable (fun μ : ℝ =>
        normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j)) := by
    simp_rw [hierarchical_mu_integrand_factorization p m₀ σ y hp hσ ht]
    exact (integrable_normalPDF (inv_pos.mpr hP)).const_mul _
  have hnn :
      0 ≤ᵐ[volume] (fun μ : ℝ =>
        normalPDF m₀ p⁻¹ μ * ∏ j : ι, normalPDF μ (σ j ^ 2 + t) (y j)) :=
    ae_of_all _ fun μ =>
      mul_nonneg (normalPDF_nonneg (inv_pos.mpr hp))
        (Finset.prod_nonneg fun j _ => normalPDF_nonneg (by have := hσ j; positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    hierarchical_mu_marginal_integral p m₀ σ y hp hσ ht]

/-! ## Centered vs. Non-Centered Marginalization Equality -/

/-- Exact single-school centered marginalization: integrating out `θ ~ N(μ, τ²)` (`τ > 0`)
against `y_j | θ ~ N(θ, σ_j²)` (`σ_j > 0`) yields `N(y_j | μ, σ_j² + τ²)`. -/
theorem centered_school_marginal_integral (μ τ σj yj : ℝ) (hσ : 0 < σj) (hτ : 0 < τ) :
    ∫ θ : ℝ, normalPDF μ (τ ^ 2) θ * normalPDF θ (σj ^ 2) yj =
      normalPDF μ (σj ^ 2 + τ ^ 2) yj := by
  have hv_sum : 0 < σj ^ 2 + τ ^ 2 := by positivity
  have hv_c : 0 < τ ^ 2 * σj ^ 2 / (σj ^ 2 + τ ^ 2) := by positivity
  let m_c : ℝ := (σj ^ 2 * μ + τ ^ 2 * yj) / (σj ^ 2 + τ ^ 2)
  have hfac : ∀ θ : ℝ,
      normalPDF μ (τ ^ 2) θ * normalPDF θ (σj ^ 2) yj =
        normalPDF μ (σj ^ 2 + τ ^ 2) yj *
          normalPDF m_c (τ ^ 2 * σj ^ 2 / (σj ^ 2 + τ ^ 2)) θ := by
    intro θ
    rw [normalPDF_eq_exp (pow_pos hτ 2), normalPDF_eq_exp (pow_pos hσ 2),
      normalPDF_eq_exp hv_sum, normalPDF_eq_exp hv_c, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_div (by positivity) hv_sum.ne',
      Real.log_mul (pow_pos hτ 2).ne' (pow_pos hσ 2).ne']
    have hquad :
        (θ - μ) ^ 2 / (2 * τ ^ 2) + (yj - θ) ^ 2 / (2 * σj ^ 2) =
          (yj - μ) ^ 2 / (2 * (σj ^ 2 + τ ^ 2)) +
            (θ - m_c) ^ 2 / (2 * (τ ^ 2 * σj ^ 2 / (σj ^ 2 + τ ^ 2))) := by
      dsimp only [m_c]
      have h1 : τ ^ 2 ≠ 0 := by positivity
      have h2 : σj ^ 2 ≠ 0 := by positivity
      have h3 : σj ^ 2 + τ ^ 2 ≠ 0 := hv_sum.ne'
      field_simp [h1, h2, h3]
      ring
    linarith
  simp_rw [hfac]
  rw [integral_const_mul, integral_normalPDF_eq_one hv_c, mul_one]

/-- Exact single-school non-centered marginalization: integrating out `η ~ N(0, 1)` against
`y_j | η ~ N(μ + τ * η, σ_j²)` (`σ_j > 0`) yields `N(y_j | μ, σ_j² + τ²)` for EVERY `τ : ℝ`
(including `τ = 0`). -/
theorem nonCentered_school_marginal_integral (μ τ σj yj : ℝ) (hσ : 0 < σj) :
    ∫ η : ℝ, normalPDF 0 1 η * normalPDF (μ + τ * η) (σj ^ 2) yj =
      normalPDF μ (σj ^ 2 + τ ^ 2) yj := by
  have hv_sum : 0 < σj ^ 2 + τ ^ 2 := by positivity
  have hv_nc : 0 < σj ^ 2 / (σj ^ 2 + τ ^ 2) := by positivity
  let m_nc : ℝ := τ * (yj - μ) / (σj ^ 2 + τ ^ 2)
  have hfac : ∀ η : ℝ,
      normalPDF 0 1 η * normalPDF (μ + τ * η) (σj ^ 2) yj =
        normalPDF μ (σj ^ 2 + τ ^ 2) yj *
          normalPDF m_nc (σj ^ 2 / (σj ^ 2 + τ ^ 2)) η := by
    intro η
    rw [normalPDF_eq_exp zero_lt_one, normalPDF_eq_exp (pow_pos hσ 2),
      normalPDF_eq_exp hv_sum, normalPDF_eq_exp hv_nc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_one, Real.log_div (pow_pos hσ 2).ne' hv_sum.ne']
    have hquad :
        (η - 0) ^ 2 / (2 * 1) + (yj - (μ + τ * η)) ^ 2 / (2 * σj ^ 2) =
          (yj - μ) ^ 2 / (2 * (σj ^ 2 + τ ^ 2)) +
            (η - m_nc) ^ 2 / (2 * (σj ^ 2 / (σj ^ 2 + τ ^ 2))) := by
      dsimp only [m_nc]
      have h2 : σj ^ 2 ≠ 0 := by positivity
      have h3 : σj ^ 2 + τ ^ 2 ≠ 0 := hv_sum.ne'
      field_simp [h2, h3]
      ring
    linarith
  simp_rw [hfac]
  rw [integral_const_mul, integral_normalPDF_eq_one hv_nc, mul_one]

/-- Exact `J`-school plate equality: integrating out `θ : ι → ℝ` in centered coordinates and
integrating out `η : ι → ℝ` in non-centered coordinates yield the identical product marginal
density `∏ j, N(y_j | μ, σ_j² + τ²)`. -/
theorem centered_eq_nonCentered_plate_marginal {ι : Type*} [Fintype ι]
    (μ τ : ℝ) (σ y : ι → ℝ) (hσ : ∀ j, 0 < σ j) (hτ : 0 < τ) :
    (∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)) =
      ∏ j : ι, normalPDF μ (σ j ^ 2 + τ ^ 2) (y j) ∧
    (∫ η : ι → ℝ, ∏ j : ι, normalPDF 0 1 (η j) * normalPDF (μ + τ * η j) (σ j ^ 2) (y j)) =
      ∏ j : ι, normalPDF μ (σ j ^ 2 + τ ^ 2) (y j) := by
  constructor
  · rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun j x => normalPDF μ (τ ^ 2) x * normalPDF x (σ j ^ 2) (y j))]
    exact Finset.prod_congr rfl fun j _ => centered_school_marginal_integral μ τ (σ j) (y j) (hσ j) hτ
  · rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun j x => normalPDF 0 1 x * normalPDF (μ + τ * x) (σ j ^ 2) (y j))]
    exact Finset.prod_congr rfl fun j _ => nonCentered_school_marginal_integral μ τ (σ j) (y j) (hσ j)

/-- Full hierarchical model evidence in centered parameterization, formulated as the iterated
integral `∫τ ∫μ ∫θ` with Bochner inner integrals:
`∫_{τ > 0} HalfCauchy(τ | s) * ∫_{μ ∈ ℝ} N(μ | m₀, p⁻¹) * (∫_{θ ∈ ℝ^ι} ∏_j N(θ_j | μ, τ²) N(y_j | θ_j, σ_j²) dθ) dμ dτ`. -/
def centeredFullEvidence {ι : Type*} [Fintype ι] (p m₀ s : ℝ) (σ y : ι → ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), halfCauchyPDF s τ *
    ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
      ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)

/-- Full hierarchical model evidence in non-centered parameterization, formulated as the iterated
integral `∫τ ∫μ ∫η` with Bochner inner integrals:
`∫_{τ > 0} HalfCauchy(τ | s) * ∫_{μ ∈ ℝ} N(μ | m₀, p⁻¹) * (∫_{η ∈ ℝ^ι} ∏_j N(η_j | 0, 1) N(y_j | μ + τ η_j, σ_j²) dη) dμ dτ`. -/
def nonCenteredFullEvidence {ι : Type*} [Fintype ι] (p m₀ s : ℝ) (σ y : ι → ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), halfCauchyPDF s τ *
    ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
      ∫ η : ι → ℝ, ∏ j : ι, normalPDF 0 1 (η j) * normalPDF (μ + τ * η j) (σ j ^ 2) (y j)

private lemma measurable_ell_evidence {ι : Type*} [Fintype ι] (p : ℝ) (σ y : ι → ℝ) (s : ℝ) :
    Measurable (ell p σ y s) := by
  unfold ell rising falling CollapsedCore.residual loss mode precision CollapsedCore.variance
  simp_rw [Real.tan_eq_sin_div_cos]
  fun_prop

private lemma integrableOn_exp_ell {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => Real.exp (ell p σ y s u)) (Ioo 0 (Real.pi / 2)) := by
  have hmeas : Measurable (fun u => Real.exp (ell p σ y s u)) :=
    Real.continuous_exp.measurable.comp (measurable_ell_evidence p σ y s)
  have hfin : volume (Ioo (0 : ℝ) (Real.pi / 2)) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hmeas.aestronglyMeasurable
    (Real.exp (-(1 / 2) * Real.log p + falling σ (CollapsedCore.variance s 0))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr
    (terminal_bin_bounds p σ y hp hσ hs le_rfl ⟨hu.1.le, hu.2⟩).2

/-- Exact `ENNReal` full hierarchical evidence bridge for the **centered** iterated integral
`∫⁻τ (∫μ ∫θ ...)` with Bochner inner integrals (closing `CollapsedCore.lean:164`; equivalence
with the non-centered parameterization is proved in `hierarchical_full_evidence_real_eq`):
applying the half-Cauchy tangent substitution `τ = s * tan u` (`u ∈ (0, π / 2)`) and Gaussian
marginalization over `θ` and `μ` produces the exact constant
`evidenceLogConst (Fintype.card ι) p = log(2 / π) + (1 / 2) * log p - (J / 2) * log(2 * π)`
multiplying `∫⁻_{u ∈ (0, π/2)} exp(ell p σ (y - m₀) s u) du`. -/
theorem hierarchical_full_evidence_lintegral_eq {ι : Type*} [Fintype ι]
    (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s) :
    let y' : ι → ℝ := fun j => y j - m₀
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (halfCauchyPDF s τ *
        ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
          ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j))) =
      ENNReal.ofReal (Real.exp (evidenceLogConst (Fintype.card ι) p)) *
        ∫⁻ u in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.exp (ell p σ y' s u)) := by
  intro y'
  have hinner : ∀ τ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (halfCauchyPDF s τ *
        ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
          ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)) =
      ENNReal.ofReal (2 / (Real.pi * s * (1 + (τ / s) ^ 2))) *
        ENNReal.ofReal
          (Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
            Real.exp (rising p σ y' (τ ^ 2) + falling σ (τ ^ 2))) := by
    intro τ hτ
    have hτpos : 0 < τ := hτ
    have hplate : ∀ μ : ℝ,
        (∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)) =
          ∏ j : ι, normalPDF μ (σ j ^ 2 + τ ^ 2) (y j) := fun μ =>
      (centered_eq_nonCentered_plate_marginal μ τ σ y hσ hτpos).1
    simp_rw [hplate]
    rw [hierarchical_mu_marginal_integral p m₀ σ y hp hσ (sq_nonneg τ),
      halfCauchyPDF, ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [← halfCauchy_tangent_pushforward_uniform s hs
    (fun τ => ENNReal.ofReal
      (Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
        Real.exp (rising p σ y' (τ ^ 2) + falling σ (τ ^ 2))))]
  have hconst :
      ENNReal.ofReal (2 / Real.pi) *
        ENNReal.ofReal (Real.exp ((1 / 2) * Real.log p -
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi))) =
      ENNReal.ofReal (Real.exp (evidenceLogConst (Fintype.card ι) p)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold evidenceLogConst
    rw [show Real.log (2 / Real.pi) + (1 / 2) * Real.log p -
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) =
        Real.log (2 / Real.pi) + ((1 / 2) * Real.log p -
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) by ring,
      Real.exp_add, Real.exp_log (by positivity)]
  have hstep :
      (fun u : ℝ => ENNReal.ofReal (2 / Real.pi) *
        ENNReal.ofReal (Real.exp ((1 / 2) * Real.log p -
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
          Real.exp (rising p σ y' ((s * Real.tan u) ^ 2) + falling σ ((s * Real.tan u) ^ 2)))) =
      (fun u : ℝ => ENNReal.ofReal (Real.exp (evidenceLogConst (Fintype.card ι) p)) *
        ENNReal.ofReal (Real.exp (ell p σ y' s u))) := by
    funext u
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, hconst]
    rfl
  rw [hstep]
  exact lintegral_const_mul (ENNReal.ofReal (Real.exp (evidenceLogConst (Fintype.card ι) p)))
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_ell_evidence p σ y' s)))

/-- Exact real-valued full hierarchical evidence equality: centered and non-centered full
evidences are identical, strictly positive, and equal to
`exp (evidenceLogConst J p) * ∫ u in Ioo 0 (π / 2), exp (ell p σ (y - m₀) s u)`. -/
theorem hierarchical_full_evidence_real_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s) :
    let y' : ι → ℝ := fun j => y j - m₀
    centeredFullEvidence p m₀ s σ y = nonCenteredFullEvidence p m₀ s σ y ∧
    centeredFullEvidence p m₀ s σ y =
      Real.exp (evidenceLogConst (Fintype.card ι) p) *
        ∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u) ∧
    0 < centeredFullEvidence p m₀ s σ y := by
  intro y'
  have hceqnc : centeredFullEvidence p m₀ s σ y = nonCenteredFullEvidence p m₀ s σ y := by
    unfold centeredFullEvidence nonCenteredFullEvidence
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    refine congrArg (halfCauchyPDF s τ * ·) ?_
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    refine congrArg (normalPDF m₀ p⁻¹ μ * ·) ?_
    have h := centered_eq_nonCentered_plate_marginal μ τ σ y hσ hτ
    exact h.1.trans h.2.symm
  have hinner_val : ∀ τ ∈ Ioi (0 : ℝ),
      halfCauchyPDF s τ *
        ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
          ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j) =
      halfCauchyPDF s τ *
        (Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
          Real.exp (rising p σ y' (τ ^ 2) + falling σ (τ ^ 2))) := by
    intro τ hτ
    refine congrArg (halfCauchyPDF s τ * ·) ?_
    have hplate : ∀ μ : ℝ,
        (∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)) =
          ∏ j : ι, normalPDF μ (σ j ^ 2 + τ ^ 2) (y j) := fun μ =>
      (centered_eq_nonCentered_plate_marginal μ τ σ y hσ hτ).1
    simp_rw [hplate]
    exact hierarchical_mu_marginal_integral p m₀ σ y hp hσ (sq_nonneg τ)
  have hmeas_g : Measurable (fun τ : ℝ => halfCauchyPDF s τ *
      (Real.exp ((1 / 2) * Real.log p - (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi)) *
        Real.exp (rising p σ y' (τ ^ 2) + falling σ (τ ^ 2)))) := by
    unfold halfCauchyPDF rising falling CollapsedCore.residual loss mode precision
    fun_prop
  have hmeas_c :
      AEStronglyMeasurable
        (fun τ : ℝ => halfCauchyPDF s τ *
          ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
            ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j))
        (volume.restrict (Ioi 0)) := by
    refine hmeas_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact (hinner_val τ hτ).symm
  have hnn_c :
      0 ≤ᵐ[volume.restrict (Ioi 0)]
        (fun τ : ℝ => halfCauchyPDF s τ *
          ∫ μ : ℝ, normalPDF m₀ p⁻¹ μ *
            ∫ θ : ι → ℝ, ∏ j : ι, normalPDF μ (τ ^ 2) (θ j) * normalPDF (θ j) (σ j ^ 2) (y j)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [hinner_val τ hτ]
    unfold halfCauchyPDF
    positivity
  have hint_ell := integrableOn_exp_ell p σ y' hp hσ hs
  have hnn_ell : 0 ≤ᵐ[volume.restrict (Ioo 0 (Real.pi / 2))]
      (fun u => Real.exp (ell p σ y' s u)) :=
    ae_of_all _ fun u => (Real.exp_pos _).le
  have hlint := hierarchical_full_evidence_lintegral_eq p m₀ s σ y hp hσ hs
  have hlint_ell :
      ∫⁻ u in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.exp (ell p σ y' s u)) =
        ENNReal.ofReal (∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_ell hnn_ell).symm
  have h_eq_real :
      centeredFullEvidence p m₀ s σ y =
        Real.exp (evidenceLogConst (Fintype.card ι) p) *
          ∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u) := by
    unfold centeredFullEvidence
    rw [integral_eq_lintegral_of_nonneg_ae hnn_c hmeas_c, hlint, hlint_ell,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.toReal_ofReal]
    exact mul_nonneg (Real.exp_nonneg _)
      (setIntegral_nonneg measurableSet_Ioo fun u _ => (Real.exp_pos _).le)
  have hpos_ell : 0 < ∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ell hint_ell]
    have hsupp : Function.support (fun u => Real.exp (ell p σ y' s u)) = univ :=
      eq_univ_of_forall fun u => (Real.exp_pos _).ne'
    rw [hsupp, univ_inter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    positivity
  exact ⟨hceqnc, h_eq_real, by rw [h_eq_real]; exact mul_pos (Real.exp_pos _) hpos_ell⟩

/-- Exact centered vs. non-centered `log Z` equality and exact restoration of
`evidenceLogConst (Fintype.card ι) p`. -/
theorem centered_eq_nonCentered_logZ {ι : Type*} [Fintype ι] [Nonempty ι]
    (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s) :
    let y' : ι → ℝ := fun j => y j - m₀
    Real.log (centeredFullEvidence p m₀ s σ y) = Real.log (nonCenteredFullEvidence p m₀ s σ y) ∧
    Real.log (centeredFullEvidence p m₀ s σ y) =
      Real.log (∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u)) +
        evidenceLogConst (Fintype.card ι) p := by
  intro y'
  obtain ⟨hceqnc, hreal, hpos⟩ := hierarchical_full_evidence_real_eq p m₀ s σ y hp hσ hs
  have hpos_ell : 0 < ∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u) := by
    rw [hreal] at hpos
    exact pos_of_mul_pos_right hpos (Real.exp_nonneg _)
  refine ⟨congrArg Real.log hceqnc, ?_⟩
  rw [hreal, Real.log_mul (Real.exp_pos _).ne' hpos_ell.ne', Real.log_exp, add_comm]

/-- Direct bridge to `CollapsedCore.hierarchical_squeeze_exact`'s `SqueezeRejection.targetMass`:
for any finite partition `⋃ k, Ico (a k) (b k) = Ico 0 (π / 2)`, the full hierarchical evidence
in `ℝ≥0∞` equals `exp(evidenceLogConst J p) * targetMass I (ell p σ (y - m₀) s) 1`. -/
theorem hierarchical_full_evidence_eq_targetMass {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s)
    (a b : κ → ℝ) (hc : (⋃ k, Ico (a k) (b k)) = Ico 0 (Real.pi / 2)) :
    let y' : ι → ℝ := fun j => y j - m₀
    ENNReal.ofReal (centeredFullEvidence p m₀ s σ y) =
      ENNReal.ofReal (Real.exp (evidenceLogConst (Fintype.card ι) p)) *
        targetMass (fun k => Ico (a k) (b k)) (ell p σ y' s) 1 := by
  intro y'
  obtain ⟨_, hreal, _⟩ := hierarchical_full_evidence_real_eq p m₀ s σ y hp hσ hs
  have hint_ell := integrableOn_exp_ell p σ y' hp hσ hs
  have hnn_ell : 0 ≤ᵐ[volume.restrict (Ioo 0 (Real.pi / 2))]
      (fun u => Real.exp (ell p σ y' s u)) :=
    ae_of_all _ fun u => (Real.exp_pos _).le
  rw [hreal, ENNReal.ofReal_mul (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_ell hnn_ell]
  congr 1
  unfold targetMass
  simp only [Pi.one_apply, one_mul, hc]
  exact setLIntegral_congr Ioo_ae_eq_Ico

/-! ## Part 2: Zero-Slack Certified Enclosure Theorems -/

/-- Zero-slack certified enclosure soundness in exact real arithmetic (`ℝ`) on any finite
measurable partition covering `(0, π / 2)` (up to null sets, covering both `Ioo 0 (π / 2)` and
`Ico 0 (π / 2)` partitions). Allows `L_k = 0` on the terminal bin as long as `0 < ∑ k, w_k * L_k`.
Floating-point evaluation of `w`, `L`, `U`, `log`, and `C` is outside the scope of this theorem;
however, `enclosure_sound` accepts any outward-rounded bin bounds `L` and `U` satisfying
`0 ≤ L_k ≤ f(u) ≤ U_k` given exact bin widths `w_k = (volume (I k)).toReal`. -/
theorem enclosure_sound {κ : Type*} [Fintype κ]
    (I : κ → Set ℝ) (L U : κ → ℝ) (f : ℝ → ℝ) (C : ℝ)
    (hm : ∀ k, MeasurableSet (I k))
    (hd : Pairwise (Function.onFun Disjoint I))
    (hc : (⋃ k, I k) =ᵐ[volume] Ioo 0 (Real.pi / 2))
    (hf_meas : Measurable f)
    (hL_nonneg : ∀ k, 0 ≤ L k)
    (hbounds : ∀ k, ∀ u ∈ I k, L k ≤ f u ∧ f u ≤ U k)
    (hpos : 0 < ∑ k, (volume (I k)).toReal * L k) :
    let w : κ → ℝ := fun k => (volume (I k)).toReal
    let Z : ℝ := ∫ u in Ioo 0 (Real.pi / 2), f u
    let Z_lb : ℝ := ∑ k, w k * L k
    let Z_ub : ℝ := ∑ k, w k * U k
    0 < Z_lb ∧ Z_lb ≤ Z ∧ Z ≤ Z_ub ∧
    Real.log Z_lb + C ≤ Real.log (Z * Real.exp C) ∧
    Real.log (Z * Real.exp C) ≤ Real.log Z_ub + C := by
  intro w Z Z_lb Z_ub
  have hvol_union : volume (⋃ k, I k) = volume (Ioo (0 : ℝ) (Real.pi / 2)) :=
    measure_congr hc
  have hvol_lt_top : ∀ k, volume (I k) < ∞ := fun k => by
    calc volume (I k) ≤ volume (⋃ j, I j) := measure_mono (subset_iUnion I k)
      _ = volume (Ioo (0 : ℝ) (Real.pi / 2)) := hvol_union
      _ < ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hvol_ne_top : ∀ k, volume (I k) ≠ ∞ := fun k => (hvol_lt_top k).ne
  have hint_k : ∀ k, IntegrableOn f (I k) := fun k => by
    refine IntegrableOn.of_bound (hvol_lt_top k) hf_meas.aestronglyMeasurable |U k| ?_
    filter_upwards [ae_restrict_mem (hm k)] with u hu
    have hlo : 0 ≤ f u := (hL_nonneg k).trans (hbounds k u hu).1
    rw [Real.norm_of_nonneg hlo]
    exact (hbounds k u hu).2.trans (le_abs_self (U k))
  have hZ_split : Z = ∑ k : κ, ∫ u in I k, f u := by
    have h1 : Z = ∫ u in ⋃ k, I k, f u := by
      unfold Z
      rw [setIntegral_congr_set hc.symm]
    have hU : (⋃ k : κ, I k) = ⋃ k ∈ (Finset.univ : Finset κ), I k := by simp
    rw [h1, hU]
    exact integral_biUnion_finset Finset.univ (fun k _ => hm k)
      (fun k _ j _ hkj => hd hkj) (fun k _ => hint_k k)
  have hbin_le : ∀ k, w k * L k ≤ ∫ u in I k, f u := fun k => by
    have hconst : IntegrableOn (fun _ : ℝ => L k) (I k) :=
      integrableOn_const (hs := hvol_ne_top k)
    have hmono := setIntegral_mono_on hconst (hint_k k) (hm k) (fun u hu => (hbounds k u hu).1)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, w] using hmono
  have hbin_ge : ∀ k, ∫ u in I k, f u ≤ w k * U k := fun k => by
    have hconst : IntegrableOn (fun _ : ℝ => U k) (I k) :=
      integrableOn_const (hs := hvol_ne_top k)
    have hmono := setIntegral_mono_on (hint_k k) hconst (hm k) (fun u hu => (hbounds k u hu).2)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, w] using hmono
  have hZ_lb : Z_lb ≤ Z := by
    rw [hZ_split]
    exact Finset.sum_le_sum fun k _ => hbin_le k
  have hZ_ub : Z ≤ Z_ub := by
    rw [hZ_split]
    exact Finset.sum_le_sum fun k _ => hbin_ge k
  have hZ_pos : 0 < Z := hpos.trans_le hZ_lb
  have hlogZ : Real.log (Z * Real.exp C) = Real.log Z + C := by
    rw [Real.log_mul hZ_pos.ne' (Real.exp_pos C).ne', Real.log_exp]
  refine ⟨hpos, hZ_lb, hZ_ub, ?_, ?_⟩
  · rw [hlogZ]
    linarith [Real.log_le_log hpos hZ_lb]
  · rw [hlogZ]
    linarith [Real.log_le_log hZ_pos hZ_ub]

/-- End-to-end exact real-arithmetic (`ℝ`) zero-slack certified `[log Z_lb, log Z_ub]` enclosure
for the full hierarchical model (both centered and non-centered) using `CollapsedCore.binLower`
and `CollapsedCore.binUpper` on any finite partition `⋃ k, Ico (a k) (b k) = Ico 0 (π / 2)`.
Floating-point evaluation of `w`, `L`, `U`, `log`, and `C` is outside the scope of this theorem
(see `enclosure_sound` for outward-rounded `L`/`U` given exact widths `w`). -/
theorem collapsedCore_enclosure_sound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (p m₀ s : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j) (hs : 0 < s)
    (a b : κ → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ Real.pi / 2)
    (hd : Pairwise (Function.onFun Disjoint (fun k => Ico (a k) (b k))))
    (hc : (⋃ k, Ico (a k) (b k)) = Ico 0 (Real.pi / 2))
    (hpos : 0 < ∑ k, (volume (Ico (a k) (b k))).toReal *
      binLower p σ (fun j => y j - m₀) s (a k) (b k)) :
    let y' : ι → ℝ := fun j => y j - m₀
    let w : κ → ℝ := fun k => (volume (Ico (a k) (b k))).toReal
    let L : κ → ℝ := fun k => binLower p σ y' s (a k) (b k)
    let U : κ → ℝ := fun k => Real.exp (binUpper p σ y' s (a k) (b k))
    let C : ℝ := evidenceLogConst (Fintype.card ι) p
    Real.log (∑ k, w k * L k) + C ≤ Real.log (centeredFullEvidence p m₀ s σ y) ∧
    Real.log (centeredFullEvidence p m₀ s σ y) ≤ Real.log (∑ k, w k * U k) + C ∧
    Real.log (centeredFullEvidence p m₀ s σ y) = Real.log (nonCenteredFullEvidence p m₀ s σ y) := by
  intro y' w L U C
  have hL_nonneg : ∀ k, 0 ≤ L k := fun k => by
    unfold L binLower
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hbounds : ∀ k, ∀ u ∈ Ico (a k) (b k),
      L k ≤ Real.exp (ell p σ y' s u) ∧ Real.exp (ell p σ y' s u) ≤ U k := by
    intro k u hu
    by_cases h : b k < Real.pi / 2
    · obtain ⟨hl, hr⟩ := finite_bin_bounds p σ y' hp hσ hs (ha k) h hu
      simp only [L, U, binLower, binUpper, ite_eq_left h]
      exact ⟨Real.exp_le_exp.mpr hl, Real.exp_le_exp.mpr hr⟩
    · have hlast : u ∈ Ico (a k) (Real.pi / 2) := ⟨hu.1, hu.2.trans_le (hb k)⟩
      obtain ⟨hl, hr⟩ := terminal_bin_bounds p σ y' hp hσ hs (ha k) hlast
      simp only [L, U, binLower, binUpper, ite_eq_right h]
      exact ⟨hl, Real.exp_le_exp.mpr hr⟩
  have hc_ae : (⋃ k, Ico (a k) (b k)) =ᵐ[volume] Ioo 0 (Real.pi / 2) := by
    rw [hc]
    exact Ioo_ae_eq_Ico.symm
  have hmeas : Measurable (fun u => Real.exp (ell p σ y' s u)) :=
    Real.continuous_exp.measurable.comp (measurable_ell_evidence p σ y' s)
  obtain ⟨_, _, _, hlog_lb, hlog_ub⟩ :=
    enclosure_sound (fun k => Ico (a k) (b k)) L U (fun u => Real.exp (ell p σ y' s u)) C
      (fun _ => measurableSet_Ico) hd hc_ae hmeas hL_nonneg hbounds hpos
  obtain ⟨hceqnc, hreal, _⟩ := hierarchical_full_evidence_real_eq p m₀ s σ y hp hσ hs
  have hmul : (∫ u in Ioo 0 (Real.pi / 2), Real.exp (ell p σ y' s u)) * Real.exp C =
      centeredFullEvidence p m₀ s σ y := by
    rw [hreal, mul_comm]
  rw [hmul] at hlog_lb hlog_ub
  exact ⟨hlog_lb, hlog_ub, congrArg Real.log hceqnc⟩

/-- Explicit certified enclosure gap bound via `Real.log x ≤ x - 1`:
`log Z_ub - log Z_lb ≤ (∑ k, w_k * (U_k - L_k)) / (∑ k, w_k * L_k)`. -/
theorem enclosure_width_bound {κ : Type*} [Fintype κ]
    (w L U : κ → ℝ) (C : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hLU : ∀ k, L k ≤ U k)
    (hpos : 0 < ∑ k, w k * L k) :
    (Real.log (∑ k, w k * U k) + C) - (Real.log (∑ k, w k * L k) + C) ≤
      (∑ k, w k * (U k - L k)) / (∑ k, w k * L k) := by
  let Z_lb := ∑ k, w k * L k
  let Z_ub := ∑ k, w k * U k
  have hle : Z_lb ≤ Z_ub :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hLU k) (hw k)
  have hpos_ub : 0 < Z_ub := hpos.trans_le hle
  have hsub : Z_ub - Z_lb = ∑ k, w k * (U k - L k) := by
    unfold Z_ub Z_lb
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  calc
    (Real.log Z_ub + C) - (Real.log Z_lb + C)
        = Real.log Z_ub - Real.log Z_lb := by ring
    _ = Real.log (Z_ub / Z_lb) := (Real.log_div hpos_ub.ne' hpos.ne').symm
    _ ≤ Z_ub / Z_lb - 1 := Real.log_le_sub_one_of_pos (div_pos hpos_ub hpos)
    _ = (Z_ub - Z_lb) / Z_lb := by rw [sub_div, div_self hpos.ne']
    _ = (∑ k, w k * (U k - L k)) / Z_lb := by rw [hsub]

/-- Non-strict (`≤`) monotonicity of `[log Z_lb, log Z_ub]` under bin refinement: splitting bin
`k₀` of width `w k₀ = b - a` at `c ∈ [a, b]` with tighter sub-bin bounds `L k₀ ≤ L₁, L₂` and
`U₁, U₂ ≤ U k₀` keeps `log Z_lb` non-decreasing, `log Z_ub` non-increasing, and ensures the
enclosure width does not widen (`≤`). -/
theorem enclosure_refinement_monotone {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w L U : κ → ℝ) (k₀ : κ) (a c b L₁ L₂ U₁ U₂ C : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw0 : w k₀ = b - a)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hLU : ∀ k, L k ≤ U k) (hLU₁ : L₁ ≤ U₁) (hLU₂ : L₂ ≤ U₂)
    (hL₁ : L k₀ ≤ L₁) (hL₂ : L k₀ ≤ L₂)
    (hU₁ : U₁ ≤ U k₀) (hU₂ : U₂ ≤ U k₀)
    (hpos : 0 < ∑ k, w k * L k) :
    let Z_lb := ∑ k, w k * L k
    let Z_ub := ∑ k, w k * U k
    let Z_lb' := (∑ k ∈ Finset.univ.erase k₀, w k * L k) + (c - a) * L₁ + (b - c) * L₂
    let Z_ub' := (∑ k ∈ Finset.univ.erase k₀, w k * U k) + (c - a) * U₁ + (b - c) * U₂
    Real.log Z_lb + C ≤ Real.log Z_lb' + C ∧
    Real.log Z_ub' + C ≤ Real.log Z_ub + C ∧
    (Real.log Z_ub' + C) - (Real.log Z_lb' + C) ≤
      (Real.log Z_ub + C) - (Real.log Z_lb + C) := by
  intro Z_lb Z_ub Z_lb' Z_ub'
  have hsum_L : Z_lb = (∑ k ∈ Finset.univ.erase k₀, w k * L k) + w k₀ * L k₀ := by
    unfold Z_lb
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ (fun k => w k * L k) (Finset.mem_univ k₀)).symm
  have hsum_U : Z_ub = (∑ k ∈ Finset.univ.erase k₀, w k * U k) + w k₀ * U k₀ := by
    unfold Z_ub
    rw [add_comm]
    exact (Finset.add_sum_erase Finset.univ (fun k => w k * U k) (Finset.mem_univ k₀)).symm
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hbc : 0 ≤ b - c := sub_nonneg.mpr hcb
  have hL_inc : Z_lb ≤ Z_lb' := by
    rw [hsum_L, hw0]
    dsimp only [Z_lb']
    have h1 : (c - a) * L k₀ ≤ (c - a) * L₁ := mul_le_mul_of_nonneg_left hL₁ hca
    have h2 : (b - c) * L k₀ ≤ (b - c) * L₂ := mul_le_mul_of_nonneg_left hL₂ hbc
    linarith
  have hU_dec : Z_ub' ≤ Z_ub := by
    rw [hsum_U, hw0]
    dsimp only [Z_ub']
    have h1 : (c - a) * U₁ ≤ (c - a) * U k₀ := mul_le_mul_of_nonneg_left hU₁ hca
    have h2 : (b - c) * U₂ ≤ (b - c) * U k₀ := mul_le_mul_of_nonneg_left hU₂ hbc
    linarith
  have hLU' : Z_lb' ≤ Z_ub' := by
    dsimp only [Z_lb', Z_ub']
    have hrest :
        ∑ k ∈ Finset.univ.erase k₀, w k * L k ≤ ∑ k ∈ Finset.univ.erase k₀, w k * U k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hLU k) (hw k)
    have h1 : (c - a) * L₁ ≤ (c - a) * U₁ := mul_le_mul_of_nonneg_left hLU₁ hca
    have h2 : (b - c) * L₂ ≤ (b - c) * U₂ := mul_le_mul_of_nonneg_left hLU₂ hbc
    linarith
  have hpos_ub' : 0 < Z_ub' := (hpos.trans_le hL_inc).trans_le hLU'
  have hlog_lb : Real.log Z_lb + C ≤ Real.log Z_lb' + C := by
    linarith [Real.log_le_log hpos hL_inc]
  have hlog_ub : Real.log Z_ub' + C ≤ Real.log Z_ub + C := by
    linarith [Real.log_le_log hpos_ub' hU_dec]
  exact ⟨hlog_lb, hlog_ub, by linarith⟩

private lemma variance_mono_evidence {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hb : b < Real.pi / 2) (hab : a ≤ b) :
    variance s a ≤ variance s b := by
  have hm : MonotoneOn Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    strictMonoOn_tan.monotoneOn
  have h0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by positivity⟩
  have h1 : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨h0.1.trans_le ha, hab.trans_lt hb⟩
  have h2 : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨h1.1.trans_le hab, hb⟩
  have hn := hm h0 h1 ha
  rw [Real.tan_zero] at hn
  exact pow_le_pow_left₀ (mul_nonneg hs.le hn)
    (mul_le_mul_of_nonneg_left (hm h1 h2 hab) hs.le) _

private lemma rising_le_limit {ι : Type*} [Fintype ι] (p : ℝ) (σ y : ι → ℝ)
    (hp : 0 < p) (hσ : ∀ j, 0 < σ j) {t : ℝ} (ht : 0 ≤ t) :
    rising p σ y t ≤ -(1 / 2) * Real.log p := by
  have hPge : p ≤ precision p σ t := by
    unfold precision
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun j _ => by have := hσ j; positivity
  have hres : 0 ≤ CollapsedCore.residual p σ y t := by
    unfold CollapsedCore.residual loss
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => by have := hσ j; positivity)
  unfold rising
  linarith [Real.log_le_log hp hPge]

/-- Splitting ANY `CollapsedCore` bin `[a, b]` (either finite `b < π / 2` or terminal `b = π / 2`)
at `c` with `0 ≤ a ≤ c < b ≤ π / 2` discharges all four bound-tightening hypotheses
(`L k₀ ≤ L₁`, `L k₀ ≤ L₂`, `U₁ ≤ U k₀`, `U₂ ≤ U k₀`) of `enclosure_refinement_monotone`, yielding
non-strict (`≤`) refinement monotonicity (the enclosure does not widen). -/
theorem collapsedCore_split_bounds_tighten {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (σ y : ι → ℝ) (hp : 0 < p) (hσ : ∀ j, 0 < σ j)
    {s a c b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c < b) (hb : b ≤ Real.pi / 2) :
    binLower p σ y s a b ≤ binLower p σ y s a c ∧
    binLower p σ y s a b ≤ binLower p σ y s c b ∧
    Real.exp (binUpper p σ y s a c) ≤ Real.exp (binUpper p σ y s a b) ∧
    Real.exp (binUpper p σ y s c b) ≤ Real.exp (binUpper p σ y s a b) := by
  obtain ⟨_, _, hr, hf⟩ := hierarchical_ell_monotone_split p σ y hp hσ
  have hc_lt : c < Real.pi / 2 := hcb.trans_le hb
  have hvn (x : ℝ) : variance s x ∈ Ici (0 : ℝ) := sq_nonneg (s * Real.tan x)
  have hvac : variance s a ≤ variance s c := variance_mono_evidence hs ha hc_lt hac
  by_cases hbfin : b < Real.pi / 2
  · have hvcb : variance s c ≤ variance s b :=
      variance_mono_evidence hs (ha.trans hac) hbfin hcb.le
    simp only [binLower, binUpper, ite_eq_left hbfin, ite_eq_left hc_lt]
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_,
      Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · linarith [hf.antitoneOn (hvn c) (hvn b) hvcb]
    · linarith [hr (hvn a) (hvn c) hvac]
    · linarith [hr (hvn c) (hvn b) hvcb]
    · linarith [hf.antitoneOn (hvn a) (hvn c) hvac]
  · simp only [binLower, binUpper, ite_eq_right hbfin, ite_eq_left hc_lt]
    refine ⟨(Real.exp_pos _).le, le_rfl, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · linarith [rising_le_limit p σ y hp hσ (hvn c)]
    · linarith [hf.antitoneOn (hvn a) (hvn c) hvac]

/-! ## Part 3: Concrete 2-School Non-Vacuity Witness -/

/-- Concrete 2-school (`J = 2`) heteroscedastic non-vacuity witness with `p = 1`, `m₀ = 0`,
`s = 1`, `σ = ![1, 2]`, `y = ![0, 1]`, and 2-bin partition `[0, π / 4)` ∪ `[π / 4, π / 2)`.
Establishes:
1. Strict positivity of the exact centered = non-centered full hierarchical evidence `Z_full`.
2. Strict positivity of the zero-slack quadrature lower bound `Z_lb` (with `L_term = 0`).
3. Exact zero-slack containment `log Z_lb + C ≤ log Z_full ≤ log Z_ub + C`.
4. Strictly positive, finitely certified enclosure width bounded by `enclosure_width_bound`. -/
theorem witness_two_school_enclosure :
    let σ : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![0, 1]
    let a : Fin 2 → ℝ := ![0, Real.pi / 4]
    let b : Fin 2 → ℝ := ![Real.pi / 4, Real.pi / 2]
    let w : Fin 2 → ℝ := fun k => (volume (Ico (a k) (b k))).toReal
    let L : Fin 2 → ℝ := fun k => binLower 1 σ y 1 (a k) (b k)
    let U : Fin 2 → ℝ := fun k => Real.exp (binUpper 1 σ y 1 (a k) (b k))
    let C : ℝ := evidenceLogConst 2 1
    let logZ_lb : ℝ := Real.log (∑ k, w k * L k) + C
    let logZ_ub : ℝ := Real.log (∑ k, w k * U k) + C
    0 < centeredFullEvidence 1 0 1 σ y ∧
    centeredFullEvidence 1 0 1 σ y = nonCenteredFullEvidence 1 0 1 σ y ∧
    0 < ∑ k, w k * L k ∧
    logZ_lb ≤ Real.log (centeredFullEvidence 1 0 1 σ y) ∧
    Real.log (centeredFullEvidence 1 0 1 σ y) ≤ logZ_ub ∧
    0 < logZ_ub - logZ_lb ∧
    logZ_ub - logZ_lb ≤ (∑ k, w k * (U k - L k)) / (∑ k, w k * L k) := by
  intro σ y a b w L U C logZ_lb logZ_ub
  have hσ : ∀ j : Fin 2, 0 < σ j := fun j => by fin_cases j <;> norm_num [σ]
  have ha : ∀ k : Fin 2, 0 ≤ a k := fun k => by
    fin_cases k
    · simp [a]
    · simp [a]; positivity
  have hb : ∀ k : Fin 2, b k ≤ Real.pi / 2 := fun k => by
    fin_cases k
    · simp [b]; linarith [Real.pi_pos]
    · simp [b]
  have hd : Pairwise (Function.onFun Disjoint (fun k => Ico (a k) (b k))) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h2.1 h1.2
    · exact Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.1 h2.2
    · exact absurd rfl hij
  have hc : (⋃ k : Fin 2, Ico (a k) (b k)) = Ico 0 (Real.pi / 2) := by
    ext u
    simp only [mem_iUnion, Fin.exists_fin_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨(by positivity : (0 : ℝ) ≤ Real.pi / 4).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hu : u < Real.pi / 4
      · exact Or.inl ⟨h1, hu⟩
      · exact Or.inr ⟨not_lt.mp hu, h2⟩
  have hw0 : w 0 = Real.pi / 4 := by
    simp [w, a, b, Real.volume_Ico, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
  have hw1 : w 1 = Real.pi / 4 := by
    have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp [w, a, b, Real.volume_Ico, hsub,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi / 4)]
  have hL0_pos : 0 < L 0 := by
    have hlt : b 0 < Real.pi / 2 := by simp [b]; linarith [Real.pi_pos]
    simp only [L, binLower, ite_eq_left hlt]
    exact Real.exp_pos _
  have hL1_eq : L 1 = 0 := by
    have hnot : ¬ b 1 < Real.pi / 2 := by simp [b]
    simp only [L, binLower, ite_eq_right hnot]
  have hU1_pos : 0 < U 1 := Real.exp_pos _
  have hpos_lb : 0 < ∑ k, w k * L k := by
    rw [Fin.sum_univ_two, hw0, hw1, hL1_eq, mul_zero, add_zero]
    exact mul_pos (by positivity) hL0_pos
  have hy_sub : (fun j : Fin 2 => y j - 0) = y := by funext j; ring
  have hpos_lb' : 0 < ∑ k, (volume (Ico (a k) (b k))).toReal *
      binLower 1 σ (fun j => y j - 0) 1 (a k) (b k) := by
    simpa only [hy_sub] using hpos_lb
  obtain ⟨hceqnc, _, hfull_pos⟩ :=
    hierarchical_full_evidence_real_eq 1 0 1 σ y zero_lt_one hσ zero_lt_one
  obtain ⟨hlog_lb, hlog_ub, _⟩ :=
    collapsedCore_enclosure_sound 1 0 1 σ y zero_lt_one hσ zero_lt_one a b ha hb hd hc hpos_lb'
  simp only [hy_sub, Fintype.card_fin] at hlog_lb hlog_ub
  have hw_nn : ∀ k : Fin 2, 0 ≤ w k := fun k => ENNReal.toReal_nonneg
  have hLU : ∀ k : Fin 2, L k ≤ U k := fun k => by
    fin_cases k
    · change L 0 ≤ U 0
      have hlt : b 0 < Real.pi / 2 := by simp [b]; linarith [Real.pi_pos]
      have h0mem : (0 : ℝ) ∈ Ico (a 0) (b 0) := by simp [a, b]; positivity
      obtain ⟨hl, hr⟩ := finite_bin_bounds 1 σ y zero_lt_one hσ zero_lt_one (ha 0) hlt h0mem
      simp only [L, U, binLower, binUpper, ite_eq_left hlt]
      exact Real.exp_le_exp.mpr (hl.trans hr)
    · change L 1 ≤ U 1
      rw [hL1_eq]
      exact hU1_pos.le
  have hwidth := enclosure_width_bound w L U C hw_nn hLU hpos_lb
  have hlt_sum : ∑ k, w k * L k < ∑ k, w k * U k := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1, hL1_eq, mul_zero, add_zero]
    have h0le : Real.pi / 4 * L 0 ≤ Real.pi / 4 * U 0 :=
      mul_le_mul_of_nonneg_left (hLU 0) (by positivity)
    have h1pos : 0 < Real.pi / 4 * U 1 := mul_pos (by positivity) hU1_pos
    linarith
  have hwidth_pos : 0 < logZ_ub - logZ_lb := by
    dsimp only [logZ_ub, logZ_lb]
    linarith [Real.log_lt_log hpos_lb hlt_sum]
  exact ⟨hfull_pos, hceqnc, hpos_lb, hlog_lb, hlog_ub, hwidth_pos, hwidth⟩

end Cascade.Transforms.CollapsedCoreEvidence
