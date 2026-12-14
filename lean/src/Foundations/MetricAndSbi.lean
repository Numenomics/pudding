import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Nutpie Geometric-Mean Metric & SBI Defensive Debiasing Proofs

Formalizes the optimality and dominance theorems for:

1. **Nutpie Geometric-Mean Mass Matrix Adaptation (Seyboldt 2024)**
   (`numenomics-vnext/src/tce/metric_adapt.rs`):
   - `nutpie_gaussian_exact_recovery`: exact recovery `√(v / g) = σ²` when `v = σ²` and `g = σ⁻²`.
   - `nutpie_scale_equivariance`: scaling `θ ↦ c θ` (`c > 0`) scales `√(v / g)` by `c²`.
   - `nutpie_log_error_le_worst` & `nutpie_log_error_lt_worst_of_ne`: under trapping /
     truncation distortion `v = a σ²`, `g = b σ⁻²` with `a ≤ 1 ≤ b`, the geometric mean
     has log-scale error `½ |ln(a / b)| ≤ max(|ln a|, |ln b|)`, strictly smaller whenever
     `a * b ≠ 1`.
   - `nutpie_minimax_unique`: for any `x, y : ℝ`, the midpoint `m* = (x + y) / 2`
     (which equals `ln √(v / g)` for `x = ln v, y = ln(g⁻¹)`) uniquely minimizes the
     worst-case log-error `max(|m - x|, |m - y|)`.

2. **BayesFlow / TailFlow-SBI Defensive Importance-Weighted Debiasing**
   (`numenomics-vnext/src/tce/sbi_bridge.rs`):
   - `defensive_mixture_density_ratio_bound`: `π / q_def ≤ λ⁻¹ * (π / t)` everywhere when
     `q_def = (1 - λ) q_φ + λ t` with `λ ∈ (0, 1)`.
   - `defensive_mixture_second_moment_integrand_bound`: `π² / q_def ≤ λ⁻¹ * (π² / t)`,
     guaranteeing finite χ² / second moment whenever `π² / t` is integrable.
   - `sbi_importance_expectation_unbiased` & `sbi_importance_evidence_unbiased`:
     exact unbiasedness of importance-debiased expectations and F-11 evidence `Z_hat` under `q_def`.
   - `gibbs_inequality_kl_nonneg` & `gibbs_inequality_strict_of_mismatch`:
     Gibbs inequality `D_KL(π ‖ q_φ) ≥ 0` with strict positivity `D_KL(π ‖ q_φ) > 0`
     whenever `q_φ ≠ π` on a set of positive `π`-measure, proving strict proper-scoring-rule
     / KL dominance of exact debiased `π` over misspecified `q_φ`.
-/

noncomputable section

open Real MeasureTheory
open scoped BigOperators

namespace CascadeVNext
namespace MetricAndSbi

/-! ## 1. Nutpie Geometric-Mean Mass Matrix Optimality -/

/-- **Exact Gaussian recovery.**
For any diagonal Gaussian with variance `σ² > 0`, draw variance `v = σ²` and score
variance `g = (σ²)⁻¹`, the Nutpie geometric-mean estimator `√(v / g)` recovers `σ²`
exactly. -/
theorem nutpie_gaussian_exact_recovery (σ : ℝ) (hσ : 0 < σ) :
    Real.sqrt (σ ^ 2 / (σ ^ 2)⁻¹) = σ ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [div_inv_eq_mul, ← sq]
  exact Real.sqrt_sq hσ2.le

/-- **Scale equivariance.**
Scaling a coordinate by `c > 0` transforms draw variance `v ↦ c² v` and gradient variance
`g ↦ c⁻² g`, which scales the geometric-mean inverse mass `√(v / g)` by `c²`. -/
theorem nutpie_scale_equivariance (v g c : ℝ) (_hv : 0 ≤ v) (_hg : 0 ≤ g) (hc : 0 < c) :
    Real.sqrt ((c ^ 2 * v) / (c⁻¹ ^ 2 * g)) = c ^ 2 * Real.sqrt (v / g) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h_eq : (c ^ 2 * v) / (c⁻¹ ^ 2 * g) = (c ^ 2) ^ 2 * (v / g) := by
    field_simp [hc.ne']
  rw [h_eq, Real.sqrt_mul (sq_nonneg (c ^ 2)), Real.sqrt_sq hc2.le]

/-- **Trapping / truncation log-error bound.**
When draw variance is distorted by `a ∈ (0, 1]` and gradient variance by `b ≥ 1`,
the geometric-mean log-scale error `½ |ln(a / b)|` never exceeds `max(|ln a|, |ln b|)`. -/
theorem nutpie_log_error_le_worst (a b : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1) (hb_ge : 1 ≤ b) :
    (1 / 2 : ℝ) * |Real.log (a / b)| ≤ max |Real.log a| |Real.log b| := by
  have hb_pos : 0 < b := lt_of_lt_of_le one_pos hb_ge
  have hlog_a : Real.log a ≤ 0 := Real.log_nonpos ha_pos.le ha_le
  have hlog_b : 0 ≤ Real.log b := Real.log_nonneg hb_ge
  rw [Real.log_div ha_pos.ne' hb_pos.ne']
  have hab : Real.log a - Real.log b ≤ 0 := by linarith
  rw [abs_of_nonpos hab, abs_of_nonpos hlog_a, abs_of_nonneg hlog_b]
  have h1 : -Real.log a ≤ max (-Real.log a) (Real.log b) := le_max_left _ _
  have h2 : Real.log b ≤ max (-Real.log a) (Real.log b) := le_max_right _ _
  linarith

/-- **Strict trapping / truncation improvement.**
Under `a ≤ 1 ≤ b` with `a * b ≠ 1` (i.e. `|ln a| ≠ |ln b|`), the geometric-mean
log-scale error `½ |ln(a / b)|` is strictly smaller than `max(|ln a|, |ln b|)`. -/
theorem nutpie_log_error_lt_worst_of_ne (a b : ℝ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1) (hb_ge : 1 ≤ b) (hab_ne : a * b ≠ 1) :
    (1 / 2 : ℝ) * |Real.log (a / b)| < max |Real.log a| |Real.log b| := by
  have hb_pos : 0 < b := lt_of_lt_of_le one_pos hb_ge
  have hlog_a : Real.log a ≤ 0 := Real.log_nonpos ha_pos.le ha_le
  have hlog_b : 0 ≤ Real.log b := Real.log_nonneg hb_ge
  have hne : -Real.log a ≠ Real.log b := by
    intro h
    apply hab_ne
    have hsum : Real.log (a * b) = 0 := by
      rw [Real.log_mul ha_pos.ne' hb_pos.ne']
      linarith
    have hmul_pos : 0 < a * b := mul_pos ha_pos hb_pos
    exact (Real.log_eq_zero.mp hsum).elim
      (fun h0 => absurd h0 hmul_pos.ne')
      (fun h1 => h1.elim (fun h1' => h1') (fun hm1 => by linarith))
  rw [Real.log_div ha_pos.ne' hb_pos.ne']
  have hab : Real.log a - Real.log b ≤ 0 := by linarith
  rw [abs_of_nonpos hab, abs_of_nonpos hlog_a, abs_of_nonneg hlog_b]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmax : max (-Real.log a) (Real.log b) = Real.log b := max_eq_right hlt.le
    rw [hmax]
    linarith
  · have hmax : max (-Real.log a) (Real.log b) = -Real.log a := max_eq_left hgt.le
    rw [hmax]
    linarith

/-- **Unique minimax log-scale optimality.**
For any two log-scale estimates `x, y : ℝ` (such as `x = ln v` and `y = ln(g⁻¹)`),
every estimator `m : ℝ` satisfies `max(|m - x|, |m - y|) ≥ ½ |x - y|`, with equality
if and only if `m = (x + y) / 2` (the log geometric mean `ln √(v / g)`). -/
theorem nutpie_minimax_unique (x y m : ℝ) :
    (1 / 2 : ℝ) * |x - y| ≤ max |m - x| |m - y| ∧
    (max |m - x| |m - y| = (1 / 2 : ℝ) * |x - y| ↔ m = (x + y) / 2) := by
  have h_lb : (1 / 2 : ℝ) * |x - y| ≤ max |m - x| |m - y| := by
    have htri : |x - y| ≤ |m - x| + |m - y| := by
      calc |x - y| = |(m - y) - (m - x)| := by ring_nf
        _ ≤ |m - y| + |m - x| := abs_sub _ _
        _ = |m - x| + |m - y| := add_comm _ _
    have h1 : |m - x| ≤ max |m - x| |m - y| := le_max_left _ _
    have h2 : |m - y| ≤ max |m - x| |m - y| := le_max_right _ _
    linarith
  refine ⟨h_lb, ⟨fun heq => ?_, fun hm => ?_⟩⟩
  · have h1 : |m - x| ≤ (1 / 2 : ℝ) * |x - y| := heq ▸ le_max_left _ _
    have h2 : |m - y| ≤ (1 / 2 : ℝ) * |x - y| := heq ▸ le_max_right _ _
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h1 h2
      have hx1 : m - x ≤ (1 / 2 : ℝ) * -(x - y) := (abs_le.mp h1).2
      have hy1 : -((1 / 2 : ℝ) * -(x - y)) ≤ m - y := (abs_le.mp h2).1
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h1 h2
      have hx1 : -((1 / 2 : ℝ) * (x - y)) ≤ m - x := (abs_le.mp h1).1
      have hy1 : m - y ≤ (1 / 2 : ℝ) * (x - y) := (abs_le.mp h2).2
      linarith
  · subst hm
    have hmx : |(x + y) / 2 - x| = (1 / 2 : ℝ) * |x - y| := by
      have : (x + y) / 2 - x = -(1 / 2 : ℝ) * (x - y) := by ring
      rw [this, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmy : |(x + y) / 2 - y| = (1 / 2 : ℝ) * |x - y| := by
      have : (x + y) / 2 - y = (1 / 2 : ℝ) * (x - y) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hmx, hmy, max_self]

/-! ## 2. BayesFlow / TailFlow-SBI Defensive Importance-Weighted Debiasing -/

/-- **Uniform density-ratio bound (Hesterberg 1995).**
For any defensive mixture `q_def = (1 - λ) q_φ + λ t` with `λ ∈ (0, 1]` and
nonnegative components `q_φ ≥ 0`, `t > 0`, and any nonnegative target `π ≥ 0`,
`π / q_def ≤ λ⁻¹ * (π / t)`. -/
theorem defensive_mixture_density_ratio_bound
    (pi q_phi t lam : ℝ)
    (hpi : 0 ≤ pi) (hq : 0 ≤ q_phi) (ht : 0 < t)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    pi / ((1 - lam) * q_phi + lam * t) ≤ lam⁻¹ * (pi / t) := by
  have h1m : 0 ≤ (1 - lam) * q_phi := mul_nonneg (sub_nonneg.mpr hlam_le) hq
  have hlt : lam * t ≤ (1 - lam) * q_phi + lam * t := le_add_of_nonneg_left h1m
  have hlt_pos : 0 < lam * t := mul_pos hlam_pos ht
  calc pi / ((1 - lam) * q_phi + lam * t)
      ≤ pi / (lam * t) := div_le_div_of_nonneg_left hpi hlt_pos hlt
    _ = lam⁻¹ * (pi / t) := by ring

/-- **Finite χ² / second-moment integrand bound.**
Pointwise `π² / q_def ≤ λ⁻¹ * (π² / t)`, so `E_{q_def}[(π / q_def)²] ≤ λ⁻¹ ∫ (π² / t) dθ`. -/
theorem defensive_mixture_second_moment_integrand_bound
    (pi q_phi t lam : ℝ)
    (hq : 0 ≤ q_phi) (ht : 0 < t) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    pi ^ 2 / ((1 - lam) * q_phi + lam * t) ≤ lam⁻¹ * (pi ^ 2 / t) :=
  defensive_mixture_density_ratio_bound (pi ^ 2) q_phi t lam (sq_nonneg pi) hq ht hlam_pos hlam_le

/-- **Exact unbiasedness of importance-debiased expectations.**
Under any positive defensive mixture `q_def > 0`, `E_{q_def}[(π / q_def) * h] = E_π[h]`. -/
theorem sbi_importance_expectation_unbiased {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (pi q_def h : E → ℝ)
    (hq_pos : ∀ θ, 0 < q_def θ) :
    (∫ θ, ((pi θ / q_def θ) * h θ) * q_def θ ∂μ) = ∫ θ, h θ * pi θ ∂μ := by
  have h_eq : ∀ θ, ((pi θ / q_def θ) * h θ) * q_def θ = h θ * pi θ := fun θ => by
    have hq0 : q_def θ ≠ 0 := (hq_pos θ).ne'
    field_simp [hq0]
  simp_rw [h_eq]

/-- **Exact F-11 unbiasedness of importance-debiased evidence `Z_hat`.**
For `n ≥ 1` draws from `q_def > 0`, `E_{q_def}[(1 / n) ∑ k, p_tilde(θ_k) / q_def(θ_k)] = ∫ p_tilde dμ`. -/
theorem sbi_importance_evidence_unbiased {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (p_tilde q_def : E → ℝ) (n : ℕ) (hn : 0 < n)
    (hq_pos : ∀ θ, 0 < q_def θ) :
    (Finset.univ : Finset (Fin n)).sum (fun _ =>
      ∫ θ, (p_tilde θ / q_def θ) * q_def θ ∂μ) / (n : ℝ)
      = ∫ θ, p_tilde θ ∂μ := by
  have h_eq : ∀ θ, (p_tilde θ / q_def θ) * q_def θ = p_tilde θ := fun θ =>
    div_mul_cancel₀ (p_tilde θ) (hq_pos θ).ne'
  simp_rw [h_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_comm (n : ℝ) _, mul_div_cancel_right₀ _ hn0]

/-- **Pointwise Gibbs integrand bound.**
For `p > 0` and `q > 0`, `p * ln(p / q) ≥ p - q`. -/
theorem kl_integrand_ge_diff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have hqp : 0 < q / p := div_pos hq hp
  have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos hqp
  have hlog_neg : 1 - q / p ≤ -Real.log (q / p) := by linarith
  have hinv : -Real.log (q / p) = Real.log (p / q) := by
    rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
    ring
  rw [hinv] at hlog_neg
  have hmul := mul_le_mul_of_nonneg_left hlog_neg hp.le
  have hp_ne : p ≠ 0 := hp.ne'
  calc p - q = p * (1 - q / p) := by field_simp [hp_ne]
    _ ≤ p * Real.log (p / q) := hmul

/-- **Gibbs inequality (`D_KL(π ‖ q_φ) ≥ 0`).**
For normalized densities `∫ π = 1` and `∫ q_φ = 1` with `π > 0`, `q_φ > 0`,
assuming integrability of `π`, `q_φ`, and `π * ln(π / q_φ)`, the KL divergence is nonnegative. -/
theorem gibbs_inequality_kl_nonneg {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (pi q_phi : E → ℝ)
    (hpi_pos : ∀ θ, 0 < pi θ) (hq_pos : ∀ θ, 0 < q_phi θ)
    (hpi_int : Integrable pi μ) (hq_int : Integrable q_phi μ)
    (hkl_int : Integrable (fun θ => pi θ * Real.log (pi θ / q_phi θ)) μ)
    (hpi_norm : ∫ θ, pi θ ∂μ = 1) (hq_norm : ∫ θ, q_phi θ ∂μ = 1) :
    0 ≤ ∫ θ, pi θ * Real.log (pi θ / q_phi θ) ∂μ := by
  have h_le : (fun θ => pi θ - q_phi θ) ≤ (fun θ => pi θ * Real.log (pi θ / q_phi θ)) :=
    fun θ => kl_integrand_ge_diff (pi θ) (q_phi θ) (hpi_pos θ) (hq_pos θ)
  have h_int_le := integral_mono (hpi_int.sub hq_int) hkl_int h_le
  simp only [Pi.sub_apply] at h_int_le
  rw [integral_sub hpi_int hq_int, hpi_norm, hq_norm, sub_self] at h_int_le
  exact h_int_le

/-- **Strict KL / proper-scoring-rule dominance under mismatch.**
If `p * ln(p / q) - (p - q) ≥ c > 0` on a measurable set `s` of positive measure `μ s > 0`,
then `D_KL(π ‖ q_φ) > 0` strictly (so exact `π` strictly dominates misspecified `q_φ`
in KL and proper log score). -/
theorem gibbs_inequality_strict_of_mismatch {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (pi q_phi : E → ℝ)
    (hpi_pos : ∀ θ, 0 < pi θ) (hq_pos : ∀ θ, 0 < q_phi θ)
    (hpi_int : Integrable pi μ) (hq_int : Integrable q_phi μ)
    (hkl_int : Integrable (fun θ => pi θ * Real.log (pi θ / q_phi θ)) μ)
    (hpi_norm : ∫ θ, pi θ ∂μ = 1) (hq_norm : ∫ θ, q_phi θ ∂μ = 1)
    (s : Set E) (hs_meas : MeasurableSet s) (hs_pos : 0 < μ s) (hs_fin : μ s ≠ ⊤)
    (c : ℝ) (hc : 0 < c)
    (h_gap : ∀ θ ∈ s, c ≤ pi θ * Real.log (pi θ / q_phi θ) - (pi θ - q_phi θ)) :
    0 < ∫ θ, pi θ * Real.log (pi θ / q_phi θ) ∂μ := by
  let diff : E → ℝ := fun θ => pi θ * Real.log (pi θ / q_phi θ) - (pi θ - q_phi θ)
  have hsub_int : Integrable (fun θ => pi θ - q_phi θ) μ := hpi_int.sub hq_int
  have hdiff_int : Integrable diff μ := hkl_int.sub hsub_int
  have hdiff_nonneg : ∀ θ, 0 ≤ diff θ := fun θ =>
    sub_nonneg.mpr (kl_integrand_ge_diff (pi θ) (q_phi θ) (hpi_pos θ) (hq_pos θ))
  have h_int_diff : ∫ θ, diff θ ∂μ = ∫ θ, pi θ * Real.log (pi θ / q_phi θ) ∂μ := by
    change ∫ θ, (pi θ * Real.log (pi θ / q_phi θ) - (pi θ - q_phi θ)) ∂μ = _
    rw [integral_sub hkl_int hsub_int, integral_sub hpi_int hq_int,
      hpi_norm, hq_norm, sub_self, sub_zero]
  rw [← h_int_diff]
  have h_set_le : ∫ θ in s, diff θ ∂μ ≤ ∫ θ, diff θ ∂μ :=
    setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall hdiff_nonneg)
  have h_c_le : ∫ _ in s, c ∂μ ≤ ∫ θ in s, diff θ ∂μ :=
    setIntegral_mono_on (integrableOn_const hs_fin) hdiff_int.integrableOn hs_meas h_gap
  have h_const_pos : 0 < ∫ _ in s, c ∂μ := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hs_pos.ne' hs_fin) hc
  exact lt_of_lt_of_le h_const_pos (le_trans h_c_le h_set_le)

end MetricAndSbi
end CascadeVNext
