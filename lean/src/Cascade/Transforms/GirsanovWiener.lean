import Cascade.Specs.EnginePhase1Spec

/-!
# Girsanov drift collapse (`numenomics-ir/src/wiener.rs`)

Proves the frozen `CascadeVNext.Spec` statements for the exact additive-drift Gaussian
elimination: the drift-quadratic decomposition of each trial, sufficiency of the series
cache, the square completion against the prior `N(0, τ₁²)` and the optional regression
link, the marginal integral identity, and the conditional restoration law.
-/

noncomputable section

namespace CascadeVNext.GirsanovWiener

open CascadeVNext CascadeVNext.Wiener Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ## Scalar Gaussian facts -/

private lemma exp_halfLn2Pi : Real.exp halfLn2Pi = Real.sqrt (2 * π) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [halfLn2Pi, ← Real.log_sqrt h2.le, Real.exp_log (Real.sqrt_pos.mpr h2)]

/-- The normalised Gaussian kernel in precision form is Mathlib's Gaussian pdf with
variance `1 / q`. -/
private lemma exp_precision_form (mu q u : ℝ) (hq : 0 < q) :
    Real.exp (-halfLn2Pi + 0.5 * Real.log q - 0.5 * q * (u - mu) ^ 2)
      = gaussianPDFReal mu (Real.toNNReal (1 / q)) u := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hv : (0 : ℝ) ≤ 1 / q := by positivity
  have hs : (0 : ℝ) < 2 * π * (1 / q) := by positivity
  have hnorm : (Real.sqrt (2 * π * (1 / q)))⁻¹ = Real.exp (-halfLn2Pi + 0.5 * Real.log q) := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hs), ← Real.exp_neg, Real.log_sqrt hs.le,
      Real.log_mul h2.ne' (by positivity), one_div, Real.log_inv, halfLn2Pi]
    congr 1
    ring
  rw [gaussianPDFReal, Real.coe_toNNReal _ hv, hnorm, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Completing the square of `k + h u - q u² / 2`. -/
private lemma complete_square (k h q u : ℝ) (hq : q ≠ 0) :
    k + h * u - q * u ^ 2 / 2 = k + 0.5 * h * h / q - 0.5 * q * (u - h / q) ^ 2 := by
  field_simp
  ring

theorem normalLpdf_eq_log_gaussianPDF : Spec.normalLpdf_eq_log_gaussianPDF := by
  intro x mu sigma hs
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hs2 : (0 : ℝ) ≤ sigma ^ 2 := by positivity
  have hprod : (0 : ℝ) < 2 * π * sigma ^ 2 := by positivity
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs2,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hprod).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt hprod.le, Real.log_exp, Real.log_mul h2.ne' (by positivity),
    Real.log_pow, normalLpdf, halfLn2Pi]
  field_simp
  ring

/-! ## Drift-quadratic decomposition and the series cache -/

theorem drift_quadratic_exact : Spec.drift_quadratic_exact := by
  intro logG t a w v bd
  cases bd with
  | upper =>
      simp only [lpdfBoundary, upperLpdfDecisionTime, driftQuadratic]
      ring
  | lower =>
      simp only [lpdfBoundary, upperLpdfDecisionTime, driftQuadratic, sub_sub_cancel]
      ring

private lemma foldl_logLik (logG : ℝ → ℝ → ℝ) (a ndt w v : ℝ) (trials : List Trial)
    (acc : Cache) :
    (trials.foldl
        (fun c tr =>
          let q := driftQuadratic logG (tr.rt - ndt) a w tr.boundary
          (⟨c.logC + q.1, c.b + q.2.1, c.tSum + q.2.2⟩ : Cache))
        acc).logLik v
      = acc.logLik v
        + (trials.map fun tr => lpdfBoundary logG (tr.rt - ndt) a w v tr.boundary).sum := by
  induction trials generalizing acc with
  | nil => simp
  | cons tr rest ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons,
        drift_quadratic_exact logG (tr.rt - ndt) a w v tr.boundary]
      simp only [Cache.logLik]
      ring

theorem cache_sufficient : Spec.cache_sufficient := by
  intro logG trials a ndt w v
  have h := foldl_logLik logG a ndt w v trials ⟨0, 0, 0⟩
  simp only [Cache.logLik] at h
  simp only [Cache.new, Cache.logLik]
  rw [h]
  ring

/-! ## Square completion -/

/-- The joint log-density is `k₀ + h u - q u² / 2` with the `(q, h)` of the collapse, and
the reported marginal is `k₀ + h² / (2q) + ½ ln 2π - ½ ln q`. -/
private lemma joint_quadratic (c : Cache) (p : DriftPrior) (link : Option GaussianLink)
    (hv : Valid c p link) :
    0 < (collapse c p link).q ∧
      ∃ k0 : ℝ,
        (collapse c p link).logMarginal
            = k0 + 0.5 * (collapse c p link).h * (collapse c p link).h / (collapse c p link).q
              + halfLn2Pi - 0.5 * Real.log (collapse c p link).q
          ∧ ∀ u : ℝ, jointLog c p link u
              = k0 + (collapse c p link).h * u - (collapse c p link).q * u ^ 2 / 2 := by
  obtain ⟨hT, htau, hsig⟩ := hv
  have htau' : p.tau1 ≠ 0 := htau.ne'
  have hq0 : 0 < c.tSum + 1 / (p.tau1 * p.tau1) := by positivity
  cases link with
  | none =>
      refine ⟨hq0, c.logC + p.alpha1 * c.b - 0.5 * p.alpha1 * p.alpha1 * c.tSum
        - Real.log p.tau1 - halfLn2Pi, rfl, fun u => ?_⟩
      simp only [jointLog, Cache.logLik, normalLpdf, linkLog, collapse]
      field_simp
      ring
  | some l =>
      have hs : 0 < l.sigma := hsig l rfl
      have hs' : l.sigma ≠ 0 := hs.ne'
      have hq : 0 < c.tSum + 1 / (p.tau1 * p.tau1) + l.beta1 * l.beta1 / (l.sigma * l.sigma) :=
        add_pos_of_pos_of_nonneg hq0 (div_nonneg (mul_self_nonneg _) (by positivity))
      refine ⟨hq, c.logC + p.alpha1 * c.b - 0.5 * p.alpha1 * p.alpha1 * c.tSum
        - Real.log p.tau1 - halfLn2Pi
        + (-0.5 * (l.y - l.m) * (l.y - l.m) / (l.sigma * l.sigma) - Real.log l.sigma
          - halfLn2Pi), rfl, fun u => ?_⟩
      simp only [jointLog, Cache.logLik, normalLpdf, linkLog, collapse]
      field_simp
      ring

theorem girsanov_square_completion : Spec.girsanov_square_completion := by
  intro c p link hv
  obtain ⟨hq, k0, hk0, hjoint⟩ := joint_quadratic c p link hv
  refine ⟨hq, fun u => ?_⟩
  rw [hjoint u, hk0, complete_square _ _ _ _ hq.ne']
  ring

theorem girsanov_restoration_density : Spec.girsanov_restoration_density := by
  intro c p link hv u
  obtain ⟨hq, hsq⟩ := girsanov_square_completion c p link hv
  rw [hsq u, Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    exp_precision_form _ _ _ hq]

theorem girsanov_marginal : Spec.girsanov_marginal := by
  intro c p link hv
  obtain ⟨hq, -⟩ := girsanov_square_completion c p link hv
  have hne : Real.toNNReal (1 / (collapse c p link).q) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  have hfun : (fun u => Real.exp (jointLog c p link u))
      = fun u => Real.exp (collapse c p link).logMarginal
          * gaussianPDFReal ((collapse c p link).h / (collapse c p link).q)
              (Real.toNNReal (1 / (collapse c p link).q)) u := by
    funext u
    rw [← girsanov_restoration_density c p link hv u,
      mul_div_cancel₀ _ (Real.exp_pos _).ne']
  rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one _ hne, mul_one]

theorem girsanov_marginal_gaussian_form : Spec.girsanov_marginal_gaussian_form := by
  intro c p l hv
  have htau : 0 < p.tau1 := hv.2.1
  have hs : 0 < l.sigma := hv.2.2 l rfl
  rw [← girsanov_marginal c p (some l) hv]
  congr 1
  funext u
  have h1 : gaussianPDFReal 0 (Real.toNNReal (p.tau1 ^ 2)) u
      = Real.exp (normalLpdf u 0 p.tau1) := by
    rw [normalLpdf_eq_log_gaussianPDF u 0 p.tau1 htau, Real.exp_log]
    exact gaussianPDFReal_pos _ _ _ (by
      rw [Ne, Real.toNNReal_eq_zero, not_le]
      positivity)
  have h2 : gaussianPDFReal (l.m + l.beta1 * u) (Real.toNNReal (l.sigma ^ 2)) l.y
      = Real.exp (normalLpdf l.y (l.m + l.beta1 * u) l.sigma) := by
    rw [normalLpdf_eq_log_gaussianPDF l.y (l.m + l.beta1 * u) l.sigma hs, Real.exp_log]
    exact gaussianPDFReal_pos _ _ _ (by
      rw [Ne, Real.toNNReal_eq_zero, not_le]
      positivity)
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
  rfl

theorem girsanov_restore_map : Spec.girsanov_restore_map := by
  intro c p link hv
  obtain ⟨hq, -⟩ := girsanov_square_completion c p link hv
  have hcomp : (collapse c p link).restore
      = (fun z => (collapse c p link).h / (collapse c p link).q + z)
        ∘ fun z => z / Real.sqrt (collapse c p link).q := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_div_const,
    gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]
    simp [Real.sq_sqrt hq.le]

end CascadeVNext.GirsanovWiener
