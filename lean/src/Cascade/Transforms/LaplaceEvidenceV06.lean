import Cascade.Transforms.MultiParentFunnelAndBasinV06
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cascade v0.6 — Arbitrary-SPD Gaussian Laplace Identity & Non-Lower-Bound Counterexample

Companion module to `Cascade.Transforms.MultiParentFunnelAndBasinV06` proving:
1. Exact arbitrary-SPD Gaussian Laplace identity (`gaussian_laplace_eq_log_Z` and
   `gaussian_laplace_eq_log_Z_of_mul_eq_one`),
2. Isotropic bridge (`gaussianModeLogDensity_isotropic`) connecting to `expectedLogDensity`,
3. Measure-theoretic counterexample (`laplace_not_lower_bound_counterexample`) showing that for
   `ℓ(x) = -x²/2 - x⁴`, the Laplace approximation strictly overestimates `log Z`.
-/

namespace Cascade.Transforms.LaplaceEvidenceV06

noncomputable section

open Cascade.Transforms.MultiParentFunnelAndBasinV06

/-- Log-density of an unnormalized `d`-dimensional Gaussian with normalizing constant `Z`
(`logZ = log Z`) and covariance matrix `S` evaluated at its mode `μ`:
`ℓ(μ) = log Z - (d / 2) * log(2π) - (1 / 2) * log det S`. -/
def gaussianModeLogDensity {d : ℕ} (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  logZ - ((d : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log S.det

/-- Log Laplace approximation given mode log-density `ellMu` and negative Hessian (precision)
matrix `H` at the mode: `ℓ(μ) + (d / 2) * log(2π) - (1 / 2) * log det H`.
This equals `log Z` identically for an exact Gaussian with `H = S⁻¹`, but for a general
non-Gaussian density it is an approximation and need NOT be a lower bound on `log Z`
(unlike a variational ELBO `E_q[ℓ] + H(q)`). -/
def laplaceLogEvidence {d : ℕ} (ellMu : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ellMu + ((d : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det

/-- Exact arbitrary-SPD Gaussian Laplace identity: for any `S : Matrix (Fin d) (Fin d) ℝ` with
`0 < S.det` and precision `H = S⁻¹`,
`ℓ(μ) + (d / 2) * log(2π) - (1 / 2) * log det(S⁻¹) = log Z`. -/
theorem gaussian_laplace_eq_log_Z {d : ℕ}
    (logZ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (hdet : 0 < S.det) :
    laplaceLogEvidence (gaussianModeLogDensity logZ S) S⁻¹ = logZ := by
  unfold laplaceLogEvidence gaussianModeLogDensity
  have hinv : S⁻¹.det = S.det⁻¹ := by
    have _ : S.det ≠ 0 := hdet.ne'
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hinv, Real.log_inv]
  ring

/-- Equivalent form parameterized by any pair `(S, H)` with `H * S = 1` and `0 < S.det`:
`det H = (det S)⁻¹` and `laplaceLogEvidence (gaussianModeLogDensity logZ S) H = logZ`. -/
theorem gaussian_laplace_eq_log_Z_of_mul_eq_one {d : ℕ}
    (logZ : ℝ) (S H : Matrix (Fin d) (Fin d) ℝ)
    (hdet : 0 < S.det) (hmul : H * S = 1) :
    laplaceLogEvidence (gaussianModeLogDensity logZ S) H = logZ := by
  have hH_eq : H = S⁻¹ := by
    have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet.ne'
    calc
      H = H * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv S hunit, Matrix.mul_one]
      _ = (H * S) * S⁻¹ := by rw [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [hmul, Matrix.one_mul]
  rw [hH_eq]
  exact gaussian_laplace_eq_log_Z logZ S hdet

/-- Isotropic specialization linking `gaussian_laplace_eq_log_Z` to `entropyAdjustedElbo`:
for `S = σ² • 1` with `0 < σ`, `gaussianModeLogDensity (Real.log Z) S` equals
`expectedLogDensity Z σ d + d / 2` (since the expected log-density subtracts the average
quadratic term `d / 2`), and its precision inverse is `(σ ^ 2)⁻¹ • 1`. -/
theorem gaussianModeLogDensity_isotropic {d : ℕ} (Z σ : ℝ) (hσ : 0 < σ) :
    gaussianModeLogDensity (Real.log Z) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      expectedLogDensity Z σ d + (d : ℝ) / 2 := by
  unfold gaussianModeLogDensity expectedLogDensity
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpow : (σ ^ 2) ^ d = σ ^ (2 * d) := by rw [← pow_mul]
  have _ : 0 < σ := hσ
  rw [hpow, Real.log_pow]
  push_cast
  ring

/-- Concrete counterexample showing the general Laplace approximation is NOT always a lower
bound on `log Z`: for `ℓ(x) = -x²/2 - x⁴` on `ℝ`, `x̂ = 0` is the unique strict global maximum
with `ℓ(0) = 0`, `ℓ'(0) = 0`, `ℓ''(0) = -1` (precision `H = 1`), yet `Z = ∫ x, exp(ℓ(x)) < √(2π)`
and therefore `log Z < (1 / 2) * log(2π) = laplaceLogEvidence (ℓ 0) 1`. -/
theorem laplace_not_lower_bound_counterexample :
    let ℓ : ℝ → ℝ := fun x => -(x ^ 2) / 2 - x ^ 4
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : ℝ := ∫ x : ℝ, Real.exp (ℓ x)
    ℓ 0 = 0 ∧
      HasDerivAt ℓ 0 0 ∧
      HasDerivAt (deriv ℓ) (-1) 0 ∧
      (∀ x : ℝ, x ≠ 0 → ℓ x < ℓ 0) ∧
      MeasureTheory.Integrable (fun x : ℝ => Real.exp (ℓ x)) ∧
      0 < Z ∧
      Z < Real.sqrt (2 * Real.pi) ∧
      laplaceLogEvidence (ℓ 0) H = (1 / 2 : ℝ) * Real.log (2 * Real.pi) ∧
      Real.log Z < laplaceLogEvidence (ℓ 0) H := by
  dsimp only
  have hℓ0 : -((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4 = 0 := by norm_num
  have hderiv_eq : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) (-x - 4 * x ^ 3) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-(2 * x ^ 1) / 2) x :=
      ((hasDerivAt_pow 2 x).neg).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := hasDerivAt_pow 4 x
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hd0 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) 0 0 := by
    simpa using hderiv_eq 0
  have hd_fun : deriv (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4) = fun x => -x - 4 * x ^ 3 :=
    funext fun x => (hderiv_eq x).deriv
  have hd2_0 : HasDerivAt (deriv (fun t : ℝ => -(t ^ 2) / 2 - t ^ 4)) (-1) 0 := by
    rw [hd_fun]
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id 0).neg
    have h2 : HasDerivAt (fun x : ℝ => 4 * x ^ 3) (4 * (3 * (0 : ℝ) ^ 2)) 0 :=
      (hasDerivAt_pow 3 0).const_mul 4
    simpa using h1.fun_sub h2
  have hstrict_max : ∀ x : ℝ, x ≠ 0 → -(x ^ 2) / 2 - x ^ 4 < -((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4 := by
    intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hx4 : 0 ≤ x ^ 4 := by positivity
    linarith
  have hgauss_int : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hgauss_val : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  have hle_gauss : ∀ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    intro x
    apply Real.exp_le_exp.mpr
    have : 0 ≤ x ^ 4 := by positivity
    linarith
  have hcont_f : Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
    continuity
  have hcont_g : Continuous (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    continuity
  have hint_f : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
    refine hgauss_int.mono' hcont_f.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle_gauss x
  have hZ_pos : 0 < ∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hint_f]
    have hsup : Function.support (fun x : ℝ => Real.exp (-(x ^ 2) / 2 - x ^ 4)) = Set.univ := by
      ext x
      simp [(Real.exp_pos _).ne']
    rw [hsup]
    simp
  have hZ_lt : ∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4) < Real.sqrt (2 * Real.pi) := by
    rw [← hgauss_val]
    have hdiff_int : MeasureTheory.Integrable
        (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) :=
      hgauss_int.sub hint_f
    have hdiff_pos :
        0 < ∫ x : ℝ, (Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun x => sub_nonneg.mpr (hle_gauss x)) hdiff_int]
      have hsub_open : IsOpen (Function.support
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4))) :=
        isOpen_ne_fun (hcont_g.sub hcont_f) continuous_const
      have h1_mem : (1 : ℝ) ∈ Function.support
          (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) - Real.exp (-(x ^ 2) / 2 - x ^ 4)) := by
        simp only [Function.mem_support, ne_eq, sub_eq_zero]
        apply ne_of_gt
        apply Real.exp_lt_exp.mpr
        norm_num
      exact hsub_open.measure_pos MeasureTheory.volume ⟨1, h1_mem⟩
    rw [MeasureTheory.integral_sub hgauss_int hint_f] at hdiff_pos
    linarith
  have hlap : laplaceLogEvidence (-((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    unfold laplaceLogEvidence
    simp
  have hlog_lt : Real.log (∫ x : ℝ, Real.exp (-(x ^ 2) / 2 - x ^ 4)) <
      laplaceLogEvidence (-((0 : ℝ) ^ 2) / 2 - (0 : ℝ) ^ 4) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hlap]
    have hsqrt_eq : (1 / 2 : ℝ) * Real.log (2 * Real.pi) = Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    rw [hsqrt_eq]
    exact Real.log_lt_log hZ_pos hZ_lt
  exact ⟨hℓ0, hd0, hd2_0, hstrict_max, hint_f, hZ_pos, hZ_lt, hlap, hlog_lt⟩

end

end Cascade.Transforms.LaplaceEvidenceV06
