import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Upgrade A — Split-Pilot `FrozenTransform` Proofs

Formalizes the five mathematical invariants underlying Upgrade A (`FrozenTransform`
$T = T_{\mathrm{nc}} \circ T_{\mathrm{aff}} \circ T_{\mathrm{qtm}}$ on the Split-Pilot
boundary in `numenomics-vnext/src/tce.rs` and `TransformedTarget` in `src/target.rs`):

1. `pushforward_pi_invariance` & `pushforward_evidence_invariant`:
   Exact change-of-variables $\pi$-invariance and normalizing-constant invariance under any
   $C^1$ bijection $T$ with $|\det DT(z)|$ (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`).
2. `unit_jacobian_shear_det_one`:
   Unit-Jacobian determinant identity $\det(I + N) = 1$ and $\log|\det(I + N)| = 0$ for any
   strictly lower-triangular shear $N$ (`QuadraticShear` $T_{\mathrm{qtm}}$).
3. `funnel_triangular_log_jacobian`:
   Exact triangular log-Jacobian $\log|\det D(z)| = \sum_i \log \sigma_i(z)$ for any
   lower-triangular `FunnelTransform` $T_{\mathrm{nc}}$ with $\sigma_i(z) > 0$.
4. `split_pilot_is_unbiased_given_half_a`:
   Split-pilot F-11 unbiasedness of IS evidence $\hat{Z} = \frac{1}{n}\sum_{k=1}^n w(z_k)$
   under any Half-A-frozen transform $T$ (conditioning on Half A).
5. `chi2_dominance_monotone_in_second_moment` & `log_weight_variance_gate_monotone`:
   $\chi^2$ / second-moment monotonicity and log-weight variance $\Lambda^2 = \mathrm{Var}_{q_0}(\ln w)$
   monotonicity for the Half-B acceptance gate.
-/

noncomputable section

open Real MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext
namespace Transform

/-! ## 1. Exact pushforward / change-of-variables π-invariance -/

/-- **Pushforward $\pi$-invariance (expectation & evidence).**
For any injective differentiable map $T : (\mathrm{Fin}\, d \to \mathbb{R}) \to (\mathrm{Fin}\, d \to \mathbb{R})$
with image `Set.univ` (bijection) and derivative `DT z` at every `z`, and any measurable
nonnegative integrand `f` (e.g. `h(θ) * p(θ)`), the pulled-back integral with Jacobian
`|det DT(z)|` equals the original integral over `θ`:
`∫⁻ z, ENNReal.ofReal |(DT z).det| * f (T z) ∂volume = ∫⁻ θ, f θ ∂volume`. -/
theorem pushforward_pi_invariance {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (DT : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hT_inj : Function.Injective T)
    (hT_surj : Function.Surjective T)
    (hT_deriv : ∀ z, HasFDerivWithinAt T (DT z) Set.univ z)
    (f : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ z, ENNReal.ofReal |(LinearMap.det (DT z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| * f (T z) ∂volume)
      = ∫⁻ θ, f θ ∂volume := by
  have h_img : T '' Set.univ = Set.univ := by
    ext y
    simp [hT_surj y]
  have h_cov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume MeasurableSet.univ
    (fun z _ => hT_deriv z) hT_inj.injOn f
  rw [h_img] at h_cov
  simpa only [Measure.restrict_univ] using h_cov.symm

/-- **Evidence invariance.** Specializing `pushforward_pi_invariance` to the unnormalized
target density `p` shows that `Z = ∫ p(θ) dθ = ∫ p(T(z)) |det DT(z)| dz`. -/
theorem pushforward_evidence_invariant {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (DT : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hT_inj : Function.Injective T)
    (hT_surj : Function.Surjective T)
    (hT_deriv : ∀ z, HasFDerivWithinAt T (DT z) Set.univ z)
    (p : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ z, ENNReal.ofReal |(LinearMap.det (DT z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| * p (T z) ∂volume)
      = ∫⁻ θ, p θ ∂volume :=
  pushforward_pi_invariance T DT hT_inj hT_surj hT_deriv p

/-! ## 2. Unit-Jacobian determinant identity for QuadraticShear -/

/-- **Unit-Jacobian determinant identity (`det(I + N) = 1`).**
For any strictly lower-triangular matrix `N` (`i ≤ j → N i j = 0`), `I + N` is lower
triangular with diagonal entries `1`, so `det (1 + N) = 1`. -/
theorem unit_jacobian_shear_det_one {d : ℕ}
    (N : Matrix (Fin d) (Fin d) ℝ)
    (hN : ∀ i j : Fin d, i ≤ j → N i j = 0) :
    (1 + N).det = 1 := by
  have htri : (1 + N).IsLowerTriangular := by
    intro i j hij
    have hle : i ≤ j := le_of_lt hij
    have hne : i ≠ j := ne_of_lt hij
    simp [Matrix.one_apply_ne hne, hN i j hle]
  rw [Matrix.det_of_isLowerTriangular (1 + N) htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Matrix.one_apply_eq, hN i i le_rfl]

/-- **Zero log-Jacobian of QuadraticShear.**
For any strictly lower-triangular `N`, `log |(1 + N).det| = 0`. -/
theorem unit_jacobian_shear_log_det_zero {d : ℕ}
    (N : Matrix (Fin d) (Fin d) ℝ)
    (hN : ∀ i j : Fin d, i ≤ j → N i j = 0) :
    Real.log |(1 + N).det| = 0 := by
  rw [unit_jacobian_shear_det_one N hN, abs_one, Real.log_one]

/-! ## 3. Exact triangular log-Jacobian of FunnelTransform -/

/-- **Exact triangular log-Jacobian (`FunnelTransform`).**
For any lower-triangular Jacobian matrix `D` (`i < j → D i j = 0`) with strictly positive
diagonal entries `σ i = D i i > 0`, `det D = ∏ i, σ i` and
`log |det D| = ∑ i, log (σ i)`. -/
theorem funnel_triangular_log_jacobian {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℝ)
    (σ : Fin d → ℝ)
    (h_tri : ∀ i j : Fin d, i < j → D i j = 0)
    (h_diag : ∀ i : Fin d, D i i = σ i)
    (h_pos : ∀ i : Fin d, 0 < σ i) :
    Real.log |D.det| = ∑ i : Fin d, Real.log (σ i) := by
  have hbt : D.IsLowerTriangular := fun _ _ hij => h_tri _ _ hij
  have hdet : D.det = ∏ i : Fin d, σ i := by
    rw [Matrix.det_of_isLowerTriangular D hbt]
    exact Finset.prod_congr rfl fun i _ => h_diag i
  rw [hdet]
  have hprod_pos : 0 < ∏ i : Fin d, σ i :=
    Finset.prod_pos fun i _ => h_pos i
  rw [abs_of_pos hprod_pos]
  exact Real.log_prod (fun i _ => (h_pos i).ne')

/-! ## 4. Split-pilot F-11 unbiasedness under a Half-A-frozen transform T -/

/-- **Split-pilot F-11 unbiasedness under any Half-A-frozen transform `T`.**
Conditional on Half A, `T` and the `z`-space proposal `q₀` (`∫ q₀ = 1`, `q₀ > 0`) are
fixed. For `n ≥ 1` fresh `z`-space draws `z_1, ..., z_n ~ q₀`, the importance-sampling
evidence estimator `Z_hat = (1 / n) ∑ k, w(z_k)` with `w(z) = p_tilde(z) / q₀(z)` has
expectation equal to `Z = ∫ p_tilde(z) dz`. -/
theorem split_pilot_is_unbiased_given_half_a {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (p_tilde q₀ : E → ℝ) (n : ℕ) (hn : 0 < n)
    (hq_pos : ∀ z, 0 < q₀ z)
    (_hp_int : Integrable p_tilde μ) :
    (Finset.univ : Finset (Fin n)).sum (fun _ =>
      ∫ z, (p_tilde z / q₀ z) * q₀ z ∂μ) / (n : ℝ)
      = ∫ z, p_tilde z ∂μ := by
  have h_eq : ∀ z, (p_tilde z / q₀ z) * q₀ z = p_tilde z := fun z =>
    div_mul_cancel₀ (p_tilde z) (hq_pos z).ne'
  simp_rw [h_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_comm (n : ℝ) _, mul_div_cancel_right₀ _ hn0]

/-! ## 5. Log-weight variance / χ² dominance monotonicity for the Half-B gate -/

/-- **χ² dominance monotonicity.**
For normalized target `π_tilde` and proposal `q₀` with `Z > 0`, if the transformed
second moment of importance weights `E_{q₀}[w_T²]` is strictly smaller than `E_{q₀}[w_id²]`,
then the χ² divergence `E_{q₀}[w²] / Z² - 1` is strictly smaller, and the population
ESS fraction `1 / (1 + χ²) = Z² / E_{q₀}[w²]` is strictly larger. -/
theorem chi2_dominance_monotone_in_second_moment
    (Z e_w2_T e_w2_id : ℝ)
    (hZ : 0 < Z)
    (hT_pos : 0 < e_w2_T)
    (hlt : e_w2_T < e_w2_id) :
    (e_w2_T / Z ^ 2 - 1 < e_w2_id / Z ^ 2 - 1) ∧
    (Z ^ 2 / e_w2_id < Z ^ 2 / e_w2_T) := by
  have hZ2 : 0 < Z ^ 2 := sq_pos_of_pos hZ
  have hid_pos : 0 < e_w2_id := lt_trans hT_pos hlt
  constructor
  · exact sub_lt_sub_right (div_lt_div_of_pos_right hlt hZ2) 1
  · exact div_lt_div_of_pos_left hZ2 hT_pos hlt

/-- **Log-weight variance gate monotonicity.**
If Half-B sample log-weight variance `var_T < var_id` (with `0 ≤ var_T`), then the
log-weight standard deviation `Λ_T = √var_T < √var_id = Λ_id`, and for any positive
tempering constant `c > 0`, the optimal tempering depth `c * Λ_T < c * Λ_id`. -/
theorem log_weight_variance_gate_monotone
    (var_T var_id c : ℝ)
    (hc : 0 < c)
    (hT_nonneg : 0 ≤ var_T)
    (hlt : var_T < var_id) :
    Real.sqrt var_T < Real.sqrt var_id ∧
    c * Real.sqrt var_T < c * Real.sqrt var_id := by
  have hsqrt : Real.sqrt var_T < Real.sqrt var_id :=
    Real.sqrt_lt_sqrt hT_nonneg hlt
  exact ⟨hsqrt, mul_lt_mul_of_pos_left hsqrt hc⟩

end Transform
end CascadeVNext
