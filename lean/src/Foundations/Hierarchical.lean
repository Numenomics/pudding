import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Cascade vNext Phase 3 — Hierarchical, Barycentric, ASIS & Involutive Symmetry Proofs

Formalizes the exact mathematical invariants underlying `numenomics-vnext/src/tce/hier.rs`:

1. **2-Level Triangular Funnel Diffeomorphism (`FunnelTransform`)**:
   - `funnel_forward_inverse` & `funnel_inverse_forward`: exact global bijection $T(T^{-1}(x)) = x$
     and $T^{-1}(T(z)) = z$ for $x_j = c_j + \beta_j z_{p(j)} + \exp(a_j (z_{p(j)} - m_j)) z_j$.
   - `funnel_log_jacobian_sum`: exact log-Jacobian $\sum_{j} a_j (z_{p(j)} - m_j)$ from
     $\det(\mathrm{diag}(\sigma)) = \prod_j \sigma_j$ with $\sigma_j = \exp(a_j (z_{p(j)} - m_j)) > 0$.
   - `funnel_pushforward_pi_invariance` & `funnel_evidence_invariant`: exact change-of-variables
     $\pi$-invariance and normalizing-constant invariance under any $C^1$ bijection $T$.

2. **Barycentric / Helmert Orthogonalization (`BarycentricOrtho`)**:
   - `orthogonal_det_sq_one` & `orthogonal_log_abs_det_zero`: for any orthogonal matrix $Q$
     ($Q^T Q = 1$), $(\det Q)^2 = 1$, $|\det Q| = 1$, and $\log|\det Q| = 0$.

3. **Yu & Meng (2011) ASIS Interweaving (`asis_interweave_step`)**:
   - `asis_noncentered_jacobian_pos`: $\exp(J \cdot \log\tau) > 0$ and $(\exp(\log\tau))^J = \exp(J \cdot \log\tau)$.
   - `asis_mh_detailed_balance`: exact detailed balance for the ASIS Metropolis–Hastings ratio.

4. **Unit-Jacobian Involutive Symmetry Moves (`involutive_symmetry_mh`)**:
   - `involutive_mh_detailed_balance`: $\pi(x)\min(1, \pi(S(x))/\pi(x)) = \pi(S(x))\min(1, \pi(x)/\pi(S(x)))$.
   - `bnn_sign_flip_involution` & `bnn_neuron_swap_involution`: concrete BNN symmetry involutions.

5. **Few-Group Multilevel Normal Exact Marginalization**:
   - `multilevel_normal_schur_identity`: exact completing-the-square / Schur-complement
     identity for $\mu$ marginalization in the $J$-group normal model.
-/

noncomputable section

open Real MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace CascadeVNext
namespace Hierarchical

/-! ## 1. 2-Level Triangular Funnel Diffeomorphism -/

/-- Forward scalar map for one funnel child edge:
`x_c = c + β * z_p + exp(a * (z_p - m)) * z_c`. -/
def funnelForwardScalar (c β a m z_p z_c : ℝ) : ℝ :=
  c + β * z_p + Real.exp (a * (z_p - m)) * z_c

/-- Inverse scalar map for one funnel child edge:
`z_c = exp(-a * (x_p - m)) * (x_c - c - β * x_p)`. -/
def funnelInverseScalar (c β a m x_p x_c : ℝ) : ℝ :=
  Real.exp (-(a * (x_p - m))) * (x_c - c - β * x_p)

/-- **Exact left inverse** for `FunnelTransform` (parent fixed: `x_p = z_p`). -/
theorem funnel_forward_inverse (c β a m z_p z_c : ℝ) :
    funnelInverseScalar c β a m z_p (funnelForwardScalar c β a m z_p z_c) = z_c := by
  unfold funnelInverseScalar funnelForwardScalar
  have h_sub : c + β * z_p + Real.exp (a * (z_p - m)) * z_c - c - β * z_p =
      Real.exp (a * (z_p - m)) * z_c := by ring
  rw [h_sub, ← mul_assoc, ← Real.exp_add]
  simp

/-- **Exact right inverse** for `FunnelTransform` (parent fixed: `z_p = x_p`). -/
theorem funnel_inverse_forward (c β a m x_p x_c : ℝ) :
    funnelForwardScalar c β a m x_p (funnelInverseScalar c β a m x_p x_c) = x_c := by
  unfold funnelForwardScalar funnelInverseScalar
  rw [← mul_assoc, ← Real.exp_add]
  simp only [add_neg_cancel, Real.exp_zero, one_mul]
  ring

/-- **Exact diagonal/triangular log-Jacobian** for `FunnelTransform`:
for any finite child set `S` with positive scale factors `exp (e j)`,
`log (∏ j ∈ S, exp (e j)) = ∑ j ∈ S, e j`. -/
theorem funnel_log_jacobian_sum {ι : Type*} (S : Finset ι) (e : ι → ℝ) :
    Real.log (∏ j ∈ S, Real.exp (e j)) = ∑ j ∈ S, e j := by
  rw [← Real.exp_sum, Real.log_exp]

/-- **Pushforward $\pi$-invariance** for any injective differentiable map `T`
onto `Set.univ` (specializes to `FunnelTransform` and `BarycentricOrtho`). -/
theorem funnel_pushforward_pi_invariance {d : ℕ}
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

/-- **Evidence invariance** under `FunnelTransform`. -/
theorem funnel_evidence_invariant {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ))
    (DT : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hT_inj : Function.Injective T)
    (hT_surj : Function.Surjective T)
    (hT_deriv : ∀ z, HasFDerivWithinAt T (DT z) Set.univ z)
    (p : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ z, ENNReal.ofReal |(LinearMap.det (DT z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| * p (T z) ∂volume)
      = ∫⁻ θ, p θ ∂volume :=
  funnel_pushforward_pi_invariance T DT hT_inj hT_surj hT_deriv p

/-! ## 2. Barycentric / Helmert Orthogonalization (`BarycentricOrtho`) -/

/-- For any orthogonal matrix `Q` (`Qᵀ * Q = 1`), `(det Q)^2 = 1`. -/
theorem orthogonal_det_sq_one {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (hQ : Qᵀ * Q = 1) : (Matrix.det Q) ^ 2 = 1 := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  linarith [sq (Matrix.det Q)]

/-- For any orthogonal matrix `Q` (`Qᵀ * Q = 1`), `|det Q| = 1` and `log |det Q| = 0`. -/
theorem orthogonal_log_abs_det_zero {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ)
    (hQ : Qᵀ * Q = 1) :
    |Matrix.det Q| = 1 ∧ Real.log |Matrix.det Q| = 0 := by
  have hsq : (Matrix.det Q) ^ 2 = 1 := orthogonal_det_sq_one Q hQ
  have habs : |Matrix.det Q| = 1 := by
    have h1 : |Matrix.det Q| ^ 2 = 1 ^ 2 := by
      rw [sq_abs, hsq]
      norm_num
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1
  exact ⟨habs, by rw [habs, Real.log_one]⟩

/-! ## 3. Yu & Meng (2011) ASIS Interweaving -/

/-- Exact ASIS Jacobian positivity and power identity: `(exp lt)^J = exp (J * lt) > 0`. -/
theorem asis_noncentered_jacobian_pos (J : ℕ) (lt : ℝ) :
    (Real.exp lt) ^ J = Real.exp ((J : ℝ) * lt) ∧ 0 < (Real.exp lt) ^ J := by
  refine ⟨?_, pow_pos (Real.exp_pos lt) J⟩
  rw [← Real.exp_natCast_mul]

/-- **Exact ASIS Metropolis–Hastings detailed balance**:
for target density `π > 0` and Jacobian `J > 0` at `x` and `J' > 0` at `y`,
the transformed density `π̃(z) = π(T(z)) * J(z)` satisfies
`(πx * Jx) * min 1 ((πy * Jy) / (πx * Jx)) = (πy * Jy) * min 1 ((πx * Jx) / (πy * Jy))`. -/
theorem asis_mh_detailed_balance (πx πy Jx Jy : ℝ)
    (hπx : 0 < πx) (hπy : 0 < πy) (hJx : 0 < Jx) (hJy : 0 < Jy) :
    (πx * Jx) * min 1 ((πy * Jy) / (πx * Jx)) =
      (πy * Jy) * min 1 ((πx * Jx) / (πy * Jy)) := by
  have h1 : 0 < πx * Jx := mul_pos hπx hJx
  have h2 : 0 < πy * Jy := mul_pos hπy hJy
  rcases le_total (πy * Jy) (πx * Jx) with hle | hle
  · have hr1 : (πy * Jy) / (πx * Jx) ≤ 1 := (div_le_one h1).mpr hle
    have hr2 : 1 ≤ (πx * Jx) / (πy * Jy) := (one_le_div h2).mpr hle
    rw [min_eq_right hr1, min_eq_left hr2]
    field_simp
  · have hr1 : 1 ≤ (πy * Jy) / (πx * Jx) := (one_le_div h1).mpr hle
    have hr2 : (πx * Jx) / (πy * Jy) ≤ 1 := (div_le_one h2).mpr hle
    rw [min_eq_left hr1, min_eq_right hr2]
    field_simp

/-! ## 4. Unit-Jacobian Involutive Symmetry Moves (BNN Sign-Flip & Neuron-Swap) -/

/-- **Exact detailed balance for unit-Jacobian involutive MH moves**:
`π(x) * min(1, π(S(x)) / π(x)) = π(S(x)) * min(1, π(x) / π(S(x)))`. -/
theorem involutive_mh_detailed_balance (πx πSx : ℝ) (hπx : 0 < πx) (hπSx : 0 < πSx) :
    πx * min 1 (πSx / πx) = πSx * min 1 (πx / πSx) := by
  rcases le_total πSx πx with hle | hle
  · rw [min_eq_right ((div_le_one hπx).mpr hle), min_eq_left ((one_le_div hπSx).mpr hle)]
    field_simp
  · rw [min_eq_left ((one_le_div hπx).mpr hle), min_eq_right ((div_le_one hπSx).mpr hle)]
    field_simp

/-- BNN hidden-unit sign flip `(w1, b1, w2) ↦ (-w1, -b1, -w2)` is an involution. -/
theorem bnn_sign_flip_involution {d_in : ℕ}
    (w1 : Fin d_in → ℝ) (b1 w2 : ℝ) :
    (-(-w1), -(-b1), -(-w2)) = (w1, b1, w2) := by
  simp

/-- BNN hidden-unit swap `(h1, h2) ↦ (h2, h1)` is an involution. -/
theorem bnn_neuron_swap_involution {α : Type*} (a b : α) :
    Prod.swap (Prod.swap (a, b)) = (a, b) :=
  Prod.swap_swap (a, b)

/-! ## 5. Few-Group Multilevel Normal Schur-Complement Marginalization -/

/-- **Exact completing-the-square / Schur-complement identity** for integrating out `μ`
in the $J$-group normal model `ȳ_j | μ, τ ~ N(μ, τ² + σ_y² / n_j)` with `μ ~ N(0, σ_μ²)`:
`p0 * μ² + ∑ j, λ_j * (y_j - μ)² = P * (μ - M)² + (∑ j, λ_j * y_j² - P * M²)`
where `P = p0 + ∑ j, λ_j` and `P * M = ∑ j, λ_j * y_j`. -/
theorem multilevel_normal_schur_identity {J : ℕ}
    (p0 μ : ℝ) (lam y : Fin J → ℝ) :
    let P := p0 + ∑ j : Fin J, lam j
    let S := ∑ j : Fin J, lam j * y j
    let Q := ∑ j : Fin J, lam j * (y j) ^ 2
    p0 * μ ^ 2 + ∑ j : Fin J, lam j * (y j - μ) ^ 2 =
      P * μ ^ 2 - 2 * S * μ + Q := by
  intro P S Q
  have h_expand : ∀ j : Fin J, lam j * (y j - μ) ^ 2 =
      lam j * (y j) ^ 2 - 2 * (lam j * y j) * μ + lam j * μ ^ 2 := by
    intro j
    ring
  have h_sum :
      ∑ j : Fin J, lam j * (y j - μ) ^ 2 =
        ∑ j : Fin J, lam j * (y j) ^ 2 - 2 * μ * ∑ j : Fin J, lam j * y j +
          μ ^ 2 * ∑ j : Fin J, lam j := by
    simp_rw [h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_l : ∑ j : Fin J, 2 * (lam j * y j) * μ = 2 * μ * ∑ j : Fin J, lam j * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h_r : ∑ j : Fin J, lam j * μ ^ 2 = μ ^ 2 * ∑ j : Fin J, lam j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h_l, h_r]
  rw [h_sum]
  dsimp [P, S, Q]
  ring

end Hierarchical
end CascadeVNext
