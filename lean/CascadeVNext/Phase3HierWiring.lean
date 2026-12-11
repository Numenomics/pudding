/-
  Cascade vNext — Phase 3 Hierarchical Wiring & ASIS Composition Proofs (HW1–HW7).
-/

import CascadeVNext.Phase3HierWiringSpec
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CascadeVNext.Phase3HierWiring

open Real MeasureTheory Matrix
open scoped BigOperators ENNReal
open CascadeVNext.Phase3HierWiringSpec

theorem two_parent_funnel_bijection : TwoParentFunnelBijectionProp := by
  intro c β_p β_μ a m_p m_μ z_p z_μ z_c x_c fwd inv
  dsimp only [fwd, inv]
  constructor
  · have h_sub :
        c + β_p * z_p + β_μ * (z_μ - m_μ) + Real.exp (a * (z_p - m_p)) * z_c - c -
            β_p * z_p - β_μ * (z_μ - m_μ) =
          Real.exp (a * (z_p - m_p)) * z_c := by ring
    rw [h_sub, ← mul_assoc, ← Real.exp_add]
    simp
  · rw [← mul_assoc, ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, one_mul]
    ring

theorem composed_funnel_affine_log_jacobian : ComposedFunnelAffineLogJacobianProp := by
  intro jF jT hjF hjT
  exact Real.log_mul hjF.ne' hjT.ne'

theorem composed_funnel_evidence_invariance : ComposedFunnelEvidenceInvarianceProp := by
  intro d T F DT DF hT_inj hT_surj hF_inj hF_surj hT_deriv hF_deriv p
  have cov (G : (Fin d → ℝ) → (Fin d → ℝ))
      (DG : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (hG_inj : Function.Injective G) (hG_surj : Function.Surjective G)
      (hG_deriv : ∀ z, HasFDerivWithinAt G (DG z) Set.univ z)
      (f : (Fin d → ℝ) → ℝ≥0∞) :
      (∫⁻ z, ENNReal.ofReal |(LinearMap.det (DG z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| *
          f (G z) ∂volume) = ∫⁻ y, f y ∂volume := by
    have h_img : G '' Set.univ = Set.univ := by
      ext y
      simp [hG_surj y]
    have h_cov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume MeasurableSet.univ (fun z _ => hG_deriv z) hG_inj.injOn f
    rw [h_img] at h_cov
    simpa only [Measure.restrict_univ] using h_cov.symm
  rw [cov T DT hT_inj hT_surj hT_deriv
    (fun z => ENNReal.ofReal |(LinearMap.det (DF z : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))| * p (F z))]
  exact cov F DF hF_inj hF_surj hF_deriv p

theorem asis_kernel_composition_invariant : AsisKernelCompositionInvariantProp := by
  intro n pi K_hmc K_asis h_hmc h_asis x
  calc
    (∑ z, pi z * (∑ y, K_hmc z y * K_asis y x))
      = ∑ z, ∑ y, pi z * K_hmc z y * K_asis y x := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ z, pi z * K_hmc z y * K_asis y x := Finset.sum_comm
    _ = ∑ y, (∑ z, pi z * K_hmc z y) * K_asis y x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ y, pi y * K_asis y x := by
          refine Finset.sum_congr rfl fun y _ => by rw [h_hmc y]
    _ = pi x := h_asis x

theorem funnel_mapped_asis_detailed_balance : FunnelMappedAsisDetailedBalanceProp := by
  intro pi_z pi_z' j_z j_z' τ_J τ_J' hpi hpi' hj hj' hτ hτ' p_x p_x'
  have hpx : 0 < p_x := div_pos hpi hj
  have hpx' : 0 < p_x' := div_pos hpi' hj'
  have h1 : 0 < p_x * τ_J := mul_pos hpx hτ
  have h2 : 0 < p_x' * τ_J' := mul_pos hpx' hτ'
  rcases le_total (p_x * τ_J) (p_x' * τ_J') with h | h
  · have h_lhs : 1 ≤ (p_x' * τ_J') / (p_x * τ_J) := (one_le_div h1).mpr h
    have h_rhs : (p_x * τ_J) / (p_x' * τ_J') ≤ 1 := (div_le_one h2).mpr h
    rw [min_eq_left h_lhs, min_eq_right h_rhs]
    have h2_ne : p_x' * τ_J' ≠ 0 := h2.ne'
    field_simp
  · have h_lhs : (p_x' * τ_J') / (p_x * τ_J) ≤ 1 := (div_le_one h1).mpr h
    have h_rhs : 1 ≤ (p_x * τ_J) / (p_x' * τ_J') := (one_le_div h2).mpr h
    rw [min_eq_right h_lhs, min_eq_left h_rhs]
    have h1_ne : p_x * τ_J ≠ 0 := h1.ne'
    field_simp

theorem helmert_orthogonal_norm_preserving : HelmertOrthogonalNormPreservingProp := by
  intro K Q z hQ
  have h_orth : ∀ i k : Fin K, (∑ j, Q j i * Q j k) = if i = k then 1 else 0 := by
    intro i k
    have h_entry := congr_fun (congr_fun hQ i) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h_entry
  calc
    (∑ j, (Q *ᵥ z) j ^ 2)
      = ∑ j, (∑ i, Q j i * z i) * (∑ k, Q j k * z k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, sq]
    _ = ∑ j, ∑ i, ∑ k, z i * z k * (Q j i * Q j k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, z i * z k * (∑ j, Q j i * Q j k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ i, ∑ k, z i * z k * (if i = k then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by rw [h_orth i k]
    _ = ∑ i, z i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [sq]

theorem bonferroni_f_gate_monotone : BonferroniFGateMonotoneProp := by
  intro N r1 r2 hN hr1 hr12 hr2
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hd1 : 0 < 1 - r1 := by linarith
  have hd2 : 0 < 1 - r2 := by linarith
  constructor
  · exact div_nonneg (mul_nonneg hN2 hr1) hd1.le
  · rw [div_le_div_iff₀ hd1 hd2]
    nlinarith

end CascadeVNext.Phase3HierWiring
