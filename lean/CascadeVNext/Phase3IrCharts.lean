/-
  Cascade vNext — Phase 3 IR Charts & Crossed Plates Proofs (IC1, IC2, RC1, PNC1, CP1).
-/

import CascadeVNext.Phase3IrChartsSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CascadeVNext.Phase3IrCharts

open scoped BigOperators
open Real MeasureTheory Matrix
open CascadeVNext.Phase3IrChartsSpec

theorem intercept_collapse_bijection_and_unit_jacobian :
    InterceptCollapseBijectionAndUnitJacobianProp := by
  intro K b0 c d fwd inv J
  refine ⟨?_, ?_, ?_⟩
  · ext
    · rfl
    · simp [fwd, inv]
  · ext
    · rfl
    · simp [fwd, inv]
  · have htri : Jᵀ.BlockTriangular id := by
      intro i j hij
      have hne : j ≠ i := ne_of_lt hij
      have hi0 : i ≠ 0 := by
        intro h
        subst h
        exact absurd hij (Fin.not_lt_zero _)
      simp [J, Matrix.transpose_apply, hne, hi0]
    have hdet : J.det = 1 := by
      rw [← Matrix.det_transpose J, Matrix.det_of_isUpperTriangular htri]
      simp [J]
    refine ⟨hdet, ?_⟩
    rw [hdet, abs_one, Real.log_one]

theorem intercept_collapse_prior_marginalization :
    InterceptCollapsePriorMarginalizationProp := by
  intro p_prior p_lik_d h_int h_norm
  rw [MeasureTheory.integral_mul_const, h_norm, one_mul]

theorem ratio_chart_bijection_and_jacobian :
    RatioChartBijectionAndJacobianProp := by
  intro d' logM u0 u1 fwd inv J
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    simp only [fwd, inv, Prod.mk.injEq]
    exact ⟨Real.exp_log hd, by ring⟩
  · refine ⟨Real.exp_pos u0, ?_⟩
    simp only [fwd, inv, Prod.mk.injEq, Real.log_exp]
    exact ⟨trivial, by ring⟩
  · have hdet : J.det = Real.exp u0 := by
      simp [J, Matrix.det_fin_two]
    refine ⟨hdet ▸ Real.exp_pos u0, hdet, ?_⟩
    rw [hdet, abs_of_pos (Real.exp_pos u0), Real.log_exp]

theorem partial_non_center_bijection_and_jacobian :
    PartialNonCenterBijectionAndJacobianProp := by
  intro J loc_off loc_w s mu theta u lam beta
  refine ⟨?_, ?_, ?_⟩
  · intro j fwd inv
    refine ⟨?_, ?_⟩
    · simp only [fwd, inv]
      rw [← mul_assoc, ← Real.exp_add]
      simp only [add_neg_cancel, Real.exp_zero, one_mul]
      ring
    · simp only [fwd, inv]
      have h_sub : loc_off + loc_w * mu + Real.exp (lam j * s + beta j) * u - loc_off - loc_w * mu =
          Real.exp (lam j * s + beta j) * u := by ring
      rw [h_sub, ← mul_assoc, ← Real.exp_add]
      simp
  · exact Finset.prod_pos fun j _ => Real.exp_pos _
  · have hpos : 0 < ∏ j : Fin J, Real.exp (lam j * s + beta j) :=
      Finset.prod_pos fun j _ => Real.exp_pos _
    rw [abs_of_pos hpos, ← Real.exp_sum, Real.log_exp]

theorem crossed_plate_conditional_independence :
    CrossedPlateConditionalIndependenceProp := by
  intro I J logPriorG logPriorU logPriorV logLik logPi
  refine ⟨?_, ?_⟩
  · have hsum :
        logPi =
          (logPriorG + ∑ j : Fin J, logPriorV j) +
            ∑ i : Fin I, (logPriorU i + ∑ j : Fin J, logLik i j) := by
      simp only [logPi, Finset.sum_add_distrib]
      ring
    rw [hsum, Real.exp_add, Real.exp_sum]
  · have hcomm :
        (∑ i : Fin I, ∑ j : Fin J, logLik i j) =
          ∑ j : Fin J, ∑ i : Fin I, logLik i j := Finset.sum_comm
    have hsum :
        logPi =
          (logPriorG + ∑ i : Fin I, logPriorU i) +
            ∑ j : Fin J, (logPriorV j + ∑ i : Fin I, logLik i j) := by
      simp only [logPi, hcomm, Finset.sum_add_distrib]
      ring
    rw [hsum, Real.exp_add, Real.exp_sum]

end CascadeVNext.Phase3IrCharts
