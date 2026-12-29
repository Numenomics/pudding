module

public import Sbi.Prism.SupportBijection
public import Sbi.Prism.ChartMixtureFlow
public import Sbi.Prism.ExactRuntimeIdentities
public import Sbi.Prism.StructuredSummary
public import Sbi.Prism.StackingAndPriorShift

/-! # Prism axiom audit

The only permitted dependencies are propext, Classical.choice and Quot.sound.
The cross-module witnesses here complement the examples in the four proof files. -/

public section
namespace Prism.Audit
open Support Flow Stacking MeasureTheory Set

/-- Half the Gaussian mass survives rejection. With target equal to the original
density on this half-line, the raw weight has expectation one instead of one half. -/
theorem truncation_witness :
    (∫ x in Ioi (0 : ℝ), gaussian x) = 1/2 ∧
    (∫ x in Ioi (0 : ℝ), gaussian x / (1/2) * (gaussian x / gaussian x)) = 1 ∧
    gaussian 1 / (gaussian 1 / (1/2)) < gaussian 1 / gaussian 1 := by
  obtain ⟨hp, _, hm⟩ := gaussian_witness
  have hz : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have he := raw_evidence measurableSet_Ioi (fun x _ => hp x) hm hz (hm.trans_gt hz.1)
  exact ⟨hm, he.1.trans (by rw [hm, div_self hz.1.ne']),
    (unnormalized_truncation_bias hm hz (hp 1) (hp 1)).2.2.2.2⟩

/-- A nonempty gate with two normalized components, one affinely transformed. -/
theorem mixture_witness :
    ∃ (w : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ), Simplex w ∧
      (∀ k x, 0 < f k x) ∧ (∀ k, ∫ x, f k x = 1) ∧
      (∫ x, mix w (fun k => f k x)) = 1 := by
  let w := fun _ : Fin 2 => (1/2 : ℝ)
  let f := fun k : Fin 2 => if k = 0 then gaussian else density (affineInv 1 2) gaussian
  have hw : Simplex w := by norm_num [Simplex, w, Fin.sum_univ_two]
  have hc := affine_chart 1 (show (0 : ℝ) < 2 by norm_num)
  obtain ⟨hp, hn, _⟩ := gaussian_witness
  have hf (k : Fin 2) (x : ℝ) : 0 < f k x := by
    unfold f
    split
    · exact hp x
    · rw [density, (hc.inverse_derivative (mem_univ x)).deriv]
      exact mul_pos (hp _) (by norm_num)
  have hi (k : Fin 2) : ∫ x, f k x = 1 := by
    unfold f
    split
    · exact hn
    · simpa only [setIntegral_univ] using (hc.normalized (fun x => (hp x).le) hn).2
  exact ⟨w, f, hw, hf, hi, (mixture_normalized (fun k => (hw.1 k).le)
    hw.2 (fun k x => (hf k x).le) hi).2⟩

/-- Instantiate the EM theorem on the same fit that loses on a fresh point. -/
theorem em_witness :
    ∃ (w : Fin 2 → ℝ) (q : Fin 1 → Fin 2 → ℝ),
      Simplex w ∧ (∀ i m, 0 < q i m) ∧ Simplex (update w q) ∧
      score w q ≤ score (update w q) q := by
  obtain ⟨w, q, _, hw, hq, _⟩ := selection_counterexample
  exact ⟨w, q, hw, hq, update_simplex hw hq, em_monotone hw hq⟩

end Prism.Audit

-- SupportBijection
#print axioms Prism.Support.Chart.strictMono
#print axioms Prism.Support.Chart.bijective
#print axioms Prism.Support.Chart.inverse_derivative
#print axioms Prism.Support.Chart.normalized
#print axioms Prism.Support.box_interior
#print axioms Prism.Support.box_right
#print axioms Prism.Support.box_derivative
#print axioms Prism.Support.sigmoid_complement
#print axioms Prism.Support.box_positive
#print axioms Prism.Support.box_chart
#print axioms Prism.Support.box_logJac
#print axioms Prism.Support.stable_softplus
#print axioms Prism.Support.shift_chart
#print axioms Prism.Support.shift_logJac
#print axioms Prism.Support.upper_chart
#print axioms Prism.Support.upper_logJac
#print axioms Prism.Support.clamp_counterexample
#print axioms Prism.Support.affine_chart
#print axioms Prism.Support.affine_logJac
#print axioms Prism.Support.unnormalized_truncation_bias
#print axioms Prism.Support.raw_evidence
#print axioms Prism.Support.common_factor_cancels
#print axioms Prism.Support.unequal_factor_counterexample
#print axioms Prism.Support.gaussian_witness
#print axioms Prism.Support.chart_witness

-- ChartMixtureFlow
#print axioms Prism.Flow.Bin.s_pos
#print axioms Prism.Flow.Bin.den_equiv
#print axioms Prism.Flow.Bin.den_pos
#print axioms Prism.Flow.Bin.endpoints
#print axioms Prism.Flow.Bin.slope_endpoints
#print axioms Prism.Flow.Bin.slope_pos
#print axioms Prism.Flow.Bin.log_slope
#print axioms Prism.Flow.Bin.derivative
#print axioms Prism.Flow.Bin.physical_derivative
#print axioms Prism.Flow.Bin.slope_continuous
#print axioms Prism.Flow.Bin.bin_C1
#print axioms Prism.Flow.Bin.strictMono
#print axioms Prism.Flow.Bin.range
#print axioms Prism.Flow.Bin.quadratic
#print axioms Prism.Flow.Bin.fraction
#print axioms Prism.Flow.Bin.disc_decomposition
#print axioms Prism.Flow.Bin.disc_bound
#print axioms Prism.Flow.Bin.disc_nonneg
#print axioms Prism.Flow.Bin.rootDen_bounds
#print axioms Prism.Flow.Bin.negative_b_root
#print axioms Prism.Flow.Bin.inverse_mem
#print axioms Prism.Flow.Bin.inverse_zero
#print axioms Prism.Flow.Bin.right_inverse
#print axioms Prism.Flow.Bin.left_inverse
#print axioms Prism.Flow.linearTails_C1
#print axioms Prism.Flow.tails_witness
#print axioms Prism.Flow.wrong_slope_counterexample
#print axioms Prism.Flow.bin_witness
#print axioms Prism.Flow.negative_b_witness
#print axioms Prism.Flow.exp_logSumExp
#print axioms Prism.Flow.logSumExp_shift
#print axioms Prism.Flow.gate_simplex
#print axioms Prism.Flow.mix_positive
#print axioms Prism.Flow.log_mixture
#print axioms Prism.Flow.mixture_normalized
#print axioms Prism.Flow.shrinkWeight_bounds
#print axioms Prism.Flow.shrinkCov_apply
#print axioms Prism.Flow.shrinkCov_posDef
#print axioms Prism.Flow.cholesky_det
#print axioms Prism.Flow.whiten_unwhiten
#print axioms Prism.Flow.unwhiten_whiten
#print axioms Prism.Flow.whiten_bijective
#print axioms Prism.Flow.whiten_unit_cov
#print axioms Prism.Flow.whiten_det
#print axioms Prism.Flow.whiten_inv_log_det
#print axioms Prism.Flow.cholesky_witness

-- StructuredSummary
#print axioms Prism.Summary.countFeatures_pos
#print axioms Prism.Summary.mean_perm
#print axioms Prism.Summary.variance_perm
#print axioms Prism.Summary.std_perm
#print axioms Prism.Summary.covariance_perm
#print axioms Prism.Summary.variance_pos
#print axioms Prism.Summary.pool_perm
#print axioms Prism.Summary.scale_separation
#print axioms Prism.Summary.two_moment_collision
#print axioms Prism.Summary.pool_witness
#print axioms Prism.Summary.gatedMass_pos
#print axioms Prism.Summary.gateWeight_pos
#print axioms Prism.Summary.gateWeight_sum
#print axioms Prism.Summary.gatedMass_perm
#print axioms Prism.Summary.gatedMean_perm
#print axioms Prism.Summary.gated_choice_separation

-- StackingAndPriorShift
#print axioms Prism.Stacking.mix_pos
#print axioms Prism.Stacking.resp_simplex
#print axioms Prism.Stacking.update_simplex
#print axioms Prism.Stacking.gibbs
#print axioms Prism.Stacking.row_bound
#print axioms Prism.Stacking.em_monotone
#print axioms Prism.Stacking.selection_counterexample
#print axioms Prism.Stacking.prior_shift
#print axioms Prism.Stacking.prior_witness
#print axioms Prism.Stacking.support_gap
#print axioms Prism.Stacking.bridge_bounds
#print axioms Prism.Stacking.bridge_witness
#print axioms Prism.Stacking.collapse_counterexample
#print axioms Prism.Stacking.enforceFloor_simplex
#print axioms Prism.Stacking.mixture_energyScore_expansion
#print axioms Prism.Stacking.tempered_telescope
#print axioms Prism.Stacking.mh_detailed_balance

-- ExactRuntimeIdentities
#print axioms Prism.ExactRuntime.sigmoid_pos
#print axioms Prism.ExactRuntime.sigmoid_zero
#print axioms Prism.ExactRuntime.one_sub_sigmoid
#print axioms Prism.ExactRuntime.hasDerivAt_sigmoid
#print axioms Prism.ExactRuntime.hasDerivAt_silu
#print axioms Prism.ExactRuntime.hasDerivAt_resMlp_entry
#print axioms Prism.ExactRuntime.resMlp_divergence_eq_trace
#print axioms Prism.ExactRuntime.resMlp_trace_bilinear
#print axioms Prism.ExactRuntime.tailflow_silu_divergence_bilinear
#print axioms Prism.ExactRuntime.smul_inv_eq
#print axioms Prism.ExactRuntime.kde_bandwidth_whiten
#print axioms Prism.ExactRuntime.kde_bandwidth_mahalanobis_sq
#print axioms Prism.ExactRuntime.kde_bandwidth_log_abs_det
#print axioms Prism.ExactRuntime.kde_bandwidth_component_log_density
#print axioms Prism.ExactRuntime.pairSwapFn_involutive
#print axioms Prism.ExactRuntime.permutePairs_gram
#print axioms Prism.ExactRuntime.irls_iter0_fisher_weight
#print axioms Prism.ExactRuntime.irls_iter0_hessian_eq
#print axioms Prism.ExactRuntime.irls_iter0_permutation_invariant
#print axioms Prism.ExactRuntime.irls_iter0_grad_eq
#print axioms Prism.ExactRuntime.irls_iter0_hessian_posDef
#print axioms Prism.ExactRuntime.linear_forward_transpose
#print axioms Prism.ExactRuntime.linear_backward_gw_transpose
#print axioms Prism.ExactRuntime.linear_backward_dx_transpose

-- Audit
#print axioms Prism.Audit.truncation_witness
#print axioms Prism.Audit.mixture_witness
#print axioms Prism.Audit.em_witness
