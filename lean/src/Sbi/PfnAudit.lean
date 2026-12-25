import Sbi.Calibration
import Sbi.Pfn.Spec
import Sbi.Pfn.Core
import Sbi.Pfn.V2
import Sbi.Pfn.FastRuntimeIdentities

/-! # SBI calibration and epistemic PFN axiom and specification audit -/

-- Calibration, defensive importance sampling and square-root allocation
example : CascadeVNext.Spec.conformal_sorted_rank := CascadeVNext.SbiCalibration.conformal_sorted_rank
example : CascadeVNext.Spec.conformal_contains_iff := CascadeVNext.SbiCalibration.conformal_contains_iff
example : CascadeVNext.Spec.conformal_rank_bounds := CascadeVNext.SbiCalibration.conformal_rank_bounds
example : CascadeVNext.Spec.conformal_count := CascadeVNext.SbiCalibration.conformal_count
example : CascadeVNext.Spec.conformal_coverage := CascadeVNext.SbiCalibration.conformal_coverage
example : CascadeVNext.Spec.cap_log_prob_block := CascadeVNext.SbiCalibration.cap_log_prob_block
example : CascadeVNext.Spec.cap_weight_bounded := CascadeVNext.SbiCalibration.cap_weight_bounded
example : CascadeVNext.Spec.cap_weight_bounded_likelihood := CascadeVNext.SbiCalibration.cap_weight_bounded_likelihood
example : CascadeVNext.Spec.cap_weight_unbiased := CascadeVNext.SbiCalibration.cap_weight_unbiased
example : CascadeVNext.Spec.cap_evidence_unbiased := CascadeVNext.SbiCalibration.cap_evidence_unbiased
example : CascadeVNext.Spec.cap_second_moment := CascadeVNext.SbiCalibration.cap_second_moment
example : CascadeVNext.Spec.sqrt_alloc_simplify := CascadeVNext.SbiCalibration.sqrt_alloc_simplify
example : CascadeVNext.Spec.sqrt_alloc_exact := CascadeVNext.SbiCalibration.sqrt_alloc_exact
example : CascadeVNext.Spec.sqrt_alloc_fresh := CascadeVNext.SbiCalibration.sqrt_alloc_fresh
example : CascadeVNext.Spec.sqrt_alloc_rust_suboptimal := CascadeVNext.SbiCalibration.sqrt_alloc_rust_suboptimal
example : CascadeVNext.Spec.sqrt_alloc_rust_k := CascadeVNext.SbiCalibration.sqrt_alloc_rust_k
example : CascadeVNext.Spec.sqrt_alloc_integer_step := CascadeVNext.SbiCalibration.sqrt_alloc_integer_step

#print axioms CascadeVNext.SbiCalibration.conformal_sorted_rank
#print axioms CascadeVNext.SbiCalibration.conformal_contains_iff
#print axioms CascadeVNext.SbiCalibration.conformal_rank_bounds
#print axioms CascadeVNext.SbiCalibration.conformal_count
#print axioms CascadeVNext.SbiCalibration.conformal_coverage
#print axioms CascadeVNext.SbiCalibration.cap_log_prob_block
#print axioms CascadeVNext.SbiCalibration.cap_weight_bounded
#print axioms CascadeVNext.SbiCalibration.cap_weight_bounded_likelihood
#print axioms CascadeVNext.SbiCalibration.cap_weight_unbiased
#print axioms CascadeVNext.SbiCalibration.cap_evidence_unbiased
#print axioms CascadeVNext.SbiCalibration.cap_second_moment
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_simplify
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_exact
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_fresh
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_rust_suboptimal
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_rust_k
#print axioms CascadeVNext.SbiCalibration.sqrt_alloc_integer_step

-- Prior-fitted networks (15)
example : CascadeVNext.PriorFittedNetworkSpec.conditional_log_score := CascadeVNext.PriorFittedNetwork.conditional_log_score
example : CascadeVNext.PriorFittedNetworkSpec.set_predict_equivariant := CascadeVNext.PriorFittedNetwork.set_predict_equivariant
example : CascadeVNext.PriorFittedNetworkSpec.epistemic_projective := CascadeVNext.PriorFittedNetwork.epistemic_projective
example : CascadeVNext.PriorFittedNetworkSpec.epistemic_covariance_sum := CascadeVNext.PriorFittedNetwork.epistemic_covariance_sum
example : CascadeVNext.PriorFittedNetworkSpec.bar_law := CascadeVNext.PriorFittedNetwork.bar_law
example : CascadeVNext.PriorFittedNetworkSpec.partition_log_regret := CascadeVNext.PriorFittedNetwork.partition_log_regret
example : CascadeVNext.PriorFittedNetworkSpec.crps_linear_piece := CascadeVNext.PriorFittedNetwork.crps_linear_piece
example : CascadeVNext.PriorFittedNetworkSpec.crps_lomax_wing := CascadeVNext.PriorFittedNetwork.crps_lomax_wing
example : CascadeVNext.PriorFittedNetworkSpec.positive_affine_predictive := CascadeVNext.PriorFittedNetwork.positive_affine_predictive
example : CascadeVNext.PriorFittedNetworkSpec.dyadic_anchor_simplex := CascadeVNext.PriorFittedNetwork.dyadic_anchor_simplex
example : CascadeVNext.PriorFittedNetworkSpec.unique_ticket := CascadeVNext.PriorFittedNetwork.unique_ticket
example : CascadeVNext.PriorFittedNetworkSpec.dyadic_order_rank := CascadeVNext.PriorFittedNetwork.dyadic_order_rank
example : CascadeVNext.PriorFittedNetworkSpec.integer_tv_iff := CascadeVNext.PriorFittedNetwork.integer_tv_iff
example : CascadeVNext.PriorFittedNetworkSpec.omitted_family_tv := CascadeVNext.PriorFittedNetwork.omitted_family_tv
example : CascadeVNext.PriorFittedNetworkSpec.balanced_coupling_preserves_marginals := CascadeVNext.PriorFittedNetwork.balanced_coupling_preserves_marginals

-- Prior-fitted networks v2 (11)
example : CascadeVNext.PriorFittedNetworkV2Spec.predictive_mixture_moments_and_affine :=
  CascadeVNext.PriorFittedNetworkV2.predictive_mixture_moments_and_affine
example : CascadeVNext.PriorFittedNetworkV2Spec.antithetic_orthonormal_cubature_moments :=
  CascadeVNext.PriorFittedNetworkV2.antithetic_orthonormal_cubature_moments
example : CascadeVNext.PriorFittedNetworkV2Spec.variance_split_discarded_covariance_bound :=
  CascadeVNext.PriorFittedNetworkV2.variance_split_discarded_covariance_bound
example : CascadeVNext.PriorFittedNetworkV2Spec.duplicate_latent_independent_emission_gap :=
  CascadeVNext.PriorFittedNetworkV2.duplicate_latent_independent_emission_gap
example : CascadeVNext.PriorFittedNetworkV2Spec.scale_mixture_second_and_fourth_moments :=
  CascadeVNext.PriorFittedNetworkV2.scale_mixture_second_and_fourth_moments
example : CascadeVNext.PriorFittedNetworkV2Spec.gaussian_schur_projectivity :=
  CascadeVNext.PriorFittedNetworkV2.gaussian_schur_projectivity
example : CascadeVNext.PriorFittedNetworkV2Spec.ar1_whitening_and_conditional_covariance :=
  CascadeVNext.PriorFittedNetworkV2.ar1_whitening_and_conditional_covariance
example : CascadeVNext.PriorFittedNetworkV2Spec.continuous_rank_coupling_preserves_marginals :=
  CascadeVNext.PriorFittedNetworkV2.continuous_rank_coupling_preserves_marginals
example : CascadeVNext.PriorFittedNetworkV2Spec.protected_mixture_log_regret_bound :=
  CascadeVNext.PriorFittedNetworkV2.protected_mixture_log_regret_bound
example : CascadeVNext.PriorFittedNetworkV2Spec.ar1_covariance_spectral_floor :=
  CascadeVNext.PriorFittedNetworkV2.ar1_covariance_spectral_floor
example : CascadeVNext.PriorFittedNetworkV2Spec.polynomial_kernel_psd :=
  CascadeVNext.PriorFittedNetworkV2.polynomial_kernel_psd

#print axioms CascadeVNext.PriorFittedNetwork.conditional_log_score
#print axioms CascadeVNext.PriorFittedNetwork.set_predict_equivariant
#print axioms CascadeVNext.PriorFittedNetwork.epistemic_projective
#print axioms CascadeVNext.PriorFittedNetwork.epistemic_covariance_sum
#print axioms CascadeVNext.PriorFittedNetwork.bar_law
#print axioms CascadeVNext.PriorFittedNetwork.partition_log_regret
#print axioms CascadeVNext.PriorFittedNetwork.crps_linear_piece
#print axioms CascadeVNext.PriorFittedNetwork.crps_lomax_wing
#print axioms CascadeVNext.PriorFittedNetwork.positive_affine_predictive
#print axioms CascadeVNext.PriorFittedNetwork.dyadic_anchor_simplex
#print axioms CascadeVNext.PriorFittedNetwork.unique_ticket
#print axioms CascadeVNext.PriorFittedNetwork.dyadic_order_rank
#print axioms CascadeVNext.PriorFittedNetwork.integer_tv_iff
#print axioms CascadeVNext.PriorFittedNetwork.omitted_family_tv
#print axioms CascadeVNext.PriorFittedNetwork.balanced_coupling_preserves_marginals

#print axioms CascadeVNext.PriorFittedNetworkV2.predictive_mixture_moments_and_affine
#print axioms CascadeVNext.PriorFittedNetworkV2.antithetic_orthonormal_cubature_moments
#print axioms CascadeVNext.PriorFittedNetworkV2.variance_split_discarded_covariance_bound
#print axioms CascadeVNext.PriorFittedNetworkV2.duplicate_latent_independent_emission_gap
#print axioms CascadeVNext.PriorFittedNetworkV2.scale_mixture_second_and_fourth_moments
#print axioms CascadeVNext.PriorFittedNetworkV2.gaussian_schur_projectivity
#print axioms CascadeVNext.PriorFittedNetworkV2.ar1_whitening_and_conditional_covariance
#print axioms CascadeVNext.PriorFittedNetworkV2.continuous_rank_coupling_preserves_marginals
#print axioms CascadeVNext.PriorFittedNetworkV2.protected_mixture_log_regret_bound
#print axioms CascadeVNext.PriorFittedNetworkV2.ar1_covariance_spectral_floor
#print axioms CascadeVNext.PriorFittedNetworkV2.polynomial_kernel_psd

-- SBI fast runtime identities (6)
example : CascadeVNext.SbiFastRuntimeSpec.student_t3_cdf_deriv :=
  CascadeVNext.SbiFastRuntime.student_t3_cdf_deriv
example : CascadeVNext.SbiFastRuntimeSpec.student_t3_cdf_properties :=
  CascadeVNext.SbiFastRuntime.student_t3_cdf_properties
example : CascadeVNext.SbiFastRuntimeSpec.student_t3_tail_inv_formula :=
  CascadeVNext.SbiFastRuntime.student_t3_tail_inv_formula
example : CascadeVNext.SbiFastRuntimeSpec.student_t1_cdf_properties :=
  CascadeVNext.SbiFastRuntime.student_t1_cdf_properties
example : CascadeVNext.SbiFastRuntimeSpec.cap_block_csir_context_caching :=
  CascadeVNext.SbiFastRuntime.cap_block_csir_context_caching
example : CascadeVNext.SbiFastRuntimeSpec.tailflow_factorized_ratio_layer :=
  CascadeVNext.SbiFastRuntime.tailflow_factorized_ratio_layer

#print axioms CascadeVNext.SbiFastRuntime.student_t3_cdf_deriv
#print axioms CascadeVNext.SbiFastRuntime.student_t3_cdf_properties
#print axioms CascadeVNext.SbiFastRuntime.student_t3_tail_inv_formula
#print axioms CascadeVNext.SbiFastRuntime.student_t1_cdf_properties
#print axioms CascadeVNext.SbiFastRuntime.cap_block_csir_context_caching
#print axioms CascadeVNext.SbiFastRuntime.tailflow_factorized_ratio_layer
