import Sbi.Calibration
import Sbi.Pfn.Spec
import Sbi.Pfn.Core
import Sbi.Pfn.V2
import Sbi.Pfn.ArSufficientStats
import Sbi.Pfn.FastRuntimeIdentities

/-! # SBI calibration and epistemic PFN axiom and specification audit -/

-- Calibration, defensive importance sampling and square-root allocation
example : Cascade.Spec.conformal_sorted_rank := Cascade.SbiCalibration.conformal_sorted_rank
example : Cascade.Spec.conformal_contains_iff := Cascade.SbiCalibration.conformal_contains_iff
example : Cascade.Spec.conformal_rank_bounds := Cascade.SbiCalibration.conformal_rank_bounds
example : Cascade.Spec.conformal_count := Cascade.SbiCalibration.conformal_count
example : Cascade.Spec.conformal_coverage := Cascade.SbiCalibration.conformal_coverage
example : Cascade.Spec.cap_log_prob_block := Cascade.SbiCalibration.cap_log_prob_block
example : Cascade.Spec.cap_weight_bounded := Cascade.SbiCalibration.cap_weight_bounded
example : Cascade.Spec.cap_weight_bounded_likelihood := Cascade.SbiCalibration.cap_weight_bounded_likelihood
example : Cascade.Spec.cap_weight_unbiased := Cascade.SbiCalibration.cap_weight_unbiased
example : Cascade.Spec.cap_evidence_unbiased := Cascade.SbiCalibration.cap_evidence_unbiased
example : Cascade.Spec.cap_second_moment := Cascade.SbiCalibration.cap_second_moment
example : Cascade.Spec.sqrt_alloc_simplify := Cascade.SbiCalibration.sqrt_alloc_simplify
example : Cascade.Spec.sqrt_alloc_exact := Cascade.SbiCalibration.sqrt_alloc_exact
example : Cascade.Spec.sqrt_alloc_fresh := Cascade.SbiCalibration.sqrt_alloc_fresh
example : Cascade.Spec.sqrt_alloc_rust_suboptimal := Cascade.SbiCalibration.sqrt_alloc_rust_suboptimal
example : Cascade.Spec.sqrt_alloc_rust_k := Cascade.SbiCalibration.sqrt_alloc_rust_k
example : Cascade.Spec.sqrt_alloc_integer_step := Cascade.SbiCalibration.sqrt_alloc_integer_step

#print axioms Cascade.SbiCalibration.conformal_sorted_rank
#print axioms Cascade.SbiCalibration.conformal_contains_iff
#print axioms Cascade.SbiCalibration.conformal_rank_bounds
#print axioms Cascade.SbiCalibration.conformal_count
#print axioms Cascade.SbiCalibration.conformal_coverage
#print axioms Cascade.SbiCalibration.cap_log_prob_block
#print axioms Cascade.SbiCalibration.cap_weight_bounded
#print axioms Cascade.SbiCalibration.cap_weight_bounded_likelihood
#print axioms Cascade.SbiCalibration.cap_weight_unbiased
#print axioms Cascade.SbiCalibration.cap_evidence_unbiased
#print axioms Cascade.SbiCalibration.cap_second_moment
#print axioms Cascade.SbiCalibration.sqrt_alloc_simplify
#print axioms Cascade.SbiCalibration.sqrt_alloc_exact
#print axioms Cascade.SbiCalibration.sqrt_alloc_fresh
#print axioms Cascade.SbiCalibration.sqrt_alloc_rust_suboptimal
#print axioms Cascade.SbiCalibration.sqrt_alloc_rust_k
#print axioms Cascade.SbiCalibration.sqrt_alloc_integer_step

-- Prior-fitted networks (15)
example : Cascade.PriorFittedNetworkSpec.conditional_log_score := Cascade.PriorFittedNetwork.conditional_log_score
example : Cascade.PriorFittedNetworkSpec.set_predict_equivariant := Cascade.PriorFittedNetwork.set_predict_equivariant
example : Cascade.PriorFittedNetworkSpec.epistemic_projective := Cascade.PriorFittedNetwork.epistemic_projective
example : Cascade.PriorFittedNetworkSpec.epistemic_covariance_sum := Cascade.PriorFittedNetwork.epistemic_covariance_sum
example : Cascade.PriorFittedNetworkSpec.bar_law := Cascade.PriorFittedNetwork.bar_law
example : Cascade.PriorFittedNetworkSpec.partition_log_regret := Cascade.PriorFittedNetwork.partition_log_regret
example : Cascade.PriorFittedNetworkSpec.crps_linear_piece := Cascade.PriorFittedNetwork.crps_linear_piece
example : Cascade.PriorFittedNetworkSpec.crps_lomax_wing := Cascade.PriorFittedNetwork.crps_lomax_wing
example : Cascade.PriorFittedNetworkSpec.positive_affine_predictive := Cascade.PriorFittedNetwork.positive_affine_predictive
example : Cascade.PriorFittedNetworkSpec.dyadic_anchor_simplex := Cascade.PriorFittedNetwork.dyadic_anchor_simplex
example : Cascade.PriorFittedNetworkSpec.unique_ticket := Cascade.PriorFittedNetwork.unique_ticket
example : Cascade.PriorFittedNetworkSpec.dyadic_order_rank := Cascade.PriorFittedNetwork.dyadic_order_rank
example : Cascade.PriorFittedNetworkSpec.integer_tv_iff := Cascade.PriorFittedNetwork.integer_tv_iff
example : Cascade.PriorFittedNetworkSpec.omitted_family_tv := Cascade.PriorFittedNetwork.omitted_family_tv
example : Cascade.PriorFittedNetworkSpec.balanced_coupling_preserves_marginals := Cascade.PriorFittedNetwork.balanced_coupling_preserves_marginals

-- Prior-fitted networks v2 (11)
example : Cascade.PriorFittedNetworkV2Spec.predictive_mixture_moments_and_affine :=
  Cascade.PriorFittedNetworkV2.predictive_mixture_moments_and_affine
example : Cascade.PriorFittedNetworkV2Spec.antithetic_orthonormal_cubature_moments :=
  Cascade.PriorFittedNetworkV2.antithetic_orthonormal_cubature_moments
example : Cascade.PriorFittedNetworkV2Spec.variance_split_discarded_covariance_bound :=
  Cascade.PriorFittedNetworkV2.variance_split_discarded_covariance_bound
example : Cascade.PriorFittedNetworkV2Spec.duplicate_latent_independent_emission_gap :=
  Cascade.PriorFittedNetworkV2.duplicate_latent_independent_emission_gap
example : Cascade.PriorFittedNetworkV2Spec.scale_mixture_second_and_fourth_moments :=
  Cascade.PriorFittedNetworkV2.scale_mixture_second_and_fourth_moments
example : Cascade.PriorFittedNetworkV2Spec.gaussian_schur_projectivity :=
  Cascade.PriorFittedNetworkV2.gaussian_schur_projectivity
example : Cascade.PriorFittedNetworkV2Spec.ar1_whitening_and_conditional_covariance :=
  Cascade.PriorFittedNetworkV2.ar1_whitening_and_conditional_covariance
example : Cascade.PriorFittedNetworkV2Spec.continuous_rank_coupling_preserves_marginals :=
  Cascade.PriorFittedNetworkV2.continuous_rank_coupling_preserves_marginals
example : Cascade.PriorFittedNetworkV2Spec.protected_mixture_log_regret_bound :=
  Cascade.PriorFittedNetworkV2.protected_mixture_log_regret_bound
example : Cascade.PriorFittedNetworkV2Spec.ar1_covariance_spectral_floor :=
  Cascade.PriorFittedNetworkV2.ar1_covariance_spectral_floor
example : Cascade.PriorFittedNetworkV2Spec.polynomial_kernel_psd :=
  Cascade.PriorFittedNetworkV2.polynomial_kernel_psd

#print axioms Cascade.PriorFittedNetwork.conditional_log_score
#print axioms Cascade.PriorFittedNetwork.set_predict_equivariant
#print axioms Cascade.PriorFittedNetwork.epistemic_projective
#print axioms Cascade.PriorFittedNetwork.epistemic_covariance_sum
#print axioms Cascade.PriorFittedNetwork.bar_law
#print axioms Cascade.PriorFittedNetwork.partition_log_regret
#print axioms Cascade.PriorFittedNetwork.crps_linear_piece
#print axioms Cascade.PriorFittedNetwork.crps_lomax_wing
#print axioms Cascade.PriorFittedNetwork.positive_affine_predictive
#print axioms Cascade.PriorFittedNetwork.dyadic_anchor_simplex
#print axioms Cascade.PriorFittedNetwork.unique_ticket
#print axioms Cascade.PriorFittedNetwork.dyadic_order_rank
#print axioms Cascade.PriorFittedNetwork.integer_tv_iff
#print axioms Cascade.PriorFittedNetwork.omitted_family_tv
#print axioms Cascade.PriorFittedNetwork.balanced_coupling_preserves_marginals

#print axioms Cascade.PriorFittedNetworkV2.predictive_mixture_moments_and_affine
#print axioms Cascade.PriorFittedNetworkV2.antithetic_orthonormal_cubature_moments
#print axioms Cascade.PriorFittedNetworkV2.variance_split_discarded_covariance_bound
#print axioms Cascade.PriorFittedNetworkV2.duplicate_latent_independent_emission_gap
#print axioms Cascade.PriorFittedNetworkV2.scale_mixture_second_and_fourth_moments
#print axioms Cascade.PriorFittedNetworkV2.gaussian_schur_projectivity
#print axioms Cascade.PriorFittedNetworkV2.ar1_whitening_and_conditional_covariance
#print axioms Cascade.PriorFittedNetworkV2.continuous_rank_coupling_preserves_marginals
#print axioms Cascade.PriorFittedNetworkV2.protected_mixture_log_regret_bound
#print axioms Cascade.PriorFittedNetworkV2.ar1_covariance_spectral_floor
#print axioms Cascade.PriorFittedNetworkV2.polynomial_kernel_psd


-- AR(1) sufficient-statistic telescoping, quadratic-form expansion, and Student-t caching
#print axioms Cascade.ArSufficientStats.ar1_Q2_eq_sub
#print axioms Cascade.ArSufficientStats.ar1_energy_sufficient_stats
#print axioms Cascade.ArSufficientStats.ar1_energy_nonneg
#print axioms Cascade.ArSufficientStats.gramMat_isSymm
#print axioms Cascade.ArSufficientStats.lag1SymMat_isSymm
#print axioms Cascade.ArSufficientStats.innerGramMat_isSymm
#print axioms Cascade.ArSufficientStats.ar1_Q0_quadratic_expansion
#print axioms Cascade.ArSufficientStats.ar1_Q1_quadratic_expansion
#print axioms Cascade.ArSufficientStats.ar1_Q2_quadratic_expansion
#print axioms Cascade.ArSufficientStats.ar1CombinedMat_isSymm
#print axioms Cascade.ArSufficientStats.ar1_energy_quadratic_form
#print axioms Cascade.ArSufficientStats.student_t_cached_log_prob_eq



-- SBI fast runtime identities (6)
example : Cascade.SbiFastRuntimeSpec.student_t3_cdf_deriv :=
  Cascade.SbiFastRuntime.student_t3_cdf_deriv
example : Cascade.SbiFastRuntimeSpec.student_t3_cdf_properties :=
  Cascade.SbiFastRuntime.student_t3_cdf_properties
example : Cascade.SbiFastRuntimeSpec.student_t3_tail_inv_formula :=
  Cascade.SbiFastRuntime.student_t3_tail_inv_formula
example : Cascade.SbiFastRuntimeSpec.student_t1_cdf_properties :=
  Cascade.SbiFastRuntime.student_t1_cdf_properties
example : Cascade.SbiFastRuntimeSpec.cap_block_csir_context_caching :=
  Cascade.SbiFastRuntime.cap_block_csir_context_caching
example : Cascade.SbiFastRuntimeSpec.tailflow_factorized_ratio_layer :=
  Cascade.SbiFastRuntime.tailflow_factorized_ratio_layer

#print axioms Cascade.SbiFastRuntime.student_t3_cdf_deriv
#print axioms Cascade.SbiFastRuntime.student_t3_cdf_properties
#print axioms Cascade.SbiFastRuntime.student_t3_tail_inv_formula
#print axioms Cascade.SbiFastRuntime.student_t1_cdf_properties
#print axioms Cascade.SbiFastRuntime.cap_block_csir_context_caching
#print axioms Cascade.SbiFastRuntime.tailflow_factorized_ratio_layer
