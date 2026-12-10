import CascadeVNext.Phase3Pilot
import CascadeVNext.Phase3Cascade
import CascadeVNext.Phase3OptBounds
import CascadeVNext.Phase3BayesTheory
import CascadeVNext.Phase3CascadeDeep
import CascadeVNext.Phase3ExpFamily
import CascadeVNext.Phase3BayesMore
import CascadeVNext.Phase3CascadeVNext
import CascadeVNext.Phase3DecisionTheory
import CascadeVNext.Phase3InfoGeom
import CascadeVNext.Phase3CascadeBounds
import CascadeVNext.Phase3Asymptotics

/-!
# Cascade vNext Phase 3 — Consolidated Axiom & Spec-Type Audit (94 Theorems)

Every declaration below is checked for exact frozen-spec type equality via
`example : <SpecProp> := <Theorem>` and audited with `#print axioms`.
Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

-- Pilot (6)
example : CascadeVNext.Phase3PilotSpec.defensive_ess_floor_general := CascadeVNext.defensive_ess_floor_general
example : CascadeVNext.Phase3PilotSpec.is_kahn_marshall_optimal := CascadeVNext.is_kahn_marshall_optimal
example : CascadeVNext.Phase3PilotSpec.tv_le_half_sqrt_chi2 := CascadeVNext.tv_le_half_sqrt_chi2
example : CascadeVNext.Phase3PilotSpec.suwa_todo_kernel_invariant := CascadeVNext.suwa_todo_kernel_invariant
example : CascadeVNext.Phase3PilotSpec.stratified_rao_blackwell_pythagoras := CascadeVNext.stratified_rao_blackwell_pythagoras
example : CascadeVNext.Phase3PilotSpec.feynman_poe_dirichlet_norm_two := CascadeVNext.feynman_poe_dirichlet_norm_two

-- Wave 1 Batch A: Cascade Holes & Optimality (8)
example : CascadeVNext.Phase3CascadeSpec.defensive_domination_ess_tv := CascadeVNext.defensive_domination_ess_tv
example : CascadeVNext.Phase3CascadeSpec.second_moment_reweight_monotone := CascadeVNext.second_moment_reweight_monotone
example : CascadeVNext.Phase3CascadeSpec.poe_beta_transform_pushforward := CascadeVNext.poe_beta_transform_pushforward
example : CascadeVNext.Phase3CascadeSpec.feynman_poe_dirichlet_norm_three := CascadeVNext.feynman_poe_dirichlet_norm_three
example : CascadeVNext.Phase3CascadeSpec.coupled_mcmc_unbiased_telescoping := CascadeVNext.coupled_mcmc_unbiased_telescoping
example : CascadeVNext.Phase3CascadeSpec.mh_detailed_balance_invariant := CascadeVNext.mh_detailed_balance_invariant
example : CascadeVNext.Phase3CascadeSpec.tempering_log_z_convex := CascadeVNext.tempering_log_z_convex
example : CascadeVNext.Phase3CascadeSpec.tempering_path_cauchy_schwarz_optimal := CascadeVNext.tempering_path_cauchy_schwarz_optimal

-- Wave 1 Batch B: Optimality & Error Bounds (8)
example : CascadeVNext.Phase3OptBoundsSpec.posterior_mean_minimizes_mse := CascadeVNext.posterior_mean_minimizes_mse
example : CascadeVNext.Phase3OptBoundsSpec.posterior_median_minimizes_mae := CascadeVNext.posterior_median_minimizes_mae
example : CascadeVNext.Phase3OptBoundsSpec.kl_nonneg_densities := CascadeVNext.kl_nonneg_densities
example : CascadeVNext.Phase3OptBoundsSpec.elbo_plus_kl_eq_log_evidence := CascadeVNext.elbo_plus_kl_eq_log_evidence
example : CascadeVNext.Phase3OptBoundsSpec.kish_ess_bounds := CascadeVNext.kish_ess_bounds
example : CascadeVNext.Phase3OptBoundsSpec.control_variate_optimal_beta := CascadeVNext.control_variate_optimal_beta
example : CascadeVNext.Phase3OptBoundsSpec.antithetic_variance_reduction := CascadeVNext.antithetic_variance_reduction
example : CascadeVNext.Phase3OptBoundsSpec.chi2_dpi_finite := CascadeVNext.chi2_dpi_finite

-- Wave 1 Batch C: Bayesian Statistics Theory Stack (8)
example : CascadeVNext.Phase3BayesTheorySpec.normal_normal_conjugate_update := CascadeVNext.normal_normal_conjugate_update
example : CascadeVNext.Phase3BayesTheorySpec.beta_binomial_conjugate_mean := CascadeVNext.beta_binomial_conjugate_mean
example : CascadeVNext.Phase3BayesTheorySpec.gamma_poisson_conjugate_update := CascadeVNext.gamma_poisson_conjugate_update
example : CascadeVNext.Phase3BayesTheorySpec.hellinger_tv_sandwich := CascadeVNext.hellinger_tv_sandwich
example : CascadeVNext.Phase3BayesTheorySpec.log_zhat_jensen_bias := CascadeVNext.log_zhat_jensen_bias
example : CascadeVNext.Phase3BayesTheorySpec.gaussian_1d_kl_closed_form := CascadeVNext.gaussian_1d_kl_closed_form
example : CascadeVNext.Phase3BayesTheorySpec.mutual_info_nonneg_finite := CascadeVNext.mutual_info_nonneg_finite
example : CascadeVNext.Phase3BayesTheorySpec.bayes_rule_finite_normalization := CascadeVNext.bayes_rule_finite_normalization

-- Wave 2 Batch D: MCMC Convergence, Spectral Gaps & Peskun Ordering (8)
example : CascadeVNext.Phase3CascadeDeepSpec.dobrushin_tv_contraction := CascadeVNext.dobrushin_tv_contraction
example : CascadeVNext.Phase3CascadeDeepSpec.reversible_self_adjoint_l2 := CascadeVNext.reversible_self_adjoint_l2
example : CascadeVNext.Phase3CascadeDeepSpec.spectral_gap_variance_decay := CascadeVNext.spectral_gap_variance_decay
example : CascadeVNext.Phase3CascadeDeepSpec.peskun_tierney_dirichlet_order := CascadeVNext.peskun_tierney_dirichlet_order
example : CascadeVNext.Phase3CascadeDeepSpec.barker_vs_mh_peskun := CascadeVNext.barker_vs_mh_peskun
example : CascadeVNext.Phase3CascadeDeepSpec.smc_ess_tempering_curvature := CascadeVNext.smc_ess_tempering_curvature
example : CascadeVNext.Phase3CascadeDeepSpec.is_variance_chi2_identity := CascadeVNext.is_variance_chi2_identity
example : CascadeVNext.Phase3CascadeDeepSpec.parallel_tempering_swap_detailed_balance := CascadeVNext.parallel_tempering_swap_detailed_balance

-- Wave 2 Batch E: Exponential Families, Fisher Info & Concentration (8)
example : CascadeVNext.Phase3ExpFamilySpec.exp_family_log_partition_deriv := CascadeVNext.exp_family_log_partition_deriv
example : CascadeVNext.Phase3ExpFamilySpec.exp_family_kl_bregman := CascadeVNext.exp_family_kl_bregman
example : CascadeVNext.Phase3ExpFamilySpec.cramer_rao_finite_score := CascadeVNext.cramer_rao_finite_score
example : CascadeVNext.Phase3ExpFamilySpec.chebyshev_inequality_prob := CascadeVNext.chebyshev_inequality_prob
example : CascadeVNext.Phase3ExpFamilySpec.chernoff_mgf_bound := CascadeVNext.chernoff_mgf_bound
example : CascadeVNext.Phase3ExpFamilySpec.jensen_convex_finite := CascadeVNext.jensen_convex_finite
example : CascadeVNext.Phase3ExpFamilySpec.am_gm_weighted_finite := CascadeVNext.am_gm_weighted_finite
example : CascadeVNext.Phase3ExpFamilySpec.renyi_monotone_order_2_kl := CascadeVNext.renyi_monotone_order_2_kl

-- Wave 2 Batch F: Bayesian Decision & Information Theory (8)
example : CascadeVNext.Phase3BayesMoreSpec.kl_pinsker_two_state := CascadeVNext.kl_pinsker_two_state
example : CascadeVNext.Phase3BayesMoreSpec.jeffreys_prior_reparam_invariant := CascadeVNext.jeffreys_prior_reparam_invariant
example : CascadeVNext.Phase3BayesMoreSpec.bayes_factor_transitivity := CascadeVNext.bayes_factor_transitivity
example : CascadeVNext.Phase3BayesMoreSpec.dirichlet_multinomial_posterior_mean := CascadeVNext.dirichlet_multinomial_posterior_mean
example : CascadeVNext.Phase3BayesMoreSpec.inverse_gamma_normal_variance_update := CascadeVNext.inverse_gamma_normal_variance_update
example : CascadeVNext.Phase3BayesMoreSpec.law_of_total_variance_finite := CascadeVNext.law_of_total_variance_finite
example : CascadeVNext.Phase3BayesMoreSpec.kl_chain_rule_finite := CascadeVNext.kl_chain_rule_finite
example : CascadeVNext.Phase3BayesMoreSpec.f_divergence_nonneg_finite := CascadeVNext.f_divergence_nonneg_finite

-- Wave 3 Batch G: Bridge Sampling, MLMC, Stein, Resampling, Laplace & AIS (8)
example : CascadeVNext.Phase3CascadeVNextSpec.optimal_bridge_sampling_mse := CascadeVNext.optimal_bridge_sampling_mse
example : CascadeVNext.Phase3CascadeVNextSpec.multilevel_mc_optimal_allocation := CascadeVNext.multilevel_mc_optimal_allocation
example : CascadeVNext.Phase3CascadeVNextSpec.stein_gaussian_identity_1d := CascadeVNext.stein_gaussian_identity_1d
example : CascadeVNext.Phase3CascadeVNextSpec.residual_resampling_variance_le_multinomial := CascadeVNext.residual_resampling_variance_le_multinomial
example : CascadeVNext.Phase3CascadeVNextSpec.log_concave_superlevel_convex := CascadeVNext.log_concave_superlevel_convex
example : CascadeVNext.Phase3CascadeVNextSpec.laplace_quadratic_sandwich := CascadeVNext.laplace_quadratic_sandwich
example : CascadeVNext.Phase3CascadeVNextSpec.f_divergence_dpi_finite := CascadeVNext.f_divergence_dpi_finite
example : CascadeVNext.Phase3CascadeVNextSpec.tempered_ais_jarzynski_unbiased := CascadeVNext.tempered_ais_jarzynski_unbiased

-- Wave 3 Batch H: Bayesian Decision Theory & Proper Scoring Rules (8)
example : CascadeVNext.Phase3DecisionTheorySpec.brier_score_strictly_proper := CascadeVNext.Phase3DecisionTheory.brier_score_strictly_proper
example : CascadeVNext.Phase3DecisionTheorySpec.log_score_strictly_proper := CascadeVNext.Phase3DecisionTheory.log_score_strictly_proper
example : CascadeVNext.Phase3DecisionTheorySpec.bayes_risk_optimal_action_finite := CascadeVNext.Phase3DecisionTheory.bayes_risk_optimal_action_finite
example : CascadeVNext.Phase3DecisionTheorySpec.minimax_le_bayes_risk := CascadeVNext.Phase3DecisionTheory.minimax_le_bayes_risk
example : CascadeVNext.Phase3DecisionTheorySpec.quantile_loss_pinball_optimal := CascadeVNext.Phase3DecisionTheory.quantile_loss_pinball_optimal
example : CascadeVNext.Phase3DecisionTheorySpec.quadratic_loss_vector_mean := CascadeVNext.Phase3DecisionTheory.quadratic_loss_vector_mean
example : CascadeVNext.Phase3DecisionTheorySpec.brier_calibration_refinement_finite := CascadeVNext.Phase3DecisionTheory.brier_calibration_refinement_finite
example : CascadeVNext.Phase3DecisionTheorySpec.rao_blackwell_convex_loss_finite := CascadeVNext.Phase3DecisionTheory.rao_blackwell_convex_loss_finite

-- Wave 3 Batch I: Entropy, Divergences & Sub-Gaussian Concentration (8)
example : CascadeVNext.Phase3InfoGeomSpec.shannon_entropy_bounds_finite := CascadeVNext.Phase3InfoGeom.shannon_entropy_bounds_finite
example : CascadeVNext.Phase3InfoGeomSpec.conditioning_reduces_entropy_finite := CascadeVNext.Phase3InfoGeom.conditioning_reduces_entropy_finite
example : CascadeVNext.Phase3InfoGeomSpec.subadditivity_entropy_finite := CascadeVNext.Phase3InfoGeom.subadditivity_entropy_finite
example : CascadeVNext.Phase3InfoGeomSpec.js_divergence_symmetric_bounded := CascadeVNext.Phase3InfoGeom.js_divergence_symmetric_bounded
example : CascadeVNext.Phase3InfoGeomSpec.hoeffding_lemma_bounded_rv := CascadeVNext.Phase3InfoGeom.hoeffding_lemma_bounded_rv
example : CascadeVNext.Phase3InfoGeomSpec.subgaussian_tail_bound := CascadeVNext.Phase3InfoGeom.subgaussian_tail_bound
example : CascadeVNext.Phase3InfoGeomSpec.total_variation_metric_finite := CascadeVNext.Phase3InfoGeom.total_variation_metric_finite
example : CascadeVNext.Phase3InfoGeomSpec.hellinger_le_half_chi2 := CascadeVNext.Phase3InfoGeom.hellinger_le_half_chi2

-- Wave 4 Batch J: Cascade Quantitative Error & Geometry Bounds (8)
example : CascadeVNext.Phase3CascadeBoundsSpec.snis_ratio_error_envelope := CascadeVNext.Phase3CascadeBounds.snis_ratio_error_envelope
example : CascadeVNext.Phase3CascadeBoundsSpec.harmonic_mean_estimator_upward_bias := CascadeVNext.Phase3CascadeBounds.harmonic_mean_estimator_upward_bias
example : CascadeVNext.Phase3CascadeBoundsSpec.gelman_rubin_anova_identity := CascadeVNext.Phase3CascadeBounds.gelman_rubin_anova_identity
example : CascadeVNext.Phase3CascadeBoundsSpec.mixture_chi2_convex_in_alpha := CascadeVNext.Phase3CascadeBounds.mixture_chi2_convex_in_alpha
example : CascadeVNext.Phase3CascadeBoundsSpec.involutive_hmc_detailed_balance := CascadeVNext.Phase3CascadeBounds.involutive_hmc_detailed_balance
example : CascadeVNext.Phase3CascadeBoundsSpec.smc_log_evidence_telescoping := CascadeVNext.Phase3CascadeBounds.smc_log_evidence_telescoping
example : CascadeVNext.Phase3CascadeBoundsSpec.poe_precision_pd_loewner := CascadeVNext.Phase3CascadeBounds.poe_precision_pd_loewner
example : CascadeVNext.Phase3CascadeBoundsSpec.wasserstein1_le_diam_mul_tv := CascadeVNext.Phase3CascadeBounds.wasserstein1_le_diam_mul_tv

-- Wave 4 Batch K: Bayesian Asymptotics, DPI & Variance Bounds (8)
example : CascadeVNext.Phase3AsymptoticsSpec.bernstein_von_mises_normal_variance := CascadeVNext.Phase3Asymptotics.bernstein_von_mises_normal_variance
example : CascadeVNext.Phase3AsymptoticsSpec.posterior_consistency_normal_mse := CascadeVNext.Phase3Asymptotics.posterior_consistency_normal_mse
example : CascadeVNext.Phase3AsymptoticsSpec.kl_data_processing_finite := CascadeVNext.Phase3Asymptotics.kl_data_processing_finite
example : CascadeVNext.Phase3AsymptoticsSpec.tv_data_processing_finite := CascadeVNext.Phase3Asymptotics.tv_data_processing_finite
example : CascadeVNext.Phase3AsymptoticsSpec.cauchy_schwarz_cov_bound := CascadeVNext.Phase3Asymptotics.cauchy_schwarz_cov_bound
example : CascadeVNext.Phase3AsymptoticsSpec.variance_sum_uncorrelated := CascadeVNext.Phase3Asymptotics.variance_sum_uncorrelated
example : CascadeVNext.Phase3AsymptoticsSpec.popoviciu_variance_bound := CascadeVNext.Phase3Asymptotics.popoviciu_variance_bound
example : CascadeVNext.Phase3AsymptoticsSpec.dirichlet_marginal_variance_sum := CascadeVNext.Phase3Asymptotics.dirichlet_marginal_variance_sum

#print axioms CascadeVNext.defensive_ess_floor_general
#print axioms CascadeVNext.is_kahn_marshall_optimal
#print axioms CascadeVNext.tv_le_half_sqrt_chi2
#print axioms CascadeVNext.suwa_todo_kernel_invariant
#print axioms CascadeVNext.stratified_rao_blackwell_pythagoras
#print axioms CascadeVNext.feynman_poe_dirichlet_norm_two
#print axioms CascadeVNext.defensive_domination_ess_tv
#print axioms CascadeVNext.second_moment_reweight_monotone
#print axioms CascadeVNext.poe_beta_transform_pushforward
#print axioms CascadeVNext.feynman_poe_dirichlet_norm_three
#print axioms CascadeVNext.coupled_mcmc_unbiased_telescoping
#print axioms CascadeVNext.mh_detailed_balance_invariant
#print axioms CascadeVNext.tempering_log_z_convex
#print axioms CascadeVNext.tempering_path_cauchy_schwarz_optimal
#print axioms CascadeVNext.posterior_mean_minimizes_mse
#print axioms CascadeVNext.posterior_median_minimizes_mae
#print axioms CascadeVNext.kl_nonneg_densities
#print axioms CascadeVNext.elbo_plus_kl_eq_log_evidence
#print axioms CascadeVNext.kish_ess_bounds
#print axioms CascadeVNext.control_variate_optimal_beta
#print axioms CascadeVNext.antithetic_variance_reduction
#print axioms CascadeVNext.chi2_dpi_finite
#print axioms CascadeVNext.normal_normal_conjugate_update
#print axioms CascadeVNext.beta_binomial_conjugate_mean
#print axioms CascadeVNext.gamma_poisson_conjugate_update
#print axioms CascadeVNext.hellinger_tv_sandwich
#print axioms CascadeVNext.log_zhat_jensen_bias
#print axioms CascadeVNext.gaussian_1d_kl_closed_form
#print axioms CascadeVNext.mutual_info_nonneg_finite
#print axioms CascadeVNext.bayes_rule_finite_normalization
#print axioms CascadeVNext.dobrushin_tv_contraction
#print axioms CascadeVNext.reversible_self_adjoint_l2
#print axioms CascadeVNext.spectral_gap_variance_decay
#print axioms CascadeVNext.peskun_tierney_dirichlet_order
#print axioms CascadeVNext.barker_vs_mh_peskun
#print axioms CascadeVNext.smc_ess_tempering_curvature
#print axioms CascadeVNext.is_variance_chi2_identity
#print axioms CascadeVNext.parallel_tempering_swap_detailed_balance
#print axioms CascadeVNext.exp_family_log_partition_deriv
#print axioms CascadeVNext.exp_family_kl_bregman
#print axioms CascadeVNext.cramer_rao_finite_score
#print axioms CascadeVNext.chebyshev_inequality_prob
#print axioms CascadeVNext.chernoff_mgf_bound
#print axioms CascadeVNext.jensen_convex_finite
#print axioms CascadeVNext.am_gm_weighted_finite
#print axioms CascadeVNext.renyi_monotone_order_2_kl
#print axioms CascadeVNext.kl_pinsker_two_state
#print axioms CascadeVNext.jeffreys_prior_reparam_invariant
#print axioms CascadeVNext.bayes_factor_transitivity
#print axioms CascadeVNext.dirichlet_multinomial_posterior_mean
#print axioms CascadeVNext.inverse_gamma_normal_variance_update
#print axioms CascadeVNext.law_of_total_variance_finite
#print axioms CascadeVNext.kl_chain_rule_finite
#print axioms CascadeVNext.f_divergence_nonneg_finite
#print axioms CascadeVNext.optimal_bridge_sampling_mse
#print axioms CascadeVNext.multilevel_mc_optimal_allocation
#print axioms CascadeVNext.stein_gaussian_identity_1d
#print axioms CascadeVNext.residual_resampling_variance_le_multinomial
#print axioms CascadeVNext.log_concave_superlevel_convex
#print axioms CascadeVNext.laplace_quadratic_sandwich
#print axioms CascadeVNext.f_divergence_dpi_finite
#print axioms CascadeVNext.tempered_ais_jarzynski_unbiased
#print axioms CascadeVNext.Phase3DecisionTheory.brier_score_strictly_proper
#print axioms CascadeVNext.Phase3DecisionTheory.log_score_strictly_proper
#print axioms CascadeVNext.Phase3DecisionTheory.bayes_risk_optimal_action_finite
#print axioms CascadeVNext.Phase3DecisionTheory.minimax_le_bayes_risk
#print axioms CascadeVNext.Phase3DecisionTheory.quantile_loss_pinball_optimal
#print axioms CascadeVNext.Phase3DecisionTheory.quadratic_loss_vector_mean
#print axioms CascadeVNext.Phase3DecisionTheory.brier_calibration_refinement_finite
#print axioms CascadeVNext.Phase3DecisionTheory.rao_blackwell_convex_loss_finite
#print axioms CascadeVNext.Phase3InfoGeom.shannon_entropy_bounds_finite
#print axioms CascadeVNext.Phase3InfoGeom.conditioning_reduces_entropy_finite
#print axioms CascadeVNext.Phase3InfoGeom.subadditivity_entropy_finite
#print axioms CascadeVNext.Phase3InfoGeom.js_divergence_symmetric_bounded
#print axioms CascadeVNext.Phase3InfoGeom.hoeffding_lemma_bounded_rv
#print axioms CascadeVNext.Phase3InfoGeom.subgaussian_tail_bound
#print axioms CascadeVNext.Phase3InfoGeom.total_variation_metric_finite
#print axioms CascadeVNext.Phase3InfoGeom.hellinger_le_half_chi2
#print axioms CascadeVNext.Phase3CascadeBounds.snis_ratio_error_envelope
#print axioms CascadeVNext.Phase3CascadeBounds.harmonic_mean_estimator_upward_bias
#print axioms CascadeVNext.Phase3CascadeBounds.gelman_rubin_anova_identity
#print axioms CascadeVNext.Phase3CascadeBounds.mixture_chi2_convex_in_alpha
#print axioms CascadeVNext.Phase3CascadeBounds.involutive_hmc_detailed_balance
#print axioms CascadeVNext.Phase3CascadeBounds.smc_log_evidence_telescoping
#print axioms CascadeVNext.Phase3CascadeBounds.poe_precision_pd_loewner
#print axioms CascadeVNext.Phase3CascadeBounds.wasserstein1_le_diam_mul_tv
#print axioms CascadeVNext.Phase3Asymptotics.bernstein_von_mises_normal_variance
#print axioms CascadeVNext.Phase3Asymptotics.posterior_consistency_normal_mse
#print axioms CascadeVNext.Phase3Asymptotics.kl_data_processing_finite
#print axioms CascadeVNext.Phase3Asymptotics.tv_data_processing_finite
#print axioms CascadeVNext.Phase3Asymptotics.cauchy_schwarz_cov_bound
#print axioms CascadeVNext.Phase3Asymptotics.variance_sum_uncorrelated
#print axioms CascadeVNext.Phase3Asymptotics.popoviciu_variance_bound
#print axioms CascadeVNext.Phase3Asymptotics.dirichlet_marginal_variance_sum
