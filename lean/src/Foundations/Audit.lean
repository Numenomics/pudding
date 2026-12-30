import Foundations.PilotProposal
import Foundations.Posterior
import Foundations.Pilot
import Foundations.Cascade
import Foundations.OptBounds
import Foundations.BayesTheory
import Foundations.CascadeDeep
import Foundations.ExpFamily
import Foundations.BayesMore
import Foundations.CascadeBridge
import Foundations.DecisionTheory
import Foundations.InfoGeom
import Foundations.CascadeBounds
import Foundations.Asymptotics
import Foundations.BayesianCore
import Foundations.CascadeDeepV2
import Foundations.MeasureMCT
import Foundations.MCMCErgodic
import Foundations.BayesInference
import Foundations.Concentration
import Foundations.Variational
import Foundations.SMCAndResampling
import Foundations.ProbMatrix
import Foundations.LangevinDiffusion
import Foundations.SequentialBayes
import Foundations.NonparamAndKernel
import Foundations.CurvedPmr
import Foundations.IrCharts
import Foundations.PseudoMarginalAsis
import Foundations.CellAggregation
import Foundations.HierWiringSpec
import Foundations.HierWiring
import Foundations.RosenbrockHsgpSpec
import Foundations.RosenbrockHsgp
import Foundations.GpCertSpec
import Foundations.GpCert
import Foundations.AtlasSotaSpec
import Foundations.AtlasSota
import Foundations.HighDBnnSpec
import Foundations.HighDBnn
import Foundations.RqmcPolishSpec
import Foundations.RqmcPolish
import Foundations.MciBarker
import Foundations.ShearStein
import Foundations.SymmetryNrpt
import Foundations.Hierarchical
import Foundations.MethodOpt
import Foundations.MetricAndSbi
import Foundations.QuantitativeSbc
import Foundations.Transform
import Foundations.LgoMarginalizationDpi

/-!
# Foundations axiom and specification audit

Each `example` checks a theorem against its specification. The axiom audit also
covers theorems stated directly in the proof files. Forwarding aliases and helper
lemmas are omitted from the list.
Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
-- Pilot (6)
example : Cascade.Phase3PilotSpec.defensive_ess_floor_general := Cascade.defensive_ess_floor_general
example : Cascade.Phase3PilotSpec.is_kahn_marshall_optimal := Cascade.is_kahn_marshall_optimal
example : Cascade.Phase3PilotSpec.tv_le_half_sqrt_chi2 := Cascade.tv_le_half_sqrt_chi2
example : Cascade.Phase3PilotSpec.suwa_todo_kernel_invariant := Cascade.suwa_todo_kernel_invariant
example : Cascade.Phase3PilotSpec.stratified_rao_blackwell_pythagoras := Cascade.stratified_rao_blackwell_pythagoras
example : Cascade.Phase3PilotSpec.feynman_poe_dirichlet_norm_two := Cascade.feynman_poe_dirichlet_norm_two

-- Wave 1 Batch A: Cascade Holes & Optimality (8)
example : Cascade.Phase3CascadeSpec.defensive_domination_ess_tv := Cascade.defensive_domination_ess_tv
example : Cascade.Phase3CascadeSpec.second_moment_reweight_monotone := Cascade.second_moment_reweight_monotone
example : Cascade.Phase3CascadeSpec.poe_beta_transform_pushforward := Cascade.poe_beta_transform_pushforward
example : Cascade.Phase3CascadeSpec.feynman_poe_dirichlet_norm_three := Cascade.feynman_poe_dirichlet_norm_three
example : Cascade.Phase3CascadeSpec.coupled_mcmc_unbiased_telescoping := Cascade.coupled_mcmc_unbiased_telescoping
example : Cascade.Phase3CascadeSpec.mh_detailed_balance_invariant := Cascade.mh_detailed_balance_invariant
example : Cascade.Phase3CascadeSpec.tempering_log_z_convex := Cascade.tempering_log_z_convex
example : Cascade.Phase3CascadeSpec.tempering_path_cauchy_schwarz_optimal := Cascade.tempering_path_cauchy_schwarz_optimal

-- Wave 1 Batch B: Optimality & Error Bounds (8)
example : Cascade.Phase3OptBoundsSpec.posterior_mean_minimizes_mse := Cascade.posterior_mean_minimizes_mse
example : Cascade.Phase3OptBoundsSpec.posterior_median_minimizes_mae := Cascade.posterior_median_minimizes_mae
example : Cascade.Phase3OptBoundsSpec.kl_nonneg_densities := Cascade.kl_nonneg_densities
example : Cascade.Phase3OptBoundsSpec.elbo_plus_kl_eq_log_evidence := Cascade.elbo_plus_kl_eq_log_evidence
example : Cascade.Phase3OptBoundsSpec.kish_ess_bounds := Cascade.kish_ess_bounds
example : Cascade.Phase3OptBoundsSpec.control_variate_optimal_beta := Cascade.control_variate_optimal_beta
example : Cascade.Phase3OptBoundsSpec.antithetic_variance_reduction := Cascade.antithetic_variance_reduction
example : Cascade.Phase3OptBoundsSpec.chi2_dpi_finite := Cascade.chi2_dpi_finite

-- Wave 1 Batch C: Bayesian Statistics Theory Stack (8)
example : Cascade.Phase3BayesTheorySpec.normal_normal_conjugate_update := Cascade.normal_normal_conjugate_update
example : Cascade.Phase3BayesTheorySpec.beta_binomial_conjugate_mean := Cascade.beta_binomial_conjugate_mean
example : Cascade.Phase3BayesTheorySpec.gamma_poisson_conjugate_update := Cascade.gamma_poisson_conjugate_update
example : Cascade.Phase3BayesTheorySpec.hellinger_tv_sandwich := Cascade.hellinger_tv_sandwich
example : Cascade.Phase3BayesTheorySpec.log_zhat_jensen_bias := Cascade.log_zhat_jensen_bias
example : Cascade.Phase3BayesTheorySpec.gaussian_1d_kl_closed_form := Cascade.gaussian_1d_kl_closed_form
example : Cascade.Phase3BayesTheorySpec.mutual_info_nonneg_finite := Cascade.mutual_info_nonneg_finite
example : Cascade.Phase3BayesTheorySpec.bayes_rule_finite_normalization := Cascade.bayes_rule_finite_normalization

-- Wave 2 Batch D: MCMC Convergence, Spectral Gaps & Peskun Ordering (8)
example : Cascade.Phase3CascadeDeepSpec.dobrushin_tv_contraction := Cascade.dobrushin_tv_contraction
example : Cascade.Phase3CascadeDeepSpec.reversible_self_adjoint_l2 := Cascade.reversible_self_adjoint_l2
example : Cascade.Phase3CascadeDeepSpec.spectral_gap_variance_decay := Cascade.spectral_gap_variance_decay
example : Cascade.Phase3CascadeDeepSpec.peskun_tierney_dirichlet_order := Cascade.peskun_tierney_dirichlet_order
example : Cascade.Phase3CascadeDeepSpec.barker_vs_mh_peskun := Cascade.barker_vs_mh_peskun
example : Cascade.Phase3CascadeDeepSpec.smc_ess_tempering_curvature := Cascade.smc_ess_tempering_curvature
example : Cascade.Phase3CascadeDeepSpec.is_variance_chi2_identity := Cascade.is_variance_chi2_identity
example : Cascade.Phase3CascadeDeepSpec.parallel_tempering_swap_detailed_balance := Cascade.parallel_tempering_swap_detailed_balance

-- Wave 2 Batch E: Exponential Families, Fisher Info & Concentration (8)
example : Cascade.Phase3ExpFamilySpec.exp_family_log_partition_deriv := Cascade.exp_family_log_partition_deriv
example : Cascade.Phase3ExpFamilySpec.exp_family_kl_bregman := Cascade.exp_family_kl_bregman
example : Cascade.Phase3ExpFamilySpec.cramer_rao_finite_score := Cascade.cramer_rao_finite_score
example : Cascade.Phase3ExpFamilySpec.chebyshev_inequality_prob := Cascade.chebyshev_inequality_prob
example : Cascade.Phase3ExpFamilySpec.chernoff_mgf_bound := Cascade.chernoff_mgf_bound
example : Cascade.Phase3ExpFamilySpec.jensen_convex_finite := Cascade.jensen_convex_finite
example : Cascade.Phase3ExpFamilySpec.am_gm_weighted_finite := Cascade.am_gm_weighted_finite
example : Cascade.Phase3ExpFamilySpec.renyi_monotone_order_2_kl := Cascade.renyi_monotone_order_2_kl

-- Wave 2 Batch F: Bayesian Decision & Information Theory (8)
example : Cascade.Phase3BayesMoreSpec.kl_pinsker_two_state := Cascade.kl_pinsker_two_state
example : Cascade.Phase3BayesMoreSpec.jeffreys_prior_reparam_invariant := Cascade.jeffreys_prior_reparam_invariant
example : Cascade.Phase3BayesMoreSpec.bayes_factor_transitivity := Cascade.bayes_factor_transitivity
example : Cascade.Phase3BayesMoreSpec.dirichlet_multinomial_posterior_mean := Cascade.dirichlet_multinomial_posterior_mean
example : Cascade.Phase3BayesMoreSpec.inverse_gamma_normal_variance_update := Cascade.inverse_gamma_normal_variance_update
example : Cascade.Phase3BayesMoreSpec.law_of_total_variance_finite := Cascade.law_of_total_variance_finite
example : Cascade.Phase3BayesMoreSpec.kl_chain_rule_finite := Cascade.kl_chain_rule_finite
example : Cascade.Phase3BayesMoreSpec.f_divergence_nonneg_finite := Cascade.f_divergence_nonneg_finite

-- Wave 3 Batch G: Bridge Sampling, MLMC, Stein, Resampling, Laplace & AIS (8)
example : Cascade.Phase3CascadeBridgeSpec.optimal_bridge_sampling_mse := Cascade.optimal_bridge_sampling_mse
example : Cascade.Phase3CascadeBridgeSpec.multilevel_mc_optimal_allocation := Cascade.multilevel_mc_optimal_allocation
example : Cascade.Phase3CascadeBridgeSpec.stein_gaussian_identity_1d := Cascade.stein_gaussian_identity_1d
example : Cascade.Phase3CascadeBridgeSpec.residual_resampling_variance_le_multinomial := Cascade.residual_resampling_variance_le_multinomial
example : Cascade.Phase3CascadeBridgeSpec.log_concave_superlevel_convex := Cascade.log_concave_superlevel_convex
example : Cascade.Phase3CascadeBridgeSpec.laplace_quadratic_sandwich := Cascade.laplace_quadratic_sandwich
example : Cascade.Phase3CascadeBridgeSpec.f_divergence_dpi_finite := Cascade.f_divergence_dpi_finite
example : Cascade.Phase3CascadeBridgeSpec.tempered_ais_jarzynski_unbiased := Cascade.tempered_ais_jarzynski_unbiased

-- Wave 3 Batch H: Bayesian Decision Theory & Proper Scoring Rules (8)
example : Cascade.Phase3DecisionTheorySpec.brier_score_strictly_proper := Cascade.Phase3DecisionTheory.brier_score_strictly_proper
example : Cascade.Phase3DecisionTheorySpec.log_score_strictly_proper := Cascade.Phase3DecisionTheory.log_score_strictly_proper
example : Cascade.Phase3DecisionTheorySpec.bayes_risk_optimal_action_finite := Cascade.Phase3DecisionTheory.bayes_risk_optimal_action_finite
example : Cascade.Phase3DecisionTheorySpec.minimax_le_bayes_risk := Cascade.Phase3DecisionTheory.minimax_le_bayes_risk
example : Cascade.Phase3DecisionTheorySpec.quantile_loss_pinball_optimal := Cascade.Phase3DecisionTheory.quantile_loss_pinball_optimal
example : Cascade.Phase3DecisionTheorySpec.quadratic_loss_vector_mean := Cascade.Phase3DecisionTheory.quadratic_loss_vector_mean
example : Cascade.Phase3DecisionTheorySpec.brier_calibration_refinement_finite := Cascade.Phase3DecisionTheory.brier_calibration_refinement_finite
example : Cascade.Phase3DecisionTheorySpec.rao_blackwell_convex_loss_finite := Cascade.Phase3DecisionTheory.rao_blackwell_convex_loss_finite

-- Wave 3 Batch I: Entropy, Divergences & Sub-Gaussian Concentration (8)
example : Cascade.Phase3InfoGeomSpec.shannon_entropy_bounds_finite := Cascade.Phase3InfoGeom.shannon_entropy_bounds_finite
example : Cascade.Phase3InfoGeomSpec.conditioning_reduces_entropy_finite := Cascade.Phase3InfoGeom.conditioning_reduces_entropy_finite
example : Cascade.Phase3InfoGeomSpec.subadditivity_entropy_finite := Cascade.Phase3InfoGeom.subadditivity_entropy_finite
example : Cascade.Phase3InfoGeomSpec.js_divergence_symmetric_bounded := Cascade.Phase3InfoGeom.js_divergence_symmetric_bounded
example : Cascade.Phase3InfoGeomSpec.hoeffding_lemma_bounded_rv := Cascade.Phase3InfoGeom.hoeffding_lemma_bounded_rv
example : Cascade.Phase3InfoGeomSpec.subgaussian_tail_bound := Cascade.Phase3InfoGeom.subgaussian_tail_bound
example : Cascade.Phase3InfoGeomSpec.total_variation_metric_finite := Cascade.Phase3InfoGeom.total_variation_metric_finite
example : Cascade.Phase3InfoGeomSpec.hellinger_le_half_chi2 := Cascade.Phase3InfoGeom.hellinger_le_half_chi2

-- Wave 4 Batch J: Cascade Quantitative Error & Geometry Bounds (8)
example : Cascade.Phase3CascadeBoundsSpec.snis_ratio_error_envelope := Cascade.Phase3CascadeBounds.snis_ratio_error_envelope
example : Cascade.Phase3CascadeBoundsSpec.harmonic_mean_estimator_upward_bias := Cascade.Phase3CascadeBounds.harmonic_mean_estimator_upward_bias
example : Cascade.Phase3CascadeBoundsSpec.gelman_rubin_anova_identity := Cascade.Phase3CascadeBounds.gelman_rubin_anova_identity
example : Cascade.Phase3CascadeBoundsSpec.mixture_chi2_convex_in_alpha := Cascade.Phase3CascadeBounds.mixture_chi2_convex_in_alpha
example : Cascade.Phase3CascadeBoundsSpec.involutive_hmc_detailed_balance := Cascade.Phase3CascadeBounds.involutive_hmc_detailed_balance
example : Cascade.Phase3CascadeBoundsSpec.smc_log_evidence_telescoping := Cascade.Phase3CascadeBounds.smc_log_evidence_telescoping
example : Cascade.Phase3CascadeBoundsSpec.poe_precision_pd_loewner := Cascade.Phase3CascadeBounds.poe_precision_pd_loewner
example : Cascade.Phase3CascadeBoundsSpec.wasserstein1_le_diam_mul_tv := Cascade.Phase3CascadeBounds.wasserstein1_le_diam_mul_tv

-- Wave 4 Batch K: Bayesian Asymptotics, DPI & Variance Bounds (8)
example : Cascade.Phase3AsymptoticsSpec.bernstein_von_mises_normal_variance := Cascade.Phase3Asymptotics.bernstein_von_mises_normal_variance
example : Cascade.Phase3AsymptoticsSpec.posterior_consistency_normal_mse := Cascade.Phase3Asymptotics.posterior_consistency_normal_mse
example : Cascade.Phase3AsymptoticsSpec.kl_data_processing_finite := Cascade.Phase3Asymptotics.kl_data_processing_finite
example : Cascade.Phase3AsymptoticsSpec.tv_data_processing_finite := Cascade.Phase3Asymptotics.tv_data_processing_finite
example : Cascade.Phase3AsymptoticsSpec.cauchy_schwarz_cov_bound := Cascade.Phase3Asymptotics.cauchy_schwarz_cov_bound
example : Cascade.Phase3AsymptoticsSpec.variance_sum_uncorrelated := Cascade.Phase3Asymptotics.variance_sum_uncorrelated
example : Cascade.Phase3AsymptoticsSpec.popoviciu_variance_bound := Cascade.Phase3Asymptotics.popoviciu_variance_bound
example : Cascade.Phase3AsymptoticsSpec.dirichlet_marginal_variance_sum := Cascade.Phase3Asymptotics.dirichlet_marginal_variance_sum

-- Wave 5 Batch L: Core Bayesian Statistics, PAC-Bayes & Divergences (8)
example : Cascade.Phase3BayesianCoreSpec.DonskerVaradhanKLFiniteProp := Cascade.Phase3BayesianCore.donsker_varadhan_kl_finite
example : Cascade.Phase3BayesianCoreSpec.GibbsPosteriorPacBayesOptimalProp := Cascade.Phase3BayesianCore.gibbs_posterior_pac_bayes_optimal
example : Cascade.Phase3BayesianCoreSpec.CramerRaoFiniteProp := Cascade.Phase3BayesianCore.cramer_rao_finite
example : Cascade.Phase3BayesianCoreSpec.LeCamTVBhattacharyyaBoundsProp := Cascade.Phase3BayesianCore.le_cam_tv_bhattacharyya_bounds
example : Cascade.Phase3BayesianCoreSpec.HellingerSqLeHalfKLProp := Cascade.Phase3BayesianCore.hellinger_sq_le_half_kl
example : Cascade.Phase3BayesianCoreSpec.CgfConvexFiniteProp := Cascade.Phase3BayesianCore.cgf_convex_finite
example : Cascade.Phase3BayesianCoreSpec.BetaBinomialShrinkageAndOverdispersionProp := Cascade.Phase3BayesianCore.beta_binomial_shrinkage_and_overdispersion
example : Cascade.Phase3BayesianCoreSpec.GammaPoissonShrinkageAndOverdispersionProp := Cascade.Phase3BayesianCore.gamma_poisson_shrinkage_and_overdispersion

-- Wave 5 Batch M: Deeper Cascade vNext & Monte Carlo Theory (8)
example : Cascade.Phase3CascadeDeepV2Spec.PoeGaussianKExpertsPrecisionAndMeanProp := Cascade.Phase3CascadeDeepV2.poe_gaussian_k_experts_precision_and_mean
example : Cascade.Phase3CascadeDeepV2Spec.HarmonicMeanPosteriorIdentityAndAmHmProp := Cascade.Phase3CascadeDeepV2.harmonic_mean_posterior_identity_and_am_hm
example : Cascade.Phase3CascadeDeepV2Spec.ThermodynamicIntegrationLogZProp := Cascade.Phase3CascadeDeepV2.thermodynamic_integration_log_z
example : Cascade.Phase3CascadeDeepV2Spec.MetropolisHastingsDetailedBalanceProp := Cascade.Phase3CascadeDeepV2.metropolis_hastings_detailed_balance
example : Cascade.Phase3CascadeDeepV2Spec.PeskunDirichletFormDominanceProp := Cascade.Phase3CascadeDeepV2.peskun_dirichlet_form_dominance
example : Cascade.Phase3CascadeDeepV2Spec.AntitheticVariatesVarianceReductionProp := Cascade.Phase3CascadeDeepV2.antithetic_variates_variance_reduction
example : Cascade.Phase3CascadeDeepV2Spec.ControlVariatesOptimalReductionProp := Cascade.Phase3CascadeDeepV2.control_variates_optimal_reduction
example : Cascade.Phase3CascadeDeepV2Spec.KishEssBoundsProp := Cascade.Phase3CascadeDeepV2.kish_ess_bounds

-- Wave 5 Batch N: Measure-Theoretic Monte Carlo & Probabilistic Inequalities (8)
example : Cascade.Phase3MeasureMCTSpec.MeasureVarianceNonnegAndAffineProp := Cascade.Phase3MeasureMCT.measure_variance_nonneg_and_affine
example : Cascade.Phase3MeasureMCTSpec.MeasureChebyshevInequalityProp := Cascade.Phase3MeasureMCT.measure_chebyshev_inequality
example : Cascade.Phase3MeasureMCTSpec.MeasureCovarianceCauchySchwarzProp := Cascade.Phase3MeasureMCT.measure_covariance_cauchy_schwarz
example : Cascade.Phase3MeasureMCTSpec.MeasureLawOfTotalVarianceProp := Cascade.Phase3MeasureMCT.measure_law_of_total_variance
example : Cascade.Phase3MeasureMCTSpec.MeasureIsUnbiasedAndVarianceProp := Cascade.Phase3MeasureMCT.measure_is_unbiased_and_variance
example : Cascade.Phase3MeasureMCTSpec.MeasureInvolutiveHmcInvarianceProp := Cascade.Phase3MeasureMCT.measure_involutive_hmc_invariance
example : Cascade.Phase3MeasureMCTSpec.MeasureDefensiveMixtureKLBoundProp := Cascade.Phase3MeasureMCT.measure_defensive_mixture_kl_bound
example : Cascade.Phase3MeasureMCTSpec.MeasureKantorovichRubinsteinWeakDualityProp := Cascade.Phase3MeasureMCT.measure_kantorovich_rubinstein_weak_duality

-- Wave 6 Batch O: MCMC Convergence, Coupling, Spectral Theory & EM (8)
example : Cascade.Phase3MCMCErgodicSpec.CouplingTVInequalityFiniteProp := Cascade.Phase3MCMCErgodic.coupling_tv_inequality_finite
example : Cascade.Phase3MCMCErgodicSpec.ReversibleTwoStepPsdAndVarContractionProp := Cascade.Phase3MCMCErgodic.reversible_two_step_psd_and_var_contraction
example : Cascade.Phase3MCMCErgodicSpec.LazyReversibleKernelPsdProp := Cascade.Phase3MCMCErgodic.lazy_reversible_kernel_psd
example : Cascade.Phase3MCMCErgodicSpec.DobrushinNStepTVContractionProp := Cascade.Phase3MCMCErgodic.dobrushin_n_step_tv_contraction
example : Cascade.Phase3MCMCErgodicSpec.CheegerIndicatorDirichletIdentityProp := Cascade.Phase3MCMCErgodic.cheeger_indicator_dirichlet_identity
example : Cascade.Phase3MCMCErgodicSpec.GibbsTwoBlockInvarianceProp := Cascade.Phase3MCMCErgodic.gibbs_two_block_invariance
example : Cascade.Phase3MCMCErgodicSpec.SliceSamplingAuxiliaryReversiblePsdProp := Cascade.Phase3MCMCErgodic.slice_sampling_auxiliary_reversible_psd
example : Cascade.Phase3MCMCErgodicSpec.EmMonotoneMarginalLogLikelihoodProp := Cascade.Phase3MCMCErgodic.em_monotone_marginal_log_likelihood

-- Wave 6 Batch P: Classical & Modern Bayesian Inference and E-Values (8)
example : Cascade.Phase3BayesInferenceSpec.LaplaceRuleOfSuccessionProp := Cascade.Phase3BayesInference.laplace_rule_of_succession
example : Cascade.Phase3BayesInferenceSpec.NormalNormalSequentialInvarianceProp := Cascade.Phase3BayesInference.normal_normal_sequential_invariance
example : Cascade.Phase3BayesInferenceSpec.BmaLawOfTotalVarianceProp := Cascade.Phase3BayesInference.bma_law_of_total_variance
example : Cascade.Phase3BayesInferenceSpec.NormalNormalEmpiricalBayesRiskDominanceProp := Cascade.Phase3BayesInference.normal_normal_empirical_bayes_risk_dominance
example : Cascade.Phase3BayesInferenceSpec.DirichletCategoricalPosteriorPredictiveProp := Cascade.Phase3BayesInference.dirichlet_categorical_posterior_predictive
example : Cascade.Phase3BayesInferenceSpec.PredictiveCrossEntropyKLDecompositionProp := Cascade.Phase3BayesInference.predictive_cross_entropy_kl_decomposition
example : Cascade.Phase3BayesInferenceSpec.LikelihoodRatioEValueAndMarkovProp := Cascade.Phase3BayesInference.likelihood_ratio_evalue_and_markov
example : Cascade.Phase3BayesInferenceSpec.EValueConvexAndProductClosureProp := Cascade.Phase3BayesInference.evalue_convex_and_product_closure

-- Wave 6 Batch Q: Concentration, Information Geometry & Convexity Bounds (8)
example : Cascade.Phase3ConcentrationSpec.EfronSteinTwoVariableFiniteProp := Cascade.Phase3Concentration.efron_stein_two_variable_finite
example : Cascade.Phase3ConcentrationSpec.LogSumExpSmoothMaxSandwichProp := Cascade.Phase3Concentration.log_sum_exp_smooth_max_sandwich
example : Cascade.Phase3ConcentrationSpec.RenyiHalfKLTwoOrderProp := Cascade.Phase3Concentration.renyi_half_kl_two_order
example : Cascade.Phase3ConcentrationSpec.LogSumInequalityFiniteProp := Cascade.Phase3Concentration.log_sum_inequality_finite
example : Cascade.Phase3ConcentrationSpec.KLJointlyConvexFiniteProp := Cascade.Phase3Concentration.kl_jointly_convex_finite
example : Cascade.Phase3ConcentrationSpec.ShannonEntropyConcaveFiniteProp := Cascade.Phase3Concentration.shannon_entropy_concave_finite
example : Cascade.Phase3ConcentrationSpec.KLPythagoreanInequalityFiniteProp := Cascade.Phase3Concentration.kl_pythagorean_inequality_finite
example : Cascade.Phase3ConcentrationSpec.BennettExpQuadraticBoundProp := Cascade.Phase3Concentration.bennett_exp_quadratic_bound

-- Wave 7 Batch R: Variational Inference, IWAE, Optimal Transport & Laplace (8)
example : Cascade.Phase3VariationalSpec.MeanFieldCaviCoordinateOptimalProp := Cascade.Phase3Variational.mean_field_cavi_coordinate_optimal
example : Cascade.Phase3VariationalSpec.TemperedElboIdentityAndBoundProp := Cascade.Phase3Variational.tempered_elbo_identity_and_bound
example : Cascade.Phase3VariationalSpec.IwelboTwoSampleTighteningProp := Cascade.Phase3Variational.iwelbo_two_sample_tightening
example : Cascade.Phase3VariationalSpec.MixtureForwardKLJsDecompositionProp := Cascade.Phase3Variational.mixture_forward_kl_js_decomposition
example : Cascade.Phase3VariationalSpec.Chi2NonnegZeroIffAndRenyi2Prop := Cascade.Phase3Variational.chi2_nonneg_zero_iff_and_renyi2
example : Cascade.Phase3VariationalSpec.EntropicOtGibbsOptimalProp := Cascade.Phase3Variational.entropic_ot_gibbs_optimal
example : Cascade.Phase3VariationalSpec.NaturalGradientReparamInvariance1DProp := Cascade.Phase3Variational.natural_gradient_reparam_invariance_1d
example : Cascade.Phase3VariationalSpec.LaplaceEvidenceGaussian1DProp := Cascade.Phase3Variational.laplace_evidence_gaussian_1d

-- Wave 7 Batch S: Sequential Monte Carlo, MIS, Resampling & Diagnostics (8)
example : Cascade.Phase3SMCAndResamplingSpec.ResamplingUnbiasedExpectationProp := Cascade.Phase3SMCAndResampling.resampling_unbiased_expectation
example : Cascade.Phase3SMCAndResamplingSpec.EssWeightTemperingMaxAtZeroProp := Cascade.Phase3SMCAndResampling.ess_weight_tempering_max_at_zero
example : Cascade.Phase3SMCAndResamplingSpec.SmcEssThresholdMaxWeightBoundProp := Cascade.Phase3SMCAndResampling.smc_ess_threshold_max_weight_bound
example : Cascade.Phase3SMCAndResamplingSpec.ParticleWeightDegeneracyProductProp := Cascade.Phase3SMCAndResampling.particle_weight_degeneracy_product
example : Cascade.Phase3SMCAndResamplingSpec.MisBalanceHeuristicUnbiasedProp := Cascade.Phase3SMCAndResampling.mis_balance_heuristic_unbiased
example : Cascade.Phase3SMCAndResamplingSpec.RaoBlackwellizedIsVarianceReductionProp := Cascade.Phase3SMCAndResampling.rao_blackwellized_is_variance_reduction
example : Cascade.Phase3SMCAndResamplingSpec.SplitRhatWithinBetweenBoundsProp := Cascade.Phase3SMCAndResampling.split_rhat_within_between_bounds
example : Cascade.Phase3SMCAndResamplingSpec.McseEssScalingBoundProp := Cascade.Phase3SMCAndResampling.mcse_ess_scaling_bound

-- Wave 7 Batch T: Multivariate Algebra, Linear Models & Tail/Duality Inequalities (8)
example : Cascade.Phase3ProbMatrixSpec.SchurComplement2x2PdProp := Cascade.Phase3ProbMatrix.schur_complement_2x2_pd
example : Cascade.Phase3ProbMatrixSpec.BivariateGaussianConditionalVarReductionProp := Cascade.Phase3ProbMatrix.bivariate_gaussian_conditional_var_reduction
example : Cascade.Phase3ProbMatrixSpec.ShermanMorrisonRank1IdentityProp := Cascade.Phase3ProbMatrix.sherman_morrison_rank1_identity
example : Cascade.Phase3ProbMatrixSpec.ExpectedQuadraticFormIdentityProp := Cascade.Phase3ProbMatrix.expected_quadratic_form_identity
example : Cascade.Phase3ProbMatrixSpec.RidgeRegressionOptimalLambdaProp := Cascade.Phase3ProbMatrix.ridge_regression_optimal_lambda
example : Cascade.Phase3ProbMatrixSpec.PaleyZygmundInequalityFiniteProp := Cascade.Phase3ProbMatrix.paley_zygmund_inequality_finite
example : Cascade.Phase3ProbMatrixSpec.CantelliOneSidedChebyshevFiniteProp := Cascade.Phase3ProbMatrix.cantelli_one_sided_chebyshev_finite
example : Cascade.Phase3ProbMatrixSpec.FenchelYoungLogExpDualityProp := Cascade.Phase3ProbMatrix.fenchel_young_log_exp_duality

-- Wave 8 Batch U: Langevin Dynamics, HMC Leapfrog, Symplectic Geometry & Diffusion (8)
example : Cascade.Phase3LangevinDiffusionSpec.LeapfrogSymplecticAreaPreservingProp := Cascade.Phase3LangevinDiffusion.leapfrog_symplectic_area_preserving
example : Cascade.Phase3LangevinDiffusionSpec.LeapfrogTimeReversibility1DProp := Cascade.Phase3LangevinDiffusion.leapfrog_time_reversibility_1d
example : Cascade.Phase3LangevinDiffusionSpec.HarmonicOscillatorLeapfrogModifiedHamiltonianProp := Cascade.Phase3LangevinDiffusion.harmonic_oscillator_leapfrog_modified_hamiltonian
example : Cascade.Phase3LangevinDiffusionSpec.OuProcessStationaryVarianceExactProp := Cascade.Phase3LangevinDiffusion.ou_process_stationary_variance_exact
example : Cascade.Phase3LangevinDiffusionSpec.UlaGaussianAsymptoticBiasProp := Cascade.Phase3LangevinDiffusion.ula_gaussian_asymptotic_bias
example : Cascade.Phase3LangevinDiffusionSpec.MalaGaussianLogAcceptanceErrorProp := Cascade.Phase3LangevinDiffusion.mala_gaussian_log_acceptance_error
example : Cascade.Phase3LangevinDiffusionSpec.GaussianFisherDivergenceClosedFormProp := Cascade.Phase3LangevinDiffusion.gaussian_fisher_divergence_closed_form
example : Cascade.Phase3LangevinDiffusionSpec.GaussianLogSobolevShiftEqualityProp := Cascade.Phase3LangevinDiffusion.gaussian_log_sobolev_shift_equality

-- Wave 8 Batch V: Sequential Analysis, Martingales, Bandits & Calibration (8)
example : Cascade.Phase3SequentialBayesSpec.OptionalStoppingTwoStepFiniteProp := Cascade.Phase3SequentialBayes.optional_stopping_two_step_finite
example : Cascade.Phase3SequentialBayesSpec.DoobMaximalTwoStepSubmartingaleProp := Cascade.Phase3SequentialBayes.doob_maximal_two_step_submartingale
example : Cascade.Phase3SequentialBayesSpec.BanditSimpleRegretOptimalityProp := Cascade.Phase3SequentialBayes.bandit_simple_regret_optimality
example : Cascade.Phase3SequentialBayesSpec.UcbHoeffdingRadiusMonotonicityProp := Cascade.Phase3SequentialBayes.ucb_hoeffding_radius_monotonicity
example : Cascade.Phase3SequentialBayesSpec.HedgeExponentialWeightsPotentialProp := Cascade.Phase3SequentialBayes.hedge_exponential_weights_potential
example : Cascade.Phase3SequentialBayesSpec.ConformalPredictionFiniteCoverageProp := Cascade.Phase3SequentialBayes.conformal_prediction_finite_coverage
example : Cascade.Phase3SequentialBayesSpec.EceSquaredLeBrierCalibrationProp := Cascade.Phase3SequentialBayes.ece_squared_le_brier_calibration
example : Cascade.Phase3SequentialBayesSpec.NormalNormalBayesFactorOccamProp := Cascade.Phase3SequentialBayes.normal_normal_bayes_factor_occam

-- Wave 8 Batch W: Kernels, RKHS, Stein Discrepancy & Nonparametrics (8)
example : Cascade.Phase3NonparamAndKernelSpec.PsdKernelCauchySchwarzProp := Cascade.Phase3NonparamAndKernel.psd_kernel_cauchy_schwarz
example : Cascade.Phase3NonparamAndKernelSpec.MmdSquaredNonnegAndExpansionProp := Cascade.Phase3NonparamAndKernel.mmd_squared_nonneg_and_expansion
example : Cascade.Phase3NonparamAndKernelSpec.GaussianRbfKernelPropertiesProp := Cascade.Phase3NonparamAndKernel.gaussian_rbf_kernel_properties
example : Cascade.Phase3NonparamAndKernelSpec.KernelPsdConeAndFeatureClosureProp := Cascade.Phase3NonparamAndKernel.kernel_psd_cone_and_feature_closure
example : Cascade.Phase3NonparamAndKernelSpec.KsdSquaredNonnegFiniteProp := Cascade.Phase3NonparamAndKernel.ksd_squared_nonneg_finite
example : Cascade.Phase3NonparamAndKernelSpec.EmpiricalCdfMonotoneBoundsProp := Cascade.Phase3NonparamAndKernel.empirical_cdf_monotone_bounds
example : Cascade.Phase3NonparamAndKernelSpec.KaplanMeierSurvivalNelsonAalenBoundProp := Cascade.Phase3NonparamAndKernel.kaplan_meier_survival_nelson_aalen_bound
example : Cascade.Phase3NonparamAndKernelSpec.DirichletProcessStickBreakingSumProp := Cascade.Phase3NonparamAndKernel.dirichlet_process_stick_breaking_sum

-- Curved PMR, Unimodal Fast-Path & Tail Coverage (6)
example : Cascade.Phase3CurvedPmrSpec.pmr_orthogonal_variance_algebra := Cascade.Phase3CurvedPmr.pmr_orthogonal_variance_algebra
example : Cascade.Phase3CurvedPmrSpec.pmr_generalized_detailed_balance := Cascade.Phase3CurvedPmr.pmr_generalized_detailed_balance
example : Cascade.Phase3CurvedPmrSpec.pmr_ar1_autocorr_time_monotone := Cascade.Phase3CurvedPmr.pmr_ar1_autocorr_time_monotone
example : Cascade.Phase3CurvedPmrSpec.unimodal_fast_path_f11_unbiased := Cascade.Phase3CurvedPmr.unimodal_fast_path_f11_unbiased
example : Cascade.Phase3CurvedPmrSpec.psis_k_gate_formula_bounds := Cascade.Phase3CurvedPmr.psis_k_gate_formula_bounds
example : Cascade.Phase3CurvedPmrSpec.laplace_box_tail_domination := Cascade.Phase3CurvedPmr.laplace_box_tail_domination
-- IR Charts & Crossed Plates (5)
example : Cascade.Phase3IrChartsSpec.InterceptCollapseBijectionAndUnitJacobianProp := Cascade.Phase3IrCharts.intercept_collapse_bijection_and_unit_jacobian
example : Cascade.Phase3IrChartsSpec.InterceptCollapsePriorMarginalizationProp := Cascade.Phase3IrCharts.intercept_collapse_prior_marginalization
example : Cascade.Phase3IrChartsSpec.RatioChartBijectionAndJacobianProp := Cascade.Phase3IrCharts.ratio_chart_bijection_and_jacobian
example : Cascade.Phase3IrChartsSpec.PartialNonCenterBijectionAndJacobianProp := Cascade.Phase3IrCharts.partial_non_center_bijection_and_jacobian
example : Cascade.Phase3IrChartsSpec.CrossedPlateConditionalIndependenceProp := Cascade.Phase3IrCharts.crossed_plate_conditional_independence
-- Rosenbrock 20D Quadratic Shear & HSGP Reverse Adjoint (4)
example : Cascade.Phase3RosenbrockHsgpSpec.rosenbrock_shear_flattening_exact := Cascade.Phase3RosenbrockHsgp.rosenbrock_shear_flattening_exact
example : Cascade.Phase3RosenbrockHsgpSpec.rosenbrock_multi_pair_kernel_dim_bound := Cascade.Phase3RosenbrockHsgp.rosenbrock_multi_pair_kernel_dim_bound
example : Cascade.Phase3RosenbrockHsgpSpec.rosenbrock_multi_pair_shear_bijection := Cascade.Phase3RosenbrockHsgp.rosenbrock_multi_pair_shear_bijection
example : Cascade.Phase3RosenbrockHsgpSpec.hsgp_per_row_log_var_deriv := Cascade.Phase3RosenbrockHsgp.hsgp_per_row_log_var_deriv

-- Pseudo-Marginal ASIS (5)
example : Cascade.Phase3PseudoMarginalAsisSpec.pm_extended_detailed_balance := Cascade.Phase3PseudoMarginalAsis.pm_extended_detailed_balance
example : Cascade.Phase3PseudoMarginalAsisSpec.pm_extended_kernel_invariance := Cascade.Phase3PseudoMarginalAsis.pm_extended_kernel_invariance
example : Cascade.Phase3PseudoMarginalAsisSpec.pm_marginal_pi_invariance := Cascade.Phase3PseudoMarginalAsis.pm_marginal_pi_invariance
example : Cascade.Phase3PseudoMarginalAsisSpec.asis_composition_invariance := Cascade.Phase3PseudoMarginalAsis.asis_composition_invariance
example : Cascade.Phase3PseudoMarginalAsisSpec.pm_log_z_var_cap_pos_and_mono := Cascade.Phase3PseudoMarginalAsis.pm_log_z_var_cap_pos_and_mono

-- Atlas SOTA Polish & Stratified Readout (5)
example : Cascade.Phase3AtlasSotaSpec.stratified_mixture_is_unbiased := Cascade.Phase3AtlasSota.stratified_mixture_is_unbiased_proof
example : Cascade.Phase3AtlasSotaSpec.stratified_variance_domination := Cascade.Phase3AtlasSota.stratified_variance_domination_proof
example : Cascade.Phase3AtlasSotaSpec.systematic_stratum_offspring_bounds := Cascade.Phase3AtlasSota.systematic_stratum_offspring_bounds_proof
example : Cascade.Phase3AtlasSotaSpec.hamilton_apportionment_exact_sum_and_bound := Cascade.Phase3AtlasSota.hamilton_apportionment_exact_sum_and_bound_proof
example : Cascade.Phase3AtlasSotaSpec.shrinkage_and_quantile_laws_monotone := Cascade.Phase3AtlasSota.shrinkage_and_quantile_laws_monotone_proof

-- RQMC Polish, Diagonal Shrinkage & Adaptive Tail (4)
example : Cascade.Phase3RqmcPolishSpec.cranley_patterson_fract_bijection := Cascade.Phase3RqmcPolish.cranley_patterson_fract_bijection_proof
example : Cascade.Phase3RqmcPolishSpec.rqmc_mixture_is_unbiased := Cascade.Phase3RqmcPolish.rqmc_mixture_is_unbiased_proof
example : Cascade.Phase3RqmcPolishSpec.diagonal_shrinkage_pd_and_trace := Cascade.Phase3RqmcPolish.diagonal_shrinkage_pd_and_trace_proof
example : Cascade.Phase3RqmcPolishSpec.student_t_tail_domination := Cascade.Phase3RqmcPolish.student_t_tail_domination_proof

-- MCI maximal-coupling meeting kernel & Barker locally-balanced teleport (8)
example : Cascade.Phase3MciBarkerSpec.imh_detailed_balance := Cascade.Phase3MciBarker.imh_detailed_balance_proof
example : Cascade.Phase3MciBarkerSpec.imh_kernel_invariant := Cascade.Phase3MciBarker.imh_kernel_invariant_proof
example : Cascade.Phase3MciBarkerSpec.imh_maximal_coupling_meeting_ge := Cascade.Phase3MciBarker.imh_maximal_coupling_meeting_ge_proof
example : Cascade.Phase3MciBarkerSpec.imh_meeting_tail_geometric := Cascade.Phase3MciBarker.imh_meeting_tail_geometric_proof
example : Cascade.Phase3MciBarkerSpec.barker_g_scaling := Cascade.Phase3MciBarker.barker_g_scaling_proof
example : Cascade.Phase3MciBarkerSpec.barker_detailed_balance := Cascade.Phase3MciBarker.barker_detailed_balance_proof
example : Cascade.Phase3MciBarkerSpec.barker_kernel_invariant := Cascade.Phase3MciBarker.barker_kernel_invariant_proof
example : Cascade.Phase3MciBarkerSpec.barker_symmetric_accept_eq_barker := Cascade.Phase3MciBarker.barker_symmetric_accept_eq_barker_proof

-- Symmetry-Quotiented Fundamental Domains & Non-Reversible PT (3)
example : Cascade.Phase3SymmetryNrptSpec.fundamental_domain_pushforward_exact := Cascade.fundamental_domain_pushforward_exact
example : Cascade.Phase3SymmetryNrptSpec.deo_swap_preserves_product_measure := Cascade.deo_swap_preserves_product_measure
example : Cascade.Phase3SymmetryNrptSpec.syed_round_trip_rate_bound := Cascade.syed_round_trip_rate_bound

-- Cell Aggregation, Stable Log-CDF Primitives & Stan-MIR Categorical Lifting (6)
example : Cascade.Phase3CellAggregationSpec.cell_aggregation_identity := Cascade.cell_aggregation_identity
example : Cascade.Phase3CellAggregationSpec.cell_aggregation_gradient := Cascade.cell_aggregation_gradient
example : Cascade.Phase3CellAggregationSpec.log_diff_exp_identity := Cascade.log_diff_exp_identity
example : Cascade.Phase3CellAggregationSpec.log_diff_exp_monotone := Cascade.log_diff_exp_monotone
example : Cascade.Phase3CellAggregationSpec.normal_cdf_symmetry := Cascade.normal_cdf_symmetry
example : Cascade.Phase3CellAggregationSpec.normal_lccdf_symmetry := Cascade.normal_lccdf_symmetry
-- Hierarchical Wiring & ASIS Composition (7)
example : Cascade.Phase3HierWiringSpec.TwoParentFunnelBijectionProp := Cascade.Phase3HierWiring.two_parent_funnel_bijection
example : Cascade.Phase3HierWiringSpec.ComposedFunnelAffineLogJacobianProp := Cascade.Phase3HierWiring.composed_funnel_affine_log_jacobian
example : Cascade.Phase3HierWiringSpec.ComposedFunnelEvidenceInvarianceProp := Cascade.Phase3HierWiring.composed_funnel_evidence_invariance
example : Cascade.Phase3HierWiringSpec.AsisKernelCompositionInvariantProp := Cascade.Phase3HierWiring.asis_kernel_composition_invariant
example : Cascade.Phase3HierWiringSpec.FunnelMappedAsisDetailedBalanceProp := Cascade.Phase3HierWiring.funnel_mapped_asis_detailed_balance
example : Cascade.Phase3HierWiringSpec.HelmertOrthogonalNormPreservingProp := Cascade.Phase3HierWiring.helmert_orthogonal_norm_preserving
example : Cascade.Phase3HierWiringSpec.BonferroniFGateMonotoneProp := Cascade.Phase3HierWiring.bonferroni_f_gate_monotone
-- GP Marginalization & CertifiedCore Exterior Ceilings (4)
example : Cascade.Phase3GpCertSpec.LatentGaussianMarginalIdentityProp := Cascade.Phase3GpCert.latent_gaussian_marginal_identity
example : Cascade.Phase3GpCertSpec.Matern12MarkovKalmanFactorizationProp := Cascade.Phase3GpCert.matern12_markov_kalman_factorization
example : Cascade.Phase3GpCertSpec.GeometricSlabExteriorTail1dProp := Cascade.Phase3GpCert.geometric_slab_exterior_tail_1d
example : Cascade.Phase3GpCertSpec.QuadrantExponentialTail2dProp := Cascade.Phase3GpCert.quadrant_exponential_tail_2d

-- High-D BNN Optimization (4)
example : Cascade.Phase3HighDBnnSpec.DenseCovParamCountArithProp := Cascade.Phase3HighDBnn.dense_cov_param_count_arith
example : Cascade.Phase3HighDBnnSpec.CenteredFunnelSufficientStatsProp := Cascade.Phase3HighDBnn.centered_funnel_sufficient_stats
example : Cascade.Phase3HighDBnnSpec.LowRankDiagSpdProp := Cascade.Phase3HighDBnn.low_rank_diag_spd
example : Cascade.Phase3HighDBnnSpec.HighDSymT2MixtureInvarianceProp := Cascade.Phase3HighDBnn.high_d_sym_t2_mixture_invariance

-- Axiom dependencies

#print axioms Cascade.defensive_ess_floor_general
#print axioms Cascade.is_kahn_marshall_optimal
#print axioms Cascade.tv_le_half_sqrt_chi2
#print axioms Cascade.suwa_todo_kernel_invariant
#print axioms Cascade.stratified_rao_blackwell_pythagoras
#print axioms Cascade.feynman_poe_dirichlet_norm_two
#print axioms Cascade.defensive_domination_ess_tv
#print axioms Cascade.second_moment_reweight_monotone
#print axioms Cascade.poe_beta_transform_pushforward
#print axioms Cascade.feynman_poe_dirichlet_norm_three
#print axioms Cascade.coupled_mcmc_unbiased_telescoping
#print axioms Cascade.mh_detailed_balance_invariant
#print axioms Cascade.tempering_log_z_convex
#print axioms Cascade.tempering_path_cauchy_schwarz_optimal
#print axioms Cascade.posterior_mean_minimizes_mse
#print axioms Cascade.posterior_median_minimizes_mae
#print axioms Cascade.kl_nonneg_densities
#print axioms Cascade.elbo_plus_kl_eq_log_evidence
#print axioms Cascade.kish_ess_bounds
#print axioms Cascade.control_variate_optimal_beta
#print axioms Cascade.antithetic_variance_reduction
#print axioms Cascade.chi2_dpi_finite
#print axioms Cascade.normal_normal_conjugate_update
#print axioms Cascade.beta_binomial_conjugate_mean
#print axioms Cascade.gamma_poisson_conjugate_update
#print axioms Cascade.hellinger_tv_sandwich
#print axioms Cascade.log_zhat_jensen_bias
#print axioms Cascade.gaussian_1d_kl_closed_form
#print axioms Cascade.mutual_info_nonneg_finite
#print axioms Cascade.bayes_rule_finite_normalization
#print axioms Cascade.dobrushin_tv_contraction
#print axioms Cascade.reversible_self_adjoint_l2
#print axioms Cascade.spectral_gap_variance_decay
#print axioms Cascade.peskun_tierney_dirichlet_order
#print axioms Cascade.barker_vs_mh_peskun
#print axioms Cascade.smc_ess_tempering_curvature
#print axioms Cascade.is_variance_chi2_identity
#print axioms Cascade.parallel_tempering_swap_detailed_balance
#print axioms Cascade.exp_family_log_partition_deriv
#print axioms Cascade.exp_family_kl_bregman
#print axioms Cascade.cramer_rao_finite_score
#print axioms Cascade.chebyshev_inequality_prob
#print axioms Cascade.chernoff_mgf_bound
#print axioms Cascade.jensen_convex_finite
#print axioms Cascade.am_gm_weighted_finite
#print axioms Cascade.renyi_monotone_order_2_kl
#print axioms Cascade.kl_pinsker_two_state
#print axioms Cascade.jeffreys_prior_reparam_invariant
#print axioms Cascade.bayes_factor_transitivity
#print axioms Cascade.dirichlet_multinomial_posterior_mean
#print axioms Cascade.inverse_gamma_normal_variance_update
#print axioms Cascade.law_of_total_variance_finite
#print axioms Cascade.kl_chain_rule_finite
#print axioms Cascade.f_divergence_nonneg_finite
#print axioms Cascade.optimal_bridge_sampling_mse
#print axioms Cascade.multilevel_mc_optimal_allocation
#print axioms Cascade.stein_gaussian_identity_1d
#print axioms Cascade.residual_resampling_variance_le_multinomial
#print axioms Cascade.log_concave_superlevel_convex
#print axioms Cascade.laplace_quadratic_sandwich
#print axioms Cascade.f_divergence_dpi_finite
#print axioms Cascade.tempered_ais_jarzynski_unbiased
#print axioms Cascade.Phase3DecisionTheory.brier_score_strictly_proper
#print axioms Cascade.Phase3DecisionTheory.log_score_strictly_proper
#print axioms Cascade.Phase3DecisionTheory.bayes_risk_optimal_action_finite
#print axioms Cascade.Phase3DecisionTheory.minimax_le_bayes_risk
#print axioms Cascade.Phase3DecisionTheory.quantile_loss_pinball_optimal
#print axioms Cascade.Phase3DecisionTheory.quadratic_loss_vector_mean
#print axioms Cascade.Phase3DecisionTheory.brier_calibration_refinement_finite
#print axioms Cascade.Phase3DecisionTheory.rao_blackwell_convex_loss_finite
#print axioms Cascade.Phase3InfoGeom.shannon_entropy_bounds_finite
#print axioms Cascade.Phase3InfoGeom.conditioning_reduces_entropy_finite
#print axioms Cascade.Phase3InfoGeom.subadditivity_entropy_finite
#print axioms Cascade.Phase3InfoGeom.js_divergence_symmetric_bounded
#print axioms Cascade.Phase3InfoGeom.hoeffding_lemma_bounded_rv
#print axioms Cascade.Phase3InfoGeom.subgaussian_tail_bound
#print axioms Cascade.Phase3InfoGeom.total_variation_metric_finite
#print axioms Cascade.Phase3InfoGeom.hellinger_le_half_chi2
#print axioms Cascade.Phase3CascadeBounds.snis_ratio_error_envelope
#print axioms Cascade.Phase3CascadeBounds.harmonic_mean_estimator_upward_bias
#print axioms Cascade.Phase3CascadeBounds.gelman_rubin_anova_identity
#print axioms Cascade.Phase3CascadeBounds.mixture_chi2_convex_in_alpha
#print axioms Cascade.Phase3CascadeBounds.involutive_hmc_detailed_balance
#print axioms Cascade.Phase3CascadeBounds.smc_log_evidence_telescoping
#print axioms Cascade.Phase3CascadeBounds.poe_precision_pd_loewner
#print axioms Cascade.Phase3CascadeBounds.wasserstein1_le_diam_mul_tv
#print axioms Cascade.Phase3Asymptotics.bernstein_von_mises_normal_variance
#print axioms Cascade.Phase3Asymptotics.posterior_consistency_normal_mse
#print axioms Cascade.Phase3Asymptotics.kl_data_processing_finite
#print axioms Cascade.Phase3Asymptotics.tv_data_processing_finite
#print axioms Cascade.Phase3Asymptotics.cauchy_schwarz_cov_bound
#print axioms Cascade.Phase3Asymptotics.variance_sum_uncorrelated
#print axioms Cascade.Phase3Asymptotics.popoviciu_variance_bound
#print axioms Cascade.Phase3Asymptotics.dirichlet_marginal_variance_sum
#print axioms Cascade.Phase3BayesianCore.donsker_varadhan_kl_finite
#print axioms Cascade.Phase3BayesianCore.gibbs_posterior_pac_bayes_optimal
#print axioms Cascade.Phase3BayesianCore.cramer_rao_finite
#print axioms Cascade.Phase3BayesianCore.le_cam_tv_bhattacharyya_bounds
#print axioms Cascade.Phase3BayesianCore.hellinger_sq_le_half_kl
#print axioms Cascade.Phase3BayesianCore.cgf_convex_finite
#print axioms Cascade.Phase3BayesianCore.beta_binomial_shrinkage_and_overdispersion
#print axioms Cascade.Phase3BayesianCore.gamma_poisson_shrinkage_and_overdispersion
#print axioms Cascade.Phase3CascadeDeepV2.poe_gaussian_k_experts_precision_and_mean
#print axioms Cascade.Phase3CascadeDeepV2.harmonic_mean_posterior_identity_and_am_hm
#print axioms Cascade.Phase3CascadeDeepV2.thermodynamic_integration_log_z
#print axioms Cascade.Phase3CascadeDeepV2.metropolis_hastings_detailed_balance
#print axioms Cascade.Phase3CascadeDeepV2.peskun_dirichlet_form_dominance
#print axioms Cascade.Phase3CascadeDeepV2.antithetic_variates_variance_reduction
#print axioms Cascade.Phase3CascadeDeepV2.control_variates_optimal_reduction
#print axioms Cascade.Phase3CascadeDeepV2.kish_ess_bounds
#print axioms Cascade.Phase3MeasureMCT.measure_variance_nonneg_and_affine
#print axioms Cascade.Phase3MeasureMCT.measure_chebyshev_inequality
#print axioms Cascade.Phase3MeasureMCT.measure_covariance_cauchy_schwarz
#print axioms Cascade.Phase3MeasureMCT.measure_law_of_total_variance
#print axioms Cascade.Phase3MeasureMCT.measure_is_unbiased_and_variance
#print axioms Cascade.Phase3MeasureMCT.measure_involutive_hmc_invariance
#print axioms Cascade.Phase3MeasureMCT.measure_defensive_mixture_kl_bound
#print axioms Cascade.Phase3MeasureMCT.measure_kantorovich_rubinstein_weak_duality
#print axioms Cascade.Phase3MCMCErgodic.coupling_tv_inequality_finite
#print axioms Cascade.Phase3MCMCErgodic.reversible_two_step_psd_and_var_contraction
#print axioms Cascade.Phase3MCMCErgodic.lazy_reversible_kernel_psd
#print axioms Cascade.Phase3MCMCErgodic.dobrushin_n_step_tv_contraction
#print axioms Cascade.Phase3MCMCErgodic.cheeger_indicator_dirichlet_identity
#print axioms Cascade.Phase3MCMCErgodic.gibbs_two_block_invariance
#print axioms Cascade.Phase3MCMCErgodic.slice_sampling_auxiliary_reversible_psd
#print axioms Cascade.Phase3MCMCErgodic.em_monotone_marginal_log_likelihood
#print axioms Cascade.Phase3BayesInference.laplace_rule_of_succession
#print axioms Cascade.Phase3BayesInference.normal_normal_sequential_invariance
#print axioms Cascade.Phase3BayesInference.bma_law_of_total_variance
#print axioms Cascade.Phase3BayesInference.normal_normal_empirical_bayes_risk_dominance
#print axioms Cascade.Phase3BayesInference.dirichlet_categorical_posterior_predictive
#print axioms Cascade.Phase3BayesInference.predictive_cross_entropy_kl_decomposition
#print axioms Cascade.Phase3BayesInference.likelihood_ratio_evalue_and_markov
#print axioms Cascade.Phase3BayesInference.evalue_convex_and_product_closure
#print axioms Cascade.Phase3Concentration.efron_stein_two_variable_finite
#print axioms Cascade.Phase3Concentration.log_sum_exp_smooth_max_sandwich
#print axioms Cascade.Phase3Concentration.renyi_half_kl_two_order
#print axioms Cascade.Phase3Concentration.log_sum_inequality_finite
#print axioms Cascade.Phase3Concentration.kl_jointly_convex_finite
#print axioms Cascade.Phase3Concentration.shannon_entropy_concave_finite
#print axioms Cascade.Phase3Concentration.kl_pythagorean_inequality_finite
#print axioms Cascade.Phase3Concentration.bennett_exp_quadratic_bound
#print axioms Cascade.Phase3Variational.mean_field_cavi_coordinate_optimal
#print axioms Cascade.Phase3Variational.tempered_elbo_identity_and_bound
#print axioms Cascade.Phase3Variational.iwelbo_two_sample_tightening
#print axioms Cascade.Phase3Variational.mixture_forward_kl_js_decomposition
#print axioms Cascade.Phase3Variational.chi2_nonneg_zero_iff_and_renyi2
#print axioms Cascade.Phase3Variational.entropic_ot_gibbs_optimal
#print axioms Cascade.Phase3Variational.natural_gradient_reparam_invariance_1d
#print axioms Cascade.Phase3Variational.laplace_evidence_gaussian_1d
#print axioms Cascade.Phase3SMCAndResampling.resampling_unbiased_expectation
#print axioms Cascade.Phase3SMCAndResampling.ess_weight_tempering_max_at_zero
#print axioms Cascade.Phase3SMCAndResampling.smc_ess_threshold_max_weight_bound
#print axioms Cascade.Phase3SMCAndResampling.particle_weight_degeneracy_product
#print axioms Cascade.Phase3SMCAndResampling.mis_balance_heuristic_unbiased
#print axioms Cascade.Phase3SMCAndResampling.rao_blackwellized_is_variance_reduction
#print axioms Cascade.Phase3SMCAndResampling.split_rhat_within_between_bounds
#print axioms Cascade.Phase3SMCAndResampling.mcse_ess_scaling_bound
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_zero
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_pos
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_continuous
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_strict_anti
#print axioms Cascade.Phase3SMCAndResampling.ess_tempering_bisection_unique_root
#print axioms Cascade.Phase3ProbMatrix.schur_complement_2x2_pd
#print axioms Cascade.Phase3ProbMatrix.bivariate_gaussian_conditional_var_reduction
#print axioms Cascade.Phase3ProbMatrix.sherman_morrison_rank1_identity
#print axioms Cascade.Phase3ProbMatrix.expected_quadratic_form_identity
#print axioms Cascade.Phase3ProbMatrix.ridge_regression_optimal_lambda
#print axioms Cascade.Phase3ProbMatrix.paley_zygmund_inequality_finite
#print axioms Cascade.Phase3ProbMatrix.cantelli_one_sided_chebyshev_finite
#print axioms Cascade.Phase3ProbMatrix.fenchel_young_log_exp_duality
#print axioms Cascade.Phase3LangevinDiffusion.leapfrog_symplectic_area_preserving
#print axioms Cascade.Phase3LangevinDiffusion.leapfrog_time_reversibility_1d
#print axioms Cascade.Phase3LangevinDiffusion.harmonic_oscillator_leapfrog_modified_hamiltonian
#print axioms Cascade.Phase3LangevinDiffusion.ou_process_stationary_variance_exact
#print axioms Cascade.Phase3LangevinDiffusion.ula_gaussian_asymptotic_bias
#print axioms Cascade.Phase3LangevinDiffusion.mala_gaussian_log_acceptance_error
#print axioms Cascade.Phase3LangevinDiffusion.gaussian_fisher_divergence_closed_form
#print axioms Cascade.Phase3LangevinDiffusion.gaussian_log_sobolev_shift_equality
#print axioms Cascade.Phase3SequentialBayes.optional_stopping_two_step_finite
#print axioms Cascade.Phase3SequentialBayes.doob_maximal_two_step_submartingale
#print axioms Cascade.Phase3SequentialBayes.bandit_simple_regret_optimality
#print axioms Cascade.Phase3SequentialBayes.ucb_hoeffding_radius_monotonicity
#print axioms Cascade.Phase3SequentialBayes.hedge_exponential_weights_potential
#print axioms Cascade.Phase3SequentialBayes.conformal_prediction_finite_coverage
#print axioms Cascade.Phase3SequentialBayes.ece_squared_le_brier_calibration
#print axioms Cascade.Phase3SequentialBayes.normal_normal_bayes_factor_occam
#print axioms Cascade.Phase3NonparamAndKernel.psd_kernel_cauchy_schwarz
#print axioms Cascade.Phase3NonparamAndKernel.mmd_squared_nonneg_and_expansion
#print axioms Cascade.Phase3NonparamAndKernel.gaussian_rbf_kernel_properties
#print axioms Cascade.Phase3NonparamAndKernel.kernel_psd_cone_and_feature_closure
#print axioms Cascade.Phase3NonparamAndKernel.ksd_squared_nonneg_finite
#print axioms Cascade.Phase3NonparamAndKernel.empirical_cdf_monotone_bounds
#print axioms Cascade.Phase3NonparamAndKernel.kaplan_meier_survival_nelson_aalen_bound
#print axioms Cascade.Phase3NonparamAndKernel.dirichlet_process_stick_breaking_sum
#print axioms Cascade.Phase3CurvedPmr.pmr_orthogonal_variance_algebra
#print axioms Cascade.Phase3CurvedPmr.pmr_generalized_detailed_balance
#print axioms Cascade.Phase3CurvedPmr.pmr_ar1_autocorr_time_monotone
#print axioms Cascade.Phase3CurvedPmr.unimodal_fast_path_f11_unbiased
#print axioms Cascade.Phase3CurvedPmr.psis_k_gate_formula_bounds
#print axioms Cascade.Phase3CurvedPmr.laplace_box_tail_domination
#print axioms Cascade.Phase3IrCharts.intercept_collapse_bijection_and_unit_jacobian
#print axioms Cascade.Phase3IrCharts.intercept_collapse_prior_marginalization
#print axioms Cascade.Phase3IrCharts.ratio_chart_bijection_and_jacobian
#print axioms Cascade.Phase3IrCharts.partial_non_center_bijection_and_jacobian
#print axioms Cascade.Phase3IrCharts.crossed_plate_conditional_independence
#print axioms Cascade.Phase3PseudoMarginalAsis.pm_extended_detailed_balance
#print axioms Cascade.Phase3PseudoMarginalAsis.pm_extended_kernel_invariance
#print axioms Cascade.Phase3PseudoMarginalAsis.pm_marginal_pi_invariance
#print axioms Cascade.Phase3PseudoMarginalAsis.asis_composition_invariance
#print axioms Cascade.Phase3PseudoMarginalAsis.pm_log_z_var_cap_pos_and_mono
#print axioms Cascade.cell_aggregation_identity
#print axioms Cascade.cell_aggregation_gradient
#print axioms Cascade.log_diff_exp_identity
#print axioms Cascade.log_diff_exp_monotone
#print axioms Cascade.normal_cdf_symmetry
#print axioms Cascade.normal_lccdf_symmetry
#print axioms Cascade.Phase3HierWiring.two_parent_funnel_bijection
#print axioms Cascade.Phase3HierWiring.composed_funnel_affine_log_jacobian
#print axioms Cascade.Phase3HierWiring.composed_funnel_evidence_invariance
#print axioms Cascade.Phase3HierWiring.asis_kernel_composition_invariant
#print axioms Cascade.Phase3HierWiring.funnel_mapped_asis_detailed_balance
#print axioms Cascade.Phase3HierWiring.helmert_orthogonal_norm_preserving
#print axioms Cascade.Phase3HierWiring.bonferroni_f_gate_monotone
#print axioms Cascade.Phase3RosenbrockHsgp.rosenbrock_shear_flattening_exact
#print axioms Cascade.Phase3RosenbrockHsgp.rosenbrock_multi_pair_kernel_dim_bound
#print axioms Cascade.Phase3RosenbrockHsgp.rosenbrock_multi_pair_shear_bijection
#print axioms Cascade.Phase3RosenbrockHsgp.hsgp_per_row_log_var_deriv
#print axioms Cascade.Phase3GpCert.latent_gaussian_marginal_identity
#print axioms Cascade.Phase3GpCert.matern12_markov_kalman_factorization
#print axioms Cascade.Phase3GpCert.geometric_slab_exterior_tail_1d
#print axioms Cascade.Phase3GpCert.quadrant_exponential_tail_2d
#print axioms Cascade.Phase3AtlasSota.stratified_mixture_is_unbiased_proof
#print axioms Cascade.Phase3AtlasSota.stratified_variance_domination_proof
#print axioms Cascade.Phase3AtlasSota.systematic_stratum_offspring_bounds_proof
#print axioms Cascade.Phase3AtlasSota.hamilton_apportionment_exact_sum_and_bound_proof
#print axioms Cascade.Phase3AtlasSota.shrinkage_and_quantile_laws_monotone_proof
#print axioms Cascade.Phase3HighDBnn.dense_cov_param_count_arith
#print axioms Cascade.Phase3HighDBnn.centered_funnel_sufficient_stats
#print axioms Cascade.Phase3HighDBnn.low_rank_diag_spd
#print axioms Cascade.Phase3HighDBnn.high_d_sym_t2_mixture_invariance
#print axioms Cascade.Phase3RqmcPolish.cranley_patterson_fract_bijection_proof
#print axioms Cascade.Phase3RqmcPolish.rqmc_mixture_is_unbiased_proof
#print axioms Cascade.Phase3RqmcPolish.diagonal_shrinkage_pd_and_trace_proof
#print axioms Cascade.Phase3RqmcPolish.student_t_tail_domination_proof
#print axioms Cascade.Phase3MciBarker.imh_detailed_balance_proof
#print axioms Cascade.Phase3MciBarker.imh_kernel_invariant_proof
#print axioms Cascade.Phase3MciBarker.imh_maximal_coupling_meeting_ge_proof
#print axioms Cascade.Phase3MciBarker.imh_meeting_tail_geometric_proof
#print axioms Cascade.Phase3MciBarker.barker_g_scaling_proof
#print axioms Cascade.Phase3MciBarker.barker_detailed_balance_proof
#print axioms Cascade.Phase3MciBarker.barker_kernel_invariant_proof
#print axioms Cascade.Phase3MciBarker.barker_symmetric_accept_eq_barker_proof
#print axioms Cascade.Phase3MciBarker.invariant_of_detailed_balance
#print axioms Cascade.Phase3MciBarker.mhKernel_row_sum
#print axioms Cascade.Phase3MciBarker.mci_meet_iff
#print axioms Cascade.Phase3ShearStein.polynomial_shear_bijection_unit_jacobian
#print axioms Cascade.Phase3ShearStein.stein_control_variate_unbiased
#print axioms Cascade.Phase3ShearStein.stein_zv_variance_reduction
#print axioms Cascade.fundamental_domain_pushforward_exact
#print axioms Cascade.deo_swap_preserves_product_measure
#print axioms Cascade.syed_round_trip_rate_bound

#print axioms Cascade.pilot_proposal_evidence

#print axioms Cascade.Hierarchical.funnel_forward_inverse
#print axioms Cascade.Hierarchical.funnel_inverse_forward
#print axioms Cascade.Hierarchical.funnel_log_jacobian_sum
#print axioms Cascade.Hierarchical.funnel_pushforward_pi_invariance
#print axioms Cascade.Hierarchical.funnel_evidence_invariant
#print axioms Cascade.Hierarchical.orthogonal_det_sq_one
#print axioms Cascade.Hierarchical.orthogonal_log_abs_det_zero
#print axioms Cascade.Hierarchical.asis_noncentered_jacobian_pos
#print axioms Cascade.Hierarchical.asis_mh_detailed_balance
#print axioms Cascade.Hierarchical.involutive_mh_detailed_balance
#print axioms Cascade.Hierarchical.bnn_sign_flip_involution
#print axioms Cascade.Hierarchical.bnn_neuron_swap_involution
#print axioms Cascade.Hierarchical.multilevel_normal_schur_identity

#print axioms Cascade.Phase3MethodOpt.affine_teleport_involution
#print axioms Cascade.Phase3MethodOpt.affine_teleport_detailed_balance
#print axioms Cascade.Phase3MethodOpt.affine_teleport_matched_acceptance_one
#print axioms Cascade.Phase3MethodOpt.per_chart_mixture_reversible
#print axioms Cascade.Phase3MethodOpt.per_chart_mixture_invariant
#print axioms Cascade.Phase3MethodOpt.kernel_comp_invariant
#print axioms Cascade.Phase3MethodOpt.kantorovichDual_concave
#print axioms Cascade.Phase3MethodOpt.laguerre_cell_supergradient
#print axioms Cascade.Phase3MethodOpt.laguerre_mass_balance_global_optimum

#print axioms Cascade.MetricAndSbi.nutpie_gaussian_exact_recovery
#print axioms Cascade.MetricAndSbi.nutpie_scale_equivariance
#print axioms Cascade.MetricAndSbi.nutpie_log_error_le_worst
#print axioms Cascade.MetricAndSbi.nutpie_log_error_lt_worst_of_ne
#print axioms Cascade.MetricAndSbi.nutpie_minimax_unique
#print axioms Cascade.MetricAndSbi.defensive_mixture_density_ratio_bound
#print axioms Cascade.MetricAndSbi.defensive_mixture_second_moment_integrand_bound
#print axioms Cascade.MetricAndSbi.sbi_importance_expectation_unbiased
#print axioms Cascade.MetricAndSbi.sbi_importance_evidence_unbiased
#print axioms Cascade.MetricAndSbi.kl_integrand_ge_diff
#print axioms Cascade.MetricAndSbi.gibbs_inequality_kl_nonneg
#print axioms Cascade.MetricAndSbi.gibbs_inequality_strict_of_mismatch

#print axioms Cascade.Transform.pushforward_pi_invariance
#print axioms Cascade.Transform.pushforward_evidence_invariant
#print axioms Cascade.Transform.unit_jacobian_shear_det_one
#print axioms Cascade.Transform.unit_jacobian_shear_log_det_zero
#print axioms Cascade.Transform.funnel_triangular_log_jacobian
#print axioms Cascade.Transform.split_pilot_is_unbiased_given_half_a
#print axioms Cascade.Transform.chi2_dominance_monotone_in_second_moment
#print axioms Cascade.Transform.log_weight_variance_gate_monotone

-- Specializing the cardinality assumptions recovers the original 256-output
-- statements. Abstract the size first so elaboration does not enumerate
-- functions out of Fin 256.
section
open Posterior.LogDelete Posterior.LogProject

example (offset : ℝ) (f : (Fin 256 → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    208 * |select raw (fun a => ell a + offset) f - test (law raw ell) f| < priorityDeficit := by
  generalize hn : 256 = n at *
  exact sameProblem (by simp [hn]) offset f hf

example (offset : ℝ) (f : (Fin 256 → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    208 * |select raw (fun a => ell a + offset) f - test (law raw ell) f| <
    test gprob (noHigh (ι := Fin 256)) - test (law raw ell) (allLow (ι := Fin 256)) := by
  generalize hn : 256 = n at *
  exact comparison256 (by simp [hn]) offset f hf

example (c : ℝ) (f : (Fin 256 → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    208 * |estimate raw (projection (fun a => ell a + c)) f - test (law raw ell) f| <
    test gprob (noHigh (ι := Fin 256)) - test (law raw ell) (allLow (ι := Fin 256)) := by
  generalize hn : 256 = n at *
  exact sameBinary (by simp [hn]) c f hf

end

-- Finite posterior calculations and sampler comparisons, including supporting lemmas.
-- Bridge
#print axioms Posterior.Bridge.centeredRow
#print axioms Posterior.Bridge.orth
#print axioms Posterior.Bridge.meanZero
#print axioms Posterior.Bridge.cost
#print axioms Posterior.Bridge.nonnegD
#print axioms Posterior.Bridge.cross
#print axioms Posterior.Bridge.totalCross
#print axioms Posterior.Bridge.colorCost
#print axioms Posterior.Bridge.colorCross
#print axioms Posterior.Bridge.colorZero
#print axioms Posterior.Bridge.mean
#print axioms Posterior.Bridge.coldPath

-- Chain
#print axioms Posterior.FinitePath.collect
#print axioms Posterior.FinitePath.disintegrate
#print axioms Posterior.FinitePath.reverse
#print axioms Posterior.FinitePath.leftLaw
#print axioms Posterior.FinitePath.rightLaw
#print axioms Posterior.FinitePath.stationary
#print axioms Posterior.FinitePath.future
#print axioms Posterior.FinitePath.nonnegF
#print axioms Posterior.FinitePath.energyNonneg
#print axioms Posterior.FinitePath.fsub
#print axioms Posterior.FinitePath.fadd
#print axioms Posterior.FinitePath.fscale
#print axioms Posterior.FinitePath.contract
#print axioms Posterior.FinitePath.polar
#print axioms Posterior.FinitePath.stepZero
#print axioms Posterior.FinitePath.stepCost
#print axioms Posterior.FinitePath.stepCov
#print axioms Posterior.FinitePath.expLinear
#print axioms Posterior.FinitePath.expSub
#print axioms Posterior.FinitePath.correctionMean
#print axioms Posterior.FinitePath.firstMoment
#print axioms Posterior.FinitePath.anyStart
#print axioms Posterior.FinitePath.secondMomentPath
#print axioms Posterior.FinitePath.secondRec
#print axioms Posterior.FinitePath.gainBound
#print axioms Posterior.FinitePath.fullPath
#print axioms Posterior.FinitePath.finiteGain
#print axioms Posterior.FinitePath.noIncrease
#print axioms Posterior.FinitePath.systemInjective
#print axioms Posterior.FinitePath.existsReport
#print axioms Posterior.FinitePath.stationaryAverages

-- Contrast
#print axioms Posterior.HiddenChoice.posLeft
#print axioms Posterior.HiddenChoice.posRight
#print axioms Posterior.HiddenChoice.conductancePos
#print axioms Posterior.HiddenChoice.chargePos
#print axioms Posterior.HiddenChoice.noCross
#print axioms Posterior.HiddenChoice.preserves
#print axioms Posterior.HiddenChoice.squareIdentity
#print axioms Posterior.HiddenChoice.squareSaving
#print axioms Posterior.HiddenChoice.sharpAtFloor
#print axioms Posterior.HiddenChoice.interpolate
#print axioms Posterior.HiddenChoice.convexSaving
#print axioms Posterior.HiddenChoice.shiftRaw
#print axioms Posterior.HiddenChoice.throughRaw
#print axioms Posterior.HiddenChoice.aggregate
#print axioms Posterior.HiddenChoice.squaredPath
#print axioms Posterior.HiddenChoice.convexPath
#print axioms Posterior.HiddenChoice.meanPath

-- Deletion
#print axioms Posterior.LogDelete.gapPositive
#print axioms Posterior.LogDelete.smallExp
#print axioms Posterior.LogDelete.expBack
#print axioms Posterior.LogDelete.highCharge
#print axioms Posterior.LogDelete.lowCharge
#print axioms Posterior.LogDelete.clipCost
#print axioms Posterior.LogDelete.pointCost
#print axioms Posterior.LogDelete.shift
#print axioms Posterior.LogDelete.normalization
#print axioms Posterior.LogDelete.normBound
#print axioms Posterior.LogDelete.valid
#print axioms Posterior.LogDelete.exchange
#print axioms Posterior.LogDelete.pool
#print axioms Posterior.LogDelete.dq
#print axioms Posterior.LogDelete.single
#print axioms Posterior.LogDelete.meanLog
#print axioms Posterior.LogDelete.target
#print axioms Posterior.LogDelete.singleGap
#print axioms Posterior.LogDelete.productGap
#print axioms Posterior.LogDelete.pooledForm
#print axioms Posterior.LogDelete.divergenceNonneg
#print axioms Posterior.LogDelete.oneAverage
#print axioms Posterior.LogDelete.over
#print axioms Posterior.LogDelete.complementSel
#print axioms Posterior.LogDelete.complementTest
#print axioms Posterior.LogDelete.wholeBatch
#print axioms Posterior.LogDelete.optimize
#print axioms Posterior.LogDelete.optimizedBatch
#print axioms Posterior.LogDelete.noClipUpper
#print axioms Posterior.LogDelete.noClip
#print axioms Posterior.LogDelete.bound256
#print axioms Posterior.LogDelete.lowEntropy
#print axioms Posterior.LogDelete.highEntropy
#print axioms Posterior.LogDelete.witness
#print axioms Posterior.LogDelete.rangeWitness
#print axioms Posterior.LogDelete.exactDeficit
#print axioms Posterior.LogDelete.sameProblem
#print axioms Posterior.LogDelete.gateLaw
#print axioms Posterior.LogDelete.productTest
#print axioms Posterior.LogDelete.allLowProb
#print axioms Posterior.LogDelete.noHighProb
#print axioms Posterior.LogDelete.comparison256

-- Envelope
#print axioms Posterior.CrossedRejection.below_tangent_cap
#print axioms Posterior.CrossedRejection.positive_half
#print axioms Posterior.CrossedRejection.positive_side
#print axioms Posterior.CrossedRejection.positive_remainder
#print axioms Posterior.CrossedRejection.global_upper
#print axioms Posterior.CrossedRejection.global_lower
#print axioms Posterior.CrossedRejection.second_nonneg
#print axioms Posterior.CrossedRejection.regression_bound
#print axioms Posterior.CrossedRejection.shift_fourth
#print axioms Posterior.CrossedRejection.independent_fourth
#print axioms Posterior.CrossedRejection.residual_nonneg
#print axioms Posterior.CrossedRejection.fourth_core
#print axioms Posterior.CrossedRejection.independent_bound
#print axioms Posterior.CrossedRejection.point_width
#print axioms Posterior.CrossedRejection.mass_ceiling
#print axioms Posterior.CrossedRejection.conditional_law
#print axioms Posterior.CrossedRejection.finite_certificate

-- Grid
#print axioms Posterior.PosteriorGrid.limits
#print axioms Posterior.PosteriorGrid.boundedAbs
#print axioms Posterior.PosteriorGrid.discriminant
#print axioms Posterior.PosteriorGrid.likelihoodUniform
#print axioms Posterior.PosteriorGrid.acceptance
#print axioms Posterior.PosteriorGrid.grid6808

-- Pairing
#print axioms Posterior.PairedRuns.iidLaw
#print axioms Posterior.PairedRuns.pairedLaw
#print axioms Posterior.PairedRuns.productIdentity
#print axioms Posterior.PairedRuns.iidMoment
#print axioms Posterior.PairedRuns.pairedMoment
#print axioms Posterior.PairedRuns.riskExpansion
#print axioms Posterior.PairedRuns.gainIdentity
#print axioms Posterior.PairedRuns.pairedSafe
#print axioms Posterior.PairedRuns.safeSquare
#print axioms Posterior.PairedRuns.entryBound
#print axioms Posterior.PairedRuns.riskDifference
#print axioms Posterior.PairedRuns.momentBound
#print axioms Posterior.PairedRuns.universalCeiling
#print axioms Posterior.PairedRuns.medianOptimal
#print axioms Posterior.PairedRuns.flipCentered
#print axioms Posterior.PairedRuns.orientLaw
#print axioms Posterior.PairedRuns.flipRule

-- Poisson
#print axioms Posterior.PoissonBudget.tangent
#print axioms Posterior.PoissonBudget.square
#print axioms Posterior.PoissonBudget.optimum
#print axioms Posterior.PoissonBudget.stability
#print axioms Posterior.PoissonBudget.scalarIdentity
#print axioms Posterior.PoissonBudget.decompose
#print axioms Posterior.PoissonBudget.finiteUpper
#print axioms Posterior.PoissonBudget.parameter

-- Projection
#print axioms Posterior.LogProject.scalarCost
#print axioms Posterior.LogProject.scoreBudget
#print axioms Posterior.LogProject.negativeMass
#print axioms Posterior.LogProject.thresholdExists
#print axioms Posterior.LogProject.projected
#print axioms Posterior.LogProject.proportional
#print axioms Posterior.LogProject.unchanged
#print axioms Posterior.LogProject.swapSigned
#print axioms Posterior.LogProject.splitSigned
#print axioms Posterior.LogProject.signedUpper
#print axioms Posterior.LogProject.projectedUpper
#print axioms Posterior.LogProject.anyBatch
#print axioms Posterior.LogProject.projectionBound
#print axioms Posterior.LogProject.uniqueIfSmall
#print axioms Posterior.LogProject.projectedNoClip
#print axioms Posterior.LogProject.finite256
#print axioms Posterior.LogProject.separation
#print axioms Posterior.LogProject.sameBinary
#print axioms Posterior.LogProject.form
#print axioms Posterior.LogProject.singleSlope
#print axioms Posterior.LogProject.stability
#print axioms Posterior.LogProject.testStability
#print axioms Posterior.LogProject.rangeStability

-- Reserve
#print axioms Posterior.SequentialReserve.slices
#print axioms Posterior.SequentialReserve.one_step
#print axioms Posterior.SequentialReserve.path
#print axioms Posterior.SequentialReserve.leaf
#print axioms Posterior.SequentialReserve.interval
#print axioms Posterior.SequentialReserve.retained
#print axioms Posterior.SequentialReserve.decode
#print axioms Posterior.SequentialReserve.postprocess
#print axioms Posterior.SequentialReserve.finite_address
#print axioms Posterior.SequentialReserve.bit_margin

-- Resolution
#print axioms Posterior.BitBudget.rem_bounds
#print axioms Posterior.BitBudget.price_nonneg
#print axioms Posterior.BitBudget.price_upper
#print axioms Posterior.BitBudget.price_lower
#print axioms Posterior.BitBudget.atom_lower
#print axioms Posterior.BitBudget.atom_floor
#print axioms Posterior.BitBudget.atom_up
#print axioms Posterior.BitBudget.top
#print axioms Posterior.BitBudget.weak_dual
#print axioms Posterior.BitBudget.attain
#print axioms Posterior.BitBudget.exact_threshold
#print axioms Posterior.BitBudget.clipped_lower
#print axioms Posterior.BitBudget.clipped_upper
#print axioms Posterior.BitBudget.address_charge
#print axioms Posterior.BitBudget.padded_decoder
#print axioms Posterior.BitBudget.mass_table
#print axioms Posterior.BitBudget.scalars
#print axioms Posterior.BitBudget.combine

-- Sums
#print axioms Posterior.RareCorrection.cubic
#print axioms Posterior.RareCorrection.cubic_log
#print axioms Posterior.RareCorrection.one_sum
#print axioms Posterior.RareCorrection.two_sums
#print axioms Posterior.RareCorrection.squares
#print axioms Posterior.RareCorrection.drift
#print axioms Posterior.RareCorrection.square_absorb
#print axioms Posterior.RareCorrection.linear_parts
#print axioms Posterior.RareCorrection.moment_bound
#print axioms Posterior.RareCorrection.identity
#print axioms Posterior.RareCorrection.quartic
#print axioms Posterior.RareCorrection.finite_square
#print axioms Posterior.RareCorrection.dominated
#print axioms Posterior.RareCorrection.log_sum
#print axioms Posterior.RareCorrection.log_base_product
#print axioms Posterior.RareCorrection.quartic_to_log
#print axioms Posterior.RareCorrection.acceptance_gap
#print axioms Posterior.RareCorrection.identity_three
#print axioms Posterior.RareCorrection.quartic_three
#print axioms Posterior.RareCorrection.sixth_minorant
#print axioms Posterior.RareCorrection.common_shift

-- Sweep
#print axioms Posterior.OrderedSweeps.no_cost
#print axioms Posterior.OrderedSweeps.ordered
#print axioms Posterior.OrderedSweeps.start
#print axioms Posterior.OrderedSweeps.next_bound
#print axioms Posterior.OrderedSweeps.distance
#print axioms Posterior.OrderedSweeps.edge_sum
#print axioms Posterior.OrderedSweeps.forest_calculation
#print axioms Posterior.OrderedSweeps.forest_roots
#print axioms Posterior.OrderedSweeps.log_convex_growth
#print axioms Posterior.OrderedSweeps.mean_shift

-- Two
#print axioms Posterior.PosteriorBatch.keepValid
#print axioms Posterior.PosteriorBatch.meanValid
#print axioms Posterior.PosteriorBatch.outputLaw
#print axioms Posterior.PosteriorBatch.outputUnit
#print axioms Posterior.PosteriorBatch.targetUnit
#print axioms Posterior.PosteriorBatch.chord
#print axioms Posterior.PosteriorBatch.meanDeviation
#print axioms Posterior.PosteriorBatch.reduceToBinary
#print axioms Posterior.PosteriorBatch.gainValid
#print axioms Posterior.PosteriorBatch.outputNonneg
#print axioms Posterior.PosteriorBatch.targetNonneg
#print axioms Posterior.PosteriorBatch.cubic
#print axioms Posterior.PosteriorBatch.binaryBound
#print axioms Posterior.PosteriorBatch.guarantee
#print axioms Posterior.PosteriorBatch.coinData
#print axioms Posterior.PosteriorBatch.coinTV
#print axioms Posterior.PosteriorBatch.binaryAttains
#print axioms Posterior.PosteriorBatch.priorityFormula
#print axioms Posterior.PosteriorBatch.comparison
#print axioms Posterior.PosteriorBatch.anonymousReduction
#print axioms Posterior.PosteriorBatch.anyExtension
#print axioms Posterior.PosteriorBatch.lowFacts
#print axioms Posterior.PosteriorBatch.twoLower
#print axioms Posterior.PosteriorBatch.ratioIdentity

-- WindowControl
#print axioms Posterior.WindowControl.flip
#print axioms Posterior.WindowControl.same
#print axioms Posterior.WindowControl.difference
#print axioms Posterior.WindowControl.centered
#print axioms Posterior.WindowControl.orthogonal
#print axioms Posterior.WindowControl.incoming
#print axioms Posterior.WindowControl.positive
#print axioms Posterior.WindowControl.secondMoment
#print axioms Posterior.WindowControl.accumLower
#print axioms Posterior.WindowControl.finiteMean

-- Windows
#print axioms Posterior.TrajectoryWindows.cycleSkew
#print axioms Posterior.TrajectoryWindows.zeroRow
#print axioms Posterior.TrajectoryWindows.zeroCol
#print axioms Posterior.TrajectoryWindows.holds
#print axioms Posterior.TrajectoryWindows.invariant
#print axioms Posterior.TrajectoryWindows.rewardLaw
#print axioms Posterior.TrajectoryWindows.difference
#print axioms Posterior.TrajectoryWindows.comparison

-- QuantitativeSbc (37)
#print axioms Foundations.QuantitativeSbc.stepVector_risk
#print axioms Foundations.QuantitativeSbc.rankScore_bounds
#print axioms Foundations.QuantitativeSbc.stepWeight_nonneg
#print axioms Foundations.QuantitativeSbc.sum_stepWeight
#print axioms Foundations.QuantitativeSbc.expected_rankScore_eq
#print axioms Foundations.QuantitativeSbc.cdfRisk_bounds
#print axioms Foundations.QuantitativeSbc.singleTruth_bias_bounds
#print axioms Foundations.QuantitativeSbc.rankLowerScore_gap
#print axioms Foundations.QuantitativeSbc.rankLowerScore_ge
#print axioms Foundations.QuantitativeSbc.clipRisk_contraction
#print axioms Foundations.QuantitativeSbc.popoviciu_bound
#print axioms Foundations.QuantitativeSbc.mean_abs_dev_le_sqrt_var
#print axioms Foundations.QuantitativeSbc.prop5_upper
#print axioms Foundations.QuantitativeSbc.noEvaluator_endpoint_risks
#print axioms Foundations.QuantitativeSbc.model2Law_eq_model1Law_of_injective
#print axioms Foundations.QuantitativeSbc.model1Law_nonneg
#print axioms Foundations.QuantitativeSbc.model2Law_nonneg
#print axioms Foundations.QuantitativeSbc.model1Law_sum_one
#print axioms Foundations.QuantitativeSbc.model2Law_sum_one
#print axioms Foundations.QuantitativeSbc.collision_prob_le
#print axioms Foundations.QuantitativeSbc.tv_model1_model2_le
#print axioms Foundations.QuantitativeSbc.leCam_two_point
#print axioms Foundations.QuantitativeSbc.prop5_lower_lecam
#print axioms Foundations.QuantitativeSbc.cone_moments_small
#print axioms Foundations.QuantitativeSbc.cone_moments_nonneg
#print axioms Foundations.QuantitativeSbc.contest_string_factorization
#print axioms Foundations.QuantitativeSbc.contest_marginal_law
#print axioms Foundations.QuantitativeSbc.contest_marginal_sum_one
#print axioms Foundations.QuantitativeSbc.contest_conditional_indep_of_k
#print axioms Foundations.QuantitativeSbc.condStringWeight_sum_one
#print axioms Foundations.QuantitativeSbc.contest_sufficiency_reduction
#print axioms Foundations.QuantitativeSbc.lp_weak_duality
#print axioms Foundations.QuantitativeSbc.contest_second_moment_lt_two
#print axioms Foundations.QuantitativeSbc.contest_nonneg_lower_bound
#print axioms Foundations.QuantitativeSbc.signedScore_range
#print axioms Foundations.QuantitativeSbc.contest_signed_upper_bound
#print axioms Foundations.QuantitativeSbc.contest_signed_beats_nonneg

-- LgoMarginalizationDpi (5)
#print axioms Foundations.LgoMarginalizationDpi.lgo_marginalization_chi2_dpi
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_precision_threshold
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conditional_infinite_vs_marginal_finite
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conjugate_likelihood_ratio
#print axioms Foundations.LgoMarginalizationDpi.normal_lgo_conditional_finite_below_threshold

-- Complete audit coverage: Foundations/BayesianCore.lean (4)
#print axioms Cascade.Phase3BayesianCore.my_sum_div
#print axioms Cascade.Phase3BayesianCore.wsum_pos
#print axioms Cascade.Phase3BayesianCore.dv_term
#print axioms Cascade.Phase3BayesianCore.hell_term

-- Complete audit coverage: Foundations/Cascade.lean (14)
#print axioms Cascade.weighted_cauchy_schwarz
#print axioms Cascade.reweight_algebra
#print axioms Cascade.poe_two_integral
#print axioms Cascade.telescoping_Ico
#print axioms Cascade.mul_min_one_div
#print axioms Cascade.sum_sq_sub
#print axioms Cascade.Phase3Cascade.defensive_domination_ess_tv
#print axioms Cascade.Phase3Cascade.second_moment_reweight_monotone
#print axioms Cascade.Phase3Cascade.poe_beta_transform_pushforward
#print axioms Cascade.Phase3Cascade.feynman_poe_dirichlet_norm_three
#print axioms Cascade.Phase3Cascade.coupled_mcmc_unbiased_telescoping
#print axioms Cascade.Phase3Cascade.mh_detailed_balance_invariant
#print axioms Cascade.Phase3Cascade.tempering_log_z_convex
#print axioms Cascade.Phase3Cascade.tempering_path_cauchy_schwarz_optimal

-- Complete audit coverage: Foundations/CascadeBridge.lean (8)
#print axioms Cascade.Phase3CascadeBridge.optimal_bridge_sampling_mse
#print axioms Cascade.Phase3CascadeBridge.multilevel_mc_optimal_allocation
#print axioms Cascade.Phase3CascadeBridge.stein_gaussian_identity_1d
#print axioms Cascade.Phase3CascadeBridge.residual_resampling_variance_le_multinomial
#print axioms Cascade.Phase3CascadeBridge.log_concave_superlevel_convex
#print axioms Cascade.Phase3CascadeBridge.laplace_quadratic_sandwich
#print axioms Cascade.Phase3CascadeBridge.f_divergence_dpi_finite
#print axioms Cascade.Phase3CascadeBridge.tempered_ais_jarzynski_unbiased

-- Complete audit coverage: Foundations/CascadeDeep.lean (8)
#print axioms Cascade.Phase3CascadeDeep.dobrushin_tv_contraction
#print axioms Cascade.Phase3CascadeDeep.reversible_self_adjoint_l2
#print axioms Cascade.Phase3CascadeDeep.spectral_gap_variance_decay
#print axioms Cascade.Phase3CascadeDeep.peskun_tierney_dirichlet_order
#print axioms Cascade.Phase3CascadeDeep.barker_vs_mh_peskun
#print axioms Cascade.Phase3CascadeDeep.smc_ess_tempering_curvature
#print axioms Cascade.Phase3CascadeDeep.is_variance_chi2_identity
#print axioms Cascade.Phase3CascadeDeep.parallel_tempering_swap_detailed_balance

-- Complete audit coverage: Foundations/CellAggregation.lean (3)
#print axioms Cascade.normalPdf_neg
#print axioms Cascade.integral_Ioi_normalPdf
#print axioms Cascade.integrable_normalPdf

-- Complete audit coverage: Foundations/ExpFamily.lean (1)
#print axioms Cascade.measureReal_ge_le_integral_div

-- Complete audit coverage: Foundations/MeasureMCT.lean (3)
#print axioms Cascade.Phase3MeasureMCT.integrable_sub_mul_sub
#print axioms Cascade.Phase3MeasureMCT.integrable_sq_sub
#print axioms Cascade.Phase3MeasureMCT.sq_dev_decomp

-- Complete audit coverage: Foundations/Pilot.lean (8)
#print axioms Cascade.pilot_integral_sq_le_integral_div
#print axioms Cascade.pilot_integral_rpow_beta
#print axioms Cascade.Phase3Pilot.defensive_ess_floor_general
#print axioms Cascade.Phase3Pilot.is_kahn_marshall_optimal
#print axioms Cascade.Phase3Pilot.tv_le_half_sqrt_chi2
#print axioms Cascade.Phase3Pilot.suwa_todo_kernel_invariant
#print axioms Cascade.Phase3Pilot.stratified_rao_blackwell_pythagoras
#print axioms Cascade.Phase3Pilot.feynman_poe_dirichlet_norm_two

-- Complete audit coverage: Foundations/ShearStein.lean (9)
#print axioms Cascade.Phase3ShearStein.shearInverseAux_eq
#print axioms Cascade.Phase3ShearStein.shearInverse_left
#print axioms Cascade.Phase3ShearStein.shearInverse_right
#print axioms Cascade.Phase3ShearStein.shearForward_hasFDerivAt
#print axioms Cascade.Phase3ShearStein.shearForward_differentiableAt
#print axioms Cascade.Phase3ShearStein.shearPrefixProj_single_eq_zero
#print axioms Cascade.Phase3ShearStein.shearJacobian_upper_eq_zero
#print axioms Cascade.Phase3ShearStein.shearJacobian_diag_eq_one
#print axioms Cascade.Phase3ShearStein.shearJacobian_det_eq_one

-- Complete audit coverage: Foundations/SymmetryNrpt.lean (3)
#print axioms Cascade.Phase3SymmetryNrpt.fundamental_domain_pushforward_exact
#print axioms Cascade.Phase3SymmetryNrpt.deo_swap_preserves_product_measure
#print axioms Cascade.Phase3SymmetryNrpt.syed_round_trip_rate_bound

-- Complete audit coverage: Foundations/Variational.lean (8)
#print axioms Cascade.Phase3Variational.gibbs
#print axioms Cascade.Phase3Variational.jensen_log
#print axioms Cascade.Phase3Variational.univ_nonempty_of_sum_eq_one
#print axioms Cascade.Phase3Variational.cavi_core
#print axioms Cascade.Phase3Variational.tempered_core
#print axioms Cascade.Phase3Variational.mixture_core
#print axioms Cascade.Phase3Variational.chi2_core
#print axioms Cascade.Phase3Variational.ot_core
