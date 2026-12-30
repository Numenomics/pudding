import Cascade.Kernels.LabelledMH
import Cascade.Kernels.PartialWalnuts
import Cascade.Kernels.WeightedWalnutsTree
import Cascade.Kernels.FrozenReflection
import Cascade.Transforms.DependentBasinEvidence
import Cascade.Transforms.Transform
import Cascade.Bridges.DefensiveIS
import Cascade.Bridges.Rng
import Cascade.Specs.PilotSanity
import Cascade.Kernels.Leapfrog
import Cascade.Bridges.TemperedSmc
import Cascade.Kernels.SuwaTodo
import Cascade.Kernels.DelayedAcceptance
import Cascade.Specs.Milestone2Sanity
import Cascade.Kernels.MamsGeometry
import Cascade.Kernels.MamsInvariance
import Cascade.Kernels.Walnuts
import Cascade.Kernels.NutsOrbit
import Cascade.Specs.Milestone3Sanity
import Cascade.Kernels.StickyZigZag
import Cascade.Certificates.CrownCert
import Cascade.Certificates.SteinSosCert
import Cascade.Specs.Milestone4Sanity
import Cascade.Kernels.WalnutsNutsBridge
import Cascade.Kernels.StickyZigZagCoupled
import Cascade.Certificates.CertFloatingPoint
import Cascade.Specs.Milestone5Sanity
import Cascade.Transforms.MultiDriverCgtt
import Cascade.Transforms.DiscoveryScreen
import Cascade.Kernels.SplitHarmonicWindow
import Cascade.Bridges.MultiChartTailBridge
import Cascade.Transforms.LatentGeometry
import Cascade.Bridges.PlanSampling
import Cascade.Kernels.RandomizedWalnuts
import Cascade.Certificates.RefereeRisk
import Cascade.Certificates.RefereeWeightedRisk
import Cascade.Transforms.GirsanovWiener
import Cascade.Transforms.SchurHoisting
import Cascade.Transforms.OrdinalAndWalls
import Cascade.Certificates.CertifiedCore
import Cascade.Kernels.Spdmp
import Cascade.Specs.EnginePhase1Sanity
import Cascade.Bridges.TceEvidence
import Cascade.Bridges.CoupledLag
import Cascade.Bridges.StateGraphMbar
import Cascade.Bridges.StateGraphGls
import Cascade.Transforms.IltTransport
import Cascade.Kernels.BlockCsir
import Cascade.Kernels.CdoKinetic
import Cascade.Bridges.PoeBridge
import Cascade.Certificates.DekkerDoubleFloat
import Cascade.Certificates.DekkerFastTwoSumFaithful
import Cascade.Certificates.FloatLibLogAddExp
import Cascade.Kernels.VerletReversibility
import Cascade.Kernels.SpdmpCarryover
import Cascade.Specs.EnginePhase2Sanity
import Cascade.Shells.ShellOverlap
import Cascade.Transforms.SchurCollapseV06
import Cascade.Bridges.AntitheticDefensiveV06
import Cascade.Transforms.IntraLogSumExpAndTreeV06
import Cascade.Bridges.FactorizedLiftAndFrozenIsV06
import Cascade.Certificates.SharpTruncatedTvV06
import Cascade.Kernels.AdaptiveWalnutsV06
import Cascade.Transforms.MultiParentFunnelAndBasinV06
import Cascade.Transforms.LaplaceEvidenceV06
import Cascade.Transforms.StructuralPassAndContractV06
import Cascade.Transforms.PrincipledFixesV063
import Cascade.Bridges.CrossFitBridgeAndImhThin
import Cascade.Transforms.BasinEvidence
import Cascade.Transforms.SelectedWindow
import Cascade.Transforms.CascadeV070
import Cascade.Certificates.CompiledDensityAuditV071
import Cascade.Transforms.ChildFunnels
import Cascade.Transforms.NeckPencil
import Cascade.Transforms.StraightLine
import Cascade.Transforms.HiddenMarkov
import Cascade.Transforms.GroupWhitening
import Cascade.Transforms.SparseGaussian
import Cascade.Transforms.CoordinateSymmetry
import Cascade.Transforms.FisherCongruence
import Cascade.Transforms.StepSizeRefreshGuard
import Cascade.Transforms.IrAdjointsAndGp
import Cascade.Transforms.IrGraphPlannerIdentities
import Cascade.Transforms.AffinePeelInverse
import Cascade.Transforms.UncollapsedGpCollapse
import Cascade.Transforms.MultiColorSchurAdmission
import Cascade.Transforms.ProgramFastReverse
import Cascade.Transforms.FusedDenseAdjoints
import Cascade.Bridges.HeavyTailProposal
import Cascade.Bridges.BoxMullerBounds
import Cascade.Transforms.WarmupPreconditioningInvariants
import Cascade.Transforms.CascadeV08EnvelopeAndSymBlock
import Cascade.Certificates.WarmupSplitBudget
import Cascade.Transforms.StanMirBlas3Ops
import Cascade.Transforms.SparsePredictor
import Cascade.Bridges.StanLiftCertification
import Cascade.Bridges.CompiledParallelAffinity
import Cascade.Transforms.GraphCompiledEquiv
import Cascade.Transforms.WoodburyExpressionCollapse
import Cascade.Certificates.ProgressiveBasinScreen
import Cascade.Certificates.UndiscoveredBasins
import Cascade.Certificates.TwoSampleLevel
import Cascade.Certificates.PairSearch
import Cascade.Transforms.MaskedBranchBatch
import Cascade.Bridges.DiagonalChartAndRqmc
import Cascade.Certificates.CrownOsSweepLineBsp
import Cascade.Kernels.LogisticHessianCv
import Cascade.Kernels.PdmpColumnFactorization
import Cascade.Kernels.SoaParallelInvariance
import Cascade.Transforms.AlgoBlas3Identities
import Cascade.Transforms.AlgoCurlCrownSteinIdentities
import Cascade.Transforms.CascadeSbiFastIdentities
import Cascade.Transforms.CondGaussianFlatTop
import Cascade.Transforms.FusedBasisPullback
import Cascade.Transforms.IrDiscreteAndJetIdentities
import Cascade.Transforms.IrQuadratureAndIntervalIdentities
import Cascade.Transforms.OdeScalarAndImqKsd
import Cascade.Bridges.BudgetLeaseAndPathfinder
import Cascade.Transforms.Stage0GaussianFastPaths
import Cascade.Transforms.TakahashiSelectedInverse
import Cascade.Metrics.FisherDamping
import Cascade.Metrics.SpdLdlGram
import Cascade.Transforms.GuardedRoot
import Cascade.Transforms.GuardedTransport
import Cascade.Transforms.PriorWarps
import Cascade.Transforms.SqueezeRejection
import Cascade.Transforms.CollapsedCore
import Cascade.Transforms.CollapsedCoreEvidence
import Cascade.Transforms.DynamicBlock
import Cascade.Transforms.OneSidedBridgeEvidence
import Cascade.Kernels.MamsRapidityGuard
import Cascade.Kernels.SkippingWalnuts
import Cascade.Kernels.SkippingWalnutsGeneralMetric
import Cascade.Bridges.CoupledCensoring
import Cascade.Bridges.CycleGraphHolonomy
import Cascade.Certificates.PsisFiniteSample
import Cascade.Kernels.RankOne
import Cascade.Kernels.Refresh
import Cascade.Shells.Ensemble
import Cascade.Shells.ExponentialAxis
import Cascade.Shells.FiberNormal
import Cascade.Shells.GuardedLeapfrog
import Cascade.Shells.LocalTails
import Cascade.Shells.PeakDirection
import Cascade.Shells.PeakWhitening
import Cascade.Shells.ProposalLag
import Cascade.Shells.Residual
import Cascade.Shells.ResidualBounds
import Cascade.Shells.Scatter
import Cascade.Shells.ShellFlow
import Cascade.Shells.ShellPair
import Cascade.Shells.ShellTilt
import Cascade.Shells.WarpForce
import Cascade.Transforms.ConditionalGaussianRisk
import Cascade.Transforms.ShearTransport

/-!
# Axiom audit

This audit covers proofs of frozen specifications and theorems stated directly
in the proof modules. CI checks each declaration below against the permitted
axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms Cascade.Transform.logAddExp_eq
#print axioms Cascade.Transform.sigmoid_eq
#print axioms Cascade.Transform.logSigma_closed_form
#print axioms Cascade.Transform.logSigma_hasDerivAt
#print axioms Cascade.Transform.tnc_left_inverse
#print axioms Cascade.Transform.tnc_right_inverse
#print axioms Cascade.Transform.tnc_contDiff
#print axioms Cascade.Transform.tnc_jacobian_triangular
#print axioms Cascade.Transform.tnc_det
#print axioms Cascade.Transform.tnc_logDet
#print axioms Cascade.Transform.tnc_vjp
#print axioms Cascade.Transform.dense_whitening
#print axioms Cascade.Transform.dplr_forward_eq
#print axioms Cascade.Transform.dplr_inverseRust_eq
#print axioms Cascade.Transform.dplr_det_lemma
#print axioms Cascade.Transform.dplr_woodbury
#print axioms Cascade.Transform.dplr_orthonormal
#print axioms Cascade.Transform.dplr_rust_inverse_needs_orthonormal
#print axioms Cascade.Transform.tqtm_origin
#print axioms Cascade.Transform.tqtm_inverse
#print axioms Cascade.Transform.tqtm_volume_preserving
#print axioms Cascade.Transform.tqtm_square_form
#print axioms Cascade.Transform.frozen_diffeo
#print axioms Cascade.Transform.pullback_generic
#print axioms Cascade.Transform.pullback_measure
#print axioms Cascade.Transform.evidence_invariant
#print axioms Cascade.DefensiveIS.components_normalized
#print axioms Cascade.DefensiveIS.q0_density
#print axioms Cascade.DefensiveIS.zhat_unbiased_conditional
#print axioms Cascade.DefensiveIS.zhat_unbiased_tower
#print axioms Cascade.DefensiveIS.ess_floor_gaussian
#print axioms Cascade.DefensiveIS.chi2_finite_elliptical
#print axioms Cascade.DefensiveIS.chi2_finite_product
#print axioms Cascade.DefensiveIS.chi2_finite_product_std
#print axioms Cascade.RngProofs.philox_round_bijective
#print axioms Cascade.RngProofs.philox_block_bijective
#print axioms Cascade.RngProofs.stage_tags_distinct
#print axioms Cascade.RngProofs.stage_chain_id_injective
#print axioms Cascade.RngProofs.stage_separation
#print axioms Cascade.RngProofs.stage_chain_id_boundary
#print axioms Cascade.RngProofs.counter_collision_free
#print axioms Cascade.RngProofs.substream_word_stream
#print axioms Cascade.RngProofs.substream_period

-- Anti-vacuity witnesses (Cascade/Sanity.lean)
#print axioms Cascade.Sanity.funnel_valid
#print axioms Cascade.Sanity.funnel_nontrivial
#print axioms Cascade.Sanity.shear_valid
#print axioms Cascade.Sanity.frozen_valid
#print axioms Cascade.Sanity.dplr_pos
#print axioms Cascade.Sanity.charts_valid

-- Milestone 2: Leapfrog, ∇ log q_0, & Single-/Multi-Chart HMC (Cascade/Leapfrog.lean)
#print axioms Cascade.Leapfrog.gradLogQ0_eq
#print axioms Cascade.Leapfrog.chartResp_valid
#print axioms Cascade.Leapfrog.leapfrog_volume_preserving
#print axioms Cascade.Leapfrog.leapfrog_reversible
#print axioms Cascade.Leapfrog.hmc_mh_invariant
#print axioms Cascade.Leapfrog.smc_single_chart_hmc_invariant
#print axioms Cascade.Leapfrog.smc_multichart_aux_hmc_invariant

-- Milestone 2: Systematic / Chart-Sorted Resampling, Waste-Free SMC, & Feynman-Kac (Cascade/TemperedSmc.lean)
#print axioms Cascade.TemperedSmc.systematic_resample_total_count
#print axioms Cascade.TemperedSmc.systematic_resample_stratified_bounds
#print axioms Cascade.TemperedSmc.systematic_resample_unbiased
#print axioms Cascade.TemperedSmc.chart_sorted_resample_unbiased
#print axioms Cascade.TemperedSmc.waste_free_preserves_invariant
#print axioms Cascade.TemperedSmc.feynman_kac_step_unbiased
#print axioms Cascade.TemperedSmc.tempered_smc_zhat_telescoping

-- Milestone 2: Suwa-Todo Geometric Allocation & Pool-MCMC (Cascade/SuwaTodo.lean)
#print axioms Cascade.SuwaTodo.suwa_todo_row_sum
#print axioms Cascade.SuwaTodo.suwa_todo_global_balance
#print axioms Cascade.SuwaTodo.suwa_todo_zero_rejection
#print axioms Cascade.SuwaTodo.suwa_todo_rejection_free
#print axioms Cascade.SuwaTodo.suwa_todo_closed_form
#print axioms Cascade.SuwaTodo.suwa_todo_pool_mcmc_invariant

-- Milestone 2: Delayed-Acceptance pCN & Speculative Parallel DA (Cascade/DelayedAcceptance.lean)
#print axioms Cascade.DelayedAcceptance.ho_rotation_volume_preserving
#print axioms Cascade.DelayedAcceptance.ho_rotation_energy_and_reversible
#print axioms Cascade.DelayedAcceptance.da_fixed_angle_invariant
#print axioms Cascade.DelayedAcceptance.da_random_angle_invariant
#print axioms Cascade.DelayedAcceptance.speculative_da_bit_identical
#print axioms Cascade.DelayedAcceptance.speculative_da_error_equiv

-- Milestone 2 Anti-vacuity witnesses (Cascade/Milestone2Sanity.lean)
#print axioms Cascade.Milestone2Sanity.suwa_weights_rej_free
#print axioms Cascade.Milestone2Sanity.suwa_weights_rej_free_le_half
#print axioms Cascade.Milestone2Sanity.suwa_weights_heavy
#print axioms Cascade.Milestone2Sanity.pool_unbiased_nontrivial
#print axioms Cascade.Milestone2Sanity.ladder2_valid

-- Milestone 3: MAMS Spherical Geometry & Partial Geodesic Refresh (Cascade/MamsGeometry.lean)
#print axioms Cascade.MamsGeometry.mamsKickNormOne
#print axioms Cascade.MamsGeometry.mamsKickBranchEquiv
#print axioms Cascade.MamsGeometry.mamsKickReversible
#print axioms Cascade.MamsGeometry.mamsKickSphericalJacobian
#print axioms Cascade.MamsGeometry.mamsOrthogonalInvariant
#print axioms Cascade.MamsGeometry.mamsRefreshNormOne
#print axioms Cascade.MamsGeometry.mamsPartialRefreshInvariant

-- Milestone 3: MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance (Cascade/MamsInvariance.lean)
#print axioms Cascade.MamsInvariance.mamsMn2NormOne
#print axioms Cascade.MamsInvariance.mamsMn2Reversible
#print axioms Cascade.MamsInvariance.mamsMn2PushforwardJacobian
#print axioms Cascade.MamsInvariance.mamsMhSkewDetailedBalance
#print axioms Cascade.MamsInvariance.mamsTransitionInvariant
#print axioms Cascade.MamsInvariance.mamsWhiteningChangeOfVars

-- Milestone 3: Low-Rank Metric, Omelyan MN2, & WALNUTS Micro-Stepping (Cascade/Walnuts.lean)
#print axioms Cascade.Walnuts.lowRankMetricSpd
#print axioms Cascade.Walnuts.lowRankMetricLogDet
#print axioms Cascade.Walnuts.omelyanMn2Reversible
#print axioms Cascade.Walnuts.omelyanMn2VolumePreserving
#print axioms Cascade.Walnuts.walnutsForwardBackwardInvolution
#print axioms Cascade.Walnuts.walnutsVolumePreserving
#print axioms Cascade.Walnuts.walnutsMhInvariant

-- Milestone 3: Multinomial NUTS Orbit Invariance (Cascade/NutsOrbit.lean)
#print axioms Cascade.NutsOrbit.noUTurnRhoReversalSym
#print axioms Cascade.NutsOrbit.mergedNoUTurnReversalSym
#print axioms Cascade.NutsOrbit.orbitDiameterReversalSym
#print axioms Cascade.NutsOrbit.buildTreeMultinomialExact
#print axioms Cascade.NutsOrbit.biasedProgressiveBoltzmannInvariant
#print axioms Cascade.NutsOrbit.nutsOrbitKernelInvariant
#print axioms Cascade.NutsOrbit.nutsTransitionMarginalInvariant

-- Milestone 3 Anti-vacuity witnesses (Cascade/Milestone3Sanity.lean)
#print axioms Cascade.Milestone3Sanity.mams_witness_valid
#print axioms Cascade.Milestone3Sanity.low_rank_metric_valid
#print axioms Cascade.Milestone3Sanity.harmH_even
#print axioms Cascade.Milestone3Sanity.walnuts_witness_accepted
#print axioms Cascade.Milestone3Sanity.nuts_weights_pos

-- Milestone 4: Preconditioned Sticky Zig-Zag PDMP (Cascade/StickyZigZag.lean)
#print axioms Cascade.StickyZigZag.linearRateBoundIntegral
#print axioms Cascade.StickyZigZag.poissonThinningSound
#print axioms Cascade.StickyZigZag.stickyZigZag1DGeneratorInvariant
#print axioms Cascade.StickyZigZag.stickyFluxBalanceUnique
#print axioms Cascade.StickyZigZag.stickyZigZagMultiDimGenerator
#print axioms Cascade.StickyZigZag.piecewiseLinearMomentIntegrals
#print axioms Cascade.StickyZigZag.lazyEagerBisimulation
#print axioms Cascade.StickyZigZag.refDistTrackerExact

-- Milestone 4: CROWN-OS* Certified Evidence Verifier (Cascade/CrownCert.lean)
#print axioms Cascade.CrownCert.intervalArithSound
#print axioms Cascade.CrownCert.affineBoxMaxSound
#print axioms Cascade.CrownCert.quadraticMinusAffineMaxSound
#print axioms Cascade.CrownCert.millsRatioTailBound
#print axioms Cascade.CrownCert.gaussianExteriorTailBound
#print axioms Cascade.CrownCert.bspBoxCoverageSound
#print axioms Cascade.CrownCert.crownCellIntegralBounds
#print axioms Cascade.CrownCert.crownOsVerifierSound

-- Milestone 4: Stein-SOS Certified Expectation Verifier (Cascade/SteinSosCert.lean)
#print axioms Cascade.SteinSosCert.sosGramNonneg
#print axioms Cascade.SteinSosCert.steinPotentialNormalizable
#print axioms Cascade.SteinSosCert.steinIdentityZero
#print axioms Cascade.SteinSosCert.steinSosLowerSound
#print axioms Cascade.SteinSosCert.steinSosUpperSound
#print axioms Cascade.SteinSosCert.steinSosVerifierEndToEnd
#print axioms Cascade.SteinSosCert.dyadicExactRepr

-- Milestone 4 Anti-vacuity witnesses (Cascade/Milestone4Sanity.lean)
#print axioms Cascade.Milestone4Sanity.linear_rate_crossing_witness
#print axioms Cascade.Milestone4Sanity.bsp_two_cell_valid
#print axioms Cascade.Milestone4Sanity.gaussian_stein_op_valid
#print axioms Cascade.Milestone4Sanity.dyadic_witness_exact
#print axioms Cascade.Milestone4Sanity.gram_sos_witness

-- Milestone 5: WALNUTS-NUTS Bridge (Cascade/WalnutsNutsBridge.lean)
#print axioms Cascade.WalnutsNutsBridge.walnutsPartialInvolutionBijection
#print axioms Cascade.WalnutsNutsBridge.partialOrbitStochastic
#print axioms Cascade.WalnutsNutsBridge.partialNutsOrbitInvariant
#print axioms Cascade.WalnutsNutsBridge.walnutsNutsCombinedInvariant
#print axioms Cascade.WalnutsNutsBridge.rustOrderWalnutsNuts_arbitrary_depth
#print axioms Cascade.WalnutsNutsBridge.rustOrderWalnutsNuts_selects_on_merged_turn
#print axioms Cascade.WalnutsNutsBridge.lowRankMetric_kinetic_even
#print axioms Cascade.WalnutsNutsBridge.walnutsNutsTargetMarginalInvariant

-- Milestone 5: Coupled d-D Sticky Zig-Zag Generator Invariance (Cascade/StickyZigZagCoupled.lean)
#print axioms Cascade.StickyZigZagCoupled.coupledStickyZigZagGeneratorInvariant
#print axioms Cascade.StickyZigZagCoupled.coupledStickyCoordAction_consistent_octant_d2_hyperplane

-- Milestone 5: Outward Rounding, Wide-Mantissa Dyadic, Greedy BSP & RefDistTracker (Cascade/CertFloatingPoint.lean)
#print axioms Cascade.CertFloatingPoint.outwardRoundedIntervalSound
#print axioms Cascade.CertFloatingPoint.dyadicWideMantissaTruncSound
#print axioms Cascade.CertFloatingPoint.greedyBspRefinesInductive
#print axioms Cascade.CertFloatingPoint.arbitraryBspCutRefinesInductive
#print axioms Cascade.CertFloatingPoint.refDistTrackerErrorBoundSound

-- Milestone 5 Anti-vacuity witnesses (Cascade/Milestone5Sanity.lean)
#print axioms Cascade.Milestone5Sanity.outward_round_witness
#print axioms Cascade.Milestone5Sanity.dyadic_trunc_witness
#print axioms Cascade.Milestone5Sanity.greedy_bsp_exec_witness
#print axioms Cascade.Milestone5Sanity.sticky_octant_hyperplane_d2_witness

-- SOTA Pillar 1 (Track M1): Multi-Driver CGTT & Hessian Commutator Algebra (Cascade/MultiDriverCgtt.lean)
#print axioms Cascade.MultiDriverCgtt.cgtt_left_inverse
#print axioms Cascade.MultiDriverCgtt.cgtt_right_inverse
#print axioms Cascade.MultiDriverCgtt.cgtt_latent_bijective
#print axioms Cascade.MultiDriverCgtt.frameDecomp_frameRecomp
#print axioms Cascade.MultiDriverCgtt.frameRecomp_frameDecomp
#print axioms Cascade.MultiDriverCgtt.cgtt_ambient_left_inverse
#print axioms Cascade.MultiDriverCgtt.cgtt_ambient_right_inverse
#print axioms Cascade.MultiDriverCgtt.cgtt_ambient_bijective
#print axioms Cascade.MultiDriverCgtt.twoBranchLogPrec_eq_log
#print axioms Cascade.MultiDriverCgtt.twoBranchPrec_eq_add
#print axioms Cascade.MultiDriverCgtt.twoBranchScale_sq_inv
#print axioms Cascade.MultiDriverCgtt.cgtt_jacobian_prod
#print axioms Cascade.MultiDriverCgtt.cgtt_jacobian_prod_pos
#print axioms Cascade.MultiDriverCgtt.prod_stdNormalPdf_eq_gaussStd
#print axioms Cascade.MultiDriverCgtt.condGaussQuadForm_eq
#print axioms Cascade.MultiDriverCgtt.cgtt_cond_gauss_pullback_factor
#print axioms Cascade.MultiDriverCgtt.diagonal_commute
#print axioms Cascade.MultiDriverCgtt.hessian_commutator_transverse_block
#print axioms Cascade.MultiDriverCgtt.hessian_commutator_transverse_block_of_diagonal
#print axioms Cascade.MultiDriverCgtt.hessian_commutator_transverse_kernel
#print axioms Cascade.MultiDriverCgtt.gaussFiber_second_diff
#print axioms Cascade.MultiDriverCgtt.hasFDerivAt_gaussFiberPotential_y
#print axioms Cascade.MultiDriverCgtt.gaussFiberGradY_second_diff_zero
#print axioms Cascade.MultiDriverCgtt.gaussFiberGradA_second_diff

-- Exact rank bounds and early stopping for the CGTT discovery screen
#print axioms Cascade.DiscoveryScreen.commutator_gram_rank_eq
#print axioms Cascade.DiscoveryScreen.stacked_commutator_rank_le
#print axioms Cascade.DiscoveryScreen.adjacent_commutator_rank_le
#print axioms Cascade.DiscoveryScreen.commutator_rank_le
#print axioms Cascade.DiscoveryScreen.stacked_rank_gap
#print axioms Cascade.DiscoveryScreen.screen_eq_batch
#print axioms Cascade.DiscoveryScreen.screen_prefix
#print axioms Cascade.DiscoveryScreen.remaining_warmup_after_screen

-- SOTA Pillar 2 (Track M2): Split-Harmonic Flow & Antithetic Windowed Orbit (Cascade/SplitHarmonicWindow.lean)
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_energy_invariant
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_zero
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_add
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_inv
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_momFlip_conj
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_time_reversible
#print axioms Cascade.SplitHarmonicWindow.harmonicMat_det
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_eq_lin
#print axioms Cascade.SplitHarmonicWindow.harmonicStep_hasFDerivAt
#print axioms Cascade.SplitHarmonicWindow.harmonicStepLin_det
#print axioms Cascade.SplitHarmonicWindow.resKick1D_momFlip_conj
#print axioms Cascade.SplitHarmonicWindow.resKick1D_inv
#print axioms Cascade.SplitHarmonicWindow.resKick1D_reversible
#print axioms Cascade.SplitHarmonicWindow.splitHarmonicStep_momFlip_conj
#print axioms Cascade.SplitHarmonicWindow.splitHarmonicStep_inv
#print axioms Cascade.SplitHarmonicWindow.splitHarmonicStep_reversible
#print axioms Cascade.SplitHarmonicWindow.splitHarmonicStep_iterate_reversible
#print axioms Cascade.SplitHarmonicWindow.harmonicStepVec_energy_invariant
#print axioms Cascade.SplitHarmonicWindow.splitHarmonicStepVec_reversible
#print axioms Cascade.SplitHarmonicWindow.inner_abs_le_one
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_nonneg
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_row_sum
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_detailed_balance
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_quadForm_eq
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_variance_dominance
#print axioms Cascade.SplitHarmonicWindow.antitheticKernel_lag1_cov_nonpos
#print axioms Cascade.SplitHarmonicWindow.fixedOriginWindow2_violates_detailed_balance
#print axioms Cascade.SplitHarmonicWindow.fixedOriginWindow2_concrete_counterexample
#print axioms Cascade.SplitHarmonicWindow.randomOriginWindow2_detailed_balance

-- SOTA Pillar 3 (Track M3 & L4): C² Tail Lightening, Mode-Jump Bridge & Pushforward Stein (Cascade/MultiChartTailBridge.lean)
#print axioms Cascade.MultiChartTailBridge.radialF_at_R
#print axioms Cascade.MultiChartTailBridge.radialFDeriv_at_R
#print axioms Cascade.MultiChartTailBridge.radialFDeriv2_at_R
#print axioms Cascade.MultiChartTailBridge.radialFDeriv_ge_one
#print axioms Cascade.MultiChartTailBridge.radialFDeriv2_eq_max
#print axioms Cascade.MultiChartTailBridge.radialFDeriv2_continuous
#print axioms Cascade.MultiChartTailBridge.radialFDeriv_eq_max
#print axioms Cascade.MultiChartTailBridge.radialFDeriv_continuous
#print axioms Cascade.MultiChartTailBridge.radialF_hasDerivAt
#print axioms Cascade.MultiChartTailBridge.radialFDeriv_hasDerivAt
#print axioms Cascade.MultiChartTailBridge.radialF_contDiff_two
#print axioms Cascade.MultiChartTailBridge.radialF_strictMono
#print axioms Cascade.MultiChartTailBridge.radialFNaiveC1Deriv_not_differentiableAt_R
#print axioms Cascade.MultiChartTailBridge.modeJumpAlpha_indep_phi
#print axioms Cascade.MultiChartTailBridge.modeJump_detailed_balance
#print axioms Cascade.MultiChartTailBridge.modeJumpKernel_row_sum
#print axioms Cascade.MultiChartTailBridge.modeJumpKernel_detailed_balance
#print axioms Cascade.MultiChartTailBridge.modeJumpKernel_invariant
#print axioms Cascade.MultiChartTailBridge.modeJump_zero_weight_flux_zero
#print axioms Cascade.MultiChartTailBridge.pushforward_stein_unbiased
#print axioms Cascade.MultiChartTailBridge.sq_integral_ne_integral_sq_of_symmetric_pos_var
#print axioms Cascade.MultiChartTailBridge.rademacherMeasure_isProbability
#print axioms Cascade.MultiChartTailBridge.rademacherMeasure_symmetric
#print axioms Cascade.MultiChartTailBridge.rademacher_sq_integral_ne_integral_sq

-- SOTA Pillar 4 (apin Referee v2): Split-Reference Risk & U-Statistic (Cascade/RefereeRisk.lean)
#print axioms Cascade.RefereeRisk.split_ref_cross_algebra
#print axioms Cascade.RefereeRisk.single_ref_sq_algebra
#print axioms Cascade.RefereeRisk.cross_replicate_algebra
#print axioms Cascade.RefereeRisk.split_ref_cross_unbiased
#print axioms Cascade.RefereeRisk.single_ref_sq_biased
#print axioms Cascade.RefereeRisk.single_vs_split_ref_bias_gap
#print axioms Cascade.RefereeRisk.cross_replicate_ustat_eq_sq_bias
#print axioms Cascade.RefereeRisk.cross_replicate_ustat_of_identDistrib
#print axioms Cascade.RefereeRisk.mse_eq_bias_sq_add_var
#print axioms Cascade.RefereeRisk.within_run_variance_isolation
#print axioms Cascade.RefereeRisk.shared_ref_cross_replicate_biased

-- Paired and importance-weighted split references
#print axioms Cascade.RefereeWeightedRisk.paired_split_ref_diff_eq
#print axioms Cascade.RefereeWeightedRisk.split_ref_mse_variance_exact
#print axioms Cascade.RefereeWeightedRisk.split_ref_variance_floor
#print axioms Cascade.RefereeWeightedRisk.unnormalized_is_split_ref_mse
#print axioms Cascade.RefereeWeightedRisk.unnormalized_is_split_ref_bias_sq
#print axioms Cascade.RefereeWeightedRisk.unnormalized_is_split_ref_target_var
#print axioms Cascade.RefereeWeightedRisk.correlated_biased_ref_mse_error
#print axioms Cascade.RefereeWeightedRisk.min_capped_reciprocal_bias_ess_biased

-- SOTA plan (Cascade/LatentGeometry.lean)
#print axioms Cascade.LatentGeometry.solve_apply
#print axioms Cascade.LatentGeometry.apply_solve
#print axioms Cascade.LatentGeometry.diagonal_whitening
#print axioms Cascade.LatentGeometry.left_inverse
#print axioms Cascade.LatentGeometry.right_inverse
#print axioms Cascade.LatentGeometry.bijective
#print axioms Cascade.LatentGeometry.affine_deriv
#print axioms Cascade.LatentGeometry.composite_deriv
#print axioms Cascade.LatentGeometry.composite_vjp
#print axioms Cascade.LatentGeometry.hessian_congruence
#print axioms Cascade.LatentGeometry.pullback_density
#print axioms Cascade.LatentGeometry.pullback_score
#print axioms Cascade.LatentGeometry.inverse_hessian_whitens

-- SOTA plan (Cascade/PlanSampling.lean)
#print axioms Cascade.PlanSampling.deo_parity_compose
#print axioms Cascade.PlanSampling.deo_edge_tries_add
#print axioms Cascade.PlanSampling.deo_edge_tries_count
#print axioms Cascade.PlanSampling.fixed_stride_stationary
#print axioms Cascade.PlanSampling.budget_seven_bounds
#print axioms Cascade.PlanSampling.stopping_time_bias

-- Randomized WALNUTS & planar fold hysteresis (Cascade/RandomizedWalnuts.lean)
#print axioms Cascade.RandomizedWalnuts.walnutsSoftAccept_at_zero
#print axioms Cascade.RandomizedWalnuts.walnutsSoftAccept_pos
#print axioms Cascade.RandomizedWalnuts.walnutsSoftAccept_le_one
#print axioms Cascade.RandomizedWalnuts.one_sub_walnutsSoftAccept
#print axioms Cascade.RandomizedWalnuts.one_sub_walnutsSoftAccept_pos
#print axioms Cascade.RandomizedWalnuts.exp_walnutsLogContinue
#print axioms Cascade.RandomizedWalnuts.walnutsLevelProb_nonneg
#print axioms Cascade.RandomizedWalnuts.walnutsLevelProb_sum_eq_one
#print axioms Cascade.RandomizedWalnuts.walnutsLevelProb_coarse_ratio
#print axioms Cascade.RandomizedWalnuts.walnutsLevelProb_zero_ratio
#print axioms Cascade.RandomizedWalnuts.intervalRootedProb_step
#print axioms Cascade.RandomizedWalnuts.intervalRootedProb_extend_right_rel_root
#print axioms Cascade.RandomizedWalnuts.intervalRootedProb_extend_left_rel_root
#print axioms Cascade.RandomizedWalnuts.intervalRootedProb_outward_right_step
#print axioms Cascade.RandomizedWalnuts.intervalRootedProb_outward_left_step
#print axioms Cascade.RandomizedWalnuts.biasedProgressive_labelled_flux_sym
#print axioms Cascade.RandomizedWalnuts.deterministic_vs_randomized_hysteresis_witness
#print axioms Cascade.RandomizedWalnuts.foldScan_deadband_no_split
#print axioms Cascade.RandomizedWalnuts.quadratic_slice_superlevel_convex
#print axioms Cascade.RandomizedWalnuts.foldScan_three_crossings_witness

/-!
# Axiom audit, Cascade vNext Phase 1

Imports every proof module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`,
no custom axiom and no `Lean.ofReduceBool` (native code) may appear.

Each audited theorem `Cascade.<Module>.X` has exactly the type of its frozen
statement `Cascade.Spec.X` in `Phase1Spec.lean`.
-/

/-! ## 1. `GirsanovWiener.lean` -/

#print axioms Cascade.GirsanovWiener.normalLpdf_eq_log_gaussianPDF
#print axioms Cascade.GirsanovWiener.drift_quadratic_exact
#print axioms Cascade.GirsanovWiener.cache_sufficient
#print axioms Cascade.GirsanovWiener.girsanov_square_completion
#print axioms Cascade.GirsanovWiener.girsanov_marginal
#print axioms Cascade.GirsanovWiener.girsanov_marginal_gaussian_form
#print axioms Cascade.GirsanovWiener.girsanov_restoration_density
#print axioms Cascade.GirsanovWiener.girsanov_restore_map

/-! ## 2. `SchurHoisting.lean` -/

#print axioms Cascade.SchurHoisting.hoist_stats
#print axioms Cascade.SchurHoisting.hoisted_eq_per_row
#print axioms Cascade.SchurHoisting.per_row_eq_loglik
#print axioms Cascade.SchurHoisting.hoisted_eq_full_likelihood
#print axioms Cascade.SchurHoisting.gaussian_marginal
#print axioms Cascade.SchurHoisting.gaussian_conditional_mean
#print axioms Cascade.SchurHoisting.gaussian_conditional_density
#print axioms Cascade.SchurHoisting.gaussian_conditional_normalized
#print axioms Cascade.SchurHoisting.woodbury_inverse
#print axioms Cascade.SchurHoisting.woodbury_quadform
#print axioms Cascade.SchurHoisting.woodbury_det
#print axioms Cascade.SchurHoisting.gp_f_collapse
#print axioms Cascade.SchurHoisting.hoisted_schur_eq_dense_marginal

/-! ## 3. `OrdinalAndWalls.lean` -/

#print axioms Cascade.OrdinalAndWalls.wall_chart_bijection
#print axioms Cascade.OrdinalAndWalls.wall_chart_deriv
#print axioms Cascade.OrdinalAndWalls.wall_chart_support
#print axioms Cascade.OrdinalAndWalls.wall_chart_subst
#print axioms Cascade.OrdinalAndWalls.wall_chart_log_jacobian
#print axioms Cascade.OrdinalAndWalls.wall_chart_pullback
#print axioms Cascade.OrdinalAndWalls.prefix_nonneg
#print axioms Cascade.OrdinalAndWalls.prefix_mono
#print axioms Cascade.OrdinalAndWalls.prefix_hasDerivAt
#print axioms Cascade.OrdinalAndWalls.prefix_pos
#print axioms Cascade.OrdinalAndWalls.prefix_backward_normalized
#print axioms Cascade.OrdinalAndWalls.prefix_telescoping
#print axioms Cascade.OrdinalAndWalls.prefix_uniform
#print axioms Cascade.OrdinalAndWalls.interval_add_sound
#print axioms Cascade.OrdinalAndWalls.interval_sub_sound
#print axioms Cascade.OrdinalAndWalls.interval_neg_sound
#print axioms Cascade.OrdinalAndWalls.interval_mul_sound
#print axioms Cascade.OrdinalAndWalls.interval_sq_sound
#print axioms Cascade.OrdinalAndWalls.interval_exp_sound

/-! ## 4. `CertifiedCore.lean` -/

#print axioms Cascade.CertifiedCore.cell_mass_enclosure
#print axioms Cascade.CertifiedCore.tv_test_functions
#print axioms Cascade.CertifiedCore.tv_all_events
#print axioms Cascade.CertifiedCore.tv_cells
#print axioms Cascade.CertifiedCore.tv_restoration
#print axioms Cascade.CertifiedCore.tv_bound_range
#print axioms Cascade.CertifiedCore.theoremA_lower
#print axioms Cascade.CertifiedCore.theoremA_attained
#print axioms Cascade.CertifiedCore.theoremA_cell_local_lower
#print axioms Cascade.CertifiedCore.theoremA_cell_local_attained
#print axioms Cascade.CertifiedCore.theoremB_popoviciu
#print axioms Cascade.CertifiedCore.theoremB_unbiased
#print axioms Cascade.CertifiedCore.theoremB_stratified
#print axioms Cascade.CertifiedCore.theoremB_proportional
#print axioms Cascade.CertifiedCore.theoremB_hoeffding
#print axioms Cascade.CertifiedCore.work_ratio_h
#print axioms Cascade.CertifiedCore.work_ratio_clamp
#print axioms Cascade.CertifiedCore.work_ratio_N

/-! ## 5. `Spdmp.lean` -/

#print axioms Cascade.Spdmp.barrier_rate_is_energy_slope
#print axioms Cascade.Spdmp.barrier_time_solves
#print axioms Cascade.Spdmp.barrier_time_unique
#print axioms Cascade.Spdmp.barrier_never_hits
#print axioms Cascade.Spdmp.ising_face_flux_balance
#print axioms Cascade.Spdmp.ising_release_rate
#print axioms Cascade.Spdmp.ising_face_flux_balance_engine
#print axioms Cascade.Spdmp.ising_slab_partial
#print axioms Cascade.Spdmp.ising_ray_rate_affine
#print axioms Cascade.Spdmp.lookahead_bound
#print axioms Cascade.Spdmp.lookahead_unit_speed

/-! ## Anti-vacuity witnesses (`Sanity.lean`) -/

#print axioms Cascade.Sanity.wiener_valid
#print axioms Cascade.Sanity.cholesky_witness
#print axioms Cascade.Sanity.outwardRounding
#print axioms Cascade.Sanity.exchangeable_witness
#print axioms Cascade.Sanity.capstone_hypotheses
#print axioms Cascade.Sanity.tv_hypotheses

/-!
# Axiom audit, Cascade vNext Phase 2

Imports every Phase 2 proof module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`,
no custom axiom and no `Lean.ofReduceBool` (native code) may appear.

Each audited theorem `Cascade.X` has exactly the type of its frozen statement
`Cascade.Spec2.X` in `Phase2Spec.lean`.
-/

/-! ## 1. `TceEvidence.lean` (13) -/

#print axioms Cascade.smc_frozen_feynman_kac
#print axioms Cascade.smc_frozen_unbiased
#print axioms Cascade.smc_init_iid
#print axioms Cascade.resample_move_of_marginals
#print axioms Cascade.systematic_expected_offspring
#print axioms Cascade.tempered_flow
#print axioms Cascade.smc_tempered_unbiased
#print axioms Cascade.island_mean_unbiased
#print axioms Cascade.island_log_mean
#print axioms Cascade.depth0_fresh_unbiased
#print axioms Cascade.depth0_pilot_reuse_biased
#print axioms Cascade.completion_conditioning_biased
#print axioms Cascade.smc_valid_ladder_witness

/-! ## 2. `CoupledLag.lean` (8) -/

#print axioms Cascade.bc_count_exact
#print axioms Cascade.bc_count_lag_one
#print axioms Cascade.coupled_lag_telescope
#print axioms Cascade.coupled_single_sum_eq_time_average
#print axioms Cascade.coupled_weights_telescope
#print axioms Cascade.coupled_weights_limit
#print axioms Cascade.coupled_unbiased_bounded_meeting
#print axioms Cascade.tv_term_count

/-! ## 3. `StateGraphMbar.lean` (8) -/

#print axioms Cascade.mbar_weight_shift_invariant
#print axioms Cascade.mbar_objective_shift_invariant
#print axioms Cascade.mbar_objective_hasDerivAt
#print axioms Cascade.mbar_selfconsistent_minimizes
#print axioms Cascade.mbar_minimizer_selfconsistent
#print axioms Cascade.mbar_fixed_point_form
#print axioms Cascade.mbar_unsampled_recovery
#print axioms Cascade.mbar_selfconsistent_witness

/-! ## 4. `StateGraphGls.lean` (9) -/

#print axioms Cascade.gls_laplacian_eq_normal
#print axioms Cascade.gls_residual_orthogonal
#print axioms Cascade.gls_pythagoras
#print axioms Cascade.gls_normal_equations_optimal
#print axioms Cascade.gls_minimizer_normal
#print axioms Cascade.gls_gauss_markov
#print axioms Cascade.gls_zero_residual_iff
#print axioms Cascade.gls_conservative_zero_holonomy
#print axioms Cascade.gls_triangle_witness

/-! ## 5. `IltTransport.lean` (15) -/

#print axioms Cascade.ilt_scale_pos
#print axioms Cascade.ilt_scale_prior_dominated
#print axioms Cascade.ilt_x_affine
#print axioms Cascade.ilt_eps_x_inverse
#print axioms Cascade.ilt_joint_bijective
#print axioms Cascade.ilt_block_jacobian_det
#print axioms Cascade.ilt_log_det
#print axioms Cascade.ilt_pullback_integral
#print axioms Cascade.ilt_dln_scale
#print axioms Cascade.ilt_anchor_valid_witness
#print axioms Cascade.exp_wall_bijection
#print axioms Cascade.exp_wall_deriv
#print axioms Cascade.exp_wall_pullback
#print axioms Cascade.wall_ilt_composite_bijective
#print axioms Cascade.wall_ilt_log_jacobian

/-! ## 6. `BlockCsir.lean` (4) -/

#print axioms Cascade.block_csir_invariant
#print axioms Cascade.block_csir_fresh_evidence_unbiased
#print axioms Cascade.block_csir_incumbent_bias
#print axioms Cascade.block_csir_state_dependent_k_breaks

/-! ## 7. `CdoKinetic.lean` (11) -/

#print axioms Cascade.cdo_sweep_invariant
#print axioms Cascade.cdo_production_invariant
#print axioms Cascade.cdo_budget_prefix
#print axioms Cascade.lifted_ordinal_acc_range
#print axioms Cascade.lifted_ordinal_skew_balance
#print axioms Cascade.lifted_ordinal_global_balance
#print axioms Cascade.suwa_todo_row_sum
#print axioms Cascade.suwa_todo_col_sum
#print axioms Cascade.suwa_todo_global_balance
#print axioms Cascade.suwa_todo_rejection_free
#print axioms Cascade.suwa_todo_perm_balance

/-! ## 8. `PoeBridge.lean` (5) -/

#print axioms Cascade.poe_log_alpha_ratio
#print axioms Cascade.poe_quadratic_completion
#print axioms Cascade.poe_c_alpha_nonneg
#print axioms Cascade.poe_bridge_unbiased
#print axioms Cascade.poe_bridge_batch_unbiased

/-! ## 9. `DekkerDoubleFloat.lean` (14) -/

#print axioms Cascade.rn_error_representable
#print axioms Cascade.sterbenz
#print axioms Cascade.quick_two_sum_exact
#print axioms Cascade.two_sum_exact
#print axioms Cascade.df_add_error_identity
#print axioms Cascade.df_add_single_exact
#print axioms Cascade.df_sub_single_exact
#print axioms Cascade.df_normalized_sign
#print axioms Cascade.df_lt_exact_sign
#print axioms Cascade.df_lt_single_exact
#print axioms Cascade.df_lt_exact_of_small_error
#print axioms Cascade.from_f64_exact_iff
#print axioms Cascade.from_f64_truncates
#print axioms Cascade.exists_isRN

/-! ## 10. `VerletReversibility.lean` (7) -/

#print axioms Cascade.verlet_rollout_eq_iterate
#print axioms Cascade.verlet_step_reversible
#print axioms Cascade.verlet_rollout_reversible
#print axioms Cascade.verlet_volume_preserving
#print axioms Cascade.verlet_direction_dependent_not_reversible
#print axioms Cascade.mh_involution_invariant
#print axioms Cascade.verlet_mh_exact

/-! ## 11. `SpdmpCarryover.lean` (13) -/

#print axioms Cascade.sched_eval_stable
#print axioms Cascade.sched_round_eq_sequential
#print axioms Cascade.sched_greedy_two_hop_independent
#print axioms Cascade.sched_commute
#print axioms Cascade.sched_two_hop_iff
#print axioms Cascade.sched_two_hop_read_noncommute
#print axioms Cascade.sticky_flux_normalizer
#print axioms Cascade.sticky_release_density_eq_flux
#print axioms Cascade.sticky_release_density_normalized
#print axioms Cascade.sticky_release_survival
#print axioms Cascade.sticky_release_sampler
#print axioms Cascade.sticky_boundary_balance
#print axioms Cascade.sticky_gaussian_release_unbalanced

/-! ## 12. `Sanity2.lean` (5 witnesses) -/

#print axioms Cascade.Sanity2.df_contract_witness
#print axioms Cascade.Sanity2.coupled_meeting_witness
#print axioms Cascade.Sanity2.gauss_markov_hypotheses
#print axioms Cascade.Sanity2.poe_bridge_hypotheses
#print axioms Cascade.Sanity2.greedy_selection_witness

/-! ## Finite probability table overlap and stationary acceptance -/

#print axioms Cascade.ShellOverlap.point_lower
#print axioms Cascade.ShellOverlap.row_bounds
#print axioms Cascade.ShellOverlap.table_bounds
#print axioms Cascade.ShellOverlap.tv_sandwich
#print axioms Cascade.ShellOverlap.oracle_comparison
#print axioms Cascade.ShellOverlap.ceiling
#print axioms Cascade.ShellOverlap.tied_pair
#print axioms Cascade.ShellOverlap.paired_score
#print axioms Cascade.ShellOverlap.root_product
#print axioms Cascade.ShellOverlap.swapped_slope
#print axioms Cascade.ShellOverlap.symmetry_obstruction
#print axioms Cascade.ShellOverlap.mixture_guard

/-! ## Cascade v0.6 foundations (`SchurCollapseV06`, `AntitheticDefensiveV06`, `IntraLogSumExpAndTreeV06`) -/

#print axioms Cascade.Transforms.SchurCollapseV06.stabilized_schur_quadratic_decomp
#print axioms Cascade.Transforms.SchurCollapseV06.stabilized_schur_mode_identity
#print axioms Cascade.Transforms.SchurCollapseV06.stabilized_schur_quadratic_at_mode
#print axioms Cascade.Transforms.SchurCollapseV06.cholesky_det_sq
#print axioms Cascade.Transforms.SchurCollapseV06.cholesky_log_det
#print axioms Cascade.Transforms.SchurCollapseV06.schur_block_quadratic_decomp
#print axioms Cascade.Transforms.SchurCollapseV06.schur_block_at_opt
#print axioms Cascade.Transforms.SchurCollapseV06.cpr_hvp_recovers_entry
#print axioms Cascade.Transforms.SchurCollapseV06.isCprColoring_of_dist2_symm
#print axioms Cascade.Transforms.SchurCollapseV06.diagonal_block_single_hvp
#print axioms Cascade.Transforms.SchurCollapseV06.quadratic_grad_diff_recovers_hessian
#print axioms Cascade.Transforms.SchurCollapseV06.quadratic_trapezoidal_identity
#print axioms Cascade.Transforms.SchurCollapseV06.affine_peel_bijective
#print axioms Cascade.Transforms.SchurCollapseV06.affine_peel_det_scaling
#print axioms Cascade.Transforms.SchurCollapseV06.affine_peel_preserves_quadratic
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_unbiased
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_variance_eq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_variance_le
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_variance_lt_half_of_cov_neg
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_ess_gt_pair_count
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_affine_variance_zero
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_cond_unbiased
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_joint_unbiased
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_linear_cond_variance_zero
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_two_regime
#print axioms Cascade.Bridges.AntitheticDefensiveV06.cascade_v06_defensive_shrink
#print axioms Cascade.Bridges.AntitheticDefensiveV06.kishEss_bounds
#print axioms Cascade.Bridges.AntitheticDefensiveV06.cascade_v06_t1_gate_max_weight
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedLse_one
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedLse_ge_entry
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedLse_le_max_add
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_order_preserving
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_ratio_power
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_ratio_strictly_lifted
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.signed_logistic_to_cosh
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.signed_logistic_canonical_identity
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.canonical_potential_sign_flip
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.Z_q_bounds
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.log_evidence_error_bound
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.composite_tv_error_bound_tight
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.composite_tv_error_bound
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_preserves_tv
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_preserves_kl
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_preserves_kl_reverse
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.gaussian_1d_marginal_exact
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.gaussian_diag_product_marginal_exact
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.gaussian_diag_log_marginal_exact
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.frozen_dependent_unnormalized_unbiased_cond
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.frozen_dependent_unnormalized_unbiased_tower
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.snis_mse_bound
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.snis_bias_bound
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.snis_mse_and_bias_bounds
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_single_block_unbiased
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_multi_block_unbiased_cond
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_multi_block_unbiased_joint
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.single_block_second_moment_iid
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_exact_product_rel_var
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_log_budget
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.factorized_lift_log_budget_pos
#print axioms Cascade.Certificates.SharpTruncatedTvV06.Z_tilde_bounds
#print axioms Cascade.Certificates.SharpTruncatedTvV06.log_evidence_ratio_bounds
#print axioms Cascade.Certificates.SharpTruncatedTvV06.sharp_truncated_tv_bound
#print axioms Cascade.Certificates.SharpTruncatedTvV06.sharp_truncated_tv_no_trunc
#print axioms Cascade.Certificates.SharpTruncatedTvV06.sharp_truncated_tv_attained_three_point
#print axioms Cascade.Certificates.SharpTruncatedTvV06.projDelProb_sum_one
#print axioms Cascade.Certificates.SharpTruncatedTvV06.projDelProb_nonneg
#print axioms Cascade.Certificates.SharpTruncatedTvV06.one_spare_marginal_density_eq
#print axioms Cascade.Certificates.SharpTruncatedTvV06.one_spare_tv_bound_finite
#print axioms Cascade.Certificates.SharpTruncatedTvV06.rademacher_single_probe_miss_le_half
#print axioms Cascade.Certificates.SharpTruncatedTvV06.rademacher_j_probes_miss_le_pow_half
#print axioms Cascade.Certificates.SharpTruncatedTvV06.rademacher_tightness_witness

/-! ## Cascade v0.6 M2 (`AdaptiveWalnutsV06`, `MultiParentFunnelAndBasinV06`) -/

#print axioms Cascade.Kernels.AdaptiveWalnutsV06.fisherDiagRaw_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.clamp_mem_Icc
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.fisherDiag_pos_and_mem_Icc
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logShrink_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logShrink_self
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logShrink_mem_Icc
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankApply_symm
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankApply_comp
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankApply_one
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_bessel
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_quadForm_eq
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_quadForm_bounds
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_spd
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_condition_bound
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRank_whitening_identity
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.dplr_quadForm_bounds
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.dplr_spd
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.dplr_whitening_kinetic_energy
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.detailed_balance_preserves_pi
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.frozen_plan_iter_preserves_pi
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pilot_averaged_production_preserves_pi
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pCont_eq_div
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pCont_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pCont_bounds
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logRatio_eq_log_cont_div
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logRatio_antisym
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.logRatio_self
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.walnuts_logRatio_sum_antisym
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.walnuts_cumulative_cont_ratio_eq_exp_sum
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.walnuts_detailed_balance_weight_cancel
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.walnuts_detailed_balance_cont_prod_cancel
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pCont_at_tol
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.walnuts_bounded_halving_accept_floor
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.forward_eq
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.inverse_forward
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.forward_inverse
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.forward_strict_lower_triangular
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.forward_diag_deriv
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.logDetJ_eq_sum_log_diag
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.scale_bounds
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.abs_logDetJ_le
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.local_log_scale_cancel
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.local_log_scale_cancel_abs
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.local_newton_location_recovery
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.entropyAdjustedElbo_eq_log_Z
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.equal_mass_basins_elbo_eq
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.equal_mass_basins_raw_gap
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.higher_mass_basin_elbo_gap
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.iter_preserves_mass
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.warmup_basin_preserves_pi
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.post_selection_unbiased_of_prob_one
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.post_selection_unbiased_of_const
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.post_selection_bias_decomp
#print axioms Cascade.Transforms.MultiParentFunnelAndBasinV06.post_selection_strict_bias_witness

/-! ## Cascade v0.6 M3 (`StructuralPassAndContractV06`) -/

#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenter_left_inv
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenter_right_inv
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenter_bijective
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenterJacobian_det
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenterJacobian_det_pos
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenterJacobian_logDet
#print axioms Cascade.Transforms.StructuralPassAndContractV06.nonCenter_pullback_logDensity
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_scale_eq_harmonic
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_scale_pos
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_scale_lt_slab
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_scale_lt_local
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_prior_cancellation
#print axioms Cascade.Transforms.StructuralPassAndContractV06.horseshoe_prior_cancellation_regularized
#print axioms Cascade.Transforms.StructuralPassAndContractV06.affinePeel_nonCenter_left_inv
#print axioms Cascade.Transforms.StructuralPassAndContractV06.affinePeel_nonCenter_right_inv
#print axioms Cascade.Transforms.StructuralPassAndContractV06.affinePeel_nonCenter_bijective
#print axioms Cascade.Transforms.StructuralPassAndContractV06.affinePeel_nonCenter_logJacobian
#print axioms Cascade.Transforms.StructuralPassAndContractV06.affinePeel_nonCenter_logJacobian_cancel
#print axioms Cascade.Transforms.StructuralPassAndContractV06.isCprColoring_of_structural
#print axioms Cascade.Transforms.StructuralPassAndContractV06.masked_cpr_decode_eq_entry
#print axioms Cascade.Transforms.StructuralPassAndContractV06.global_quadratic_sum_sound
#print axioms Cascade.Transforms.StructuralPassAndContractV06.global_quadratic_admission_sound
#print axioms Cascade.Transforms.StructuralPassAndContractV06.quadPotential_linear_pullback
#print axioms Cascade.Transforms.StructuralPassAndContractV06.antitheticPairLaw_valid
#print axioms Cascade.Transforms.StructuralPassAndContractV06.iidPairLaw_valid
#print axioms Cascade.Transforms.StructuralPassAndContractV06.antithetic_pair_sum_prob_one
#print axioms Cascade.Transforms.StructuralPassAndContractV06.iid_pair_sum_prob_lt_one
#print axioms Cascade.Transforms.StructuralPassAndContractV06.finTV_event_lower_bound
#print axioms Cascade.Transforms.StructuralPassAndContractV06.antithetic_vs_iid_separation_witness
#print axioms Cascade.Transforms.StructuralPassAndContractV06.digitalShift_involutive
#print axioms Cascade.Transforms.StructuralPassAndContractV06.digitalShift_bijective
#print axioms Cascade.Transforms.StructuralPassAndContractV06.digitalShift_uniform_marginal
#print axioms Cascade.Transforms.StructuralPassAndContractV06.digitalShift_marginal_prob
#print axioms Cascade.Transforms.StructuralPassAndContractV06.digitalShift_rqmc_unbiased

/-! ## Cascade v0.6.1 Proof Extensions (BdLr Block Congruence, Soft WALNUTS Flux, SPD Laplace, Inverse Peel, Schur Envelope) -/

#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankApply_spd_of_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankMatrix_mulVec
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankMatrix_isSymm
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.lowRankMatrix_posDef
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrMatrix_isSymm
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlr_quadForm_eq
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrMatrix_posDef
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlr_kinetic_whitening_eq
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlr_kinetic_whitening_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlr_full_whitening_kinetic_energy
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.diagSqrtMatrix_isUnit_det
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrBlock_isUnit_det
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrBlock_isSymm
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrBlock_posDef
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrBlock_full_whitening_kinetic_energy
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.bdlrBlock_eq_dplr_of_one
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pAcc_eq_walnutsSoftAccept
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.pCont_eq_one_sub_walnutsSoftAccept
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_lt
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_cap
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_nonneg
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_sum_eq_one
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_zero_error_cut
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_zero_error_at_zero
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_zero_error_gt_zero
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_pos_implies_coarse_pos
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_coarse_ratio
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelProb_ratio_eq_exp_logRatio_sum
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softAcceptProb_nonneg
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softAcceptProb_le_one
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softAcceptProb_eq_min_exp_delta
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelFlux_eq_min
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelFlux_sym
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevelFlux_sym_of_exp_ratio
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevel_integral_detailed_balance
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevel_capped_sum_detailed_balance
#print axioms Cascade.Kernels.AdaptiveWalnutsV06.softLevel_capped_boltzmann_invariance
#print axioms Cascade.Transforms.LaplaceEvidenceV06.gaussian_laplace_eq_log_Z
#print axioms Cascade.Transforms.LaplaceEvidenceV06.gaussian_laplace_eq_log_Z_of_mul_eq_one
#print axioms Cascade.Transforms.LaplaceEvidenceV06.gaussianModeLogDensity_isotropic
#print axioms Cascade.Transforms.LaplaceEvidenceV06.laplace_not_lower_bound_counterexample
#print axioms Cascade.Transforms.StructuralPassAndContractV06.pass1ThenUnpeel_bijective
#print axioms Cascade.Transforms.StructuralPassAndContractV06.inv_peel_composite_det
#print axioms Cascade.Transforms.StructuralPassAndContractV06.inv_peel_composite_logDet
#print axioms Cascade.Transforms.StructuralPassAndContractV06.inv_peel_lowerTriangular_logDet
#print axioms Cascade.Transforms.StructuralPassAndContractV06.inv_peel_nonCenter_logDet
#print axioms Cascade.Transforms.StructuralPassAndContractV06.inv_peel_composite_not_triangular_witness
#print axioms Cascade.Transforms.SchurCollapseV06.schur_quadCond_partial_hasDerivAt
#print axioms Cascade.Transforms.SchurCollapseV06.schur_quadCond_total_hasDerivAt
#print axioms Cascade.Transforms.SchurCollapseV06.schur_envelope_theorem
#print axioms Cascade.Transforms.SchurCollapseV06.grouped_diag_det_eq
#print axioms Cascade.Transforms.SchurCollapseV06.grouped_diag_logDet_eq
#print axioms Cascade.Transforms.SchurCollapseV06.grouped_diag_neg_half_logDet_hasDerivAt
#print axioms Cascade.Transforms.SchurCollapseV06.schur_grouped_diag_marginal_hasDerivAt

/-! ## Cascade v0.6.3 (`PrincipledFixesV063`) -/

#print axioms Cascade.Transforms.PrincipledFixesV063.affine_comp
#print axioms Cascade.Transforms.PrincipledFixesV063.affineCompInv_eq
#print axioms Cascade.Transforms.PrincipledFixesV063.affineComp_left_inv
#print axioms Cascade.Transforms.PrincipledFixesV063.affineComp_right_inv
#print axioms Cascade.Transforms.PrincipledFixesV063.affineComp_bijective
#print axioms Cascade.Transforms.PrincipledFixesV063.affineComp_logAbsDet
#print axioms Cascade.Transforms.PrincipledFixesV063.affineComp_logDensity
#print axioms Cascade.Transforms.PrincipledFixesV063.summands_sum
#print axioms Cascade.Transforms.PrincipledFixesV063.split_sum
#print axioms Cascade.Transforms.PrincipledFixesV063.split_target_pullback
#print axioms Cascade.Transforms.PrincipledFixesV063.shrinkInvMass_equivariant
#print axioms Cascade.Transforms.PrincipledFixesV063.shrinkInvMass_gaussian_fixedPoint
#print axioms Cascade.Transforms.PrincipledFixesV063.clamp_not_equivariant
#print axioms Cascade.Transforms.PrincipledFixesV063.logScale_of_score
#print axioms Cascade.Transforms.PrincipledFixesV063.logScale_gaussian_zero
#print axioms Cascade.Transforms.PrincipledFixesV063.path_crosses
#print axioms Cascade.Transforms.PrincipledFixesV063.barrier_lower_bound
#print axioms Cascade.Transforms.PrincipledFixesV063.divergencesEscalate_iff
#print axioms Cascade.Transforms.PrincipledFixesV063.divergencesEscalate_monotone
#print axioms Cascade.Transforms.PrincipledFixesV063.divergencesEscalate_antitone
#print axioms Cascade.Transforms.PrincipledFixesV063.divergencesEscalate_zero
#print axioms Cascade.Transforms.PrincipledFixesV063.divergencesEscalate_one_of_lt
#print axioms Cascade.Transforms.PrincipledFixesV063.rescale_orthogonal
#print axioms Cascade.Transforms.PrincipledFixesV063.rescale_children
#print axioms Cascade.Transforms.PrincipledFixesV063.rescale_left_inv
#print axioms Cascade.Transforms.PrincipledFixesV063.rescale_bijective
#print axioms Cascade.Transforms.PrincipledFixesV063.blockFunnel_logAbsDet
#print axioms Cascade.Transforms.PrincipledFixesV063.dual_of_orthonormal
#print axioms Cascade.Transforms.PrincipledFixesV063.frame_rotation_orthogonal
#print axioms Cascade.Transforms.PrincipledFixesV063.spread_reduction_iff
#print axioms Cascade.Transforms.PrincipledFixesV063.flat_cannot_pass
#print axioms Cascade.Transforms.PrincipledFixesV063.childEquation_score
#print axioms Cascade.Transforms.PrincipledFixesV063.childEquation_exact
#print axioms Cascade.Transforms.PrincipledFixesV063.childEquation_residual
#print axioms Cascade.Transforms.PrincipledFixesV063.childEquation_weight
#print axioms Cascade.Transforms.PrincipledFixesV063.residual_eq_correlation
#print axioms Cascade.Transforms.PrincipledFixesV063.blend_explains_both
#print axioms Cascade.Transforms.PrincipledFixesV063.central_difference_exact

/-! ## Cascade v0.7.0 (`CascadeV070`) -/

#print axioms Cascade.Transforms.CascadeV070.scoreLine_secondDiff_mem_span
#print axioms Cascade.Transforms.CascadeV070.projectorSum_top_eigenspace
#print axioms Cascade.Transforms.CascadeV070.precisionSlice_ratio
#print axioms Cascade.Transforms.CascadeV070.conditionalTransport_leftInverse
#print axioms Cascade.Transforms.CascadeV070.conditionalTransport_rightInverse
#print axioms Cascade.Transforms.CascadeV070.conditionalTransport_logAbsDet
#print axioms Cascade.Transforms.CascadeV070.conditionalTransport_factorizes
#print axioms Cascade.Transforms.CascadeV070.householder_involutive
#print axioms Cascade.Transforms.CascadeV070.householder_orthogonal
#print axioms Cascade.Transforms.CascadeV070.householder_absDet_one
#print axioms Cascade.Transforms.CascadeV070.blockLogScale_eq_phi
#print axioms Cascade.Transforms.CascadeV070.weightedVariance_gain_eq
#print axioms Cascade.Transforms.CascadeV070.constantScale_cannot_pass
#print axioms Cascade.Transforms.CascadeV070.ellipticalMixture_score_mem_radial_add_centers
#print axioms Cascade.Transforms.CascadeV070.strictlyConcaveQuadratic_unique_max
#print axioms Cascade.Transforms.CascadeV070.segment_logDensity_lower_bound
#print axioms Cascade.Transforms.CascadeV070.chartJump_generalProposal_detailedBalance
#print axioms Cascade.Transforms.CascadeV070.cachedResidual_transition_eq_uncached
#print axioms Cascade.Transforms.CascadeV070.partialCenter_optimal
#print axioms Cascade.Transforms.CascadeV070.partialCenter_mem_unitInterval
#print axioms Cascade.Transforms.CascadeV070.partialCenter_logAbsDet
#print axioms Cascade.Transforms.CascadeV070.plateSharedMetric_spd
#print axioms Cascade.Transforms.CascadeV070.subspaceGeometricMean_riccati
#print axioms Cascade.Transforms.CascadeV070.woodbury_conditional_covariance
#print axioms Cascade.Transforms.CascadeV070.woodbury_matrix_determinant
#print axioms Cascade.Transforms.CascadeV070.v06_early_warmup_exit_iff
#print axioms Cascade.Transforms.CascadeV070.v06_walnuts_smooth_disable_iff
#print axioms Cascade.Transforms.CascadeV070.v06_production_max_tree_depth_mem
#print axioms Cascade.Transforms.CascadeV070.v06_production_max_tree_depth_low_dim
#print axioms Cascade.Transforms.CascadeV070.v06_production_max_tree_depth_unclean_or_rough
#print axioms Cascade.Transforms.CascadeV070.v06_production_max_tree_depth_eq_seven_iff

/-! ## Evidence from a window that the draws chose (`SelectedWindow`) -/

#print axioms Cascade.Transforms.SelectedWindow.selected_window_evidence
#print axioms Cascade.Transforms.SelectedWindow.geometric_levels_le

/-! ## Which basins may be dropped (`BasinEvidence`) -/

#print axioms Cascade.Transforms.BasinEvidence.basinScore_eq
#print axioms Cascade.Transforms.BasinEvidence.scoreBias_diagonal
#print axioms Cascade.Transforms.BasinEvidence.scoreBias_two
#print axioms Cascade.Transforms.BasinEvidence.ridge_det
#print axioms Cascade.Transforms.BasinEvidence.scoreBias_ridge
#print axioms Cascade.Transforms.BasinEvidence.scoreBias_unbounded
#print axioms Cascade.Transforms.BasinEvidence.basinScore_misorders
#print axioms Cascade.Transforms.BasinEvidence.referenceTerm_mem_Icc
#print axioms Cascade.Transforms.BasinEvidence.basinTerm_mem_Icc
#print axioms Cascade.Transforms.BasinEvidence.bridge_identity
#print axioms Cascade.Transforms.BasinEvidence.log_mass_eq_bridge
#print axioms Cascade.Transforms.BasinEvidence.bridgeEstimate_scale
#print axioms Cascade.Transforms.BasinEvidence.reference_mean_eq
#print axioms Cascade.Transforms.BasinEvidence.basin_bridge_le
#print axioms Cascade.Transforms.BasinEvidence.EValue.average
#print axioms Cascade.Transforms.BasinEvidence.EValue.reject
#print axioms Cascade.Transforms.BasinEvidence.Ratios.product
#print axioms Cascade.Transforms.BasinEvidence.Ratios.lowerBet_valid
#print axioms Cascade.Transforms.BasinEvidence.Ratios.lowerBet_anti
#print axioms Cascade.Transforms.BasinEvidence.geometric_bet_le
#print axioms Cascade.Transforms.BasinEvidence.qFactor_bounds
#print axioms Cascade.Transforms.BasinEvidence.pGain_nonneg
#print axioms Cascade.Transforms.BasinEvidence.bridge_factors
#print axioms Cascade.Transforms.BasinEvidence.repeat_mean_eq
#print axioms Cascade.Transforms.BasinEvidence.upperBet_mono
#print axioms Cascade.Transforms.BasinEvidence.BasinSample.qProduct
#print axioms Cascade.Transforms.BasinEvidence.BasinSample.pProduct
#print axioms Cascade.Transforms.BasinEvidence.bridge_product_le
#print axioms Cascade.Transforms.BasinEvidence.upperBet_measurable
#print axioms Cascade.Transforms.BasinEvidence.BasinSample.joint
#print axioms Cascade.Transforms.BasinEvidence.upperBet_valid
#print axioms Cascade.Transforms.BasinEvidence.dropped_mass_le
#print axioms Cascade.Transforms.BasinEvidence.dropped_share_le
#print axioms Cascade.Transforms.BasinEvidence.dropped_expectation_error
#print axioms Cascade.Transforms.BasinEvidence.dropped_expectation_error_le
#print axioms Cascade.Transforms.BasinEvidence.basinEvidenceExcludes_sound
#print axioms Cascade.Transforms.BasinEvidence.GivenFit.reject
#print axioms Cascade.Transforms.BasinEvidence.wrong_drop_measure_le
#print axioms Cascade.Transforms.BasinEvidence.pooled_mean_unbounded
#print axioms Cascade.Transforms.BasinEvidence.overlap_ge_affinity_sq
#print axioms Cascade.Transforms.BasinEvidence.exp_neg_half_kl_le_affinity
#print axioms Cascade.Transforms.BasinEvidence.exp_neg_kl_le_overlap

/-! ## Cascade v0.7.1: Compiled-density audit (`CompiledDensityAuditV071`) -/

#print axioms Cascade.Certificates.CompiledDensityAuditV071.compiled_tv
#print axioms Cascade.Certificates.CompiledDensityAuditV071.compiled_kl
#print axioms Cascade.Certificates.CompiledDensityAuditV071.compiled_hellinger
#print axioms Cascade.Certificates.CompiledDensityAuditV071.local_discrepancy
#print axioms Cascade.Certificates.CompiledDensityAuditV071.conditional_shift
#print axioms Cascade.Certificates.CompiledDensityAuditV071.conditional_shift_bound
#print axioms Cascade.Certificates.CompiledDensityAuditV071.central_diff_taylor_error
#print axioms Cascade.Certificates.CompiledDensityAuditV071.central_diff_perturbed_error
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_error
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_central_diff_error
#print axioms Cascade.Certificates.CompiledDensityAuditV071.arbitration_sound
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_opt_step_le
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_opt_step_hasDerivAt_zero
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_half_step_bound_eq
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_half_step_deriv_zero_iff
#print axioms Cascade.Certificates.CompiledDensityAuditV071.richardson_half_step_opt_le

/-! ## Symmetries of the coordinates (`CoordinateSymmetry`) -/

#print axioms Cascade.Transforms.CoordinateSymmetry.sign_mul_self
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPerm_measurePreserving
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPerm_dot
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPermL_apply
#print axioms Cascade.Transforms.CoordinateSymmetry.partial_signedPerm
#print axioms Cascade.Transforms.CoordinateSymmetry.partial_fixed
#print axioms Cascade.Transforms.CoordinateSymmetry.refine_equivariant
#print axioms Cascade.Transforms.CoordinateSymmetry.refine_iterate_equivariant
#print axioms Cascade.Transforms.CoordinateSymmetry.leaf_determines
#print axioms Cascade.Transforms.CoordinateSymmetry.analytic_zeros_null
#print axioms Cascade.Transforms.CoordinateSymmetry.false_candidate_exposed
#print axioms Cascade.Transforms.CoordinateSymmetry.audit_damage_le
#print axioms Cascade.Transforms.CoordinateSymmetry.posterior_invariant
#print axioms Cascade.Transforms.CoordinateSymmetry.randomize_law
#print axioms Cascade.Transforms.CoordinateSymmetry.spread_restores_iff
#print axioms Cascade.Transforms.CoordinateSymmetry.nearly_uniform_choice
#print axioms Cascade.Transforms.CoordinateSymmetry.closed_products_are_group
#print axioms Cascade.Transforms.CoordinateSymmetry.sum_over_levels
#print axioms Cascade.Transforms.CoordinateSymmetry.orbit_mass_le
#print axioms Cascade.Transforms.CoordinateSymmetry.card_kept_eq
#print axioms Cascade.Transforms.CoordinateSymmetry.drop_orbit
#print axioms Cascade.Transforms.CoordinateSymmetry.lower_shift_unsound
#print axioms Cascade.Transforms.CoordinateSymmetry.pooled_spread
#print axioms Cascade.Transforms.CoordinateSymmetry.align_minimises_distance
#print axioms Cascade.Transforms.CoordinateSymmetry.invariant_metric_precond_similar
#print axioms Cascade.Transforms.CoordinateSymmetry.invariant_metric_quadForm
#print axioms Cascade.Transforms.CoordinateSymmetry.reynolds_average_posDef
#print axioms Cascade.Transforms.CoordinateSymmetry.reynolds_average_invariant
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPermMatrix_mulVec
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPermMatrix_orthogonal
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPermMatrix_conj_apply
#print axioms Cascade.Transforms.CoordinateSymmetry.genStep_reflTransGen_iff_orbit
#print axioms Cascade.Transforms.CoordinateSymmetry.group_avg_eq_orbit_avg
#print axioms Cascade.Transforms.CoordinateSymmetry.reynolds_signed_pair_zero_of_flip
#print axioms Cascade.Transforms.CoordinateSymmetry.reynolds_signed_pair_orbit_avg
#print axioms Cascade.Transforms.CoordinateSymmetry.trivial_spread_eq_id
#print axioms Cascade.Transforms.CoordinateSymmetry.subgroup_spread_preserves_posterior
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPerm_fixes_zero
#print axioms Cascade.Transforms.CoordinateSymmetry.signedPerm_displacement_sq_le
#print axioms Cascade.Transforms.CoordinateSymmetry.imh_skip_symmetry_invariant

/-! ## Heavy-tail Student-$t$ proposal identification, frozen IMH, & ESS (`HeavyTailProposal`) -/

#print axioms Cascade.Bridges.HeavyTailProposal.studentT_laplace_scale
#print axioms Cascade.Bridges.HeavyTailProposal.one_add_div_rpow_mono
#print axioms Cascade.Bridges.HeavyTailProposal.peakKernel_antitone
#print axioms Cascade.Bridges.HeavyTailProposal.student_minorization
#print axioms Cascade.Bridges.HeavyTailProposal.fixedRadii_rejects
#print axioms Cascade.Bridges.HeavyTailProposal.scaledRadii_detects
#print axioms Cascade.Bridges.HeavyTailProposal.hyperbolic_not_detected
#print axioms Cascade.Bridges.HeavyTailProposal.radialScore_recovers
#print axioms Cascade.Bridges.HeavyTailProposal.radialScore_doubling_bounds
#print axioms Cascade.Bridges.HeavyTailProposal.tiltedEss_antitone
#print axioms Cascade.Bridges.HeavyTailProposal.imh_acceptance_ge_ess
#print axioms Cascade.Bridges.HeavyTailProposal.lifted_imh_flux
#print axioms Cascade.Bridges.HeavyTailProposal.imh_minorize
#print axioms Cascade.Bridges.HeavyTailProposal.matched_imh_accept
#print axioms Cascade.Bridges.HeavyTailProposal.mixture_minorization
#print axioms Cascade.Bridges.HeavyTailProposal.ess_blind_counterexample
#print axioms Cascade.Bridges.HeavyTailProposal.geometric_schedule_terminal
#print axioms Cascade.Bridges.HeavyTailProposal.geometric_schedule_initial
#print axioms Cascade.Bridges.HeavyTailProposal.geometric_schedule_mono
#print axioms Cascade.Bridges.HeavyTailProposal.rescue_cycle_invariant
#print axioms Cascade.Bridges.HeavyTailProposal.pilot_blind

/-! ## Many children, each with a scale of its own (`ChildFunnels`) -/

#print axioms Cascade.Transforms.ChildFunnels.inv_fwd
#print axioms Cascade.Transforms.ChildFunnels.fwd_inv
#print axioms Cascade.Transforms.ChildFunnels.fwd_bijective
#print axioms Cascade.Transforms.ChildFunnels.lintegral_scale_shift
#print axioms Cascade.Transforms.ChildFunnels.lintegral_rescale_children
#print axioms Cascade.Transforms.ChildFunnels.child_score_first_diff
#print axioms Cascade.Transforms.ChildFunnels.child_score_second_diff_zero
#print axioms Cascade.Transforms.ChildFunnels.logDensity_second_diff
#print axioms Cascade.Transforms.ChildFunnels.driver_score_second_diff
#print axioms Cascade.Transforms.ChildFunnels.joint_eigenvector_unique
#print axioms Cascade.Transforms.ChildFunnels.equal_children_interchangeable
#print axioms Cascade.Transforms.ChildFunnels.pair_leak_expansion
#print axioms Cascade.Transforms.ChildFunnels.pair_leak_identified
#print axioms Cascade.Transforms.ChildFunnels.center_drift
#print axioms Cascade.Transforms.ChildFunnels.deep_probe_error
#print axioms Cascade.Transforms.ChildFunnels.deep_probe_tendsto
#print axioms Cascade.Transforms.ChildFunnels.neck_move_isolated
#print axioms Cascade.Transforms.ChildFunnels.exp_logScale_sq
#print axioms Cascade.Transforms.ChildFunnels.share_mem
#print axioms Cascade.Transforms.ChildFunnels.hasDerivAt_logScale
#print axioms Cascade.Transforms.ChildFunnels.scale_le_floor
#print axioms Cascade.Transforms.ChildFunnels.logScale_lipschitz
#print axioms Cascade.Transforms.ChildFunnels.hasDerivAt_pullback

/-! ## Cholesky congruence identity for the SPD Fisher geometric mean (`FisherCongruence`) -/

#print axioms Cascade.Transforms.FisherCongruence.congruence_posDef
#print axioms Cascade.Transforms.FisherCongruence.congruence_transpose_posDef
#print axioms Cascade.Transforms.FisherCongruence.cholesky_congruence_riccati
#print axioms Cascade.Transforms.FisherCongruence.cholesky_congruence_factorized
#print axioms Cascade.Transforms.FisherCongruence.exists_posDef_sqrt
#print axioms Cascade.Transforms.FisherCongruence.posDef_sqrt_unique
#print axioms Cascade.Transforms.FisherCongruence.riccati_posDef_unique
#print axioms Cascade.Transforms.FisherCongruence.cholesky_congruence_eq_symmetric_geom_mean
#print axioms Cascade.Transforms.FisherCongruence.cholesky_congruence_det_sq

/-! ## Box–Muller domain bounds, quadrant reduction, & chunked Philox continuity (`BoxMullerBounds`) -/

#print axioms Cascade.Bridges.BoxMullerBounds.bits52Of_lt
#print axioms Cascade.Bridges.BoxMullerBounds.uniform52_eq_bit_or_sub
#print axioms Cascade.Bridges.BoxMullerBounds.uniform52_lower_bound
#print axioms Cascade.Bridges.BoxMullerBounds.uniform52_upper_bound
#print axioms Cascade.Bridges.BoxMullerBounds.uniform52_mem_Ioo
#print axioms Cascade.Bridges.BoxMullerBounds.uniform52_log_neg
#print axioms Cascade.Bridges.BoxMullerBounds.boxMuller_radicand_pos
#print axioms Cascade.Bridges.BoxMullerBounds.boxMuller_radius_pos
#print axioms Cascade.Bridges.BoxMullerBounds.boxMuller_radius_sq
#print axioms Cascade.Bridges.BoxMullerBounds.quadrant_sin_eq
#print axioms Cascade.Bridges.BoxMullerBounds.quadrant_cos_eq
#print axioms Cascade.Bridges.BoxMullerBounds.quadrant_pythagorean
#print axioms Cascade.Bridges.BoxMullerBounds.quadrant_trig_pythagorean
#print axioms Cascade.Bridges.BoxMullerBounds.reduced_angle_abs_le
#print axioms Cascade.Bridges.BoxMullerBounds.boxMuller_energy_eq
#print axioms Cascade.Bridges.BoxMullerBounds.stepN_four_of_empty
#print axioms Cascade.Bridges.BoxMullerBounds.stepN_four_mul_of_empty
#print axioms Cascade.Bridges.BoxMullerBounds.nthWord_chunked_of_empty
#print axioms Cascade.Bridges.BoxMullerBounds.batch8_counter_advance
#print axioms Cascade.Bridges.BoxMullerBounds.batch8_word_eq

/-! ## Straight-line programs in batches (`StraightLine`) -/

#print axioms Cascade.Transforms.StraightLine.IsSchedule.done
#print axioms Cascade.Transforms.StraightLine.run_eq_of_solves
#print axioms Cascade.Transforms.StraightLine.run_solves
#print axioms Cascade.Transforms.StraightLine.run_eq_run
#print axioms Cascade.Transforms.StraightLine.singletons_isSchedule
#print axioms Cascade.Transforms.StraightLine.levels_isSchedule
#print axioms Cascade.Transforms.StraightLine.sweep_solves
#print axioms Cascade.Transforms.StraightLine.sweep_dot
#print axioms Cascade.Transforms.StraightLine.sweep_eq_sweep
#print axioms Cascade.Transforms.StraightLine.hasDerivAt_run
#print axioms Cascade.Transforms.StraightLine.det_eq_prod_diag
#print axioms Cascade.Transforms.StraightLine.logDet_eq_weighted_sum

/-! ## Warmup preconditioning, relative funnel guard, dual averaging & `lp_hist` (`WarmupPreconditioningInvariants`) -/

#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.gradNorm_smul
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.relative_grad_growth_scale_invariant
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.absolute_grad_threshold_not_scale_invariant
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.daStep_pos
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.soft_recenter_da_no_jump
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.naive_reset_da_tenfold_jump
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.diagMetric_isSymm
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.diagMetric_posDef
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.diagMetric_quadForm_bounds
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.diagMetric_condition_le
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.kinetic_energy_whitening_exact
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.kinetic_energy_expected_half_dim
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.lpHist_empty
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.lpHist_append
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.lpHist_overwrite
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.lpHist_map_invariant
#print axioms Cascade.Transforms.WarmupPreconditioningInvariants.lpHist_zero_eval_error

/-! ## Cascade v0.8 Envelope & Symmetry-Derived Plate-Shared Block Metric (`CascadeV08EnvelopeAndSymBlock`) -/

#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signVal_mul_self
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signVal_not
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signVal_xor
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signFlipMat_transpose
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signFlipMat_orthogonal
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signFlipMat_conj_entry
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signFlipAvg_offDiag_zero
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signFlipAvg_diag_eq
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.blockPermMat_mulVec_entry
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.blockPermMat_conj_entry
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.blockPermMat_orthogonal
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signedBlockMat_orthogonal
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.blockPermAvg_signFlipAvg_eq_plateBlockDiag
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.signedBlockAvg_eq_plateBlockDiag
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.avgDiagBlock_isSymm
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.avgDiagBlock_posDef
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.plateBlockDiag_isSymm
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.plateBlockDiag_posDef
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.plateBlockDiag_signedBlock_invariant
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.cholesky_precision_inv_mul_eq_one
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.cholesky_precision_inv_symm_posDef
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.cholesky_whitening_exact
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.cholesky_whitening_quadForm
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.newton_step_exact_gaussian_mode
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.rowExactHessianAffordable_iff
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.rowExactHessianAffordable_zero_or_one
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.rowExactHessianAffordable_overflow_free
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.rowExactHessianAffordable_mono_warm
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.condGaussAffordable_iff
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.condGaussAffordable_zero_or_one
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.condGaussAffordable_overflow_free
#print axioms Cascade.Transforms.CascadeV08EnvelopeAndSymBlock.condGaussAffordable_budget_quarter

/-! ## Exhaustion-safe step-size refresh guard (`StepSizeRefreshGuard`) -/

#print axioms Cascade.Transforms.StepSizeRefreshGuard.finalStepSize_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.metricScaleRatio_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.softRecenter_eps_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.softRecenter_finalStepSize_eq_eps
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_eps_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_preserves_momentum
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_eps_exact
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_da_consistent
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_eps_avoids_floor
#print axioms Cascade.Transforms.StepSizeRefreshGuard.shiftScale_finalStepSize_avoids_floor
#print axioms Cascade.Transforms.StepSizeRefreshGuard.unguardedRefresh_poison_collapses
#print axioms Cascade.Transforms.StepSizeRefreshGuard.guardedRefresh_eq_unguarded_of_not_exhausted
#print axioms Cascade.Transforms.StepSizeRefreshGuard.guardedRefresh_exhaustedBefore_eq_shiftScale
#print axioms Cascade.Transforms.StepSizeRefreshGuard.guardedRefresh_exhaustedAfter_eq_shiftScale
#print axioms Cascade.Transforms.StepSizeRefreshGuard.guardedRefresh_avoids_poison_floor
#print axioms Cascade.Transforms.StepSizeRefreshGuard.guardedRefresh_preserves_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.applyBarriersGuarded_preserves_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.applyBarriersGuarded_eq_unguarded
#print axioms Cascade.Transforms.StepSizeRefreshGuard.hmc_leapfrog_cost_ratio
#print axioms Cascade.Transforms.StepSizeRefreshGuard.hmc_leapfrog_cost_strict_improvement
#print axioms Cascade.Transforms.StepSizeRefreshGuard.bnn_cancer_leapfrog_ratio_witness

/-! ## Warmup split budget between basin search and kernel adaptation (`WarmupSplitBudget`) -/

#print axioms Cascade.Certificates.WarmupSplitBudget.floorOf_bounds
#print axioms Cascade.Certificates.WarmupSplitBudget.floorOf_pos
#print axioms Cascade.Certificates.WarmupSplitBudget.searchShare_le_window
#print axioms Cascade.Certificates.WarmupSplitBudget.searchShare_preserves_floor
#print axioms Cascade.Certificates.WarmupSplitBudget.kernelWarmupShare_ge_floor
#print axioms Cascade.Certificates.WarmupSplitBudget.kernelWarmupShare_le_left
#print axioms Cascade.Certificates.WarmupSplitBudget.kernelWarmupShare_ge_window
#print axioms Cascade.Certificates.WarmupSplitBudget.kernelWarmupShare_eq_min_max
#print axioms Cascade.Certificates.WarmupSplitBudget.sequential_non_starvation
#print axioms Cascade.Certificates.WarmupSplitBudget.kernel_warmup_pos_after_search
#print axioms Cascade.Certificates.WarmupSplitBudget.production_non_starvation_when_floor_binds
#print axioms Cascade.Certificates.WarmupSplitBudget.empty_budgets
#print axioms Cascade.Certificates.WarmupSplitBudget.real_kernel_ge_two_fifths
#print axioms Cascade.Certificates.WarmupSplitBudget.real_kernel_le_left
#print axioms Cascade.Certificates.WarmupSplitBudget.real_sequential_non_starvation
#print axioms Cascade.Certificates.WarmupSplitBudget.real_production_non_starvation_when_floor_binds
#print axioms Cascade.Certificates.WarmupSplitBudget.discrete_floor_real_gap

/-! ## IR Reverse-Mode Adjoints and GP Conditional Posterior Identities (`IrAdjointsAndGp`) -/

#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_mean_eq
#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_mean_with_prior_eq
#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_cov_eq
#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_cov_chol_eq
#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_cov_chol_symm
#print axioms Cascade.Transforms.IrAdjointsAndGp.gp_cond_cov_psd
#print axioms Cascade.Transforms.IrAdjointsAndGp.softmax_shift_invariant
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_multinomialLogit_coord
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_categoricalLogit_coord
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_hoistedQuad_coord
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_hoistedQuad_dir
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_mvnPrec_x_coord
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_mvnPrec_mu_coord
#print axioms Cascade.Transforms.IrAdjointsAndGp.hasDerivAt_mvnPrec_scale

/-! ## IR lifting, Stage-0 planner, and star-coloring identities (`IrGraphPlannerIdentities`) -/

#print axioms Cascade.Transforms.IrGraphPlannerIdentities.cpr_dist2_iff_closed_nbhd_pairwise
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.cpr_dist2_iff_closed_nbhd_nodup
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.affine_restriction_split
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.affine_restriction_offset_w_free
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.affine_restriction_diff
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.comp_factors_eq_biUnion
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.comp_factors_finset_eq_biUnion
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.full_sweep_reaches_fixpoint
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.worklist_fixpoint_eq_full_sweep
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.worklist_dirty_invariant
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.exists_other_same_color_iff_countP_ge_two
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.star_coloring_interior_multiplicity_iff
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.star_coloring_endpoint_multiplicity_iff

/-! ## `AffinePeel` inverse uniqueness, LU equivalence, direct `(A, b)` reuse, & residual certificate (`AffinePeelInverse`) -/

#print axioms Cascade.Transforms.AffinePeelInverse.matrix_inv_unique
#print axioms Cascade.Transforms.AffinePeelInverse.matrix_right_inv_unique
#print axioms Cascade.Transforms.AffinePeelInverse.matrix_right_inv_eq_nonsing_inv
#print axioms Cascade.Transforms.AffinePeelInverse.lu_partial_piv_inv_eq
#print axioms Cascade.Transforms.AffinePeelInverse.lu_partial_piv_log_abs_det
#print axioms Cascade.Transforms.AffinePeelInverse.transpose_inv_and_log_abs_det
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_cert_eq_of_Ab
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_compose
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_left_inv
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_right_inv
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_roundtrip_iff
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_bijective
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_hasFDerivAt
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_jacobian_log_abs_det
#print axioms Cascade.Transforms.AffinePeelInverse.affine_peel_pullback_density
#print axioms Cascade.Transforms.AffinePeelInverse.residual_row_sum_ker_trivial
#print axioms Cascade.Transforms.AffinePeelInverse.residual_row_sum_certifies_invertible
#print axioms Cascade.Transforms.AffinePeelInverse.is_inverse_entrywise_certifies_invertible
#print axioms Cascade.Transforms.AffinePeelInverse.residual_inverse_error_bound

/-! ## `stan_mir` BLAS-3, blocked Cholesky, and math op identities (`StanMirBlas3Ops`) -/

#print axioms Cascade.Transforms.StanMirBlas3Ops.constMatMul_glm_eta_eq
#print axioms Cascade.Transforms.StanMirBlas3Ops.constMatMul_adjoint
#print axioms Cascade.Transforms.StanMirBlas3Ops.solveLowerMulti_col_equiv
#print axioms Cascade.Transforms.StanMirBlas3Ops.trace_transpose_mul_tril
#print axioms Cascade.Transforms.StanMirBlas3Ops.solveLowerMulti_vjp_identity
#print axioms Cascade.Transforms.StanMirBlas3Ops.solveLowerMulti_vjp_tril
#print axioms Cascade.Transforms.StanMirBlas3Ops.phi_add_transpose_of_isLowerTri
#print axioms Cascade.Transforms.StanMirBlas3Ops.trace_phi_symm
#print axioms Cascade.Transforms.StanMirBlas3Ops.isLowerTri_mul
#print axioms Cascade.Transforms.StanMirBlas3Ops.blocked_cholesky_vjp_identity
#print axioms Cascade.Transforms.StanMirBlas3Ops.blocked_cholesky_vjp_symm_form
#print axioms Cascade.Transforms.StanMirBlas3Ops.sum_exp_pos
#print axioms Cascade.Transforms.StanMirBlas3Ops.logSoftmax_shift_invariant
#print axioms Cascade.Transforms.StanMirBlas3Ops.softmax_shift_invariant
#print axioms Cascade.Transforms.StanMirBlas3Ops.exp_logSoftmax_eq_softmax
#print axioms Cascade.Transforms.StanMirBlas3Ops.softmax_sum_one
#print axioms Cascade.Transforms.StanMirBlas3Ops.softmaxJacobian_symm
#print axioms Cascade.Transforms.StanMirBlas3Ops.hypot_nonneg
#print axioms Cascade.Transforms.StanMirBlas3Ops.hypot_comm
#print axioms Cascade.Transforms.StanMirBlas3Ops.hypot_scale
#print axioms Cascade.Transforms.StanMirBlas3Ops.hypot_hasDerivAt_left
#print axioms Cascade.Transforms.StanMirBlas3Ops.hypot_hasDerivAt_right

/-! ## Linear predictors with crossed group effects (`SparsePredictor`) -/

#print axioms Cascade.Transforms.SparsePredictor.scatter_eq_vjp
#print axioms Cascade.Transforms.SparsePredictor.vjp_adjoint
#print axioms Cascade.Transforms.SparsePredictor.vjp_eq_zero
#print axioms Cascade.Transforms.SparsePredictor.predictor_eq_table
#print axioms Cascade.Transforms.SparsePredictor.vjp_eq_table
#print axioms Cascade.Transforms.SparsePredictor.predictor_blocks
#print axioms Cascade.Transforms.SparsePredictor.vjp_blocks
#print axioms Cascade.Transforms.SparsePredictor.predictor_reindex
#print axioms Cascade.Transforms.SparsePredictor.vjp_reindex
#print axioms Cascade.Transforms.SparsePredictor.density_reindex
#print axioms Cascade.Transforms.SparsePredictor.hasFDerivAt_density

/-! ## Sweeps over hidden Markov chains (`HiddenMarkov`) -/

#print axioms Cascade.Transforms.HiddenMarkov.exp_logForward
#print axioms Cascade.Transforms.HiddenMarkov.lse_eq_bot_iff
#print axioms Cascade.Transforms.HiddenMarkov.impossible_observation
#print axioms Cascade.Transforms.HiddenMarkov.forward_eq_scaled
#print axioms Cascade.Transforms.HiddenMarkov.log_forward_eq_scaled
#print axioms Cascade.Transforms.HiddenMarkov.logLikelihood_eq_scaled
#print axioms Cascade.Transforms.HiddenMarkov.likelihood_split
#print axioms Cascade.Transforms.HiddenMarkov.scaled_state
#print axioms Cascade.Transforms.HiddenMarkov.scaled_transition
#print axioms Cascade.Transforms.HiddenMarkov.hasDerivAt_logLikelihood
#print axioms Cascade.Transforms.HiddenMarkov.scaled_step_range
#print axioms Cascade.Transforms.HiddenMarkov.scaled_le
#print axioms Cascade.Transforms.HiddenMarkov.threshold_emission
#print axioms Cascade.Transforms.HiddenMarkov.threshold_transition

/-! ## Stan White-Box Lifted-Density Certification & Strict Fallback (`StanLiftCertification`) -/

#print axioms Cascade.Bridges.StanLiftCertification.softmaxProb_shift
#print axioms Cascade.Bridges.StanLiftCertification.mhRatio_shift
#print axioms Cascade.Bridges.StanLiftCertification.hasFDerivAt_add_const_iff
#print axioms Cascade.Bridges.StanLiftCertification.peeled_offset_invariant
#print axioms Cascade.Bridges.StanLiftCertification.probe_offset_exact
#print axioms Cascade.Bridges.StanLiftCertification.sorted_median_breakdown_robust
#print axioms Cascade.Bridges.StanLiftCertification.shifted_residual_le_two_delta
#print axioms Cascade.Bridges.StanLiftCertification.lifted_logDensity_tv_le
#print axioms Cascade.Bridges.StanLiftCertification.lifted_logDensity_kl_le
#print axioms Cascade.Bridges.StanLiftCertification.lifted_logDensity_hellinger_le
#print axioms Cascade.Bridges.StanLiftCertification.lifted_logDensity_exact_eq
#print axioms Cascade.Bridges.StanLiftCertification.strict_never_trusts_uncertified_graph
#print axioms Cascade.Bridges.StanLiftCertification.strict_compiled_iff
#print axioms Cascade.Bridges.StanLiftCertification.strict_missing_source_fallback
#print axioms Cascade.Bridges.StanLiftCertification.strict_malformed_lift_fallback
#print axioms Cascade.Bridges.StanLiftCertification.strict_dim_mismatch_fallback
#print axioms Cascade.Bridges.StanLiftCertification.strict_certify_fail_fallback
#print axioms Cascade.Bridges.StanLiftCertification.strict_audit_fail_never_releases_compiled
#print axioms Cascade.Bridges.StanLiftCertification.strict_released_tv_bound

/-! ## Compiled-density parallel chain affinity & determinism (`CompiledParallelAffinity`) -/

#print axioms Cascade.Bridges.CompiledParallelAffinity.effectiveParallel_false_of_not_userAllows
#print axioms Cascade.Bridges.CompiledParallelAffinity.effectiveParallel_false_of_serialized_uncompiled
#print axioms Cascade.Bridges.CompiledParallelAffinity.effectiveParallel_iff
#print axioms Cascade.Bridges.CompiledParallelAffinity.effectiveParallel_compiled_unlocks
#print axioms Cascade.Bridges.CompiledParallelAffinity.worker_v06_composition_exact
#print axioms Cascade.Bridges.CompiledParallelAffinity.worker_v06_kill_switch_exact
#print axioms Cascade.Bridges.CompiledParallelAffinity.v06_backward_compat_default
#print axioms Cascade.Bridges.CompiledParallelAffinity.audit_fallback_restores_serial
#print axioms Cascade.Bridges.CompiledParallelAffinity.worker_threadpool_sufficient
#print axioms Cascade.Bridges.CompiledParallelAffinity.compiled_sampling_zero_oracle_calls
#print axioms Cascade.Bridges.CompiledParallelAffinity.nonthreaded_phase_concurrent_oracle_le_one
#print axioms Cascade.Bridges.CompiledParallelAffinity.maxConcurrentOracle_le_one_of_safe
#print axioms Cascade.Bridges.CompiledParallelAffinity.certified_run_max_concurrent_oracle_le_one
#print axioms Cascade.Bridges.CompiledParallelAffinity.parallel_at_eq_serial
#print axioms Cascade.Bridges.CompiledParallelAffinity.parallel_list_eq_serial_list
#print axioms Cascade.Bridges.CompiledParallelAffinity.dispatchRun_bit_identical
#print axioms Cascade.Bridges.CompiledParallelAffinity.chain_substreams_disjoint

/-! ## Compiled-density equivalence for `GraphTarget` and `GraphOracle` (`GraphCompiledEquiv`) -/

#print axioms Cascade.Transforms.GraphCompiledEquiv.calibratedOffset_eq_neg_const
#print axioms Cascade.Transforms.GraphCompiledEquiv.calibratedDensity_eq
#print axioms Cascade.Transforms.GraphCompiledEquiv.calibratedDensity_exp_eq
#print axioms Cascade.Transforms.GraphCompiledEquiv.calibratedOffset_zero_of_exact
#print axioms Cascade.Transforms.GraphCompiledEquiv.hasFDerivAt_add_const_iff
#print axioms Cascade.Transforms.GraphCompiledEquiv.calibrated_hasFDerivAt
#print axioms Cascade.Transforms.GraphCompiledEquiv.calibrated_directional_hasDerivAt
#print axioms Cascade.Transforms.GraphCompiledEquiv.orthogonal_mulVec_norm_sq
#print axioms Cascade.Transforms.GraphCompiledEquiv.split_sum_sq
#print axioms Cascade.Transforms.GraphCompiledEquiv.graphDispatch_eq_compiled_iff
#print axioms Cascade.Transforms.GraphCompiledEquiv.graphDispatch_discrete_fallback
#print axioms Cascade.Transforms.GraphCompiledEquiv.graphDispatch_none_fallback
#print axioms Cascade.Transforms.GraphCompiledEquiv.graphDispatch_uncalibrated_fallback
#print axioms Cascade.Transforms.GraphCompiledEquiv.evalWithFallback_sound
#print axioms Cascade.Transforms.GraphCompiledEquiv.graphProvenance_exact_preserved
#print axioms Cascade.Transforms.GraphCompiledEquiv.evalSequential_scratch_independent
#print axioms Cascade.Transforms.GraphCompiledEquiv.evalWithScratches_eq_evalSequential
#print axioms Cascade.Transforms.GraphCompiledEquiv.parallel_threadLocal_scratch_eq_sequential
#print axioms Cascade.Transforms.GraphCompiledEquiv.reentrant_local_scratch_eq
#print axioms Cascade.Transforms.GraphCompiledEquiv.alternating_density_scratch_reuse

/-! ## Exact uncollapsed-GP marginal collapse (`UncollapsedGpCollapse`) -/

#print axioms Cascade.Transforms.UncollapsedGpCollapse.cholesky_factor_cov_invariant
#print axioms Cascade.Transforms.UncollapsedGpCollapse.marginalCov_symm
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condPrec_symm
#print axioms Cascade.Transforms.UncollapsedGpCollapse.marginalCov_posDef
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condPrec_ge_id
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condPrec_posDef
#print axioms Cascade.Transforms.UncollapsedGpCollapse.marginalCov_det_pos
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condPrec_det_pos
#print axioms Cascade.Transforms.UncollapsedGpCollapse.sylvester_det_marginal_cond
#print axioms Cascade.Transforms.UncollapsedGpCollapse.sylvester_log_det
#print axioms Cascade.Transforms.UncollapsedGpCollapse.push_through_identity
#print axioms Cascade.Transforms.UncollapsedGpCollapse.woodbury_mean_matrix
#print axioms Cascade.Transforms.UncollapsedGpCollapse.woodbury_cond_mean
#print axioms Cascade.Transforms.UncollapsedGpCollapse.woodbury_marginal_inv
#print axioms Cascade.Transforms.UncollapsedGpCollapse.woodbury_cond_cov
#print axioms Cascade.Transforms.UncollapsedGpCollapse.woodbury_quad_identity
#print axioms Cascade.Transforms.UncollapsedGpCollapse.uncollapsed_gp_joint_factorization
#print axioms Cascade.Transforms.UncollapsedGpCollapse.uncollapsed_gp_quad_only_factorization
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condLogDensity_at_mode
#print axioms Cascade.Transforms.UncollapsedGpCollapse.back_sample_quadratic_exact
#print axioms Cascade.Transforms.UncollapsedGpCollapse.condLogDensity_normalized
#print axioms Cascade.Transforms.UncollapsedGpCollapse.probe_cert_exact_joint_posterior

/-! ## White-box group-effect whitening / smooth partial centering (`GroupWhitening`) -/

#print axioms Cascade.Transforms.GroupWhitening.one_add_pos
#print axioms Cascade.Transforms.GroupWhitening.center_eq
#print axioms Cascade.Transforms.GroupWhitening.exp_logScale
#print axioms Cascade.Transforms.GroupWhitening.weight_eq_sigmoid
#print axioms Cascade.Transforms.GroupWhitening.logScale_eq_softplus
#print axioms Cascade.Transforms.GroupWhitening.logScale_pos_branch
#print axioms Cascade.Transforms.GroupWhitening.weight_mul_inv_var
#print axioms Cascade.Transforms.GroupWhitening.bestCenter_normal_eq
#print axioms Cascade.Transforms.GroupWhitening.logScale_eq_childFunnels
#print axioms Cascade.Transforms.GroupWhitening.hasDerivAt_logScale
#print axioms Cascade.Transforms.GroupWhitening.hasDerivAt_weight
#print axioms Cascade.Transforms.GroupWhitening.hasDerivAt_center
#print axioms Cascade.Transforms.GroupWhitening.hasDerivAt_fwd_scale
#print axioms Cascade.Transforms.GroupWhitening.weight_zero
#print axioms Cascade.Transforms.GroupWhitening.noncentered
#print axioms Cascade.Transforms.GroupWhitening.weight_mem
#print axioms Cascade.Transforms.GroupWhitening.logScale_le
#print axioms Cascade.Transforms.GroupWhitening.centered_limit
#print axioms Cascade.Transforms.GroupWhitening.wide_prior_limit
#print axioms Cascade.Transforms.GroupWhitening.whitens
#print axioms Cascade.Transforms.GroupWhitening.Edge.zeroEvidence_noncentered
#print axioms Cascade.Transforms.GroupWhitening.Edge.gate_false_noncentered
#print axioms Cascade.Transforms.GroupWhitening.Edge.inv_fwd
#print axioms Cascade.Transforms.GroupWhitening.Edge.fwd_inv
#print axioms Cascade.Transforms.GroupWhitening.Edge.lintegral_fwd
#print axioms Cascade.Transforms.GroupWhitening.runInv_run
#print axioms Cascade.Transforms.GroupWhitening.run_runInv
#print axioms Cascade.Transforms.GroupWhitening.remap_and_rollback_exact
#print axioms Cascade.Transforms.GroupWhitening.run_bijective
#print axioms Cascade.Transforms.GroupWhitening.lintegral_run
#print axioms Cascade.Transforms.GroupWhitening.map_run
#print axioms Cascade.Transforms.GroupWhitening.map_run_commit_or_rollback
#print axioms Cascade.Transforms.GroupWhitening.map_run_base
#print axioms Cascade.Transforms.GroupWhitening.lintegral_run_density
#print axioms Cascade.Transforms.GroupWhitening.totalMass_run_eq
#print axioms Cascade.Transforms.GroupWhitening.map_run_normalized
#print axioms Cascade.Transforms.GroupWhitening.integral_run_eq
#print axioms Cascade.Transforms.GroupWhitening.bridge_in_frozen_transport_coords
#print axioms Cascade.Transforms.GroupWhitening.bridge_weight_in_frozen_transport_coords

#print axioms Cascade.Transforms.SparseGaussian.run_edges
#print axioms Cascade.Transforms.SparseGaussian.run_edges_eq
#print axioms Cascade.Transforms.SparseGaussian.logDet_edges
#print axioms Cascade.Transforms.SparseGaussian.map_edges
#print axioms Cascade.Transforms.SparseGaussian.map_backSolve
#print axioms Cascade.Transforms.SparseGaussian.map_backSolve_joint
#print axioms Cascade.Transforms.SparseGaussian.svPrecision_posDef

/-! ## Multi-color & sub-block Schur collapse admission (`MultiColorSchurAdmission`) -/

#print axioms Cascade.Transforms.MultiColorSchurAdmission.selectBlock_isSome_of_mem_feasible
#print axioms Cascade.Transforms.MultiColorSchurAdmission.subblock_admission_non_shadowing
#print axioms Cascade.Transforms.MultiColorSchurAdmission.selectBlock_prefers_larger_when_both_feasible
#print axioms Cascade.Transforms.MultiColorSchurAdmission.selectBlock_prefers_symbolic_over_hvp
#print axioms Cascade.Transforms.MultiColorSchurAdmission.feasible_mono_maxColors
#print axioms Cascade.Transforms.MultiColorSchurAdmission.selectBlock_mono_maxColors
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_ldu_factor
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_det_eq
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_log_det_eq
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_mul_inv
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_inv_eq
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_solve_exact
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_cov_sqrt_factor
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_spd_of_spd_schur
#print axioms Cascade.Transforms.MultiColorSchurAdmission.grounded_reach_vanishes
#print axioms Cascade.Transforms.MultiColorSchurAdmission.grounded_quadratic_spd
#print axioms Cascade.Transforms.MultiColorSchurAdmission.dist2_coloring_recovers_all_support_entries
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_two_probe_recovery
#print axioms Cascade.Transforms.MultiColorSchurAdmission.arrowhead_schur_joint_log_density_exact
#print axioms Cascade.Transforms.MultiColorSchurAdmission.schur_lift_preserves_joint_and_divergences

/-! ## Woodbury expression collapse & batched TRSM marginal gradients (`WoodburyExpressionCollapse`) -/

#print axioms Cascade.Transforms.WoodburyExpressionCollapse.dotSelf_linear_likelihood_eq_sum_normalLpdf
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.dotSelf_linear_likelihood_div_sigma_eq
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.dotSelf_residual_sign_invariant
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.dotSelf_diag_prior_eq_sum_normalLpdf
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.dotSelf_diag_prior_shifted_eq_sum_normalLpdf
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_joint_quadratic_expansion
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_det_lemma
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_log_det_cholesky
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_precision_inverse
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_mode_solves_normal_eq
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_mode_cancellation_free
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.trsm_col_norm_sq_eq_quad
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.trsm_inv_col_norm_sq_eq_diag
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.trsm_trace_dD
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.trsm_trace_dSigma
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.rank_one_det_lemma
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.hasDerivAt_woodbury_log_det_d
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.hasDerivAt_woodbury_log_det_sigma
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.matheron_lift_covariance
#print axioms Cascade.Transforms.WoodburyExpressionCollapse.woodbury_joint_posterior_exact

/-! ## Fast batched evaluation and reverse-mode differentiation (`ProgramFastReverse`) -/

#print axioms Cascade.Transforms.ProgramFastReverse.gather_append
#print axioms Cascade.Transforms.ProgramFastReverse.scatterAdd_append
#print axioms Cascade.Transforms.ProgramFastReverse.scatterAdd_comm
#print axioms Cascade.Transforms.ProgramFastReverse.scatterAdd_aliased_self
#print axioms Cascade.Transforms.ProgramFastReverse.runIdx_injective
#print axioms Cascade.Transforms.ProgramFastReverse.scatterAdd_run
#print axioms Cascade.Transforms.ProgramFastReverse.scatterAdd_disjoint_runs
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_square
#print axioms Cascade.Transforms.ProgramFastReverse.vjp_square
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_ln
#print axioms Cascade.Transforms.ProgramFastReverse.vjp_ln
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_recip
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_sqrt
#print axioms Cascade.Transforms.ProgramFastReverse.vjp_sqrt
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_sigmoid
#print axioms Cascade.Transforms.ProgramFastReverse.sigmoid_deriv_stable_form
#print axioms Cascade.Transforms.ProgramFastReverse.tanh_neg
#print axioms Cascade.Transforms.ProgramFastReverse.tanh_eq_exp_neg_two
#print axioms Cascade.Transforms.ProgramFastReverse.tanh_eq_expm1_form
#print axioms Cascade.Transforms.ProgramFastReverse.tanh_abs_lt_one
#print axioms Cascade.Transforms.ProgramFastReverse.hasDerivAt_tanh

/-! ## Progressive basin screening and unimodal warmup allocation (`ProgressiveBasinScreen`) -/

#print axioms Cascade.Certificates.ProgressiveBasinScreen.missProb_nonneg
#print axioms Cascade.Certificates.ProgressiveBasinScreen.missProb_le_one
#print axioms Cascade.Certificates.ProgressiveBasinScreen.missProb_antitone
#print axioms Cascade.Certificates.ProgressiveBasinScreen.missProb_strict_overclaim
#print axioms Cascade.Certificates.ProgressiveBasinScreen.missProb_cert_honest
#print axioms Cascade.Certificates.ProgressiveBasinScreen.goodTuringBound_mem_Ioc
#print axioms Cascade.Certificates.ProgressiveBasinScreen.goodTuringBound_antitone
#print axioms Cascade.Certificates.ProgressiveBasinScreen.goodTuringBound_strict_overclaim
#print axioms Cascade.Certificates.ProgressiveBasinScreen.bernoulli_screen_term_le
#print axioms Cascade.Certificates.ProgressiveBasinScreen.stageA_unanimous_miss_le_goodTuring
#print axioms Cascade.Certificates.ProgressiveBasinScreen.escalatesToFull_eq_true_iff
#print axioms Cascade.Certificates.ProgressiveBasinScreen.realizedDispersed_eq_full_of_scout
#print axioms Cascade.Certificates.ProgressiveBasinScreen.realizedDispersed_eq_full_of_stageA
#print axioms Cascade.Certificates.ProgressiveBasinScreen.earlyStop_iff
#print axioms Cascade.Certificates.ProgressiveBasinScreen.realizedDispersed_mono
#print axioms Cascade.Certificates.ProgressiveBasinScreen.realizedDispersed_bounds
#print axioms Cascade.Certificates.ProgressiveBasinScreen.twoStage_missProb_bounds
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps_mono
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps_unimodal_decided
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps_multimodal
#print axioms Cascade.Certificates.ProgressiveBasinScreen.earlyExitEligible_iff_unimodal
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps3_mono
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps3_unimodal_decided
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps3_multimodal
#print axioms Cascade.Certificates.ProgressiveBasinScreen.warmupSteps3_cold

/-! ## Masked partition equivalence for plate-batched `CondBranch` (`MaskedBranchBatch`) -/

#print axioms Cascade.Transforms.MaskedBranchBatch.thenSet_disjoint_elseSet
#print axioms Cascade.Transforms.MaskedBranchBatch.thenSet_union_elseSet
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedForward_eq_perLaneForward
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedForward_untaken_else_irrelevant
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedForward_untaken_then_irrelevant
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedAdjoint_eq_perLaneAdjoint
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedAdjoint_untaken_irrelevant
#print axioms Cascade.Transforms.MaskedBranchBatch.allTrue_fast_path_adjoint
#print axioms Cascade.Transforms.MaskedBranchBatch.allFalse_fast_path_adjoint
#print axioms Cascade.Transforms.MaskedBranchBatch.threeWay_partition_disjoint_union
#print axioms Cascade.Transforms.MaskedBranchBatch.partitionedAdjoint3_eq_perLaneAdjoint3
#print axioms Cascade.Transforms.MaskedBranchBatch.lane_permutation_adjoint_invariant

/-! ## LogSumExpRows, BinomialLogit, and tiled fused tanh MLP adjoints (`FusedDenseAdjoints`) -/

#print axioms Cascade.Transforms.FusedDenseAdjoints.lse_shift_invariance
#print axioms Cascade.Transforms.FusedDenseAdjoints.softmax_shift_invariance
#print axioms Cascade.Transforms.FusedDenseAdjoints.softmax_pos
#print axioms Cascade.Transforms.FusedDenseAdjoints.softmax_sum_one
#print axioms Cascade.Transforms.FusedDenseAdjoints.lse_hasDerivAt_coord
#print axioms Cascade.Transforms.FusedDenseAdjoints.softmaxCrossEntropy_hasDerivAt_coord
#print axioms Cascade.Transforms.FusedDenseAdjoints.softplus_hasDerivAt
#print axioms Cascade.Transforms.FusedDenseAdjoints.binomialLogit_hasDerivAt
#print axioms Cascade.Transforms.FusedDenseAdjoints.tanh_hasDerivAt_one_sub_sq
#print axioms Cascade.Transforms.FusedDenseAdjoints.fusedMlp_hasDerivAt_b2
#print axioms Cascade.Transforms.FusedDenseAdjoints.fusedMlp_hasDerivAt_w2
#print axioms Cascade.Transforms.FusedDenseAdjoints.fusedMlp_hasDerivAt_b1
#print axioms Cascade.Transforms.FusedDenseAdjoints.fusedMlp_hasDerivAt_w1
#print axioms Cascade.Transforms.FusedDenseAdjoints.tiled_sum_eq

/-! ## Neck-pencil multi-driver funnel recovery & complement shear (`NeckPencil`) -/

#print axioms Cascade.Transforms.NeckPencil.pencil_affine_similar
#print axioms Cascade.Transforms.NeckPencil.pencil_affine_generalized_eigen
#print axioms Cascade.Transforms.NeckPencil.neck_pencil_subspace_eigen
#print axioms Cascade.Transforms.NeckPencil.neck_pencil_multiplicity_ge
#print axioms Cascade.Transforms.NeckPencil.neck_pencil_affine_multiplicity_ge
#print axioms Cascade.Transforms.NeckPencil.driver_scale_from_pencil_eig
#print axioms Cascade.Transforms.NeckPencil.complementShear_det_one
#print axioms Cascade.Transforms.NeckPencil.complementShear_inv
#print axioms Cascade.Transforms.NeckPencil.complementShear_mul_det
#print axioms Cascade.Transforms.NeckPencil.complementShear_bijective
#print axioms Cascade.Transforms.NeckPencil.multiDriverCore_inv_fwd
#print axioms Cascade.Transforms.NeckPencil.multiDriverCore_fwd_inv
#print axioms Cascade.Transforms.NeckPencil.multiDriverCore_bijective
#print axioms Cascade.Transforms.NeckPencil.multiDriverCore_lintegral
#print axioms Cascade.Transforms.NeckPencil.neckPencil_bijective
#print axioms Cascade.Transforms.NeckPencil.flatTopSat_eq_id
#print axioms Cascade.Transforms.NeckPencil.abs_tanh_lt_one
#print axioms Cascade.Transforms.NeckPencil.flatTopSat_abs_lt
#print axioms Cascade.Transforms.NeckPencil.hasDerivAt_flatTopSat_core
#print axioms Cascade.Transforms.NeckPencil.hasDerivAt_flatTopSat_pos_wing
#print axioms Cascade.Transforms.NeckPencil.orthogonal_preserves_norm_sq
#print axioms Cascade.Transforms.NeckPencil.orthogonal_abs_det_one
#print axioms Cascade.Transforms.NeckPencil.orthogonal_commutes_group_scale
#print axioms Cascade.Transforms.NeckPencil.fiber_marginal_lintegral
#print axioms Cascade.Transforms.NeckPencil.fiber_marginal_prior_eq
#print axioms Cascade.Transforms.NeckPencil.fiber_marginal_likelihood_eq
#print axioms Cascade.Transforms.NeckPencil.neck_weight_tendsto_zero_of_lt_one
#print axioms Cascade.Transforms.NeckPencil.neck_weight_retains_mass_iff
#print axioms Cascade.Transforms.NeckPencil.hasDerivAt_blockLogDensity_on_neck
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_on_neck
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_prior_eq
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_likelihood_eq
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_midpoint_separation
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_prior_abs_lt_half
#print axioms Cascade.Transforms.NeckPencil.hasDerivAt_quadEnergyVec_on_neck
#print axioms Cascade.Transforms.NeckPencil.hasDerivAt_blockLogDensityVec_on_neck
#print axioms Cascade.Transforms.NeckPencil.neckMassRate_affine_invariant

/-! ## Start mass that leads to basins no search has found (`UndiscoveredBasins`) -/

#print axioms Cascade.Certificates.UndiscoveredBasins.singletonCount_le_of_refines
#print axioms Cascade.Certificates.UndiscoveredBasins.singletonCount_update_fresh
#print axioms Cascade.Certificates.UndiscoveredBasins.singletonCount_le_update_fresh
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_prod
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_sum
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_const_mul
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_const
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_mono
#print axioms Cascade.Certificates.UndiscoveredBasins.sum_mul_ne_ite
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_unseen
#print axioms Cascade.Certificates.UndiscoveredBasins.expect_singletonCount
#print axioms Cascade.Certificates.UndiscoveredBasins.singletonMass_sub_unseenMass
#print axioms Cascade.Certificates.UndiscoveredBasins.mul_unseenMass_le_singletonMass
#print axioms Cascade.Certificates.UndiscoveredBasins.unseenMass_le_pooled
#print axioms Cascade.Certificates.UndiscoveredBasins.unseenMass_le_one
#print axioms Cascade.Certificates.UndiscoveredBasins.unseenMass_le_expect_goodTuring_of_refines
#print axioms Cascade.Certificates.UndiscoveredBasins.unseenMass_le_expect_goodTuring
#print axioms Cascade.Certificates.UndiscoveredBasins.laneLaw_nonneg
#print axioms Cascade.Certificates.UndiscoveredBasins.laneLaw_sum
#print axioms Cascade.Certificates.UndiscoveredBasins.integral_eq_expect
#print axioms Cascade.Certificates.UndiscoveredBasins.laneEnds_iIndepFun
#print axioms Cascade.Certificates.UndiscoveredBasins.laneEnds_unseenMass_le
#print axioms Cascade.Certificates.UndiscoveredBasins.lanes_all_miss_le
#print axioms Cascade.Certificates.UndiscoveredBasins.bestLaw_false
#print axioms Cascade.Certificates.UndiscoveredBasins.bestLaw_true
#print axioms Cascade.Certificates.UndiscoveredBasins.best_of_four_breaks_goodTuring

/-! ## Search over a pair of points (`PairSearch`) -/

#print axioms Cascade.Certificates.PairSearch.funnel_not_bddBelow
#print axioms Cascade.Certificates.PairSearch.le_pair_funnel
#print axioms Cascade.Certificates.PairSearch.funnelFloor_le_pair
#print axioms Cascade.Certificates.PairSearch.pair_funnel_attained
#print axioms Cascade.Certificates.PairSearch.pair_funnel_bddBelow_iff
#print axioms Cascade.Certificates.PairSearch.affine_add
#print axioms Cascade.Certificates.PairSearch.affine_sub
#print axioms Cascade.Certificates.PairSearch.pair_funnels_ge
#print axioms Cascade.Certificates.PairSearch.pair_quadratic
#print axioms Cascade.Certificates.PairSearch.pair_quadratic_isMinOn_iff
#print axioms Cascade.Certificates.PairSearch.pair_affine
#print axioms Cascade.Certificates.PairSearch.pair_affine_equiv
#print axioms Cascade.Certificates.PairSearch.stdDensity_pos
#print axioms Cascade.Certificates.PairSearch.measurable_stdDensity
#print axioms Cascade.Certificates.PairSearch.stdNormal_eq_withDensity
#print axioms Cascade.Certificates.PairSearch.log_stdDensity
#print axioms Cascade.Certificates.PairSearch.integrable_sq_gaussian
#print axioms Cascade.Certificates.PairSearch.integral_sq_gaussian
#print axioms Cascade.Certificates.PairSearch.integrable_log_stdDensity
#print axioms Cascade.Certificates.PairSearch.integral_log_stdDensity
#print axioms Cascade.Certificates.PairSearch.gibbs_stdNormal
#print axioms Cascade.Certificates.PairSearch.stdNormal_neg
#print axioms Cascade.Certificates.PairSearch.pair_evidence_bound_matrix
#print axioms Cascade.Certificates.PairSearch.measurePreserving_sqrt_mulVec
#print axioms Cascade.Certificates.PairSearch.multivariateGaussian_neg
#print axioms Cascade.Certificates.PairSearch.integrable_pairObjective
#print axioms Cascade.Certificates.PairSearch.log_abs_det_sqrt
#print axioms Cascade.Certificates.PairSearch.integral_comp_sqrt
#print axioms Cascade.Certificates.PairSearch.integral_comp_toLp
#print axioms Cascade.Certificates.PairSearch.pair_evidence_bound
#print axioms Cascade.Certificates.PairSearch.hop_value
#print axioms Cascade.Certificates.PairSearch.lane_antitone
#print axioms Cascade.Certificates.PairSearch.lane_le_candidate
#print axioms Cascade.Certificates.PairSearch.lane_pair_antitone
#print axioms Cascade.Certificates.PairSearch.pair_quadratic_sub
#print axioms Cascade.Certificates.PairSearch.redrawn_offset_keeps_worse_point
#print axioms Cascade.Certificates.PairSearch.redrawn_offset_can_cycle
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.bridgeF1_bounds
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.bridgeF2_bounds
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.bridge_pointwise_identity
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.logF1_strictMono
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.logF2_strictAnti
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.bridgeScore_strictAnti
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.bridgeScore_shift_invariant
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.popoviciu_var_bound
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.cross_fit_var_eq
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.cross_fit_var_le_avg
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.two_component_mixture_valid
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.markov_pow_invariant
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.imh_thinned_autocorr_le
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.imh_thinned_iat_le
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.imh_thinned_iat_le_two
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.imh_thinned_iat_le_five_fourths


/-! ## Fused orthogonal-basis pullback & Cholesky-Gram equivalence (`FusedBasisPullback`) -/

#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_forward_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_affine_forward_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_vjp_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_vjp_dot_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_hasFDerivAt
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_gram_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_gram_det_eq
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_orthonormal
#print axioms Cascade.Transforms.FusedBasisPullback.fusedBasis_orthonormal_det
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_gram_isUnit
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_gram_inv_eq
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_orthonormal
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_reconstruct
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_range_eq
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_projector_eq
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_projector_symm
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_projector_idempotent
#print axioms Cascade.Transforms.FusedBasisPullback.cholGram_equiv_qr_projector
#print axioms Cascade.Transforms.FusedBasisPullback.sqrt_p_eq_inv_sqrt_p_inv
#print axioms Cascade.Transforms.FusedBasisPullback.inv_p_eq_inv_sqrt_p_sq
#print axioms Cascade.Transforms.FusedBasisPullback.exp_s_over_p_eq_mul

/-! ## Diagonal Chart Equivalence, Zero-Weight Pruning & RQMC Replicate Invariance (`DiagonalChartAndRqmc`) -/

#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_det_pos
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_inv_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_log_det_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_forward_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_transpose_mulVec_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_inv_transpose_mulVec_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_whitened_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_quadForm_eq
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_chart_equivalence
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.diagonal_cholesky_sqrt
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.responsibility_nonneg
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.score_sub_prunedScore
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.responsibility_pruning_norm_bound
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.responsibility_pruning_exact_of_zero
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.exp_sub_logSumExp_eq_responsibility
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.responsibility_pruning_log_threshold_bound
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.pooledMean_perm_invariant
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.sampleVar_perm_invariant
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.pooledLogEvidence_perm_invariant
#print axioms Cascade.Bridges.DiagonalChartAndRqmc.relVar_perm_invariant

/-! ## CPU SoA Parallel Schedule Invariance & Waste-Free Carry-Over (`SoaParallelInvariance`) -/

#print axioms Cascade.Kernels.SoaParallelInvariance.soaIndex_mod
#print axioms Cascade.Kernels.SoaParallelInvariance.soaIndex_div
#print axioms Cascade.Kernels.SoaParallelInvariance.soaIndex_injective
#print axioms Cascade.Kernels.SoaParallelInvariance.soaIndex_disjoint_chains
#print axioms Cascade.Kernels.SoaParallelInvariance.soaIndex_lt_backing
#print axioms Cascade.Kernels.SoaParallelInvariance.writeLane_self
#print axioms Cascade.Kernels.SoaParallelInvariance.writeLane_other_chain
#print axioms Cascade.Kernels.SoaParallelInvariance.writeLane_comm
#print axioms Cascade.Kernels.SoaParallelInvariance.chainStep_comm
#print axioms Cascade.Kernels.SoaParallelInvariance.runSchedule_perm_eq
#print axioms Cascade.Kernels.SoaParallelInvariance.parallel_perm_schedule_eq_sequential
#print axioms Cascade.Kernels.SoaParallelInvariance.chunked_parallel_eq_sequential
#print axioms Cascade.Kernels.SoaParallelInvariance.coord_outer_eq_chain_outer
#print axioms Cascade.Kernels.SoaParallelInvariance.multi_step_schedule_invariant
#print axioms Cascade.Kernels.SoaParallelInvariance.lockstep_batch_eval_calls
#print axioms Cascade.Kernels.SoaParallelInvariance.hmcTransition_preserves_cache
#print axioms Cascade.Kernels.SoaParallelInvariance.wasteFree_carryOver_eq_naive
#print axioms Cascade.Kernels.SoaParallelInvariance.wasteFree_carryOver_eval_savings

/-! ## PDMP Column Factorization, Incremental Updates, Lazy BPS Sync & Stuck-Clock Invariance (`PdmpColumnFactorization`) -/

#print axioms Cascade.Kernels.PdmpColumnFactorization.trace_scatter_cholesky_eq_col_sum
#print axioms Cascade.Kernels.PdmpColumnFactorization.trace_scatter_cholesky_lowerTri
#print axioms Cascade.Kernels.PdmpColumnFactorization.cholesky_logDet_eq_two_sum_diag
#print axioms Cascade.Kernels.PdmpColumnFactorization.cholesky_potential_col_decomp
#print axioms Cascade.Kernels.PdmpColumnFactorization.colPotential_hasDerivAt
#print axioms Cascade.Kernels.PdmpColumnFactorization.cholesky_partial_deriv_exact
#print axioms Cascade.Kernels.PdmpColumnFactorization.cholesky_partial_deriv_col_independent
#print axioms Cascade.Kernels.PdmpColumnFactorization.affine_trajectory_mulVec
#print axioms Cascade.Kernels.PdmpColumnFactorization.affine_trajectory_mulVec_entry
#print axioms Cascade.Kernels.PdmpColumnFactorization.coord_vel_update_mulVec
#print axioms Cascade.Kernels.PdmpColumnFactorization.affine_rate_from_cached_mulVec
#print axioms Cascade.Kernels.PdmpColumnFactorization.lazy_bps_pos_sync_identity
#print axioms Cascade.Kernels.PdmpColumnFactorization.lazy_bps_first_moment_split
#print axioms Cascade.Kernels.PdmpColumnFactorization.lazy_bps_second_moment_split
#print axioms Cascade.Kernels.PdmpColumnFactorization.lazy_bps_single_coord_event_equiv
#print axioms Cascade.Kernels.PdmpColumnFactorization.bps_diag_quad_ray_bound_update
#print axioms Cascade.Kernels.PdmpColumnFactorization.exp_survival_memoryless
#print axioms Cascade.Kernels.PdmpColumnFactorization.constant_sticky_clock_independent_of_neighbors
#print axioms Cascade.Kernels.PdmpColumnFactorization.state_dependent_sticky_clock_not_invariant

/-! ## `numenomics-ir` discrete forward-backward, elementwise 2-jet locality & ODE decoupling (`IrDiscreteAndJetIdentities`) -/

#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainMarginal_eq_alpha_mul_beta
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainPartition_eq_sum_alpha_mul_beta
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainPartition_invariant
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainNormalizedMarginal_eq
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainNormalizedMarginal_sum_one
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.chainPartition_pos
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.elemMap_ray_off_diag
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.elemMap_ray_diag
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.elemLogJac_ray_jet
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.coupled_ode_projects_to_state
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.coupled_ode_state_eq_decoupled
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.rk_step_state_decoupled

/-! ## Logistic Hessian Control Variate & Godambe/Lyddon Trace Identities (`LogisticHessianCv`) -/

#print axioms Cascade.Kernels.LogisticHessianCv.sigmoid_pos
#print axioms Cascade.Kernels.LogisticHessianCv.sigmoid_lt_one
#print axioms Cascade.Kernels.LogisticHessianCv.hasDerivAt_sigmoid
#print axioms Cascade.Kernels.LogisticHessianCv.hasDerivAt_sigmoid_deriv
#print axioms Cascade.Kernels.LogisticHessianCv.logistic_cubic_sq_bound
#print axioms Cascade.Kernels.LogisticHessianCv.logistic_cubic_abs_le
#print axioms Cascade.Kernels.LogisticHessianCv.abs_sigmoid_second_deriv_le
#print axioms Cascade.Kernels.LogisticHessianCv.sigmoid_taylor2_remainder_le
#print axioms Cascade.Kernels.LogisticHessianCv.sigmoid_taylor2_remainder_linear_le
#print axioms Cascade.Kernels.LogisticHessianCv.importance_sample_unbiased
#print axioms Cascade.Kernels.LogisticHessianCv.hessian_cv_one_row_unbiased
#print axioms Cascade.Kernels.LogisticHessianCv.hessian_cv_envelope_dominates
#print axioms Cascade.Kernels.LogisticHessianCv.cholesky_inv_right
#print axioms Cascade.Kernels.LogisticHessianCv.cholesky_inv_left
#print axioms Cascade.Kernels.LogisticHessianCv.trace_transpose_mul_self
#print axioms Cascade.Kernels.LogisticHessianCv.godambe_trace_factorization
#print axioms Cascade.Kernels.LogisticHessianCv.lyddon_trace_factorization

/-! ## CROWN-OS* Sweep-Line Balanced BSP & Blockwise CertifiedCore Invariance (`CrownOsSweepLineBsp`) -/

#print axioms Cascade.Certificates.CrownOsSweepLineBsp.sweep_active_eq_straddling_card
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.sweep_active_eq_zero_iff_guillotine
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.sweep_closed_open_partition_card
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.guillotine_partition_disjoint
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.guillotine_cross_disjoint
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.leaf_duplicate_implies_overlap
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.clamped_cut_overlap_iff
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.clamped_cut_cover_iff
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.clamped_cut_exact_partition_iff
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.guillotine_exact_partition_iff
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.blockwise_prod_perm_invariant
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.blockwise_log_sum_perm_invariant
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.blockwise_log_prod_eq_sum_log
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.blockwise_tv_survival_perm_invariant
#print axioms Cascade.Certificates.CrownOsSweepLineBsp.blockwise_ordered_collection_invariant

/-! ## Win #20 (`10WH`): BLAS-3 algebraic identities (`AlgoBlas3Identities`) -/

#print axioms Cascade.Transforms.AlgoBlas3Identities.frobInner_eq_trace_transpose_mul
#print axioms Cascade.Transforms.AlgoBlas3Identities.frobSq_eq_trace_transpose_mul
#print axioms Cascade.Transforms.AlgoBlas3Identities.gram_quadForm_eq_sum_sq
#print axioms Cascade.Transforms.AlgoBlas3Identities.genbayes_cyclic_trace
#print axioms Cascade.Transforms.AlgoBlas3Identities.genbayes_weighted_gram
#print axioms Cascade.Transforms.AlgoBlas3Identities.genbayes_mbar_fixed_point
#print axioms Cascade.Transforms.AlgoBlas3Identities.genbayes_mbar_hessian_symm
#print axioms Cascade.Transforms.AlgoBlas3Identities.inla_schur_cholesky
#print axioms Cascade.Transforms.AlgoBlas3Identities.inla_batched_trsm_col
#print axioms Cascade.Transforms.AlgoBlas3Identities.spectral_reconstruction
#print axioms Cascade.Transforms.AlgoBlas3Identities.fep_residual_gram
#print axioms Cascade.Transforms.AlgoBlas3Identities.cascade_opt_trace_frob_duality
#print axioms Cascade.Transforms.AlgoBlas3Identities.cascade_opt_rank_mu_update

/-! ## Win #29: Flat scalar ODE RHS, row-wise LogSumExp shift invariance, & BLAS-3 IMQ-KSD (`OdeScalarAndImqKsd`) -/

#print axioms Cascade.Transforms.OdeScalarAndImqKsd.dot_comm
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.sqDist_nonneg
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.sqDist_self
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.sqDist_symm
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.sqDist_eq_gram
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.scoreDiff_dot_stateDiff_eq_gram
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.imqKsdKernelGram_eq_imqKsdKernel
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.imqKsdKernel_symm
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.imqKsd_quadForm_eq
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.rowMax_ge
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.shiftedRowLse_eq_rowLse
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.shiftedRowLse_rowMax_eq
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.exp_shifted_mem_Ioc
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.exp_sub_rowMax_mem_Ioc
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.rowSoftmax_shift_invariant
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.rowSoftmax_sum_one
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.execFlat_flattenBatch_eq
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.execFlat_program_eq
#print axioms Cascade.Transforms.OdeScalarAndImqKsd.ode_coupled_rhs_outputs_eq

/-! ## IR Quadrature, IEEE-754 ULP Enclosure, and Structural Cell-Aggregation (`IrQuadratureAndIntervalIdentities`) -/

#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.single_panel_terminates
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.single_panel_sum_eq_val
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.single_panel_sorted_sum_eq_val
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.const_shift_cancel
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.exp_const_shift_cancel
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.quadrature_const_shift_invariant
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.wiener_log_drift_hoist_eq
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.stepUpN_eq_iterate
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.stepDownN_eq_iterate
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.stepUpN_mono
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.stepDownN_mono
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.toRank_fromRankUp
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.toRank_fromRankDown
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.nextUpN_eq_iterate
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.nextDownN_eq_iterate
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.toRank_nextUpN
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.toRank_nextDownN
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.ulp_interval_enclosure
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.same_key_iff_same_rendered
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.groupOf_render_eq_groupOf_key
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.groupList_render_eq_groupList_key
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.partition_image_eq
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.aggregated_cell_sum_eq
#print axioms Cascade.Transforms.IrQuadratureAndIntervalIdentities.total_sum_eq_sum_over_cells

/-! ## Algorithmic identities for `levy_curl`, `crown_os`, and `stein_sos` (`AlgoCurlCrownSteinIdentities`) -/

#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_diag
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_skew
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_transpose
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_trace_zero
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_quadForm_zero
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.J_checker_mulVec_prefix_suffix
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.scanRange_of_ge
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.scanRange_add
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.foldBatch_map_range_eq_scanRange
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.runBatches_eq_scanRange
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.batched_rejection_prefix_exact
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.tilted_inv_cdf_precomp_eq
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.tilted_inv_cdf_pos_precomp_eq
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.tilted_inv_cdf_branches_agree
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.woodbury_admm_right_inv
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.woodbury_admm_solve
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.psd_proj_factor_eq
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.psd_proj_factor_symm
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.psd_proj_quadForm_eq_sq_norm
#print axioms Cascade.Transforms.AlgoCurlCrownSteinIdentities.psd_proj_quadForm_nonneg

/-! ## Fast SBI acceleration identities (`CascadeSbiFastIdentities`) -/

#print axioms Cascade.Transforms.CascadeSbiFastIdentities.matmul_forward_duality
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.matmul_forward_duality_symm
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.matmul_backward_dx_duality
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.matmul_backward_dw_duality
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.batched_rot_row_eq
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.rqs_softmax_pullback_dot
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.rqs_softmax_pullback_sum_zero
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.rqs_active_bin_locality
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.sigmoid_pos
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.sigmoid_lt_one
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.hasDerivAt_sigmoid
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.hasDerivAt_silu
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.deriv_silu
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.mdn_affine_precision_fusion
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.mdn_affine_precision_fusion_batch

/-! ## `CondGaussianTransport` `C^2` flat-top saturation map (`CondGaussianFlatTop`) -/

#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_eq_id_of_abs_le
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_zero
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_neg
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopDeriv_neg
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopDeriv2_neg
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_at_junctions
#print axioms Cascade.Transforms.CondGaussianFlatTop.abs_flatTop_lt
#print axioms Cascade.Transforms.CondGaussianFlatTop.abs_two_k_flatTop_lt
#print axioms Cascade.Transforms.CondGaussianFlatTop.exp_neg_two_k_flatTop_bounds
#print axioms Cascade.Transforms.CondGaussianFlatTop.hasDerivAt_posWing
#print axioms Cascade.Transforms.CondGaussianFlatTop.hasDerivAt_posWingDeriv
#print axioms Cascade.Transforms.CondGaussianFlatTop.hasDerivAt_flatTop
#print axioms Cascade.Transforms.CondGaussianFlatTop.hasDerivAt_flatTopDeriv
#print axioms Cascade.Transforms.CondGaussianFlatTop.continuous_flatTopDeriv2
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopDeriv_mem_Ioc
#print axioms Cascade.Transforms.CondGaussianFlatTop.strictMono_flatTop
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_injective
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_lipschitz
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopInv_flatTop
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_flatTopInv
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_distortion_zero_on_core
#print axioms Cascade.Transforms.CondGaussianFlatTop.tanh_lt_self_of_pos
#print axioms Cascade.Transforms.CondGaussianFlatTop.bareTanh_strictly_distorts_pos
#print axioms Cascade.Transforms.CondGaussianFlatTop.hasDerivAt_logPrecision_flatTop
#print axioms Cascade.Transforms.CondGaussianFlatTop.logPrecision_flatTop_on_core


/-! ## Chunked-lease budget safety, zero-solve affine densities & extended-horizon upper bounds (`BudgetLeaseAndPathfinder`) -/

#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.init_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.total_spent_le_cap
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.adaptiveChunk_take_bounds
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.reserve_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.consume_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.consume_one_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.returnToLease_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.refund_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.all_refunded_reserved_eq_spent
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.step_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.trace_valid
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.LeaseState.trace_total_spent_le_cap
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.affine_whiten_cancel
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.affine_whiten_norm_sq
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.gaussian_log_prob_zero_solve
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.scaled_affine_whiten_cancel
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.scaled_affine_whiten_norm_sq
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.studentT_log_density_zero_solve
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.compact_lbfgs_factor_mul_transpose
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.cappedUpper_antitone
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.cappedUpper_finite_of_witness
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.cappedUpper_ge_true
#print axioms Cascade.Bridges.BudgetLeaseAndPathfinder.cappedUpper_markov_sound



/-! ## Stage-0 exact `GaussianMarginal` pre-hoisted fast paths (`Stage0GaussianFastPaths`) -/

#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_conjugate_diag
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_precision_eq
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_det
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_log_det
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_inv
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_quad_form
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_deriv_tau_y
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_scaled_deriv_tau_y
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_deriv_tau_w
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.spectral_backsample_moments
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.arrowhead_det
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.arrowhead_inv
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.arrowhead_quad_form
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.arrowhead_backsample_moments
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.multigroup_trace_identity
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.multigroup_diag_trace_identity
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.multigroup_general_trace_identity
#print axioms Cascade.Transforms.Stage0GaussianFastPaths.multigroup_quad_deriv_tau_y


/-! ## Takahashi selected inverse, support-restricted trace, and Woodbury diagonal (`TakahashiSelectedInverse`) -/

#print axioms Cascade.Transforms.TakahashiSelectedInverse.lowerTriangular_inv_zero_above
#print axioms Cascade.Transforms.TakahashiSelectedInverse.lowerTriangular_inv_diag
#print axioms Cascade.Transforms.TakahashiSelectedInverse.cholesky_inv_symm_and_lt_mul
#print axioms Cascade.Transforms.TakahashiSelectedInverse.takahashi_row_equation
#print axioms Cascade.Transforms.TakahashiSelectedInverse.takahashi_offdiag
#print axioms Cascade.Transforms.TakahashiSelectedInverse.takahashi_offdiag_sparse_symm
#print axioms Cascade.Transforms.TakahashiSelectedInverse.takahashi_diag_sparse_symm
#print axioms Cascade.Transforms.TakahashiSelectedInverse.perm_congruence_det_and_inv
#print axioms Cascade.Transforms.TakahashiSelectedInverse.trace_mul_eq_sum_support
#print axioms Cascade.Transforms.TakahashiSelectedInverse.trace_mul_symm_lower_triangle
#print axioms Cascade.Transforms.TakahashiSelectedInverse.hasDerivAt_det_eq_trace_adjugate
#print axioms Cascade.Transforms.TakahashiSelectedInverse.neg_half_logDet_hasDerivAt_support
#print axioms Cascade.Transforms.TakahashiSelectedInverse.woodbury_inv_eq_lt_inv_mul_l_inv
#print axioms Cascade.Transforms.TakahashiSelectedInverse.woodbury_diag_inv_eq_col_norm_sq
#print axioms Cascade.Transforms.TakahashiSelectedInverse.woodbury_quadform_inv_eq_norm_sq
#print axioms Cascade.Transforms.TakahashiSelectedInverse.woodbury_trace_diag_eq_sum_col_norm_sq


/-! ## Two-sample Mann–Whitney level screening algebraic & refinement invariants (`TwoSampleLevel`) -/

#print axioms Cascade.Certificates.TwoSampleLevel.mwKernel_nonneg
#print axioms Cascade.Certificates.TwoSampleLevel.mwKernel_le_one
#print axioms Cascade.Certificates.TwoSampleLevel.mwKernel_antisymm
#print axioms Cascade.Certificates.TwoSampleLevel.mwKernel_abs_sub_le_one
#print axioms Cascade.Certificates.TwoSampleLevel.mwStat_range
#print axioms Cascade.Certificates.TwoSampleLevel.mwStat_antisymm
#print axioms Cascade.Certificates.TwoSampleLevel.mwStat_abs_sub_half_symm
#print axioms Cascade.Certificates.TwoSampleLevel.mwStat_bounded_diff_left
#print axioms Cascade.Certificates.TwoSampleLevel.mwStat_bounded_diff_right
#print axioms Cascade.Certificates.TwoSampleLevel.effectiveTwoSample_symm
#print axioms Cascade.Certificates.TwoSampleLevel.effectiveTwoSample_le_min
#print axioms Cascade.Certificates.TwoSampleLevel.sum_sq_bounded_diffs
#print axioms Cascade.Certificates.TwoSampleLevel.mcdiarmid_exponent_eq
#print axioms Cascade.Certificates.TwoSampleLevel.singletonCount_le_of_barrier_guarded

-- Partial trials, frozen reflections and dependent basin samples
#print axioms Cascade.LabelledMH.Plan.move_nonneg
#print axioms Cascade.LabelledMH.Plan.stay_nonneg
#print axioms Cascade.LabelledMH.Plan.step_one
#print axioms Cascade.LabelledMH.Plan.move_meas
#print axioms Cascade.LabelledMH.Plan.step_meas
#print axioms Cascade.LabelledMH.Plan.flux
#print axioms Cascade.LabelledMH.Plan.edge_balance
#print axioms Cascade.LabelledMH.Plan.expand
#print axioms Cascade.LabelledMH.Plan.detailed_balance
#print axioms Cascade.LabelledMH.Plan.invariant
#print axioms Cascade.PartialWalnuts.mass_nonneg
#print axioms Cascade.PartialWalnuts.mass_split
#print axioms Cascade.PartialWalnuts.failure_cut
#print axioms Cascade.PartialWalnuts.asymmetric_skip_witness
#print axioms Cascade.PartialWalnuts.endpoint_involutive
#print axioms Cascade.PartialWalnuts.failure_le_stay
#print axioms Cascade.PartialWalnuts.reject_either
#print axioms Cascade.PartialWalnuts.detailed_balance
#print axioms Cascade.PartialWalnuts.invariant
#print axioms Cascade.PartialWalnuts.edge_ratio
#print axioms Cascade.PartialWalnuts.path_pos_iff
#print axioms Cascade.PartialWalnuts.path_failure
#print axioms Cascade.PartialWalnuts.reroot
#print axioms Cascade.PartialWalnuts.merge_balance
#print axioms Cascade.PartialWalnuts.cross_balance
#print axioms Cascade.PartialWalnuts.doubling_balance
#print axioms Cascade.PartialWalnuts.tree_balance
#print axioms Cascade.PartialWalnuts.Trees.supported_tree
#print axioms Cascade.PartialWalnuts.Trees.draw_balance
#print axioms Cascade.PartialWalnuts.Trees.draw_nonneg
#print axioms Cascade.PartialWalnuts.Trees.draw_sum
#print axioms Cascade.PartialWalnuts.Trees.move_eq_proposal
#print axioms Cascade.PartialWalnuts.Trees.integral_step
#print axioms Cascade.PartialWalnuts.Trees.detailed_balance
#print axioms Cascade.PartialWalnuts.Trees.step_one
#print axioms Cascade.PartialWalnuts.Trees.invariant
#print axioms Cascade.FrozenReflection.involutive
#print axioms Cascade.FrozenReflection.unit_jacobian
#print axioms Cascade.FrozenReflection.preserves_volume
#print axioms Cascade.FrozenReflection.acceptance
#print axioms Cascade.FrozenReflection.detailed_balance
#print axioms Cascade.FrozenReflection.invariant
#print axioms Cascade.FrozenReflection.Charts.remaining_pos
#print axioms Cascade.FrozenReflection.Charts.proposal_sum
#print axioms Cascade.FrozenReflection.Charts.cold_marginal
#print axioms Cascade.FrozenReflection.Charts.jump_acceptance
#print axioms Cascade.FrozenReflection.Charts.tempered_balance
#print axioms Cascade.FrozenReflection.Charts.tempered_invariant
#print axioms Cascade.FrozenReflection.compose_invariant
#print axioms Cascade.FrozenReflection.mixture_invariant
#print axioms Cascade.FrozenReflection.Charts.bridged_step_none
#print axioms Cascade.FrozenReflection.Charts.bridged_step_some
#print axioms Cascade.FrozenReflection.Charts.bridged_cold_marginal
#print axioms Cascade.FrozenReflection.Charts.bridged_invariant
#print axioms Cascade.FrozenReflection.Charts.bridged_mixture_invariant
#print axioms Cascade.Transforms.BasinEvidence.chainBet_one_le
#print axioms Cascade.Transforms.BasinEvidence.upperBet_one_valid
#print axioms Cascade.Transforms.BasinEvidence.upperTest_one_reject
#print axioms Cascade.Transforms.BasinEvidence.upperBet_one_duplicated_valid
#print axioms Cascade.Transforms.BasinEvidence.upperBet_two_duplicated_fails
#print axioms Cascade.Transforms.BasinEvidence.givenFit_eValue
#print axioms Cascade.Transforms.BasinEvidence.pilotFrozen_from_prod_evalue
#print axioms Cascade.Transforms.BasinEvidence.splitChainCrossFit_from_prod_evalue
#print axioms Cascade.Transforms.BasinEvidence.crossfit_reference_bias_counterexample
#print axioms Cascade.Transforms.BasinEvidence.frozen_reference_valid
#print axioms Cascade.Transforms.BasinEvidence.EValue.prod_indep
#print axioms Cascade.Transforms.BasinEvidence.upperBet_indep_chains_product_evalue
#print axioms Cascade.Transforms.BasinEvidence.upperTest_indep_chains_product_evalue
#print axioms Cascade.Transforms.BasinEvidence.prod_upperTest_indep_chains_evalue
#print axioms Cascade.Transforms.BasinEvidence.upperBetIndepChains_measurable
#print axioms Cascade.Transforms.BasinEvidence.upperBetIndepChains_nonneg
#print axioms Cascade.Transforms.BasinEvidence.upperBetIndepChains_mono
#print axioms Cascade.Transforms.BasinEvidence.chainsIndep_of_raw_iIndepFun
#print axioms Cascade.Transforms.BasinEvidence.indepChains_upperBet_bias_budget
#print axioms Cascade.Transforms.BasinEvidence.chain_product_upperBet_valid
#print axioms Cascade.Transforms.BasinEvidence.indepChains_upperBet_biased_evalue
#print axioms Cascade.Transforms.BasinEvidence.unmix_one_valid
#print axioms Cascade.Transforms.BasinEvidence.indepChains_unmixed_fails
#print axioms Cascade.Transforms.BasinEvidence.EValue.reject_ennreal
#print axioms Cascade.Transforms.BasinEvidence.wrong_drop_of_evalues
#print axioms Cascade.Transforms.BasinEvidence.wrong_drop_of_evalues_ennreal
#print axioms Cascade.Transforms.BasinEvidence.lowerTest_eValue
#print axioms Cascade.Transforms.BasinEvidence.dependent_upperBet_reject_ennreal
#print axioms Cascade.Transforms.BasinEvidence.dependent_wrong_drop_measure_le
#print axioms Cascade.Transforms.BasinEvidence.dependent_wrong_drop_measure_ennreal_le
#print axioms Cascade.Transforms.BasinEvidence.dependent_multi_chain_wrong_drop_measure_le
#print axioms Cascade.Transforms.BasinEvidence.dependent_multi_chain_wrong_drop_measure_ennreal_le
#print axioms Cascade.Transforms.BasinEvidence.dependent_prod_chains_wrong_drop_measure_le
#print axioms Cascade.Transforms.BasinEvidence.pilotFrozen_indepChains_wrong_drop_measure_le

/-! ## Statistical Fisher metric promotion, generalized-eigenvalue spectral damping & capped warmup guard (`FisherDamping`) -/

#print axioms Cascade.Metrics.FisherDamping.outerProduct_quadForm
#print axioms Cascade.Metrics.FisherDamping.empiricalFisherSum_quadForm
#print axioms Cascade.Metrics.FisherDamping.empiricalFisher_quadForm
#print axioms Cascade.Metrics.FisherDamping.empiricalFisherSum_isHermitian
#print axioms Cascade.Metrics.FisherDamping.empiricalFisherSum_posSemidef
#print axioms Cascade.Metrics.FisherDamping.empiricalFisher_isHermitian
#print axioms Cascade.Metrics.FisherDamping.empiricalFisher_posSemidef
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_isHermitian
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_quad_eq
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_quad_lower
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_posDef
#print axioms Cascade.Metrics.FisherDamping.shrunkEmpiricalFisher_posDef
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_trace
#print axioms Cascade.Metrics.FisherDamping.shrunkFisher_trace_preserved
#print axioms Cascade.Metrics.FisherDamping.clampEigen_bounds
#print axioms Cascade.Metrics.FisherDamping.clampEigen_pos
#print axioms Cascade.Metrics.FisherDamping.clampEigen_mono
#print axioms Cascade.Metrics.FisherDamping.clampEigen_eq_rpow
#print axioms Cascade.Metrics.FisherDamping.clampEigen_one
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_isHermitian
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_posDef
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_quad_bounds
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_inv_eq
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_inv_posDef
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_inv_quad_bounds
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_condition_cap
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_det_eq
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_det_pos
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_logDet_eq
#print axioms Cascade.Metrics.FisherDamping.dampedMatrix_logDet_bounds
#print axioms Cascade.Metrics.FisherDamping.baseMetric_posDef
#print axioms Cascade.Metrics.FisherDamping.whitenedFisher_isHermitian
#print axioms Cascade.Metrics.FisherDamping.whitenedFisher_posSemidef
#print axioms Cascade.Metrics.FisherDamping.whitenedFisher_posDef
#print axioms Cascade.Metrics.FisherDamping.whitenedFisher_generalized_eigenvalue
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_isHermitian
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_posDef
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_quad_sandwich
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_inv_quad_sandwich
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_det_eq
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_logDet_eq
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_logDet_bounds
#print axioms Cascade.Metrics.FisherDamping.generalizedDampedMetric_base_fixedPoint
#print axioms Cascade.Metrics.FisherDamping.disagreesRat_eq_true_iff
#print axioms Cascade.Metrics.FisherDamping.defaultDisagreesRat_eq_true_iff
#print axioms Cascade.Metrics.FisherDamping.warmup_total_eq_base_add_extra
#print axioms Cascade.Metrics.FisherDamping.warmup_extra_le_max
#print axioms Cascade.Metrics.FisherDamping.warmup_terminates_bounded
#print axioms Cascade.Metrics.FisherDamping.warmup_adversarial_hits_cap
#print axioms Cascade.Metrics.FisherDamping.warmup_no_overhead_when_clean
#print axioms Cascade.Metrics.FisherDamping.warmup_no_overhead_when_clean_real
#print axioms Cascade.Metrics.FisherDamping.warmup_stops_clean_or_at_cap
#print axioms Cascade.Metrics.FisherDamping.kernelPow_invariant
#print axioms Cascade.Metrics.FisherDamping.frozen_metric_sampling_invariant
#print axioms Cascade.Metrics.FisherDamping.frozen_metric_sampling_bind_invariant
#print axioms Cascade.Metrics.FisherDamping.end_to_end_fisher_damped_warmup_invariant
#print axioms Cascade.Metrics.FisherDamping.witness_2x2_empiricalFisher_singular_and_psd
#print axioms Cascade.Metrics.FisherDamping.witness_2x2_shrunk_and_generalizedDamped_nonvacuous
#print axioms Cascade.Metrics.FisherDamping.witness_warmup_clean_and_adversarial

/-! ## GuardedRoot -/

#print axioms Cascade.Transforms.GuardedRoot.connected_icar_posDef
#print axioms Cascade.Transforms.GuardedRoot.connected_softSum_posDef
#print axioms Cascade.Transforms.GuardedRoot.grounded_icar_posDef
#print axioms Cascade.Transforms.GuardedRoot.alpha_spec
#print axioms Cascade.Transforms.GuardedRoot.rankOne_core_inv
#print axioms Cascade.Transforms.GuardedRoot.softSum_rankOne_root

/-! ## GuardedTransport -/

#print axioms Cascade.Transforms.GuardedTransport.precisionRoot_forward
#print axioms Cascade.Transforms.GuardedTransport.scaledRoot_pushforward
#print axioms Cascade.Transforms.GuardedTransport.conditional_pushforward
#print axioms Cascade.Transforms.GuardedTransport.guardedSemi_pushforward
#print axioms Cascade.Transforms.GuardedTransport.map_guardedSemi_joint

/-! ## PriorWarps -/

#print axioms Cascade.Transforms.PriorWarps.halfCauchy_tangent_pushforward_uniform
#print axioms Cascade.Transforms.PriorWarps.normalCDF_spec
#print axioms Cascade.Transforms.PriorWarps.betaHalfWarp_jacobian
#print axioms Cascade.Transforms.PriorWarps.betaHalfWarp_logJacobian
#print axioms Cascade.Transforms.PriorWarps.betaHalfWarp_pushforward

/-! ## SqueezeRejection -/

#print axioms Cascade.Transforms.SqueezeRejection.squeeze_mass
#print axioms Cascade.Transforms.SqueezeRejection.trial_mass
#print axioms Cascade.Transforms.SqueezeRejection.evidence_bounds
#print axioms Cascade.Transforms.SqueezeRejection.piecewise_squeeze_rejection_exact

/-! ## CollapsedCore -/

#print axioms Cascade.Transforms.CollapsedCore.residual_min
#print axioms Cascade.Transforms.CollapsedCore.hierarchical_ell_monotone_split
#print axioms Cascade.Transforms.CollapsedCore.rising_limit
#print axioms Cascade.Transforms.CollapsedCore.finite_bin_bounds
#print axioms Cascade.Transforms.CollapsedCore.terminal_bin_bounds
#print axioms Cascade.Transforms.CollapsedCore.hierarchical_squeeze_exact

/-! ## CollapsedCoreEvidence -/

#print axioms Cascade.Transforms.CollapsedCoreEvidence.normalPDF_eq_gaussianPDFReal
#print axioms Cascade.Transforms.CollapsedCoreEvidence.normalPDF_pos
#print axioms Cascade.Transforms.CollapsedCoreEvidence.normalPDF_nonneg
#print axioms Cascade.Transforms.CollapsedCoreEvidence.normalPDF_eq_exp
#print axioms Cascade.Transforms.CollapsedCoreEvidence.normalPDF_prior_precision
#print axioms Cascade.Transforms.CollapsedCoreEvidence.integral_normalPDF_eq_one
#print axioms Cascade.Transforms.CollapsedCoreEvidence.integrable_normalPDF
#print axioms Cascade.Transforms.CollapsedCoreEvidence.loss_complete_square
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_mu_integrand_factorization
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_mu_marginal_integral
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_mu_marginal_integral_explicit
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_mu_marginal_lintegral
#print axioms Cascade.Transforms.CollapsedCoreEvidence.centered_school_marginal_integral
#print axioms Cascade.Transforms.CollapsedCoreEvidence.nonCentered_school_marginal_integral
#print axioms Cascade.Transforms.CollapsedCoreEvidence.centered_eq_nonCentered_plate_marginal
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_full_evidence_lintegral_eq
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_full_evidence_real_eq
#print axioms Cascade.Transforms.CollapsedCoreEvidence.centered_eq_nonCentered_logZ
#print axioms Cascade.Transforms.CollapsedCoreEvidence.hierarchical_full_evidence_eq_targetMass
#print axioms Cascade.Transforms.CollapsedCoreEvidence.enclosure_sound
#print axioms Cascade.Transforms.CollapsedCoreEvidence.collapsedCore_enclosure_sound
#print axioms Cascade.Transforms.CollapsedCoreEvidence.enclosure_width_bound
#print axioms Cascade.Transforms.CollapsedCoreEvidence.enclosure_refinement_monotone
#print axioms Cascade.Transforms.CollapsedCoreEvidence.collapsedCore_split_bounds_tighten
#print axioms Cascade.Transforms.CollapsedCoreEvidence.witness_two_school_enclosure

/-! ## DynamicBlock -/

#print axioms Cascade.Transforms.DynamicBlock.scaledDesign_precision
#print axioms Cascade.Transforms.DynamicBlock.groupedDesign_precision
#print axioms Cascade.Transforms.DynamicBlock.dynamicBlock_logMarginal_deriv

/-! ## MamsRapidityGuard -/

#print axioms Cascade.Kernels.MamsRapidityGuard.rapidityGuardOkRat_eq_true_iff
#print axioms Cascade.Kernels.MamsRapidityGuard.rapidityGuardOk_rev_iff
#print axioms Cascade.Kernels.MamsRapidityGuard.rapidityGuardOk_swap_iff
#print axioms Cascade.Kernels.MamsRapidityGuard.rapidityGuardOkRat_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.oneSidedRapidityGuard_not_rev_symm
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsKickStartRapidity_neg
#print axioms Cascade.Kernels.MamsRapidityGuard.vecDot_mamsUnitForce_mamsKick
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsKickStartRapidity_after_kick
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsKick_rapidity_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.mams_rapidity_guard_involution
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_proposal_involutive
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_mh_detailed_balance
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_mh_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_mams_proposal_involutive
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_mams_mh_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.guarded_mams_mn2_mh_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsKickStartRapidity_pole
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsKick_rapidityGuardOk_rev_all
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsRustKickGuard_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsMn2StepGuard_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsMn2TrajGuard_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.mamsRustTrajGuard_rev
#print axioms Cascade.Kernels.MamsRapidityGuard.measurableSet_mamsRustKickGuard
#print axioms Cascade.Kernels.MamsRapidityGuard.measurableSet_mamsMn2TrajGuard
#print axioms Cascade.Kernels.MamsRapidityGuard.implemented_guard_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.laps_warmup_frozen_mams_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.laps_warmup_frozen_mams_bind_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.laps_measurable_warmup_marginal_mams_invariant
#print axioms Cascade.Kernels.MamsRapidityGuard.witness_rapidity_guard_16
#print axioms Cascade.Kernels.MamsRapidityGuard.witness_mams_kick_rapidity_involution_16
#print axioms Cascade.Kernels.MamsRapidityGuard.witness_guarded_involution_and_frozen_mams

/-! ## DekkerFastTwoSumFaithful -/

#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.isRN_to_isFaithful
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_fix
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_lower
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_upper
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_abs_le
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_abs_ge
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_reflect
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_eq_zero_iff
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_grid
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_err_lt_ulp
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_err_lt_of_abs_lt_pow2
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_err_lt_of_abs_le_pow2
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_err_le_two_u
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.abs_fl_le
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.fl_residual_err
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.rn_err_le_half_ulp
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.rn_err_le_of_abs_le_pow2
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.rn_err_le_u
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.ulpGrid_of_abs_ge
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.ulpGrid_zero_right
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quick_gap_of_ulpGrid_faithful
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quickTwoSum_eq_faithful_of_ulpGrid
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quickTwoSum_eq_of_ulpGrid
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quickTwoSum_exact_of_ulpGrid
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.dfUlpContract_of_dfContract
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.lo_eq_zero_of_hi_eq_zero
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.abs_lo_le_u_mul_hi_of_normalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_contract_discharged_no_cancel
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_ulp_contract_discharged
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_isNormalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_error_identity_of_normalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_rn_err_bound
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_contract_fails_on_cancellation
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quickTwoSum_faithful_err
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.twoSum_faithful_err_abs_sum
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.twoSum_faithful_err
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.lo_eq_zero_of_faithfulNormalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.isFaithfulNormalized_of_isNormalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.quickTwoSum_faithfulNormalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_ulp_contract_faithful
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_faithfulNormalized
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_faithful_err
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_faithful_err_f32
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.df_add_faithful_err_f32_lt
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.isFaithful_flAway
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.not_isRN_flAway_24
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.exists_isFaithful
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.witness_quickTwoSum_ulpGrid_cancellation
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.witness_quickTwoSum_ulpGrid_inexact_sum
#print axioms Cascade.Certificates.DekkerFastTwoSumFaithful.witness_df_add_faithful_f32
#print axioms Cascade.Certificates.FloatLibLogAddExp.unitRoundoffAt_binary64
#print axioms Cascade.Certificates.FloatLibLogAddExp.underflowErrorAt_binary64
#print axioms Cascade.Certificates.FloatLibLogAddExp.two_mul_underflowErrorAt_binary64
#print axioms Cascade.Certificates.FloatLibLogAddExp.posMaxFinite_binary64_ge
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExp_b64_mixedError
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExp_b64_abs_error
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExp_b64_finite_of_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExpDecomposed_mixedError
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExpDecomposed_finite_and_error
#print axioms Cascade.Certificates.FloatLibLogAddExp.correctlyRounded_exp_contract
#print axioms Cascade.Certificates.FloatLibLogAddExp.correctlyRounded_logp1_contract
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExpDecomposed_correctlyRounded_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.logAddExpDecomposed_oneUlp_libm_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.logSumExpExact_snoc
#print axioms Cascade.Certificates.FloatLibLogAddExp.abs_logSumExpExact_le
#print axioms Cascade.Certificates.FloatLibLogAddExp.logSumExpFold_abs_error
#print axioms Cascade.Certificates.FloatLibLogAddExp.logSumExpFold_mixedError_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.logSumExpFold_modelLogAddExp_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.logSumExpFold_decomposed_bound
#print axioms Cascade.Certificates.FloatLibLogAddExp.abs_toReal_add_logZ_const_sub_le
#print axioms Cascade.Certificates.FloatLibLogAddExp.rounded_logZ_enclosure_sound
#print axioms Cascade.Certificates.FloatLibLogAddExp.collapsedCore_rounded_logZ_enclosure_sound
#print axioms Cascade.Certificates.FloatLibLogAddExp.witness_b64_logAddExp
#print axioms Cascade.Certificates.FloatLibLogAddExp.witness_two_school_rounded_logZ_enclosure

/-! ## One-sided bridge `log Z` evidence bounds, tilted Gaussian moments & Gamma ratio shifts (`OneSidedBridgeEvidence`) -/

#print axioms Cascade.Transforms.OneSidedBridgeEvidence.abs_exp_sub_one_sub_le
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.abs_exp_sub_one_sub_le_posPart
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.one_add_le_exp_le_quadratic_posPart
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integrableOn_Ioi_iff_integrable_exp_smul
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_Ioi_eq_integral_exp_smul
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.centered_log_evidence
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.shifted_log_evidence
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.shifted_log_evidence_abs_err
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.one_add_sq_sq_le
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.exists_integral_exp_sub_one_mul_le
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.norm_mul_pow_mul_cexp_le
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.hasDerivAt_integral_mul_pow_mul_cexp
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_mul_pow_mul_cexp_eq
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integrable_exp_neg_mul_sq_norm_add_mul_norm
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_gaussian_mul_cexp
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_gaussian_mul_self_mul_cexp
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_real_gaussian_mul_exp
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.integral_real_gaussian_mul_self_mul_exp
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.log_norm_shift_taylor
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.tendsto_log_norm_gamma
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.log_norm_gamma_shift_bound
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.stirling_norm_gamma_add_bounds
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.real_gamma_shift_bounds
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.studentT_gamma_ratio_bounds
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.witness_rademacher_centered_and_shifted_log_evidence
#print axioms Cascade.Transforms.OneSidedBridgeEvidence.witness_tilted_gaussian_and_studentT_gamma

/-! ## Generalized SPD unitriangular LDL factorization & rank-free Gram orthogonal equivalence (`SpdLdlGram`) -/

#print axioms Cascade.Metrics.SpdLdlGram.congruence_diag_entry
#print axioms Cascade.Metrics.SpdLdlGram.unitLowerTriangular_det
#print axioms Cascade.Metrics.SpdLdlGram.unitLowerTriangular_inv
#print axioms Cascade.Metrics.SpdLdlGram.exists_unitriangular_ldl_congruence
#print axioms Cascade.Metrics.SpdLdlGram.exists_unitriangular_ldl_factorization
#print axioms Cascade.Metrics.SpdLdlGram.posDef_det_pos_of_ldl
#print axioms Cascade.Metrics.SpdLdlGram.exists_isometry_of_gram_eq
#print axioms Cascade.Metrics.SpdLdlGram.exists_unitary_mul_of_gram_eq
#print axioms Cascade.Metrics.SpdLdlGram.exists_orthogonal_mul_of_gram_eq
#print axioms Cascade.Metrics.SpdLdlGram.exists_mul_orthogonal_of_row_gram_eq
#print axioms Cascade.Metrics.SpdLdlGram.witness_2x2_spd_ldl
#print axioms Cascade.Metrics.SpdLdlGram.witness_rank_deficient_gram_equiv

/-! ## Skipping Randomized WALNUTS & Variable-Depth Stopped Doubling Tree (`SkippingWalnuts`) -/

#print axioms Cascade.SkippingWalnuts.one_sub_acc
#print axioms Cascade.SkippingWalnuts.acc_mem
#print axioms Cascade.SkippingWalnuts.cont_mem
#print axioms Cascade.SkippingWalnuts.skipMass_nonneg
#print axioms Cascade.SkippingWalnuts.skipMass_split
#print axioms Cascade.SkippingWalnuts.reject_nonneg
#print axioms Cascade.SkippingWalnuts.skipMass_sum_le_one
#print axioms Cascade.SkippingWalnuts.skipMass_ratio
#print axioms Cascade.SkippingWalnuts.log_cont_of_none
#print axioms Cascade.SkippingWalnuts.log_cont_eq_walnutsLogContinue
#print axioms Cascade.SkippingWalnuts.skipMass_log_ratio
#print axioms Cascade.SkippingWalnuts.endpoint_involutive
#print axioms Cascade.SkippingWalnuts.flux_balance
#print axioms Cascade.SkippingWalnuts.detailed_balance
#print axioms Cascade.SkippingWalnuts.invariant
#print axioms Cascade.SkippingWalnuts.run_eq_some
#print axioms Cascade.SkippingWalnuts.run_isSome_iff
#print axioms Cascade.SkippingWalnuts.trials_inverse
#print axioms Cascade.SkippingWalnuts.endpoint_mp
#print axioms Cascade.SkippingWalnuts.measurable_skipMass
#print axioms Cascade.SkippingWalnuts.measurableSet_trials_isSome
#print axioms Cascade.SkippingWalnuts.measurable_trials_errors
#print axioms Cascade.SkippingWalnuts.measurable_skipMass_trials
#print axioms Cascade.SkippingWalnuts.asymmetric_finiteness_witness
#print axioms Cascade.SkippingWalnuts.cross_balance_nonneg
#print axioms Cascade.SkippingWalnuts.doubling_balance_nonneg
#print axioms Cascade.SkippingWalnuts.doubling_stochastic_nonneg
#print axioms Cascade.SkippingWalnuts.mixture_balance
#print axioms Cascade.SkippingWalnuts.Stopped.wt_nonneg
#print axioms Cascade.SkippingWalnuts.Stopped.q_nonneg
#print axioms Cascade.SkippingWalnuts.Stopped.q_sum
#print axioms Cascade.SkippingWalnuts.Stopped.step_meas
#print axioms Cascade.SkippingWalnuts.Stopped.detailed_balance
#print axioms Cascade.SkippingWalnuts.Stopped.invariant
#print axioms Cascade.SkippingWalnuts.Stopped.invariant_withDensity
#print axioms Cascade.SkippingWalnuts.Stopped.step_congr_of_pos
#print axioms Cascade.SkippingWalnuts.Stopped.step_indicator_outside
#print axioms Cascade.SkippingWalnuts.Stopped.invariant_restrict
#print axioms Cascade.SkippingWalnuts.intervalRootedProb_split_right
#print axioms Cascade.SkippingWalnuts.intervalRootedProb_split_left
#print axioms Cascade.SkippingWalnuts.measurable_nutsDoublingKernel_true
#print axioms Cascade.SkippingWalnuts.leftHalf_concatOrbit
#print axioms Cascade.SkippingWalnuts.rightHalf_concatOrbit
#print axioms Cascade.SkippingWalnuts.concatOrbit_leftHalf_rightHalf
#print axioms Cascade.SkippingWalnuts.Growth.pointAux_mp
#print axioms Cascade.SkippingWalnuts.Growth.point_mp
#print axioms Cascade.SkippingWalnuts.Growth.orb_zero
#print axioms Cascade.SkippingWalnuts.Growth.orb_succ
#print axioms Cascade.SkippingWalnuts.Growth.orb_reanchor
#print axioms Cascade.SkippingWalnuts.Growth.point_split_left
#print axioms Cascade.SkippingWalnuts.Growth.point_split_right
#print axioms Cascade.SkippingWalnuts.Growth.leftHalf_orb_split
#print axioms Cascade.SkippingWalnuts.Growth.rightHalf_orb_split
#print axioms Cascade.SkippingWalnuts.Growth.path_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.path_zero_depth
#print axioms Cascade.SkippingWalnuts.Growth.extR_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.extL_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.path_split_left
#print axioms Cascade.SkippingWalnuts.Growth.path_split_right
#print axioms Cascade.SkippingWalnuts.Growth.validSub_iff_reach_and_noUTurn
#print axioms Cascade.SkippingWalnuts.Growth.reach_root_invariant
#print axioms Cascade.SkippingWalnuts.Growth.stopProb_root_invariant
#print axioms Cascade.SkippingWalnuts.Growth.pRight_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.pLeft_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.contProb_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.fwd_path_sum_le_one
#print axioms Cascade.SkippingWalnuts.Growth.bwd_path_sum_le_one
#print axioms Cascade.SkippingWalnuts.Growth.pRight_le_one
#print axioms Cascade.SkippingWalnuts.Growth.pLeft_le_one
#print axioms Cascade.SkippingWalnuts.Growth.contProb_le_one
#print axioms Cascade.SkippingWalnuts.Growth.stopProb_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.gen_nonneg
#print axioms Cascade.SkippingWalnuts.Growth.reachMass_zero
#print axioms Cascade.SkippingWalnuts.Growth.reachMass_succ_eq_contMass
#print axioms Cascade.SkippingWalnuts.Growth.gen_total
#print axioms Cascade.SkippingWalnuts.Growth.measurable_orb
#print axioms Cascade.SkippingWalnuts.Growth.measurable_leftHalf
#print axioms Cascade.SkippingWalnuts.Growth.measurable_rightHalf
#print axioms Cascade.SkippingWalnuts.Growth.measurable_concatOrbit
#print axioms Cascade.SkippingWalnuts.Growth.measurableSet_validSub
#print axioms Cascade.SkippingWalnuts.Growth.measurableSet_reach
#print axioms Cascade.SkippingWalnuts.Growth.measurable_path
#print axioms Cascade.SkippingWalnuts.Growth.measurable_extR
#print axioms Cascade.SkippingWalnuts.Growth.measurable_extL
#print axioms Cascade.SkippingWalnuts.Growth.measurable_pRight
#print axioms Cascade.SkippingWalnuts.Growth.measurable_pLeft
#print axioms Cascade.SkippingWalnuts.Growth.measurable_contProb
#print axioms Cascade.SkippingWalnuts.Growth.measurable_stopProb
#print axioms Cascade.SkippingWalnuts.Growth.measurable_gen
#print axioms Cascade.SkippingWalnuts.Growth.toStopped_q_measurable
#print axioms Cascade.SkippingWalnuts.Growth.toStopped_detailed_balance
#print axioms Cascade.SkippingWalnuts.Growth.toStopped_invariant
#print axioms Cascade.SkippingWalnuts.Growth.orbitLogPath_self
#print axioms Cascade.SkippingWalnuts.Growth.orbitLogPath_step_right
#print axioms Cascade.SkippingWalnuts.Growth.exp_orbitLogPath_eq_path_ratio
#print axioms Cascade.SkippingWalnuts.Growth.orbitLogPath_eq_log_path_ratio
#print axioms Cascade.SkippingWalnuts.Growth.exp_logWeight_eq_wt_ratio
#print axioms Cascade.SkippingWalnuts.measurable_maskedForce
#print axioms Cascade.SkippingWalnuts.leapfrogMicro_mp
#print axioms Cascade.SkippingWalnuts.leapfrogMacro_mp
#print axioms Cascade.SkippingWalnuts.leapfrogMicro_rev
#print axioms Cascade.SkippingWalnuts.leapfrogMacroEquiv_mp
#print axioms Cascade.SkippingWalnuts.leapfrogHam_flip
#print axioms Cascade.SkippingWalnuts.measurable_leapfrogHam
#print axioms Cascade.SkippingWalnuts.leapfrogLaw
#print axioms Cascade.SkippingWalnuts.measurableSet_orbitEnergyGuard
#print axioms Cascade.SkippingWalnuts.measurableSet_shippedNoUTurn
#print axioms Cascade.SkippingWalnuts.leapfrogStopped_gen_eq_zero_of_outside
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_detailed_balance
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_invariant
#print axioms Cascade.SkippingWalnuts.stopped_marginal_invariant_of_separable
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_marginal_invariant
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_stdGauss_marginal_invariant
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_invariant_restrict
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_marginal_invariant_restrict
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_stdGauss_marginal_invariant_restrict
#print axioms Cascade.SkippingWalnuts.leapfrog_edge_trials
#print axioms Cascade.SkippingWalnuts.leapfrog_exp_logWeight_eq_wt_ratio
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_asymmetric_finiteness_witness
#print axioms Cascade.SkippingWalnuts.leapfrog_stopped_early_stop_witness

/-! ## General-Metric SPD & Palindromic `OmelyanMn2` Skipping WALNUTS (`SkippingWalnutsGeneralMetric`) -/

#print axioms Cascade.SkippingWalnutsGeneralMetric.generalDrift_generalDrift
#print axioms Cascade.SkippingWalnutsGeneralMetric.generalDrift_zero
#print axioms Cascade.SkippingWalnutsGeneralMetric.generalDrift_flip
#print axioms Cascade.SkippingWalnutsGeneralMetric.flip_generalDrift_flip
#print axioms Cascade.SkippingWalnutsGeneralMetric.flip_kick_flip
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurePreserving_generalDrift
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStep_half_eq_kdk
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStep_half_diag_eq_leapfrog
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStep_zero_eq_dkd
#print axioms Cascade.SkippingWalnutsGeneralMetric.flip_omelyanStep_flip
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStep_reversible
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStep_iterate_reversible
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanMidpoint_reverse_fst
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanMicro_mp
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanMacro_mp
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanMicro_rev
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanMacroEquiv_mp
#print axioms Cascade.SkippingWalnutsGeneralMetric.generalHam_flip
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurable_generalHam
#print axioms Cascade.SkippingWalnutsGeneralMetric.generalHam_diagonal_eq_leapfrogHam
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanRun_eq_some
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanRun_isSome_iff
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurableSet_midGuard
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanTrials_half_diag_eq_leapfrogTrials
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanTrials_inverse
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurableSet_omelyanTrials_isSome
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurable_omelyanTrials_errors
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurable_skipMass_omelyanTrials
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanLaw
#print axioms Cascade.SkippingWalnutsGeneralMetric.shippedNoUTurnGeneral_diagonal
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurableSet_shippedNoUTurnGeneral
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyanStopped_gen_eq_zero_of_outside
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_edge_trials
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_exp_logWeight_eq_wt_ratio
#print axioms Cascade.SkippingWalnutsGeneralMetric.gaussMomentumNormConst_pos
#print axioms Cascade.SkippingWalnutsGeneralMetric.measurable_gaussMomentumDensity
#print axioms Cascade.SkippingWalnutsGeneralMetric.lintegral_exp_neg_half_quad
#print axioms Cascade.SkippingWalnutsGeneralMetric.lintegral_exp_neg_half_quad_pos_lt_top
#print axioms Cascade.SkippingWalnutsGeneralMetric.lintegral_gaussMomentumDensity
#print axioms Cascade.SkippingWalnutsGeneralMetric.gaussMomentumMeasure_isProbabilityMeasure
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_stopped_detailed_balance
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_stopped_invariant
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_stopped_invariant_restrict
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_stopped_marginal_invariant
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_stopped_marginal_invariant_restrict
#print axioms Cascade.SkippingWalnutsGeneralMetric.omelyan_general_nondiag_witness

/-! ## Complete audit coverage: `Cascade/Bridges/AntitheticDefensiveV06.lean` (40) -/

#print axioms Cascade.Bridges.AntitheticDefensiveV06.variance_eq_expectation_sq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.variance_nonneg
#print axioms Cascade.Bridges.AntitheticDefensiveV06.expectation_const
#print axioms Cascade.Bridges.AntitheticDefensiveV06.variance_const
#print axioms Cascade.Bridges.AntitheticDefensiveV06.expectation_comp_involution
#print axioms Cascade.Bridges.AntitheticDefensiveV06.variance_comp_involution
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_variance_reduction_eq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.cov_self_comp_le_variance
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_eq_const_of_sum_eq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_variance_zero_of_sum_eq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_affine_eq_mean
#print axioms Cascade.Bridges.AntitheticDefensiveV06.antithetic_dotProduct_variance_zero
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schurLift_neg
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schurAntithetic_eq_antithetic
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_product_unbiased
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_cond_variance_le
#print axioms Cascade.Bridges.AntitheticDefensiveV06.schur_antithetic_linear_eq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.qMix_pos
#print axioms Cascade.Bridges.AntitheticDefensiveV06.qMix_sum_eq_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_pos
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_self
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_ge_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.chi2Div_nonneg
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_le_fit
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_le_def
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_convex
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_exact_fit_le
#print axioms Cascade.Bridges.AntitheticDefensiveV06.idealEssFrac_qMix_exact_fit_ge
#print axioms Cascade.Bridges.AntitheticDefensiveV06.secondMoment_qMix_exact_fit_mono
#print axioms Cascade.Bridges.AntitheticDefensiveV06.idealEssFrac_qMix_exact_fit_anti
#print axioms Cascade.Bridges.AntitheticDefensiveV06.weight_le_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.sum_sq_pos_of_sum_eq_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.sum_sq_le_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.one_le_mul_sum_sq
#print axioms Cascade.Bridges.AntitheticDefensiveV06.kishEss_ge_one
#print axioms Cascade.Bridges.AntitheticDefensiveV06.kishEss_le_card
#print axioms Cascade.Bridges.AntitheticDefensiveV06.kishEss_uniform
#print axioms Cascade.Bridges.AntitheticDefensiveV06.kishEss_delta
#print axioms Cascade.Bridges.AntitheticDefensiveV06.weight_sq_le_of_kishEss_ge
#print axioms Cascade.Bridges.AntitheticDefensiveV06.weight_le_of_kishEss_ge

/-! ## Complete audit coverage: `Cascade/Bridges/Chi2.lean` (32) -/

#print axioms Cascade.Chi2.sqn_nonneg
#print axioms Cascade.Chi2.euclNorm_nonneg
#print axioms Cascade.Chi2.euclNorm_sq
#print axioms Cascade.Chi2.continuous_euclNorm
#print axioms Cascade.Chi2.norm_le_euclNorm
#print axioms Cascade.Chi2.sqn_mulVec_le
#print axioms Cascade.Chi2.sqn_sub_le
#print axioms Cascade.Chi2.sqn_affine_le
#print axioms Cascade.Chi2.gaussStd_pos
#print axioms Cascade.Chi2.studentT_pos
#print axioms Cascade.Chi2.cauchyProd_pos
#print axioms Cascade.Chi2.comp5_pos
#print axioms Cascade.Chi2.gauss_le_comp5
#print axioms Cascade.Chi2.t1_le_comp5
#print axioms Cascade.Chi2.cauchy_le_comp5
#print axioms Cascade.Chi2.term_le_q0
#print axioms Cascade.Chi2.nonempty_of_mixtureValid
#print axioms Cascade.Chi2.eps_stdChart
#print axioms Cascade.Chi2.q0_stdChart
#print axioms Cascade.Chi2.mixtureValid_stdChart
#print axioms Cascade.Chi2.gaussStd_eq_prod
#print axioms Cascade.Chi2.integrable_gaussStd
#print axioms Cascade.Chi2.lintegral_gaussStd
#print axioms Cascade.Chi2.ess_floor_gaussian
#print axioms Cascade.Chi2.q0_ge_poly
#print axioms Cascade.Chi2.chi2_finite_elliptical
#print axioms Cascade.Chi2.integrable_one_add_sq_rpow
#print axioms Cascade.Chi2.lintegral_comp_affine_lt_top
#print axioms Cascade.Chi2.cauchy_factor_ge
#print axioms Cascade.Chi2.factor_eq
#print axioms Cascade.Chi2.chi2_finite_product
#print axioms Cascade.Chi2.chi2_finite_product_std

/-! ## Complete audit coverage: `Cascade/Bridges/CoupledCensoring.lean` (19) -/

#print axioms Cascade.Coupled.TwoState.bit_mem
#print axioms Cascade.Coupled.TwoState.immediate_iff
#print axioms Cascade.Coupled.TwoState.zero_of_immediate
#print axioms Cascade.Coupled.TwoState.lag_one
#print axioms Cascade.Coupled.TwoState.duration_mean
#print axioms Cascade.Coupled.TwoState.duration_second_moment
#print axioms Cascade.Coupled.TwoState.immediate_probability
#print axioms Cascade.Coupled.TwoState.completed_mean
#print axioms Cascade.Coupled.TwoState.mean
#print axioms Cascade.Coupled.TwoState.second_moment
#print axioms Cascade.Coupled.TwoState.square_integrable
#print axioms Cascade.Coupled.TwoState.variance_eq
#print axioms Cascade.two_state_censoring_counterexample
#print axioms Cascade.symmetric_two_state_censoring
#print axioms Cascade.no_universal_censoring_fraction_bias_bound
#print axioms Cascade.completion_conditioning_cs_bias_bound
#print axioms Cascade.Coupled.bcWeight_mem
#print axioms Cascade.truncated_coupled_bias_bound
#print axioms Cascade.truncated_coupled_geometric_hazard_bound

/-! ## Complete audit coverage: `Cascade/Bridges/CoupledLag.lean` (4) -/

#print axioms Cascade.Coupled.filter_eq_image
#print axioms Cascade.Coupled.inner_reindex
#print axioms Cascade.Coupled.lag_filter
#print axioms Cascade.Coupled.tv_filter

/-! ## Complete audit coverage: `Cascade/Bridges/CrossFitBridgeAndImhThin.lean` (2) -/

#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.logF1_pos
#print axioms Cascade.Bridges.CrossFitBridgeAndImhThin.logF2_pos

/-! ## Complete audit coverage: `Cascade/Bridges/CycleGraphHolonomy.lean` (13) -/

#print axioms Cascade.weighted_gls_pythagorean
#print axioms Cascade.coherent_shift_zero_cycle_residual
#print axioms Cascade.single_vertex_modedrop_invisible
#print axioms Cascade.single_vertex_modedrop_unbounded
#print axioms Cascade.imperfect_anchor_exact_residual
#print axioms Cascade.Gls.incidence_constant
#print axioms Cascade.imperfect_anchor_fiedler_lower_bound
#print axioms Cascade.Gls.exists_weighted_fit
#print axioms Cascade.Gls.weightedFit_normal
#print axioms Cascade.Gls.profileMatrix_mulVec
#print axioms Cascade.Gls.profileMatrix_symmetric
#print axioms Cascade.two_edge_cut_equal_cycle_projection
#print axioms Cascade.two_edge_cut_equal_profile_scores

/-! ## Complete audit coverage: `Cascade/Bridges/FactorizedLiftAndFrozenIsV06.lean` (8) -/

#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_nonneg
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_marginal_eq
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.lift_sum_one
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.frozen_dependent_unnormalized_unbiased_joint
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.blockPoolEst_mul_selProb
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.iidPoolLaw_sum_one
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.iidPoolLaw_marginal
#print axioms Cascade.Bridges.FactorizedLiftAndFrozenIsV06.blockRelVar_nonneg

/-! ## Complete audit coverage: `Cascade/Bridges/PoeBridge.lean` (5) -/

#print axioms Cascade.Poe.dot_mulVec_symm
#print axioms Cascade.Poe.quad_sub
#print axioms Cascade.Poe.sum_smul_mulVec
#print axioms Cascade.Poe.dot_sum_smul
#print axioms Cascade.Poe.transpose_sum_smul

/-! ## Complete audit coverage: `Cascade/Bridges/Rng.lean` (21) -/

#print axioms Cascade.RngProofs.M0inv_mul
#print axioms Cascade.RngProofs.M1inv_mul
#print axioms Cascade.RngProofs.lo_mul
#print axioms Cascade.RngProofs.round_eq
#print axioms Cascade.RngProofs.xor_cancel_left
#print axioms Cascade.RngProofs.xor_cancel_right
#print axioms Cascade.RngProofs.inv_mul_cancel0
#print axioms Cascade.RngProofs.inv_mul_cancel1
#print axioms Cascade.RngProofs.mul_inv_cancel0
#print axioms Cascade.RngProofs.mul_inv_cancel1
#print axioms Cascade.RngProofs.roundInv_round
#print axioms Cascade.RngProofs.round_roundInv
#print axioms Cascade.RngProofs.blockLoop_bijective_aux
#print axioms Cascade.RngProofs.block_injective
#print axioms Cascade.RngProofs.stages_toNat
#print axioms Cascade.RngProofs.toNat_stageChainId
#print axioms Cascade.RngProofs.step_eq_of_halves
#print axioms Cascade.RngProofs.nthWord_eq
#print axioms Cascade.RngProofs.ofNat_succ
#print axioms Cascade.RngProofs.stepN_succ
#print axioms Cascade.RngProofs.nthWord_fromPhaseKey

/-! ## Complete audit coverage: `Cascade/Bridges/StanLiftCertification.lean` (3) -/

#print axioms Cascade.Bridges.StanLiftCertification.exp_sum_pos
#print axioms Cascade.Bridges.StanLiftCertification.softmaxProb_pos
#print axioms Cascade.Bridges.StanLiftCertification.softmaxProb_sum_eq_one

/-! ## Complete audit coverage: `Cascade/Bridges/StateGraphMbar.lean` (8) -/

#print axioms Cascade.Mbar.denom_pos
#print axioms Cascade.Mbar.denom_shift
#print axioms Cascade.Mbar.sum_cnt_weight
#print axioms Cascade.Mbar.denom_update
#print axioms Cascade.Mbar.lin_update
#print axioms Cascade.Mbar.denom_split
#print axioms Cascade.Mbar.denom_update_unsampled
#print axioms Cascade.Mbar.log_denom_ge

/-! ## Complete audit coverage: `Cascade/Bridges/Unbiased.lean` (13) -/

#print axioms Cascade.Unbiased.measurable_foldl
#print axioms Cascade.Unbiased.measurable_mulVec
#print axioms Cascade.Unbiased.measurable_logAddExp_comp
#print axioms Cascade.Unbiased.measurable_logSigma
#print axioms Cascade.Unbiased.measurable_muHat
#print axioms Cascade.Unbiased.measurable_forward
#print axioms Cascade.Unbiased.measurable_shear_delta
#print axioms Cascade.Unbiased.measurable_shear_apply
#print axioms Cascade.Unbiased.measurable_frozen_apply
#print axioms Cascade.Unbiased.measurable_logDetRust
#print axioms Cascade.Unbiased.measurable_pulledDensity
#print axioms Cascade.Unbiased.zhat_unbiased_conditional_of
#print axioms Cascade.Unbiased.zhat_unbiased_tower_of

/-! ## Complete audit coverage: `Cascade/Certificates/CertAllocation.lean` (12) -/

#print axioms Cascade.CertAllocation.theoremA_lower
#print axioms Cascade.CertAllocation.theoremA_attained
#print axioms Cascade.CertAllocation.theoremA_cell_local_lower
#print axioms Cascade.CertAllocation.theoremA_cell_local_attained
#print axioms Cascade.CertAllocation.theoremB_popoviciu
#print axioms Cascade.CertAllocation.theoremB_unbiased
#print axioms Cascade.CertAllocation.theoremB_stratified
#print axioms Cascade.CertAllocation.theoremB_proportional
#print axioms Cascade.CertAllocation.theoremB_hoeffding
#print axioms Cascade.CertAllocation.work_ratio_h
#print axioms Cascade.CertAllocation.work_ratio_clamp
#print axioms Cascade.CertAllocation.work_ratio_N

/-! ## Complete audit coverage: `Cascade/Certificates/CertTv.lean` (6) -/

#print axioms Cascade.CertTv.cell_mass_enclosure
#print axioms Cascade.CertTv.tv_test_functions
#print axioms Cascade.CertTv.tv_all_events
#print axioms Cascade.CertTv.tv_cells
#print axioms Cascade.CertTv.tv_restoration
#print axioms Cascade.CertTv.tv_bound_range

/-! ## Complete audit coverage: `Cascade/Certificates/PsisFiniteSample.lean` (6) -/

#print axioms Cascade.PsisFiniteSample.psis_midpoint_strict_underestimation
#print axioms Cascade.PsisFiniteSample.psis_strictAntiOn
#print axioms Cascade.PsisFiniteSample.psis_tendsto_atTop
#print axioms Cascade.PsisFiniteSample.psis_zero_bias_offset_exists_unique
#print axioms Cascade.PsisFiniteSample.snis_ratio_error_decomp
#print axioms Cascade.PsisFiniteSample.snis_unnormalized_debiasing_reversal

/-! ## Complete audit coverage: `Cascade/Kernels/BlockCsir.lean` (7) -/

#print axioms Cascade.Csir.expect_eq
#print axioms Cascade.Csir.expect_insertNth
#print axioms Cascade.Csir.sum_mul_expect
#print axioms Cascade.Csir.measurable_expect
#print axioms Cascade.Csir.lintegral_pi_eval
#print axioms Cascade.Csir.lintegral_pi_insertNth
#print axioms Cascade.Csir.lintegral_sum_fresh

/-! ## Complete audit coverage: `Cascade/Kernels/CdoKinetic.lean` (17) -/

#print axioms Cascade.Cdo.invariant_id
#print axioms Cascade.Cdo.foldl_invariant
#print axioms Cascade.Cdo.mul_min_one_div
#print axioms Cascade.Cdo.pre_succ
#print axioms Cascade.Cdo.pre_zero
#print axioms Cascade.Cdo.pre_one
#print axioms Cascade.Cdo.pre_mono
#print axioms Cascade.Cdo.pre_nonneg
#print axioms Cascade.Cdo.min4
#print axioms Cascade.Cdo.flow_eq
#print axioms Cascade.Cdo.overlap_clamp_left
#print axioms Cascade.Cdo.overlap_clamp_right
#print axioms Cascade.Cdo.clampTo_of_le
#print axioms Cascade.Cdo.clampTo_of_ge
#print axioms Cascade.Cdo.loT_bounds
#print axioms Cascade.Cdo.row_sum
#print axioms Cascade.Cdo.col_sum

/-! ## Complete audit coverage: `Cascade/Kernels/Leapfrog.lean` (4) -/

#print axioms Cascade.Leapfrog.chartRespRaw_pos
#print axioms Cascade.Leapfrog.chartRespRaw_sum_pos
#print axioms Cascade.Leapfrog.continuous_chartRespRaw
#print axioms Cascade.Leapfrog.continuous_chartResp

/-! ## Complete audit coverage: `Cascade/Kernels/LogisticHessianCv.lean` (3) -/

#print axioms Cascade.Kernels.LogisticHessianCv.one_sub_sigmoid
#print axioms Cascade.Kernels.LogisticHessianCv.deriv_sigmoid_eq
#print axioms Cascade.Kernels.LogisticHessianCv.deriv_deriv_sigmoid_eq

/-! ## Complete audit coverage: `Cascade/Kernels/MamsGeometry.lean` (48) -/

#print axioms Cascade.MamsGeometry.sqn_nonneg
#print axioms Cascade.MamsGeometry.euclNorm_nonneg
#print axioms Cascade.MamsGeometry.euclNorm_sq
#print axioms Cascade.MamsGeometry.sqn_eq_zero_iff
#print axioms Cascade.MamsGeometry.euclNorm_eq_zero_iff
#print axioms Cascade.MamsGeometry.sqn_pos_iff
#print axioms Cascade.MamsGeometry.euclNorm_pos_iff
#print axioms Cascade.MamsGeometry.vecDot_self
#print axioms Cascade.MamsGeometry.vecDot_comm
#print axioms Cascade.MamsGeometry.vecDot_zero_left
#print axioms Cascade.MamsGeometry.vecDot_zero_right
#print axioms Cascade.MamsGeometry.vecDot_neg_left
#print axioms Cascade.MamsGeometry.vecDot_neg_right
#print axioms Cascade.MamsGeometry.vecDot_add_left
#print axioms Cascade.MamsGeometry.vecDot_add_right
#print axioms Cascade.MamsGeometry.vecDot_sub_left
#print axioms Cascade.MamsGeometry.vecDot_sub_right
#print axioms Cascade.MamsGeometry.vecDot_smul_left
#print axioms Cascade.MamsGeometry.vecDot_smul_right
#print axioms Cascade.MamsGeometry.sqn_smul
#print axioms Cascade.MamsGeometry.sqn_div
#print axioms Cascade.MamsGeometry.sqn_linear_comb
#print axioms Cascade.MamsGeometry.sqn_add_smul
#print axioms Cascade.MamsGeometry.sqn_sub_smul
#print axioms Cascade.MamsGeometry.euclNorm_smul
#print axioms Cascade.MamsGeometry.cauchy_schwarz_sq
#print axioms Cascade.MamsGeometry.abs_vecDot_le_one
#print axioms Cascade.MamsGeometry.sqn_radProj
#print axioms Cascade.MamsGeometry.euclNorm_radProj
#print axioms Cascade.MamsGeometry.radProj_smul_pos
#print axioms Cascade.MamsGeometry.radProj_of_sqn_one
#print axioms Cascade.MamsGeometry.euclNorm_smul_radProj
#print axioms Cascade.MamsGeometry.abs_sinh_lt_cosh
#print axioms Cascade.MamsGeometry.mamsKickDenom_pos
#print axioms Cascade.MamsGeometry.mamsKick_of_sqn_zero
#print axioms Cascade.MamsGeometry.mamsKickDenom_of_sqn_zero
#print axioms Cascade.MamsGeometry.mamsKick_neg_eps
#print axioms Cascade.MamsGeometry.mamsKickDenom_neg_eps
#print axioms Cascade.MamsGeometry.vecDot_mulVec_orth
#print axioms Cascade.MamsGeometry.sqn_mulVec_orth
#print axioms Cascade.MamsGeometry.euclNorm_mulVec_orth
#print axioms Cascade.MamsGeometry.gaussStd_mulVec_orth
#print axioms Cascade.MamsGeometry.radProj_mulVec_orth
#print axioms Cascade.MamsGeometry.orth_abs_det
#print axioms Cascade.MamsGeometry.measurable_euclNorm
#print axioms Cascade.MamsGeometry.measurable_radProj
#print axioms Cascade.MamsGeometry.measurePreserving_mulVec_orth_volume
#print axioms Cascade.MamsGeometry.measurePreserving_mulVec_orth_stdGauss

/-! ## Complete audit coverage: `Cascade/Kernels/MamsInvariance.lean` (5) -/

#print axioms Cascade.MamsInvariance.mamsMn2NormOne_of
#print axioms Cascade.MamsInvariance.mamsMn2Reversible_of
#print axioms Cascade.MamsInvariance.mamsMn2PushforwardJacobian_of
#print axioms Cascade.MamsInvariance.mamsMhSkewDetailedBalance_of
#print axioms Cascade.MamsInvariance.mamsTransitionInvariant_of

/-! ## Complete audit coverage: `Cascade/Kernels/RankOne.lean` (4) -/

#print axioms Cascade.RankOne.volume_eq
#print axioms Cascade.RankOne.density_eq
#print axioms Cascade.RankOne.ratio_eq
#print axioms Cascade.RankOne.log_balance

/-! ## Complete audit coverage: `Cascade/Kernels/Refresh.lean` (4) -/

#print axioms Cascade.Refresh.ratio_eq
#print axioms Cascade.Refresh.accepts_all
#print axioms Cascade.Refresh.global_error
#print axioms Cascade.Refresh.missed_region

/-! ## Complete audit coverage: `Cascade/Kernels/SoaParallelInvariance.lean` (2) -/

#print axioms Cascade.Kernels.SoaParallelInvariance.runSchedule_append
#print axioms Cascade.Kernels.SoaParallelInvariance.runSchedule_eq_piecewise

/-! ## Complete audit coverage: `Cascade/Kernels/SpdmpCarryover.lean` (11) -/

#print axioms Cascade.Sched.round_aux
#print axioms Cascade.Sched.select_aux
#print axioms Cascade.StickyBps.tendsto_exp_neg_sq_half
#print axioms Cascade.StickyBps.hasDerivAt_neg_exp
#print axioms Cascade.StickyBps.integral_Ioi_mul_exp
#print axioms Cascade.StickyBps.integral_abs_mul_exp
#print axioms Cascade.StickyBps.sqrt_two_pi_pos
#print axioms Cascade.StickyBps.sqrt2OverPi_pos
#print axioms Cascade.StickyBps.sqrt_mul_sqrt2OverPi
#print axioms Cascade.StickyBps.integral_abs_mul_phi
#print axioms Cascade.StickyBps.releaseDensity_eq

/-! ## Complete audit coverage: `Cascade/Kernels/VerletReversibility.lean` (16) -/

#print axioms Cascade.Verlet.kick_kick
#print axioms Cascade.Verlet.kick_zero
#print axioms Cascade.Verlet.drift_drift
#print axioms Cascade.Verlet.drift_zero
#print axioms Cascade.Verlet.flip_flip
#print axioms Cascade.Verlet.kick_flip
#print axioms Cascade.Verlet.drift_flip
#print axioms Cascade.Verlet.flip_leapfrog_flip
#print axioms Cascade.Verlet.step_reversible
#print axioms Cascade.Verlet.iterate_reversible
#print axioms Cascade.Verlet.rollout_prefix
#print axioms Cascade.Verlet.rollout_eq_iterate
#print axioms Cascade.Verlet.measurePreserving_kick
#print axioms Cascade.Verlet.measurePreserving_drift
#print axioms Cascade.Verlet.measurePreserving_flip
#print axioms Cascade.Verlet.measurePreserving_foldl

/-! ## Complete audit coverage: `Cascade/Shells/Ensemble.lean` (3) -/

#print axioms Cascade.Ensemble.marginal
#print axioms Cascade.Ensemble.shared_marginals
#print axioms Cascade.Ensemble.product_not_stationary

/-! ## Complete audit coverage: `Cascade/Shells/ExponentialAxis.lean` (5) -/

#print axioms Cascade.ExponentialAxis.recurrence
#print axioms Cascade.ExponentialAxis.recover
#print axioms Cascade.ExponentialAxis.projected_recurrence
#print axioms Cascade.ExponentialAxis.projection_ratio
#print axioms Cascade.ExponentialAxis.exponential_axis

/-! ## Complete audit coverage: `Cascade/Shells/FiberNormal.lean` (10) -/

#print axioms Cascade.FiberNormal.signal
#print axioms Cascade.FiberNormal.parallel
#print axioms Cascade.FiberNormal.cubic
#print axioms Cascade.FiberNormal.good_anchor
#print axioms Cascade.FiberNormal.false_normal
#print axioms Cascade.FiberNormal.flat_anchor
#print axioms Cascade.FiberNormal.two_anchors
#print axioms Cascade.FiberNormal.collinear_anchors
#print axioms Cascade.FiberNormal.opposite_sign
#print axioms Cascade.FiberNormal.signal_even

/-! ## Complete audit coverage: `Cascade/Shells/GuardedLeapfrog.lean` (6) -/

#print axioms Cascade.Leapfrog.undoKick
#print axioms Cascade.Leapfrog.undoDrift
#print axioms Cascade.Leapfrog.bounded_neg
#print axioms Cascade.Leapfrog.reverse_step
#print axioms Cascade.Leapfrog.reverse_path
#print axioms Cascade.Leapfrog.one_sided

/-! ## Complete audit coverage: `Cascade/Shells/LocalTails.lean` (5) -/

#print axioms Cascade.LocalTails.component
#print axioms Cascade.LocalTails.mixture
#print axioms Cascade.LocalTails.omit_iff
#print axioms Cascade.LocalTails.disjoint_peaks
#print axioms Cascade.LocalTails.soft_assignment

/-! ## Complete audit coverage: `Cascade/Shells/PeakDirection.lean` (5) -/

#print axioms Cascade.PeakDirection.transverse
#print axioms Cascade.PeakDirection.dot_identity
#print axioms Cascade.PeakDirection.fixed
#print axioms Cascade.PeakDirection.weighted
#print axioms Cascade.PeakDirection.nonunique

/-! ## Complete audit coverage: `Cascade/Shells/PeakWhitening.lean` (4) -/

#print axioms Cascade.PeakWhitening.centers
#print axioms Cascade.PeakWhitening.axis
#print axioms Cascade.PeakWhitening.score
#print axioms Cascade.PeakWhitening.anisotropic

/-! ## Complete audit coverage: `Cascade/Shells/ProposalLag.lean` (6) -/

#print axioms Cascade.ProposalLag.flux
#print axioms Cascade.ProposalLag.output
#print axioms Cascade.ProposalLag.paired_sums
#print axioms Cascade.ProposalLag.unit_change
#print axioms Cascade.ProposalLag.short_run
#print axioms Cascade.ProposalLag.longer_run

/-! ## Complete audit coverage: `Cascade/Shells/Residual.lean` (9) -/

#print axioms Cascade.Residual.involution
#print axioms Cascade.Residual.square_sum
#print axioms Cascade.Residual.log_balance
#print axioms Cascade.Residual.interaction
#print axioms Cascade.Residual.many_weak_terms
#print axioms Cascade.Residual.accepted_flux
#print axioms Cascade.Residual.unchanged_mean
#print axioms Cascade.Residual.error_change
#print axioms Cascade.Residual.excess

/-! ## Complete audit coverage: `Cascade/Shells/ResidualBounds.lean` (4) -/

#print axioms Cascade.ResidualBounds.decided
#print axioms Cascade.ResidualBounds.truncation
#print axioms Cascade.ResidualBounds.split_height
#print axioms Cascade.ResidualBounds.rejection_correction

/-! ## Complete audit coverage: `Cascade/Shells/Scatter.lean` (5) -/

#print axioms Cascade.Scatter.expand
#print axioms Cascade.Scatter.nonnegative
#print axioms Cascade.Scatter.leverage
#print axioms Cascade.Scatter.outlier
#print axioms Cascade.Scatter.random_reflection

/-! ## Complete audit coverage: `Cascade/Shells/ShellFlow.lean` (10) -/

#print axioms Cascade.ShellFlow.balance
#print axioms Cascade.ShellFlow.symmetric_loss
#print axioms Cascade.ShellFlow.correction_loss
#print axioms Cascade.ShellFlow.protected_flow
#print axioms Cascade.ShellFlow.upper_pos
#print axioms Cascade.ShellFlow.upper_neg
#print axioms Cascade.ShellFlow.convex
#print axioms Cascade.ShellFlow.pilot_convex
#print axioms Cascade.ShellFlow.angular_floor
#print axioms Cascade.ShellFlow.floor_attained

/-! ## Complete audit coverage: `Cascade/Shells/ShellPair.lean` (6) -/

#print axioms Cascade.ShellPair.sandwich
#print axioms Cascade.ShellPair.sharp
#print axioms Cascade.ShellPair.invariant
#print axioms Cascade.ShellPair.lift_balance
#print axioms Cascade.ShellPair.integrate
#print axioms Cascade.ShellPair.sign_variance

/-! ## Complete audit coverage: `Cascade/Shells/ShellTilt.lean` (8) -/

#print axioms Cascade.ShellTilt.orbit_law
#print axioms Cascade.ShellTilt.bounded_tilt
#print axioms Cascade.ShellTilt.conditional_law
#print axioms Cascade.ShellTilt.marginal_pairs
#print axioms Cascade.ShellTilt.parity_mean
#print axioms Cascade.ShellTilt.supporting_line
#print axioms Cascade.ShellTilt.affine_bound
#print axioms Cascade.ShellTilt.optimal

/-! ## Complete audit coverage: `Cascade/Shells/WarpForce.lean` (5) -/

#print axioms Cascade.WarpForce.unshift
#print axioms Cascade.WarpForce.adjoint
#print axioms Cascade.WarpForce.accumulate
#print axioms Cascade.WarpForce.blind
#print axioms Cascade.WarpForce.missing_volume

/-! ## Complete audit coverage: `Cascade/Specs/EnginePhase2Sanity.lean` (1) -/

#print axioms Cascade.Sanity2.rn_fix

/-! ## Complete audit coverage: `Cascade/Transforms/Affine.lean` (21) -/

#print axioms Cascade.Affine.log_inv_sqrt
#print axioms Cascade.Affine.inv_sqrt_pos
#print axioms Cascade.Affine.log_abs_prod_of_pos
#print axioms Cascade.Affine.conj_diagonal_mul_conj_diagonal
#print axioms Cascade.Affine.det_smul_one_add_mul
#print axioms Cascade.Affine.smul_one_add_mul_mul_woodbury
#print axioms Cascade.Affine.diagonal_mul_diagonal_inv
#print axioms Cascade.Affine.lowRank_mul_lowRank
#print axioms Cascade.Affine.dense_whitening
#print axioms Cascade.Affine.DplrAux.S_eq
#print axioms Cascade.Affine.DplrAux.gram_eq
#print axioms Cascade.Affine.DplrAux.beta_pos
#print axioms Cascade.Affine.DplrAux.prod_dInvSqrt_pos
#print axioms Cascade.Affine.DplrAux.det_S_mul
#print axioms Cascade.Affine.DplrAux.log_abs_det_S
#print axioms Cascade.Affine.dplr_forward_eq
#print axioms Cascade.Affine.dplr_inverseRust_eq
#print axioms Cascade.Affine.dplr_det_lemma
#print axioms Cascade.Affine.dplr_woodbury
#print axioms Cascade.Affine.dplr_orthonormal
#print axioms Cascade.Affine.dplr_rust_inverse_needs_orthonormal

/-! ## Complete audit coverage: `Cascade/Transforms/CascadeSbiFastIdentities.lean` (2) -/

#print axioms Cascade.Transforms.CascadeSbiFastIdentities.one_add_exp_neg_pos
#print axioms Cascade.Transforms.CascadeSbiFastIdentities.one_sub_sigmoid

/-! ## Complete audit coverage: `Cascade/Transforms/CondGaussianFlatTop.lean` (6) -/

#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTop_eq_posWing
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopDeriv_eq_posWingDeriv
#print axioms Cascade.Transforms.CondGaussianFlatTop.flatTopDeriv2_eq_posWingDeriv2
#print axioms Cascade.Transforms.CondGaussianFlatTop.tanh_pos_of_pos
#print axioms Cascade.Transforms.CondGaussianFlatTop.tanh_half_log
#print axioms Cascade.Transforms.CondGaussianFlatTop.half_log_tanh

/-! ## Complete audit coverage: `Cascade/Transforms/ConditionalGaussianRisk.lean` (8) -/

#print axioms Cascade.ConditionalGaussianRisk.thirdDeriv_apply
#print axioms Cascade.ConditionalGaussianRisk.multidriver_third_deriv_gram_exact
#print axioms Cascade.ConditionalGaussianRisk.multidriver_gram_eigenvalues
#print axioms Cascade.ConditionalGaussianRisk.multidriver_gram_driver_span
#print axioms Cascade.ConditionalGaussianRisk.gaussian_chi2_finite_iff
#print axioms Cascade.ConditionalGaussianRisk.gaussian_square_ratio_integral
#print axioms Cascade.ConditionalGaussianRisk.gaussian_square_ratio_mono_abs
#print axioms Cascade.ConditionalGaussianRisk.gaussian_chi2_divergent

/-! ## Complete audit coverage: `Cascade/Transforms/FunnelBasic.lean` (32) -/

#print axioms Cascade.FunnelBasic.logAddExp_eq_log
#print axioms Cascade.FunnelBasic.logAddExp_eq
#print axioms Cascade.FunnelBasic.sigmoid_eq_logistic
#print axioms Cascade.FunnelBasic.sigmoid_pos
#print axioms Cascade.FunnelBasic.sigmoid_lt_one
#print axioms Cascade.FunnelBasic.sigmoid_eq
#print axioms Cascade.FunnelBasic.logSigma_none
#print axioms Cascade.FunnelBasic.logSigma_some
#print axioms Cascade.FunnelBasic.logSigma_closed_form
#print axioms Cascade.FunnelBasic.logSigma_hasDerivAt
#print axioms Cascade.FunnelBasic.contDiff_logSigma
#print axioms Cascade.FunnelBasic.contDiff_muHat_foldl
#print axioms Cascade.FunnelBasic.contDiff_muHat
#print axioms Cascade.FunnelBasic.muHat_foldl_congr
#print axioms Cascade.FunnelBasic.muHat_congr
#print axioms Cascade.FunnelBasic.contDiff_update_of
#print axioms Cascade.FunnelBasic.childSlot_spec
#print axioms Cascade.FunnelBasic.childSlot_eq_none_iff
#print axioms Cascade.FunnelBasic.foldl_update_apply
#print axioms Cascade.FunnelBasic.inverse_apply
#print axioms Cascade.FunnelBasic.idxOf_lt_of_prefix
#print axioms Cascade.FunnelBasic.forward_prefix
#print axioms Cascade.FunnelBasic.apply_solves
#print axioms Cascade.FunnelBasic.solves_unique
#print axioms Cascade.FunnelBasic.apply_eq_iff
#print axioms Cascade.FunnelBasic.tnc_left_inverse
#print axioms Cascade.FunnelBasic.tnc_right_inverse
#print axioms Cascade.FunnelBasic.contDiff_forward_foldl
#print axioms Cascade.FunnelBasic.contDiff_inverse_foldl
#print axioms Cascade.FunnelBasic.contDiff_apply_top
#print axioms Cascade.FunnelBasic.contDiff_inverse
#print axioms Cascade.FunnelBasic.tnc_contDiff

/-! ## Complete audit coverage: `Cascade/Transforms/FunnelDeriv.lean` (46) -/

#print axioms Cascade.FunnelDeriv.updCLM_apply
#print axioms Cascade.FunnelDeriv.hasFDerivAt_update
#print axioms Cascade.FunnelDeriv.sum_update_mul
#print axioms Cascade.FunnelDeriv.sum_mul_update
#print axioms Cascade.FunnelDeriv.det_of_lower_wrt_list
#print axioms Cascade.FunnelDeriv.locLin_apply
#print axioms Cascade.FunnelDeriv.locLin_single
#print axioms Cascade.FunnelDeriv.hasFDerivAt_locFoldl
#print axioms Cascade.FunnelDeriv.hasFDerivAt_muHat
#print axioms Cascade.FunnelDeriv.locFold_apply_of
#print axioms Cascade.FunnelDeriv.locFold_pair
#print axioms Cascade.FunnelDeriv.childSlot_spec
#print axioms Cascade.FunnelDeriv.prod_childSlot
#print axioms Cascade.FunnelDeriv.rowD_apply
#print axioms Cascade.FunnelDeriv.E_apply_ne
#print axioms Cascade.FunnelDeriv.DE_apply_ne
#print axioms Cascade.FunnelDeriv.Phi_apply_not_mem
#print axioms Cascade.FunnelDeriv.dPhi_apply_not_mem
#print axioms Cascade.FunnelDeriv.Phi_parent
#print axioms Cascade.FunnelDeriv.DE_single_ne
#print axioms Cascade.FunnelDeriv.DE_single_self
#print axioms Cascade.FunnelDeriv.good_of_idx
#print axioms Cascade.FunnelDeriv.good_order
#print axioms Cascade.FunnelDeriv.foldl_fwdStep
#print axioms Cascade.FunnelDeriv.apply_eq
#print axioms Cascade.FunnelDeriv.logDet_eq
#print axioms Cascade.FunnelDeriv.Lsum_eq
#print axioms Cascade.FunnelDeriv.hasDerivAt_sigma
#print axioms Cascade.FunnelDeriv.hasFDerivAt_row
#print axioms Cascade.FunnelDeriv.hasFDerivAt_E
#print axioms Cascade.FunnelDeriv.hasFDerivAt_G
#print axioms Cascade.FunnelDeriv.hasFDerivAt_Phi
#print axioms Cascade.FunnelDeriv.hasFDerivAt_Lsum
#print axioms Cascade.FunnelDeriv.fderiv_apply
#print axioms Cascade.FunnelDeriv.dPhi_tri
#print axioms Cascade.FunnelDeriv.dPhi_diag
#print axioms Cascade.FunnelDeriv.vjpStep_none
#print axioms Cascade.FunnelDeriv.vjpStep_some
#print axioms Cascade.FunnelDeriv.step_pair
#print axioms Cascade.FunnelDeriv.vjp_aux
#print axioms Cascade.FunnelDeriv.det_eq
#print axioms Cascade.FunnelDeriv.H_eq_exp_G
#print axioms Cascade.FunnelDeriv.tnc_jacobian_triangular_of
#print axioms Cascade.FunnelDeriv.tnc_det_of
#print axioms Cascade.FunnelDeriv.tnc_logDet_of
#print axioms Cascade.FunnelDeriv.tnc_vjp_of

/-! ## Complete audit coverage: `Cascade/Transforms/GroupWhitening.lean` (9) -/

#print axioms Cascade.Transforms.GroupWhitening.tendsto_weight_of_atTop
#print axioms Cascade.Transforms.GroupWhitening.Edge.mid_update
#print axioms Cascade.Transforms.GroupWhitening.Edge.ls_update
#print axioms Cascade.Transforms.GroupWhitening.Edge.measurable_ls
#print axioms Cascade.Transforms.GroupWhitening.Edge.measurable_mid
#print axioms Cascade.Transforms.GroupWhitening.Edge.measurable_fwd
#print axioms Cascade.Transforms.GroupWhitening.Edge.lintegral_affine
#print axioms Cascade.Transforms.GroupWhitening.measurable_run
#print axioms Cascade.Transforms.GroupWhitening.measurable_logDet

/-! ## Complete audit coverage: `Cascade/Transforms/HiddenMarkov.lean` (10) -/

#print axioms Cascade.Transforms.HiddenMarkov.toReal_forward
#print axioms Cascade.Transforms.HiddenMarkov.scaled_nonneg
#print axioms Cascade.Transforms.HiddenMarkov.scaled_term_eq_zero
#print axioms Cascade.Transforms.HiddenMarkov.scaled_mul_adjoint
#print axioms Cascade.Transforms.HiddenMarkov.prod_scale
#print axioms Cascade.Transforms.HiddenMarkov.sum_dForward
#print axioms Cascade.Transforms.HiddenMarkov.Within.mul
#print axioms Cascade.Transforms.HiddenMarkov.Within.sum
#print axioms Cascade.Transforms.HiddenMarkov.two_pow_eq_exp
#print axioms Cascade.Transforms.HiddenMarkov.half_pow_eq_exp

/-! ## Complete audit coverage: `Cascade/Transforms/IltTransport.lean` (8) -/

#print axioms Cascade.Ilt.scale_pos
#print axioms Cascade.Ilt.scale_ne_zero
#print axioms Cascade.Ilt.xOf_eq
#print axioms Cascade.Ilt.epsOf_xOf
#print axioms Cascade.Ilt.xOf_epsOf
#print axioms Cascade.Ilt.log_abs_det_diagonal_mul
#print axioms Cascade.Ilt.hAt_update
#print axioms Cascade.Ilt.hAt_pos

/-! ## Complete audit coverage: `Cascade/Transforms/IntraLogSumExpAndTreeV06.lean` (5) -/

#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_pos
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_sum_one
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.temperedWeight_ratio_lifted
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.Z_q_pos
#print axioms Cascade.Transforms.IntraLogSumExpAndTreeV06.log_evidence_error_bound_no_trunc

/-! ## Complete audit coverage: `Cascade/Transforms/IrDiscreteAndJetIdentities.lean` (2) -/

#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.beta_last
#print axioms Cascade.Transforms.IrDiscreteAndJetIdentities.beta_step

/-! ## Complete audit coverage: `Cascade/Transforms/IrGraphPlannerIdentities.lean` (5) -/

#print axioms Cascade.Transforms.IrGraphPlannerIdentities.sweepStep_subset
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.sweepStep_mono
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.sweepStep_iterate_subset
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.sweepStep_iterate_mono
#print axioms Cascade.Transforms.IrGraphPlannerIdentities.sweepStep_iterate_fixpoint_of_eq

/-! ## Complete audit coverage: `Cascade/Transforms/Normalization.lean` (34) -/

#print axioms Cascade.Normalization.lintegral_ofReal_of_integral_eq
#print axioms Cascade.Normalization.lintegral_ofReal_sum_mul
#print axioms Cascade.Normalization.sqrt_pow_eq_rpow
#print axioms Cascade.Normalization.lintegral_comp_affine
#print axioms Cascade.Normalization.sqn_nonneg
#print axioms Cascade.Normalization.continuous_sqn
#print axioms Cascade.Normalization.integral_exp_neg_mul_sqn
#print axioms Cascade.Normalization.lintegral_exp_neg_mul_sqn
#print axioms Cascade.Normalization.gaussStd_pos
#print axioms Cascade.Normalization.continuous_gaussStd
#print axioms Cascade.Normalization.lintegral_gaussStd
#print axioms Cascade.Normalization.integral_cauchy1
#print axioms Cascade.Normalization.cauchyProd_pos
#print axioms Cascade.Normalization.continuous_cauchyProd
#print axioms Cascade.Normalization.lintegral_cauchyProd
#print axioms Cascade.Normalization.lintegral_rpow_mul_exp_neg_mul_Ioi
#print axioms Cascade.Normalization.studentT_nonneg
#print axioms Cascade.Normalization.continuous_studentT
#print axioms Cascade.Normalization.lintegral_studentT
#print axioms Cascade.Normalization.components_normalized
#print axioms Cascade.Normalization.comp5_eq_sum
#print axioms Cascade.Normalization.mixF_nonneg
#print axioms Cascade.Normalization.continuous_mixF
#print axioms Cascade.Normalization.lintegral_mixF
#print axioms Cascade.Normalization.mixW_nonneg
#print axioms Cascade.Normalization.continuous_comp5
#print axioms Cascade.Normalization.comp5_pos
#print axioms Cascade.Normalization.lintegral_comp5
#print axioms Cascade.Normalization.continuous_eps
#print axioms Cascade.Normalization.continuous_chartDensity
#print axioms Cascade.Normalization.chartDensity_pos
#print axioms Cascade.Normalization.lintegral_chartDensity
#print axioms Cascade.Normalization.q0_eq_sum
#print axioms Cascade.Normalization.q0_density

/-! ## Complete audit coverage: `Cascade/Transforms/ProgramFastReverse.lean` (1) -/

#print axioms Cascade.Transforms.ProgramFastReverse.sigmoid_denom_pos

/-! ## Complete audit coverage: `Cascade/Transforms/Pullback.lean` (14) -/

#print axioms Cascade.Pullback.pullback_generic
#print axioms Cascade.Pullback.affApply_eq_clm
#print axioms Cascade.Pullback.affApply_hasFDerivAt
#print axioms Cascade.Pullback.affApply_contDiff
#print axioms Cascade.Pullback.affApply_bijective
#print axioms Cascade.Pullback.det_toContinuousLinearMap_toLin'
#print axioms Cascade.Pullback.clm_det_comp
#print axioms Cascade.Pullback.frozen_hasFDerivAt
#print axioms Cascade.Pullback.frozen_det
#print axioms Cascade.Pullback.frozen_det_ne_zero
#print axioms Cascade.Pullback.frozen_diffeo_of
#print axioms Cascade.Pullback.pulledDensity_eq
#print axioms Cascade.Pullback.pullback_measure_of
#print axioms Cascade.Pullback.evidence_invariant_of

/-! ## Complete audit coverage: `Cascade/Transforms/SchurCollapseV06.lean` (11) -/

#print axioms Cascade.Transforms.SchurCollapseV06.symm_dotProduct_mulVec_comm
#print axioms Cascade.Transforms.SchurCollapseV06.symm_quad_add
#print axioms Cascade.Transforms.SchurCollapseV06.schur_complement_symm
#print axioms Cascade.Transforms.SchurCollapseV06.hvp_colorVec_apply
#print axioms Cascade.Transforms.SchurCollapseV06.cpr_hvp_zero_of_no_row_conflict
#print axioms Cascade.Transforms.SchurCollapseV06.quadratic_grad_diff
#print axioms Cascade.Transforms.SchurCollapseV06.quadratic_trapezoidal_residual_zero
#print axioms Cascade.Transforms.SchurCollapseV06.unpeel_peel
#print axioms Cascade.Transforms.SchurCollapseV06.peel_unpeel
#print axioms Cascade.Transforms.SchurCollapseV06.affine_peel_hessian_symm
#print axioms Cascade.Transforms.SchurCollapseV06.affine_peel_grad_pullback

/-! ## Complete audit coverage: `Cascade/Transforms/Shear.lean` (35) -/

#print axioms Cascade.Shear.foldl_update_add
#print axioms Cascade.Shear.foldl_ite_add
#print axioms Cascade.Shear.contDiff_update_fun
#print axioms Cascade.Shear.mulVecCLM_apply
#print axioms Cascade.Shear.toMatrix'_mulVecCLM
#print axioms Cascade.Shear.dsum_congr
#print axioms Cascade.Shear.dsum_smul
#print axioms Cascade.Shear.contDiff_dsum
#print axioms Cascade.Shear.delta_apply
#print axioms Cascade.Shear.delta_eq
#print axioms Cascade.Shear.delta_congr
#print axioms Cascade.Shear.delta_smul
#print axioms Cascade.Shear.delta_zero
#print axioms Cascade.Shear.contDiff_delta
#print axioms Cascade.Shear.differentiable_delta
#print axioms Cascade.Shear.solveV_eq
#print axioms Cascade.Shear.solveV_add_delta
#print axioms Cascade.Shear.eq_of_add_delta_eq
#print axioms Cascade.Shear.Qt_Q
#print axioms Cascade.Shear.Qt_apply
#print axioms Cascade.Shear.inverse_apply
#print axioms Cascade.Shear.apply_inverse
#print axioms Cascade.Shear.apply_eq_clm
#print axioms Cascade.Shear.contDiff_shear
#print axioms Cascade.Shear.contDiff_foldl_step
#print axioms Cascade.Shear.contDiff_solveV
#print axioms Cascade.Shear.contDiff_shearInverse
#print axioms Cascade.Shear.hasFDerivAt_shear
#print axioms Cascade.Shear.fderiv_delta_single
#print axioms Cascade.Shear.fderiv_delta_zero
#print axioms Cascade.Shear.det_fderiv_shear
#print axioms Cascade.Shear.tqtm_origin
#print axioms Cascade.Shear.tqtm_inverse
#print axioms Cascade.Shear.tqtm_volume_preserving
#print axioms Cascade.Shear.tqtm_square_form

/-! ## Complete audit coverage: `Cascade/Transforms/SparsePredictor.lean` (1) -/

#print axioms Cascade.Transforms.SparsePredictor.scatter_apply

/-! ## Complete audit coverage: `Cascade/Transforms/StepSizeRefreshGuard.lean` (12) -/

#print axioms Cascade.Transforms.StepSizeRefreshGuard.clamp_ge_left
#print axioms Cascade.Transforms.StepSizeRefreshGuard.clamp_le_right
#print axioms Cascade.Transforms.StepSizeRefreshGuard.clamp_eq_self
#print axioms Cascade.Transforms.StepSizeRefreshGuard.clamp_mono
#print axioms Cascade.Transforms.StepSizeRefreshGuard.clamp_lt_of_lt
#print axioms Cascade.Transforms.StepSizeRefreshGuard.epsMin_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.epsFloor_pos
#print axioms Cascade.Transforms.StepSizeRefreshGuard.epsMin_lt_epsFloor
#print axioms Cascade.Transforms.StepSizeRefreshGuard.epsFloor_lt_epsMax
#print axioms Cascade.Transforms.StepSizeRefreshGuard.epsMin_le_epsMax
#print axioms Cascade.Transforms.StepSizeRefreshGuard.logMin_le_logMax
#print axioms Cascade.Transforms.StepSizeRefreshGuard.log_epsFloor_lt_logMax

/-! ## Complete audit coverage: `Cascade/Transforms/TakahashiSelectedInverse.lean` (5) -/

#print axioms Cascade.Transforms.TakahashiSelectedInverse.isUnit_det_of_lowerTriangular
#print axioms Cascade.Transforms.TakahashiSelectedInverse.permMat_mul_transpose
#print axioms Cascade.Transforms.TakahashiSelectedInverse.permMat_transpose_mul
#print axioms Cascade.Transforms.TakahashiSelectedInverse.permMat_conj_apply
#print axioms Cascade.Transforms.TakahashiSelectedInverse.sum_perm_sign_prod_erase_eq_adjugate

/-! ## Complete audit coverage: `Cascade/Transforms/ShearTransport.lean` (66) -/

#print axioms Cascade.Transforms.ShearTransport.measurePreserving_of_hasFDerivAt_det_one
#print axioms Cascade.Transforms.ShearTransport.lintegral_of_measurePreserving
#print axioms Cascade.Transforms.ShearTransport.measurePreserving_inverse_of_leftInverse
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.delta_congr
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.delta_zero
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.apply_zero
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.apply_inverse
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.eq_of_apply_eq
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.inverse_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.bijective
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.contDiff_delta
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.differentiable_delta
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.contDiff_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.contDiff_inverse
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.measurable_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.measurable_inverse
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.hasFDerivAt_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.fderiv_delta_single
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.det_fderiv_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.log_abs_det_fderiv_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.measurePreserving_apply
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.measurePreserving_inverse
#print axioms Cascade.Transforms.ShearTransport.TriangularQuadLinearShear.lintegral_apply
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.bijective
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.measurable_apply
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.measurable_inverse
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.log_abs_det_fderiv
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.measurePreserving_apply
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.measurePreserving_inverse
#print axioms Cascade.Transforms.ShearTransport.QuadraticShear.lintegral_apply
#print axioms Cascade.Transforms.ShearTransport.inv_comp_run_comp
#print axioms Cascade.Transforms.ShearTransport.run_comp_inv_comp
#print axioms Cascade.Transforms.ShearTransport.bijective_run_comp
#print axioms Cascade.Transforms.ShearTransport.lintegral_run_comp_mp
#print axioms Cascade.Transforms.ShearTransport.map_run_comp_mp_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_run_comp_mp_eq
#print axioms Cascade.Transforms.ShearTransport.integral_run_comp_mp_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_run_comp_mp
#print axioms Cascade.Transforms.ShearTransport.inv_comp_mp_comp_run
#print axioms Cascade.Transforms.ShearTransport.mp_comp_run_inv_comp
#print axioms Cascade.Transforms.ShearTransport.bijective_mp_comp_run
#print axioms Cascade.Transforms.ShearTransport.lintegral_mp_comp_run
#print axioms Cascade.Transforms.ShearTransport.map_mp_comp_run_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_mp_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.integral_mp_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_mp_comp_run
#print axioms Cascade.Transforms.ShearTransport.run_comp_triShear_inverse
#print axioms Cascade.Transforms.ShearTransport.map_run_comp_triShear_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_run_comp_triShear_eq
#print axioms Cascade.Transforms.ShearTransport.integral_run_comp_triShear_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_in_frozen_transport_run_comp_triShear
#print axioms Cascade.Transforms.ShearTransport.triShear_comp_run_inverse
#print axioms Cascade.Transforms.ShearTransport.map_triShear_comp_run_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_triShear_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.integral_triShear_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_in_frozen_transport_triShear_comp_run
#print axioms Cascade.Transforms.ShearTransport.run_comp_shear_inverse
#print axioms Cascade.Transforms.ShearTransport.map_run_comp_shear_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_run_comp_shear_eq
#print axioms Cascade.Transforms.ShearTransport.integral_run_comp_shear_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_in_frozen_transport_comp_shear
#print axioms Cascade.Transforms.ShearTransport.shear_comp_run_inverse
#print axioms Cascade.Transforms.ShearTransport.map_shear_comp_run_base
#print axioms Cascade.Transforms.ShearTransport.totalMass_shear_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.integral_shear_comp_run_eq
#print axioms Cascade.Transforms.ShearTransport.bridge_in_frozen_transport_shear_comp_run
