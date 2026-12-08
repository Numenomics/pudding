import Cascade.Transform
import Cascade.DefensiveIS
import Cascade.Rng
import Cascade.Sanity
import Cascade.Leapfrog
import Cascade.TemperedSmc
import Cascade.SuwaTodo
import Cascade.DelayedAcceptance
import Cascade.Milestone2Sanity
import Cascade.MamsGeometry
import Cascade.MamsInvariance
import Cascade.Walnuts
import Cascade.NutsOrbit
import Cascade.Milestone3Sanity
import Cascade.StickyZigZag
import Cascade.CrownCert
import Cascade.SteinSosCert
import Cascade.Milestone4Sanity
import Cascade.WalnutsNutsBridge
import Cascade.StickyZigZagCoupled
import Cascade.CertFloatingPoint
import Cascade.Milestone5Sanity

/-!
# Axiom audit

Imports every theorem module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No
`sorryAx`, no custom axiom, and no `Lean.ofReduceBool` (native code) may appear.
Each audited theorem has exactly the type of its frozen `Cascade.Spec` statement.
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
#print axioms Cascade.TemperedSmc.tempered_smc_zhat_unbiased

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
