import CascadeVNext.TceEvidence
import CascadeVNext.CoupledLag
import CascadeVNext.StateGraphMbar
import CascadeVNext.StateGraphGls
import CascadeVNext.IltTransport
import CascadeVNext.BlockCsir
import CascadeVNext.CdoKinetic
import CascadeVNext.PoeBridge
import CascadeVNext.DekkerDoubleFloat
import CascadeVNext.VerletReversibility
import CascadeVNext.SpdmpCarryover
import CascadeVNext.Sanity2

/-!
# Axiom audit, Cascade vNext Phase 2

Imports every Phase 2 proof module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`,
no custom axiom and no `Lean.ofReduceBool` (native code) may appear.

Each audited theorem `CascadeVNext.X` has exactly the type of its frozen statement
`CascadeVNext.Spec2.X` in `Phase2Spec.lean`.
-/

/-! ## 1. `TceEvidence.lean` (13) -/

#print axioms CascadeVNext.smc_frozen_feynman_kac
#print axioms CascadeVNext.smc_frozen_unbiased
#print axioms CascadeVNext.smc_init_iid
#print axioms CascadeVNext.resample_move_of_marginals
#print axioms CascadeVNext.systematic_expected_offspring
#print axioms CascadeVNext.tempered_flow
#print axioms CascadeVNext.smc_tempered_unbiased
#print axioms CascadeVNext.island_mean_unbiased
#print axioms CascadeVNext.island_log_mean
#print axioms CascadeVNext.depth0_fresh_unbiased
#print axioms CascadeVNext.depth0_pilot_reuse_biased
#print axioms CascadeVNext.completion_conditioning_biased
#print axioms CascadeVNext.smc_valid_ladder_witness

/-! ## 2. `CoupledLag.lean` (8) -/

#print axioms CascadeVNext.bc_count_exact
#print axioms CascadeVNext.bc_count_lag_one
#print axioms CascadeVNext.coupled_lag_telescope
#print axioms CascadeVNext.coupled_single_sum_eq_time_average
#print axioms CascadeVNext.coupled_weights_telescope
#print axioms CascadeVNext.coupled_weights_limit
#print axioms CascadeVNext.coupled_unbiased_bounded_meeting
#print axioms CascadeVNext.tv_term_count

/-! ## 3. `StateGraphMbar.lean` (8) -/

#print axioms CascadeVNext.mbar_weight_shift_invariant
#print axioms CascadeVNext.mbar_objective_shift_invariant
#print axioms CascadeVNext.mbar_objective_hasDerivAt
#print axioms CascadeVNext.mbar_selfconsistent_minimizes
#print axioms CascadeVNext.mbar_minimizer_selfconsistent
#print axioms CascadeVNext.mbar_fixed_point_form
#print axioms CascadeVNext.mbar_unsampled_recovery
#print axioms CascadeVNext.mbar_selfconsistent_witness

/-! ## 4. `StateGraphGls.lean` (9) -/

#print axioms CascadeVNext.gls_laplacian_eq_normal
#print axioms CascadeVNext.gls_residual_orthogonal
#print axioms CascadeVNext.gls_pythagoras
#print axioms CascadeVNext.gls_normal_equations_optimal
#print axioms CascadeVNext.gls_minimizer_normal
#print axioms CascadeVNext.gls_gauss_markov
#print axioms CascadeVNext.gls_zero_residual_iff
#print axioms CascadeVNext.gls_conservative_zero_holonomy
#print axioms CascadeVNext.gls_triangle_witness

/-! ## 5. `IltTransport.lean` (15) -/

#print axioms CascadeVNext.ilt_scale_pos
#print axioms CascadeVNext.ilt_scale_prior_dominated
#print axioms CascadeVNext.ilt_x_affine
#print axioms CascadeVNext.ilt_eps_x_inverse
#print axioms CascadeVNext.ilt_joint_bijective
#print axioms CascadeVNext.ilt_block_jacobian_det
#print axioms CascadeVNext.ilt_log_det
#print axioms CascadeVNext.ilt_pullback_integral
#print axioms CascadeVNext.ilt_dln_scale
#print axioms CascadeVNext.ilt_anchor_valid_witness
#print axioms CascadeVNext.exp_wall_bijection
#print axioms CascadeVNext.exp_wall_deriv
#print axioms CascadeVNext.exp_wall_pullback
#print axioms CascadeVNext.wall_ilt_composite_bijective
#print axioms CascadeVNext.wall_ilt_log_jacobian

/-! ## 6. `BlockCsir.lean` (4) -/

#print axioms CascadeVNext.block_csir_invariant
#print axioms CascadeVNext.block_csir_fresh_evidence_unbiased
#print axioms CascadeVNext.block_csir_incumbent_bias
#print axioms CascadeVNext.block_csir_state_dependent_k_breaks

/-! ## 7. `CdoKinetic.lean` (11) -/

#print axioms CascadeVNext.cdo_sweep_invariant
#print axioms CascadeVNext.cdo_production_invariant
#print axioms CascadeVNext.cdo_budget_prefix
#print axioms CascadeVNext.lifted_ordinal_acc_range
#print axioms CascadeVNext.lifted_ordinal_skew_balance
#print axioms CascadeVNext.lifted_ordinal_global_balance
#print axioms CascadeVNext.suwa_todo_row_sum
#print axioms CascadeVNext.suwa_todo_col_sum
#print axioms CascadeVNext.suwa_todo_global_balance
#print axioms CascadeVNext.suwa_todo_rejection_free
#print axioms CascadeVNext.suwa_todo_perm_balance

/-! ## 8. `PoeBridge.lean` (5) -/

#print axioms CascadeVNext.poe_log_alpha_ratio
#print axioms CascadeVNext.poe_quadratic_completion
#print axioms CascadeVNext.poe_c_alpha_nonneg
#print axioms CascadeVNext.poe_bridge_unbiased
#print axioms CascadeVNext.poe_bridge_batch_unbiased

/-! ## 9. `DekkerDoubleFloat.lean` (14) -/

#print axioms CascadeVNext.rn_error_representable
#print axioms CascadeVNext.sterbenz
#print axioms CascadeVNext.quick_two_sum_exact
#print axioms CascadeVNext.two_sum_exact
#print axioms CascadeVNext.df_add_error_identity
#print axioms CascadeVNext.df_add_single_exact
#print axioms CascadeVNext.df_sub_single_exact
#print axioms CascadeVNext.df_normalized_sign
#print axioms CascadeVNext.df_lt_exact_sign
#print axioms CascadeVNext.df_lt_single_exact
#print axioms CascadeVNext.df_lt_exact_of_small_error
#print axioms CascadeVNext.from_f64_exact_iff
#print axioms CascadeVNext.from_f64_truncates
#print axioms CascadeVNext.exists_isRN

/-! ## 10. `VerletReversibility.lean` (7) -/

#print axioms CascadeVNext.verlet_rollout_eq_iterate
#print axioms CascadeVNext.verlet_step_reversible
#print axioms CascadeVNext.verlet_rollout_reversible
#print axioms CascadeVNext.verlet_volume_preserving
#print axioms CascadeVNext.verlet_direction_dependent_not_reversible
#print axioms CascadeVNext.mh_involution_invariant
#print axioms CascadeVNext.verlet_mh_exact

/-! ## 11. `SpdmpCarryover.lean` (13) -/

#print axioms CascadeVNext.sched_eval_stable
#print axioms CascadeVNext.sched_round_eq_sequential
#print axioms CascadeVNext.sched_greedy_two_hop_independent
#print axioms CascadeVNext.sched_commute
#print axioms CascadeVNext.sched_two_hop_iff
#print axioms CascadeVNext.sched_two_hop_read_noncommute
#print axioms CascadeVNext.sticky_flux_normalizer
#print axioms CascadeVNext.sticky_release_density_eq_flux
#print axioms CascadeVNext.sticky_release_density_normalized
#print axioms CascadeVNext.sticky_release_survival
#print axioms CascadeVNext.sticky_release_sampler
#print axioms CascadeVNext.sticky_boundary_balance
#print axioms CascadeVNext.sticky_gaussian_release_unbalanced

/-! ## 12. `Sanity2.lean` (5 witnesses) -/

#print axioms CascadeVNext.Sanity2.df_contract_witness
#print axioms CascadeVNext.Sanity2.coupled_meeting_witness
#print axioms CascadeVNext.Sanity2.gauss_markov_hypotheses
#print axioms CascadeVNext.Sanity2.poe_bridge_hypotheses
#print axioms CascadeVNext.Sanity2.greedy_selection_witness
