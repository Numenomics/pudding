import CascadeVNext.GirsanovWiener
import CascadeVNext.SchurHoisting
import CascadeVNext.OrdinalAndWalls
import CascadeVNext.CertifiedCore
import CascadeVNext.Spdmp
import CascadeVNext.SbiCalibration
import CascadeVNext.Sanity

/-!
# Axiom audit, Cascade vNext Phase 1

Imports every proof module and prints the axioms behind every exported theorem.
Each must depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`,
no custom axiom and no `Lean.ofReduceBool` (native code) may appear.

Each audited theorem `CascadeVNext.<Module>.X` has exactly the type of its frozen
statement `CascadeVNext.Spec.X` in `Phase1Spec.lean`.
-/

/-! ## 1. `GirsanovWiener.lean` -/

#print axioms CascadeVNext.GirsanovWiener.normalLpdf_eq_log_gaussianPDF
#print axioms CascadeVNext.GirsanovWiener.drift_quadratic_exact
#print axioms CascadeVNext.GirsanovWiener.cache_sufficient
#print axioms CascadeVNext.GirsanovWiener.girsanov_square_completion
#print axioms CascadeVNext.GirsanovWiener.girsanov_marginal
#print axioms CascadeVNext.GirsanovWiener.girsanov_marginal_gaussian_form
#print axioms CascadeVNext.GirsanovWiener.girsanov_restoration_density
#print axioms CascadeVNext.GirsanovWiener.girsanov_restore_map

/-! ## 2. `SchurHoisting.lean` -/

#print axioms CascadeVNext.SchurHoisting.hoist_stats
#print axioms CascadeVNext.SchurHoisting.hoisted_eq_per_row
#print axioms CascadeVNext.SchurHoisting.per_row_eq_loglik
#print axioms CascadeVNext.SchurHoisting.hoisted_eq_full_likelihood
#print axioms CascadeVNext.SchurHoisting.gaussian_marginal
#print axioms CascadeVNext.SchurHoisting.gaussian_conditional_mean
#print axioms CascadeVNext.SchurHoisting.gaussian_conditional_density
#print axioms CascadeVNext.SchurHoisting.gaussian_conditional_normalized
#print axioms CascadeVNext.SchurHoisting.woodbury_inverse
#print axioms CascadeVNext.SchurHoisting.woodbury_quadform
#print axioms CascadeVNext.SchurHoisting.woodbury_det
#print axioms CascadeVNext.SchurHoisting.gp_f_collapse
#print axioms CascadeVNext.SchurHoisting.hoisted_schur_eq_dense_marginal

/-! ## 3. `OrdinalAndWalls.lean` -/

#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_bijection
#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_deriv
#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_support
#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_subst
#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_log_jacobian
#print axioms CascadeVNext.OrdinalAndWalls.wall_chart_pullback
#print axioms CascadeVNext.OrdinalAndWalls.prefix_nonneg
#print axioms CascadeVNext.OrdinalAndWalls.prefix_mono
#print axioms CascadeVNext.OrdinalAndWalls.prefix_hasDerivAt
#print axioms CascadeVNext.OrdinalAndWalls.prefix_pos
#print axioms CascadeVNext.OrdinalAndWalls.prefix_backward_normalized
#print axioms CascadeVNext.OrdinalAndWalls.prefix_telescoping
#print axioms CascadeVNext.OrdinalAndWalls.prefix_uniform
#print axioms CascadeVNext.OrdinalAndWalls.interval_add_sound
#print axioms CascadeVNext.OrdinalAndWalls.interval_sub_sound
#print axioms CascadeVNext.OrdinalAndWalls.interval_neg_sound
#print axioms CascadeVNext.OrdinalAndWalls.interval_mul_sound
#print axioms CascadeVNext.OrdinalAndWalls.interval_sq_sound
#print axioms CascadeVNext.OrdinalAndWalls.interval_exp_sound

/-! ## 4. `CertifiedCore.lean` -/

#print axioms CascadeVNext.CertifiedCore.cell_mass_enclosure
#print axioms CascadeVNext.CertifiedCore.tv_test_functions
#print axioms CascadeVNext.CertifiedCore.tv_all_events
#print axioms CascadeVNext.CertifiedCore.tv_cells
#print axioms CascadeVNext.CertifiedCore.tv_restoration
#print axioms CascadeVNext.CertifiedCore.tv_bound_range
#print axioms CascadeVNext.CertifiedCore.theoremA_lower
#print axioms CascadeVNext.CertifiedCore.theoremA_attained
#print axioms CascadeVNext.CertifiedCore.theoremA_cell_local_lower
#print axioms CascadeVNext.CertifiedCore.theoremA_cell_local_attained
#print axioms CascadeVNext.CertifiedCore.theoremB_popoviciu
#print axioms CascadeVNext.CertifiedCore.theoremB_unbiased
#print axioms CascadeVNext.CertifiedCore.theoremB_stratified
#print axioms CascadeVNext.CertifiedCore.theoremB_proportional
#print axioms CascadeVNext.CertifiedCore.theoremB_hoeffding
#print axioms CascadeVNext.CertifiedCore.work_ratio_h
#print axioms CascadeVNext.CertifiedCore.work_ratio_clamp
#print axioms CascadeVNext.CertifiedCore.work_ratio_N

/-! ## 5. `Spdmp.lean` -/

#print axioms CascadeVNext.Spdmp.barrier_rate_is_energy_slope
#print axioms CascadeVNext.Spdmp.barrier_time_solves
#print axioms CascadeVNext.Spdmp.barrier_time_unique
#print axioms CascadeVNext.Spdmp.barrier_never_hits
#print axioms CascadeVNext.Spdmp.ising_face_flux_balance
#print axioms CascadeVNext.Spdmp.ising_release_rate
#print axioms CascadeVNext.Spdmp.ising_face_flux_balance_engine
#print axioms CascadeVNext.Spdmp.ising_slab_partial
#print axioms CascadeVNext.Spdmp.ising_ray_rate_affine
#print axioms CascadeVNext.Spdmp.lookahead_bound
#print axioms CascadeVNext.Spdmp.lookahead_unit_speed

/-! ## 6. `SbiCalibration.lean` -/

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

/-! ## Anti-vacuity witnesses (`Sanity.lean`) -/

#print axioms CascadeVNext.Sanity.wiener_valid
#print axioms CascadeVNext.Sanity.cholesky_witness
#print axioms CascadeVNext.Sanity.outwardRounding
#print axioms CascadeVNext.Sanity.exchangeable_witness
#print axioms CascadeVNext.Sanity.capstone_hypotheses
#print axioms CascadeVNext.Sanity.tv_hypotheses
