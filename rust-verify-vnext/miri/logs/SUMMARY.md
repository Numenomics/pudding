# Miri results, regenerated from the raw logs by `scripts/summarize.py`

| Label | MIRIFLAGS | Tests | PASS | FAIL | UB | TIMEOUT | Sum of wall s |
|---|---|---|---|---|---|---|---|
| `certpdmp` | `-Zmiri-disable-isolation` | 13 | 6 | 1 | 1 | 5 | 2873 |
| `core` | `-Zmiri-disable-isolation` | 18 | 18 | 0 | 0 | 0 | 115 |
| `detfloat-certpdmp` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 36 |
| `detfloat-heavy-planner` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 0 | 0 | 0 | 1 | 600 |
| `detfloat-ir-lib` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 4 | 3 | 0 | 0 | 1 | 436 |
| `detfloat-ir-lib-long` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 1505 |
| `detfloat-ir-semantics` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 175 |
| `detfloat-ir-wiener` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 2 |
| `detfloat-sbi` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 7 |
| `gpu-harness-csir` | `` | 2 | 2 | 0 | 0 | 0 | 7 |
| `gpu-harness-sb` | `` | 13 | 13 | 0 | 0 | 0 | 200 |
| `gpu-harness-strict` | `-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check` | 13 | 13 | 0 | 0 | 0 | 176 |
| `gpu-harness-tb` | `-Zmiri-tree-borrows` | 13 | 13 | 0 | 0 | 0 | 308 |
| `gpu-pool-preempt50-seeds32` | `-Zmiri-preemption-rate=0.5 -Zmiri-many-seeds=0..32` | 5 | 5 | 0 | 0 | 0 | 212 |
| `gpu-pool-sb-seeds64` | `-Zmiri-many-seeds=0..64` | 6 | 6 | 0 | 0 | 0 | 975 |
| `gpu-pool-tb-seeds64` | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..64` | 5 | 5 | 0 | 0 | 0 | 544 |
| `gpu-vnext` | `-Zmiri-disable-isolation` | 5 | 3 | 0 | 1 | 1 | 464 |
| `gpu-vnext-own-pool` | `` | 2 | 2 | 0 | 0 | 0 | 24 |
| `head-gpu-harness-sb` | `` | 15 | 15 | 0 | 0 | 0 | 183 |
| `head-gpu-harness-tb` | `-Zmiri-tree-borrows` | 15 | 15 | 0 | 0 | 0 | 291 |
| `head-gpu-pool-sb-seeds16` | `-Zmiri-many-seeds=0..16` | 5 | 5 | 0 | 0 | 0 | 113 |
| `head-gpu-pool-tb-seeds16` | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..16` | 5 | 5 | 0 | 0 | 0 | 144 |
| `head-sbi-harness-scalar` | `` | 3 | 3 | 0 | 0 | 0 | 119 |
| `head-sbi-integer-step` | `` | 3 | 3 | 0 | 0 | 0 | 35 |
| `heavy-certpdmp` | `-Zmiri-disable-isolation` | 1 | 0 | 0 | 0 | 1 | 120 |
| `heavy-gpu` | `-Zmiri-disable-isolation` | 3 | 0 | 0 | 3 | 0 | 28 |
| `heavy-planner` | `-Zmiri-disable-isolation` | 3 | 0 | 1 | 0 | 2 | 265 |
| `heavy-sbi` | `-Zmiri-disable-isolation` | 5 | 0 | 0 | 0 | 5 | 600 |
| `heavy-wiener` | `-Zmiri-disable-isolation` | 1 | 0 | 0 | 0 | 1 | 120 |
| `ir-ddm` | `-Zmiri-disable-isolation` | 5 | 1 | 0 | 0 | 4 | 2032 |
| `ir-lib` | `-Zmiri-disable-isolation` | 19 | 15 | 4 | 0 | 0 | 495 |
| `ir-planner` | `-Zmiri-disable-isolation` | 6 | 5 | 0 | 0 | 1 | 1268 |
| `ir-semantics` | `-Zmiri-disable-isolation` | 4 | 3 | 1 | 0 | 0 | 60 |
| `ir-wiener` | `-Zmiri-disable-isolation` | 8 | 6 | 1 | 0 | 1 | 741 |
| `mutant-m1-both-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 102 |
| `mutant-m2-acquire-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 105 |
| `mutant-m3-release-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 119 |
| `mutant-m4-toctou-claim` | `-Zmiri-many-seeds=0..8` | 6 | 4 | 0 | 2 | 0 | 124 |
| `mutant-m5-valid-mask-off-by-one` | `-Zmiri-many-seeds=0..8` | 6 | 2 | 4 | 0 | 0 | 39 |
| `mutant-m6-release-wrong-bit` | `-Zmiri-many-seeds=0..8` | 6 | 4 | 1 | 0 | 1 | 1849 |
| `sbi` | `-Zmiri-disable-isolation` | 5 | 2 | 1 | 0 | 2 | 1157 |
| `sbi-harness-scalar` | `` | 3 | 3 | 0 | 0 | 0 | 138 |
| `tb-certpdmp` | `-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats` | 1 | 0 | 0 | 0 | 1 | 1200 |
| `tb-gpu-vnext` | `-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats` | 4 | 0 | 0 | 0 | 4 | 2400 |

## `certpdmp`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `certified_core_admission_refuses_rough_12d_admits_smooth_12d` | PASS | 79.9 | 0 |  |
| `certified_core_eight_schools_2d_box_conditional` | TIMEOUT | 420.0 | 124 |  |
| `certified_core_exp8x_exact_no_loose_corner_bug` | PASS | 8.3 | 0 |  |
| `rhee_glynn_ratio_unbiased_and_resumable` | FAIL | 65.2 | 101 | panic at `crates/numenomics-cert-pdmp/tests/cert_pdmp_tests.rs:387:5`: assertion `left == right` failed |
| `spdmp_1d_ray_taylor_zero_violations` | PASS | 269.9 | 0 |  |
| `spdmp_ising_2x2_exact_enumeration` | TIMEOUT | 420.0 | 124 |  |
| `spdmp_sparse_cholesky_analytic_log_barrier` | TIMEOUT | 420.0 | 124 |  |
| `spdmp_windowed_parallel_bit_identical_to_sequential` | UB | 310.9 | 1 | trying to retag from <21647946> for SharedReadWrite permission at alloc4884422[0x8], but that tag does not exist in the borrow stack for this location |
| `sticky_bps_coupled_gaussian_spike_and_slab` | TIMEOUT | 420.0 | 124 |  |
| `test_f3_theorem_a_multi_method_and_full_space_t1_restoration` | PASS | 29.2 | 0 |  |
| `test_f5_non_silent_failed_point_eval_refuses` | PASS | 6.1 | 0 |  |
| `test_f6_f7_f8_half_ln_2pi_and_realized_work_ratio` | PASS | 3.2 | 0 |  |
| `test_sparse_graph_ising_per_coord_vel_scale_invariance` | TIMEOUT | 420.0 | 124 |  |

## `core`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `borrowed_slice_local_oracle_compiles_and_runs_without_e0521` | PASS | 3.3 | 0 |  |
| `crown_os_quadratic_tail_bound_subnormal_q_and_log_space_mass_regressions` | PASS | 3.5 | 0 |  |
| `crown_os_verifier_mints_valid_and_rejects_tampered` | PASS | 5.5 | 0 |  |
| `golden_targets_gradients_and_jets_match_finite_differences` | PASS | 3.4 | 0 |  |
| `inference_result_enforces_guarantee_and_archive_layout` | PASS | 4.9 | 0 |  |
| `nuts_plan_and_token_prevent_counting_measure_forgery` | PASS | 4.8 | 0 |  |
| `philox4x32_10_salmon_2011_reference_vectors` | PASS | 4.4 | 0 |  |
| `philox_substreams_are_deterministic_and_independent_across_phases` | PASS | 37.8 | 0 |  |
| `plan_enforces_vulkan_shader_f64_and_bf16_unbypassably` | PASS | 3.3 | 0 |  |
| `plan_rejects_absolute_evidence_on_unknown_and_unnormalized` | PASS | 3.1 | 0 |  |
| `plan_rejects_counting_measure_on_nuts` | PASS | 4.0 | 0 |  |
| `plan_rejects_density_on_simulator_only_and_accepts_sbi` | PASS | 4.6 | 0 |  |
| `plan_rejects_fp64_on_gpu_webgpu_even_if_spoofed` | PASS | 3.1 | 0 |  |
| `prepare_parallel_rejects_caller_thread_only_and_serialized` | PASS | 3.0 | 0 |  |
| `stein_sos_verifier_mints_valid_and_rejects_tampered` | PASS | 7.8 | 0 |  |
| `stein_sos_verifier_rejects_unnormalizable_stein_operators` | PASS | 3.2 | 0 |  |
| `sync_oracle_parallel_prepare_and_worker_eval` | PASS | 3.2 | 0 |  |
| `uniform_f64_is_strictly_open_unit_interval` | PASS | 11.8 | 0 |  |

## `detfloat-certpdmp`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `rhee_glynn_ratio_unbiased_and_resumable` | PASS | 35.6 | 0 |  |

## `detfloat-heavy-planner`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `birthdays_back_sampling_recovers_exact_conditional_with_anticorrelation` | TIMEOUT | 600.0 | 124 |  |

## `detfloat-ir-lib`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `interval::tests::elementary_ops_contain_pointwise_results` | TIMEOUT | 420.0 | 124 |  |
| `scalar::tests::jet_chain_rules_match_finite_differences` | PASS | 4.9 | 0 |  |
| `special::tests::erf_matches_reference_values` | PASS | 6.9 | 0 |  |
| `special::tests::lgamma_and_polygamma_reference_values` | PASS | 4.7 | 0 |  |

## `detfloat-ir-lib-long`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `interval::tests::elementary_ops_contain_pointwise_results` | PASS | 1504.9 | 0 |  |

## `detfloat-ir-semantics`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `interval_enclosure_contains_point_values_on_composite_graph` | PASS | 175.0 | 0 |  |

## `detfloat-ir-wiener`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `zero_drift_entry_point_is_consistent` | PASS | 2.2 | 0 |  |

## `detfloat-sbi`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `test_f1_sqrt_alloc_integer_step_and_incumbent_caching` | PASS | 6.8 | 0 |  |

## `gpu-harness-csir`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `csir_candidates_ordinary_and_guard_inputs` | PASS | 3.2 | 0 |  |
| `csir_candidates_overflow_for_huge_cost_ratio` | PASS | 3.6 | 0 |  |

## `gpu-harness-sb`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `dekker_ops_accuracy_and_bit_digest` | PASS | 24.0 | 0 |  |
| `dekker_results_are_normalized` | PASS | 5.5 | 0 |  |
| `dekker_split_overflow_gives_nan_for_large_finite_operands` | PASS | 4.0 | 0 |  |
| `pool_capacity_one_handoff_is_race_free` | PASS | 3.2 | 0 |  |
| `pool_contended_stress_small` | PASS | 3.4 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 3.0 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 3.4 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 3.3 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 18.4 | 0 |  |
| `soa_get_out_of_range_particle_is_caught_by_debug_assert` | PASS | 3.8 | 0 |  |
| `soa_new_panics_instead_of_err_when_byte_len_overflows` | PASS | 3.1 | 0 |  |
| `soa_new_rejects_arithmetic_overflow` | PASS | 3.3 | 0 |  |
| `soa_stride_index_contract_grid` | PASS | 121.6 | 0 |  |

## `gpu-harness-strict`  (`MIRIFLAGS='-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `dekker_ops_accuracy_and_bit_digest` | PASS | 26.2 | 0 |  |
| `dekker_results_are_normalized` | PASS | 6.1 | 0 |  |
| `dekker_split_overflow_gives_nan_for_large_finite_operands` | PASS | 3.8 | 0 |  |
| `pool_capacity_one_handoff_is_race_free` | PASS | 3.6 | 0 |  |
| `pool_contended_stress_small` | PASS | 6.0 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 3.3 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 3.2 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 3.9 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 20.4 | 0 |  |
| `soa_get_out_of_range_particle_is_caught_by_debug_assert` | PASS | 5.2 | 0 |  |
| `soa_new_panics_instead_of_err_when_byte_len_overflows` | PASS | 3.1 | 0 |  |
| `soa_new_rejects_arithmetic_overflow` | PASS | 3.3 | 0 |  |
| `soa_stride_index_contract_grid` | PASS | 88.1 | 0 |  |

## `gpu-harness-tb`  (`MIRIFLAGS='-Zmiri-tree-borrows'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `dekker_ops_accuracy_and_bit_digest` | PASS | 57.4 | 0 |  |
| `dekker_results_are_normalized` | PASS | 8.4 | 0 |  |
| `dekker_split_overflow_gives_nan_for_large_finite_operands` | PASS | 4.6 | 0 |  |
| `pool_capacity_one_handoff_is_race_free` | PASS | 8.0 | 0 |  |
| `pool_contended_stress_small` | PASS | 8.8 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 4.4 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 6.4 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 4.1 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 26.6 | 0 |  |
| `soa_get_out_of_range_particle_is_caught_by_debug_assert` | PASS | 4.2 | 0 |  |
| `soa_new_panics_instead_of_err_when_byte_len_overflows` | PASS | 4.1 | 0 |  |
| `soa_new_rejects_arithmetic_overflow` | PASS | 6.5 | 0 |  |
| `soa_stride_index_contract_grid` | PASS | 164.9 | 0 |  |

## `gpu-pool-preempt50-seeds32`  (`MIRIFLAGS='-Zmiri-preemption-rate=0.5 -Zmiri-many-seeds=0..32'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | PASS | 41.3 | 0 |  |
| `pool_contended_stress_small` | PASS | 48.2 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 38.8 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 41.0 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 43.2 | 0 |  |

## `gpu-pool-sb-seeds64`  (`MIRIFLAGS='-Zmiri-many-seeds=0..64'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | PASS | 78.2 | 0 | (6 runs, all PASS) |
| `pool_contended_stress_small` | PASS | 87.9 | 0 | (6 runs, all PASS) |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 76.0 | 0 | (6 runs, all PASS) |
| `pool_guard_moves_across_threads` | PASS | 79.2 | 0 | (6 runs, all PASS) |
| `pool_shared_guard_concurrent_reads` | PASS | 80.1 | 0 | (6 runs, all PASS) |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 573.9 | 0 | (5 runs, all PASS) |

## `gpu-pool-tb-seeds64`  (`MIRIFLAGS='-Zmiri-tree-borrows -Zmiri-many-seeds=0..64'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | PASS | 107.7 | 0 |  |
| `pool_contended_stress_small` | PASS | 118.9 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 102.5 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 105.8 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 109.2 | 0 |  |

## `gpu-vnext`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `batched_block_csir_recovers_exact_moments_and_unbiased_z_across_100_blocks` | UB | 3.8 | 1 | trying to retag from <178373> for SharedReadWrite permission at alloc53658[0x8], but that tag does not exist in the borrow stack for this location |
| `free_width_profiler_returns_valid_curve_and_finite_optimal_width` | TIMEOUT | 420.0 | 124 |  |
| `lock_free_scratch_pool_concurrent_stress_zero_deadlocks` | PASS | 15.0 | 0 |  |
| `soa_layout_alignment_and_aos_roundtrip_parity` | PASS | 8.3 | 0 |  |
| `wgsl_shaders_validate_and_dekker_double_float_matches_f64` | PASS | 16.6 | 0 |  |

## `gpu-vnext-own-pool`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `lock_free_scratch_pool_concurrent_stress_zero_deadlocks` | PASS | 13.5 | 0 |  |
| `soa_layout_alignment_and_aos_roundtrip_parity` | PASS | 10.9 | 0 |  |

## `head-gpu-harness-sb`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `csir_candidates_ordinary_and_guard_inputs` | PASS | 5.2 | 0 |  |
| `csir_candidates_overflow_for_huge_cost_ratio` | PASS | 6.3 | 0 |  |
| `dekker_ops_accuracy_and_bit_digest` | PASS | 24.7 | 0 |  |
| `dekker_results_are_normalized` | PASS | 4.8 | 0 |  |
| `dekker_split_overflow_gives_nan_for_large_finite_operands` | PASS | 3.5 | 0 |  |
| `pool_capacity_one_handoff_is_race_free` | PASS | 6.3 | 0 |  |
| `pool_contended_stress_small` | PASS | 3.6 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 3.1 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 3.2 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 4.7 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 21.2 | 0 |  |
| `soa_get_out_of_range_particle_is_caught_by_debug_assert` | PASS | 3.7 | 0 |  |
| `soa_new_panics_instead_of_err_when_byte_len_overflows` | PASS | 3.2 | 0 |  |
| `soa_new_rejects_arithmetic_overflow` | PASS | 3.1 | 0 |  |
| `soa_stride_index_contract_grid` | PASS | 86.7 | 0 |  |

## `head-gpu-harness-tb`  (`MIRIFLAGS='-Zmiri-tree-borrows'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `csir_candidates_ordinary_and_guard_inputs` | PASS | 4.9 | 0 |  |
| `csir_candidates_overflow_for_huge_cost_ratio` | PASS | 5.9 | 0 |  |
| `dekker_ops_accuracy_and_bit_digest` | PASS | 45.6 | 0 |  |
| `dekker_results_are_normalized` | PASS | 5.6 | 0 |  |
| `dekker_split_overflow_gives_nan_for_large_finite_operands` | PASS | 6.4 | 0 |  |
| `pool_capacity_one_handoff_is_race_free` | PASS | 4.6 | 0 |  |
| `pool_contended_stress_small` | PASS | 4.4 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 5.8 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 4.1 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 3.8 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 26.2 | 0 |  |
| `soa_get_out_of_range_particle_is_caught_by_debug_assert` | PASS | 3.9 | 0 |  |
| `soa_new_panics_instead_of_err_when_byte_len_overflows` | PASS | 4.0 | 0 |  |
| `soa_new_rejects_arithmetic_overflow` | PASS | 5.9 | 0 |  |
| `soa_stride_index_contract_grid` | PASS | 159.9 | 0 |  |

## `head-gpu-pool-sb-seeds16`  (`MIRIFLAGS='-Zmiri-many-seeds=0..16'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | PASS | 22.2 | 0 |  |
| `pool_contended_stress_small` | PASS | 22.8 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 22.8 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 21.7 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 23.4 | 0 |  |

## `head-gpu-pool-tb-seeds16`  (`MIRIFLAGS='-Zmiri-tree-borrows -Zmiri-many-seeds=0..16'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | PASS | 29.3 | 0 |  |
| `pool_contended_stress_small` | PASS | 31.3 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 27.7 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 27.9 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 27.5 | 0 |  |

## `head-sbi-harness-scalar`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `conformal_order_rank_contract_grid` | PASS | 108.8 | 0 |  |
| `sqrt_alloc_ordinary_and_guard_inputs` | PASS | 4.2 | 0 |  |
| `sqrt_alloc_overflows_for_large_finite_inputs` | PASS | 6.0 | 0 |  |

## `head-sbi-integer-step`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `integer_step_guards_and_ties` | PASS | 6.8 | 0 |  |
| `integer_step_is_the_discrete_argmin` | PASS | 18.3 | 0 |  |
| `integer_step_overflows_for_large_finite_inputs` | PASS | 10.2 | 0 |  |

## `heavy-certpdmp`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `spdmp_million_dim_implicit_lattice_under_64mb` | TIMEOUT | 120.0 | 124 |  |

## `heavy-gpu`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `persistent_chees_hmc_recovers_20d_rosenbrock_exact_moments` | UB | 14.4 | 1 | trying to retag from <1039149> for SharedReadWrite permission at alloc195347[0x8], but that tag does not exist in the borrow stack for this location |
| `persistent_chees_hmc_recovers_ill_conditioned_gaussian_fp64_and_mixed_f32` | UB | 10.9 | 1 | trying to retag from <637738> for SharedReadWrite permission at alloc133711[0x8], but that tag does not exist in the borrow stack for this location |
| `waste_free_tempered_smc_recovers_exact_log_z_and_bimodal_weights` | UB | 3.2 | 1 | trying to retag from <154560> for SharedReadWrite permission at alloc49142[0x8], but that tag does not exist in the borrow stack for this location |

## `heavy-planner`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `birthdays_back_sampling_recovers_exact_conditional_with_anticorrelation` | FAIL | 25.1 | 101 | panic at `crates/numenomics-ir/tests/planner.rs:265:9`: assertion failed: (full[0] - theta[0]).abs() == 0.0 && (full[1] - theta[1]).abs() == 0.0 |
| `hmm_contraction_matches_enumeration_and_ffbs_frequencies` | TIMEOUT | 120.0 | 124 |  |
| `ordered_cutpoint_restoration_has_exact_moments` | TIMEOUT | 120.0 | 124 |  |

## `heavy-sbi`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `test_cap_end_to_end_block_csir_prior_shift_and_self_distillation` | TIMEOUT | 120.0 | 124 |  |
| `test_cap_student_t_and_rqs_normalization_parity` | TIMEOUT | 120.0 | 124 |  |
| `test_lc2st_catches_miscalibrated_and_passes_calibrated` | TIMEOUT | 120.0 | 124 |  |
| `test_tailflow_heavy_tail_base_vs_gaussian_collapse` | TIMEOUT | 120.0 | 124 |  |
| `test_tailflow_zero_retrain_prior_shift_and_ood_refinement` | TIMEOUT | 120.0 | 124 |  |

## `heavy-wiener`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `cached_log_drift_integration_matches_brute_force` | TIMEOUT | 120.0 | 124 |  |

## `ir-ddm`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `ddm_lifts_to_l2_with_person_plates` | TIMEOUT | 420.0 | 124 |  |
| `ddm_oracle_semantics` | TIMEOUT | 420.0 | 124 |  |
| `ddm_planner_charts_walls_collapses_drift_and_keeps_beta_global` | TIMEOUT | 420.0 | 124 |  |
| `sexp_parser_handles_real_mir_and_errors` | TIMEOUT | 420.0 | 124 |  |
| `unsupported_statements_lower_the_level_honestly` | PASS | 352.3 | 0 |  |

## `ir-lib`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `graph::expr::tests::affine_decomposition_is_exact` | PASS | 6.7 | 0 |  |
| `interval::tests::composite_factor_containment` | PASS | 12.1 | 0 |  |
| `interval::tests::constructor_rejects_empty_and_nan` | PASS | 4.7 | 0 |  |
| `interval::tests::elementary_ops_contain_pointwise_results` | FAIL | 9.4 | 101 | panic at `crates/numenomics-ir/src/interval.rs:662:17`: assertion failed: p.powi(-2).contains(x.powi(-2)) |
| `interval::tests::logsumexp_enclosure` | PASS | 7.2 | 0 |  |
| `interval::tests::ray_taylor_model_contains_samples` | PASS | 7.0 | 0 |  |
| `linalg::tests::cholesky_solves_spd_system` | PASS | 294.9 | 0 |  |
| `scalar::tests::jet_chain_rules_match_finite_differences` | FAIL | 6.9 | 101 | panic at `crates/numenomics-ir/src/scalar.rs:552:13`: assertion failed: (j.v - ff(x0)).abs() < 1e-14 |
| `scalar::tests::jet_logsumexp_derivatives` | PASS | 4.9 | 0 |  |
| `schema::tests::log_det_jacobian_is_exact` | PASS | 5.3 | 0 |  |
| `schema::tests::transforms_roundtrip` | PASS | 7.2 | 0 |  |
| `special::tests::adaptive_quadrature_gaussian` | PASS | 6.0 | 0 |  |
| `special::tests::erf_matches_reference_values` | FAIL | 6.2 | 101 | panic at `crates/numenomics-ir/src/special.rs:440:13`: erf(0.5)=0.5204998778130469 vs 0.5204998778130465 |
| `special::tests::gauss_legendre_integrates_polynomials_exactly` | PASS | 5.5 | 0 |  |
| `special::tests::lgamma_and_polygamma_reference_values` | FAIL | 4.5 | 101 | panic at `crates/numenomics-ir/src/special.rs:450:9`: assertion failed: lgamma(1.0).abs() < 4e-15 |
| `wiener::tests::density_integrates_to_hitting_probability` | PASS | 71.2 | 0 |  |
| `wiener::tests::interval_series_encloses_point_values` | PASS | 19.8 | 0 |  |
| `wiener::tests::series_derivatives_match_finite_differences` | PASS | 9.0 | 0 |  |
| `wiener::tests::small_and_large_time_series_agree` | PASS | 6.1 | 0 |  |

## `ir-planner`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `birthdays_hoisting_and_schur_collapse_equal_dense_marginal` | PASS | 157.6 | 0 |  |
| `flat_ordinal_prefix_uniform_fast_path_exact` | PASS | 387.7 | 0 |  |
| `motorcycle_collapses_mean_gp_exactly_and_keeps_noise_gp` | PASS | 211.4 | 0 |  |
| `ordered_cutpoint_prefix_integration_matches_quadrature` | TIMEOUT | 420.0 | 124 |  |
| `plan_serializes_and_round_trips` | PASS | 79.5 | 0 |  |
| `semidefinite_rw1_prior_schur_marginal_matches_exact` | PASS | 12.0 | 0 |  |

## `ir-semantics`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `interval_enclosure_contains_point_values_on_composite_graph` | FAIL | 22.3 | 101 | panic at `crates/numenomics-ir/tests/semantics.rs:162:9`: point boxes stay tight: Interval { lo: -inf, hi: inf } |
| `opaque_leaves_fail_honestly_for_missing_extensions` | PASS | 5.4 | 0 |  |
| `ray_taylor_model_encloses_the_ray` | PASS | 22.6 | 0 |  |
| `taylor_jet_and_gradient_match_finite_differences` | PASS | 10.0 | 0 |  |

## `ir-wiener`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `cached_series_reproduces_direct_likelihood` | PASS | 26.2 | 0 |  |
| `cmdstan_compat_port_matches_cmdstan_2_40_to_1e12` | PASS | 21.2 | 0 |  |
| `exact_series_matches_cmdstan_up_to_cmdstan_truncation` | PASS | 23.5 | 0 |  |
| `exact_series_matches_mpmath_to_1e12` | PASS | 21.7 | 0 |  |
| `girsanov_collapse_matches_direct_quadrature_both_signs_and_near_wall` | TIMEOUT | 420.0 | 124 |  |
| `girsanov_collapse_matches_mpmath_to_1e12` | PASS | 12.6 | 0 |  |
| `trial_varying_wiener_collapse_and_multiple_links_match_quadrature` | PASS | 211.7 | 0 |  |
| `zero_drift_entry_point_is_consistent` | FAIL | 3.8 | 101 | panic at `crates/numenomics-ir/tests/common/mod.rs:18:5`: zero drift: -1.9204917178771148 vs -1.9204917178771113 (err 3.553e-15, tol 1.0e-15) |

## `mutant-m1-both-relaxed`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | UB | 2.5 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `[u64; 4]` on thread `unnamed-3` at alloc81237 |
| `pool_contended_stress_small` | UB | 4.1 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag write of type `std::vec::Vec<usize>` on thread `unnamed-3` at alloc8099 |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 8.9 | 0 |  |
| `pool_guard_moves_across_threads` | UB | 3.4 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `std::vec::Vec<u32>` on thread `pool_guard_move` at alloc8 |
| `pool_shared_guard_concurrent_reads` | PASS | 10.3 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 72.4 | 0 |  |

## `mutant-m2-acquire-relaxed`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | UB | 2.9 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `[u64; 4]` on thread `unnamed-3` at alloc81256 |
| `pool_contended_stress_small` | UB | 2.8 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag write of type `std::vec::Vec<usize>` on thread `unnamed-3` at alloc8101 |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 11.3 | 0 |  |
| `pool_guard_moves_across_threads` | UB | 2.6 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `std::vec::Vec<u32>` on thread `pool_guard_move` at alloc8 |
| `pool_shared_guard_concurrent_reads` | PASS | 12.4 | 0 | (summary.tsv said FAIL) |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 73.4 | 0 |  |

## `mutant-m3-release-relaxed`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | UB | 4.6 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `[u64; 4]` on thread `unnamed-3` at alloc81276 |
| `pool_contended_stress_small` | UB | 4.1 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag write of type `std::vec::Vec<usize>` on thread `unnamed-3` at alloc8101 |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 13.1 | 0 |  |
| `pool_guard_moves_across_threads` | UB | 2.7 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `std::vec::Vec<u32>` on thread `pool_guard_move` at alloc8 |
| `pool_shared_guard_concurrent_reads` | PASS | 13.3 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 80.9 | 0 | (summary.tsv said FAIL) |

## `mutant-m4-toctou-claim`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | UB | 10.6 | 1 | Data race detected between (1) retag write on thread `unnamed-2` and (2) retag read of type `[u64; 4]` on thread `unnamed-3` at alloc262831 |
| `pool_contended_stress_small` | UB | 3.0 | 1 | not granting access to tag <147308> because that would remove [SharedReadOnly for <146652>] which is strongly protected (i.e. it is in use as a functi |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 12.6 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 11.9 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 10.0 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | PASS | 76.4 | 0 |  |

## `mutant-m5-valid-mask-off-by-one`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | FAIL | 6.7 | 101 | panic at `crates/numenomics-gpu/src/vnext_soa.rs:610:28`: index out of bounds: the len is 1 but the index is 1 |
| `pool_contended_stress_small` | FAIL | 3.4 | 101 | panic at `crates/numenomics-gpu/src/vnext_soa.rs:623:32`: index out of bounds: the len is 2 but the index is 2 |
| `pool_forgotten_guard_leaks_slot_only` | FAIL | 2.9 | 101 | panic at `crates/numenomics-gpu/tests/miri_vnext_soa.rs:234:5`: assertion failed: pool.try_acquire().is_none() |
| `pool_guard_moves_across_threads` | PASS | 11.2 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 11.6 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | FAIL | 2.9 | 101 | panic at `crates/numenomics-gpu/tests/miri_vnext_soa.rs:50:9`: exhausted pool must return None |

## `mutant-m6-release-wrong-bit`  (`MIRIFLAGS='-Zmiri-many-seeds=0..8'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `pool_capacity_one_handoff_is_race_free` | TIMEOUT | 1800.0 | 124 |  |
| `pool_contended_stress_small` | PASS | 13.8 | 0 |  |
| `pool_forgotten_guard_leaks_slot_only` | PASS | 11.0 | 0 |  |
| `pool_guard_moves_across_threads` | PASS | 10.8 | 0 |  |
| `pool_shared_guard_concurrent_reads` | PASS | 9.3 | 0 |  |
| `pool_single_thread_exhaust_release_reacquire` | FAIL | 4.1 | 101 | panic at `crates/numenomics-gpu/tests/miri_vnext_soa.rs:70:36`: released slot is free again |

## `sbi`  (`MIRIFLAGS='-Zmiri-disable-isolation'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `test_adapter_defensive_mixture_and_budget_laws` | PASS | 296.4 | 0 |  |
| `test_f1_sqrt_alloc_integer_step_and_incumbent_caching` | FAIL | 5.7 | 101 | panic at `crates/numenomics-sbi/tests/sbi_proofs.rs:897:9`: assertion `left == right` failed |
| `test_f4_strict_defensive_lambda_and_prior_defensive` | TIMEOUT | 420.0 | 124 |  |
| `test_split_conformal_500_exchangeable_coverage_and_edge_cases` | PASS | 14.6 | 0 |  |
| `test_tailflow_multifidelity_coupled_control_variate_and_neyman` | TIMEOUT | 420.0 | 124 |  |

## `sbi-harness-scalar`  (`MIRIFLAGS=''`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `conformal_order_rank_contract_grid` | PASS | 120.9 | 0 |  |
| `sqrt_alloc_ordinary_and_guard_inputs` | PASS | 8.9 | 0 |  |
| `sqrt_alloc_overflows_for_large_finite_inputs` | PASS | 7.8 | 0 |  |

## `tb-certpdmp`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `spdmp_windowed_parallel_bit_identical_to_sequential` | TIMEOUT | 1200.0 | 124 |  |

## `tb-gpu-vnext`  (`MIRIFLAGS='-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats'`)

| Test | Status | Wall s | Exit | Note |
|---|---|---|---|---|
| `batched_block_csir_recovers_exact_moments_and_unbiased_z_across_100_blocks` | TIMEOUT | 600.0 | 124 |  |
| `persistent_chees_hmc_recovers_20d_rosenbrock_exact_moments` | TIMEOUT | 600.0 | 124 |  |
| `persistent_chees_hmc_recovers_ill_conditioned_gaussian_fp64_and_mixed_f32` | TIMEOUT | 600.0 | 124 |  |
| `waste_free_tempered_smc_recovers_exact_log_z_and_bimodal_weights` | TIMEOUT | 600.0 | 124 |  |
