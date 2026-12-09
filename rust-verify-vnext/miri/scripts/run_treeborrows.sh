#!/usr/bin/env bash
# Stage B6: follow-up on the rows that default Miri (Stacked Borrows) reported as UB in the
# crate suites. Every one of those reports is inside crossbeam-epoch 0.9.21
# (`internal.rs:567`, the intrusive-list `element_of` cast), reached through rayon's work
# stealing. Re-run the same tests under Tree Borrows, with float nondeterminism off so that
# a float-tolerance assertion cannot hide the answer.
# Also: the two float-dependent rows that stage B5 did not settle.
export RUSTUP_HOME=/content/rustup CARGO_HOME=/content/cargo PATH=/content/cargo/bin:$PATH
SUITE="python3 /content/kit/scripts/miri_suite.py"
TB="-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats"
DF="-Zmiri-disable-isolation -Zmiri-deterministic-floats"
cd /content/numenomics-head
echo "=== $(date -u +%T) B6 Tree Borrows re-run of the Stacked Borrows UB rows"
(
  TEST_FILTER='^(batched_block_csir_recovers|persistent_chees_hmc_recovers|waste_free_tempered_smc_recovers)' \
    $SUITE tb-gpu-vnext 600 2 "$TB" -- -p numenomics-gpu --test vnext_soa_tests
) &
(
  TEST_FILTER='^spdmp_windowed_parallel_bit_identical_to_sequential$' \
    $SUITE tb-certpdmp 1200 1 "$TB" -- -p numenomics-cert-pdmp --test cert_pdmp_tests
  TEST_FILTER='^birthdays_back_sampling' \
    $SUITE detfloat-heavy-planner 600 1 "$DF" -- -p numenomics-ir --test planner
  TEST_FILTER='^interval::tests::elementary_ops_contain_pointwise_results$' \
    $SUITE detfloat-ir-lib-long 1800 1 "$DF" -- -p numenomics-ir --lib
) &
wait
echo "=== $(date -u +%T) TB_DONE"
