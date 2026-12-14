#!/usr/bin/env bash
# Everything after the first harness passes (default / Tree Borrows / strict provenance /
# 64-seed Stacked Borrows, all on the fec635d snapshot). Run on the Colab VM.
#   /content/numenomics       snapshot A: numenomics@fec635d + the then-uncommitted vnext_soa.rs
#   /content/numenomics-head  snapshot B: `git archive 37f1f32` (committed)
export RUSTUP_HOME=/content/rustup CARGO_HOME=/content/cargo PATH=/content/cargo/bin:$PATH
SUITE="python3 /content/kit/scripts/miri_suite.py"
G="-p numenomics-gpu --test miri_vnext_soa"
SEEDED='^pool_(capacity|contended|forgotten|guard|shared)'   # the multi-threaded pool tests
F="-Zmiri-disable-isolation"                                  # crate tests read fixtures / use std::time
stage() { echo "=== $(date -u +%T) $*"; }

# ---------------- snapshot A ----------------
cd /content/numenomics
cp /content/kit/harness/miri_vnext_soa.rs crates/numenomics-gpu/tests/
cp /content/kit/harness/miri_sbi_scalar.rs crates/numenomics-sbi/tests/
stage A1 pool schedule exploration
TEST_FILTER="$SEEDED" $SUITE gpu-pool-tb-seeds64 1800 1 "-Zmiri-tree-borrows -Zmiri-many-seeds=0..64" -- $G
TEST_FILTER="$SEEDED" $SUITE gpu-pool-preempt50-seeds32 1800 1 "-Zmiri-preemption-rate=0.5 -Zmiri-many-seeds=0..32" -- $G
TEST_FILTER='lock_free_scratch_pool|soa_layout' $SUITE gpu-vnext-own-pool 1800 2 "" -- -p numenomics-gpu --test vnext_soa_tests
stage A2 scalar kernels
TEST_FILTER='^csir_' $SUITE gpu-harness-csir 900 2 "" -- $G
$SUITE sbi-harness-scalar 900 2 "" -- -p numenomics-sbi --test miri_sbi_scalar
for prof in "" "--release"; do
  tag=${prof:+release}; tag=${tag:-debug}
  ( cargo test $prof -p numenomics-gpu --test miri_vnext_soa -- --nocapture --test-threads=1
    cargo test $prof -p numenomics-sbi --test miri_sbi_scalar -- --nocapture --test-threads=1 ) > /content/logs/04-native-harness-$tag.log 2>&1
done
stage A3 mutants
rm -rf /content/numenomics-mut && mkdir /content/numenomics-mut
tar xzf /content/numenomics-snap.tar.gz -C /content/numenomics-mut
cp /content/kit/harness/miri_vnext_soa.rs /content/numenomics-mut/crates/numenomics-gpu/tests/
cd /content/numenomics-mut
for m in /content/kit/mutants/*.patch; do
  name=$(basename "$m" .patch)
  patch -p1 < "$m" > /content/logs/mutant-$name.patch.log 2>&1
  TEST_FILTER='^pool_' $SUITE mutant-$name 1800 1 "-Zmiri-many-seeds=0..8" -- $G
  patch -R -p1 < "$m" >> /content/logs/mutant-$name.patch.log 2>&1
done

# ---------------- snapshot B ----------------
stage B1 harness on 37f1f32
rm -rf /content/numenomics-head && mkdir /content/numenomics-head
tar xzf /content/numenomics-37f1f32.tar.gz -C /content/numenomics-head
cd /content/numenomics-head
cp /content/kit/harness/miri_vnext_soa.rs crates/numenomics-gpu/tests/
cp /content/kit/harness/miri_sbi_scalar.rs /content/kit/harness/miri_sbi_integer_step.rs crates/numenomics-sbi/tests/
$SUITE head-sbi-integer-step 900 2 "" -- -p numenomics-sbi --test miri_sbi_integer_step
$SUITE head-sbi-harness-scalar 900 2 "" -- -p numenomics-sbi --test miri_sbi_scalar
$SUITE head-gpu-harness-sb 900 2 "" -- $G
$SUITE head-gpu-harness-tb 900 2 "-Zmiri-tree-borrows" -- $G
TEST_FILTER="$SEEDED" $SUITE head-gpu-pool-sb-seeds16 1800 1 "-Zmiri-many-seeds=0..16" -- $G
TEST_FILTER="$SEEDED" $SUITE head-gpu-pool-tb-seeds16 1800 1 "-Zmiri-tree-borrows -Zmiri-many-seeds=0..16" -- $G
stage B2 native baseline on 37f1f32
( time cargo test -p numenomics-core -p numenomics-ir -p numenomics-cert-pdmp -p numenomics-sbi -p numenomics-gpu --no-fail-fast -- -Z unstable-options --report-time ) > /content/logs/05-head-native-test.log 2>&1
echo "EXIT=$?" >> /content/logs/05-head-native-test.log
( cargo test --release -p numenomics-gpu --test miri_vnext_soa -- --nocapture --test-threads=1
  cargo test --release -p numenomics-sbi --test miri_sbi_scalar --test miri_sbi_integer_step -- --nocapture --test-threads=1 ) > /content/logs/06-head-native-harness-release.log 2>&1
stage B3 crate suites on 37f1f32, pass 1
# Pass 1: everything that takes < 1.5 s natively (debug) at fec635d, plus all tests added since; 420 s box.
# Pass 2: the tests that take 1.5-64 s natively; they cannot finish under Miri, so a 120 s box
#         (Miri checks the executed prefix only; result TIMEOUT).
HEAVY='ordered_cutpoint_restoration_has_exact_moments|test_lc2st_catches|test_tailflow_zero_retrain|test_tailflow_heavy_tail|persistent_chees_hmc|test_cap_end_to_end|hmm_contraction_matches|cached_log_drift_integration|spdmp_million_dim|waste_free_tempered_smc|birthdays_back_sampling|test_cap_student_t_and_rqs'
run() { local label=$1; shift; TEST_EXCLUDE="$HEAVY" $SUITE "$label" 420 2 "$F" -- "$@"; }
run ir-lib        -p numenomics-ir --lib
run ir-semantics  -p numenomics-ir --test semantics
run sbi           -p numenomics-sbi --test sbi_proofs
run certpdmp      -p numenomics-cert-pdmp --test cert_pdmp_tests
run ir-wiener     -p numenomics-ir --test wiener
run ir-planner    -p numenomics-ir --test planner
run gpu-vnext     -p numenomics-gpu --test vnext_soa_tests
run core          -p numenomics-core --test core_tests
run ir-ddm        -p numenomics-ir --test ddm_mir
stage B4 crate suites, pass 2
for spec in "heavy-sbi -p numenomics-sbi --test sbi_proofs" "heavy-planner -p numenomics-ir --test planner" "heavy-wiener -p numenomics-ir --test wiener" "heavy-gpu -p numenomics-gpu --test vnext_soa_tests" "heavy-certpdmp -p numenomics-cert-pdmp --test cert_pdmp_tests"; do
  set -- $spec; label=$1; shift
  TEST_FILTER="$HEAVY" $SUITE "$label" 120 2 "$F" -- "$@"
done
stage REST_DONE
