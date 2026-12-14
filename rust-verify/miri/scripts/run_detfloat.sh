#!/usr/bin/env bash
# Stage B5: re-run every crate-suite test that FAILED under default Miri, with
# -Zmiri-deterministic-floats. Default Miri adds a random error of a few ULPs to every
# non-exact float operation (powi, exp, ln, sin, ...), because Rust does not guarantee their
# precision. A test that fails by default and passes here depends on host-libm precision or
# on bit-reproducible transcendentals; it is not a memory-safety failure.
# Usage: run_detfloat.sh [PID_TO_WAIT_FOR]
export RUSTUP_HOME=/content/rustup CARGO_HOME=/content/cargo PATH=/content/cargo/bin:$PATH
SUITE="python3 /content/kit/scripts/miri_suite.py"
[ -n "$1" ] && tail --pid="$1" -f /dev/null
cd /content/numenomics-head
echo "=== $(date -u +%T) B5 deterministic-float re-run of the FAIL rows"
while read -r label args; do
  tsv=/content/logs/$label/summary.tsv
  [ -f "$tsv" ] || continue
  names=$(awk -F'\t' '$2=="FAIL"{print $1}' "$tsv" | paste -sd'|')
  [ -n "$names" ] || continue
  # shellcheck disable=SC2086
  TEST_FILTER="^($names)\$" $SUITE "detfloat-$label" 420 2 "-Zmiri-disable-isolation -Zmiri-deterministic-floats" -- $args
done <<'LIST'
ir-lib -p numenomics-ir --lib
ir-semantics -p numenomics-ir --test semantics
sbi -p numenomics-sbi --test sbi_proofs
certpdmp -p numenomics-cert-pdmp --test cert_pdmp_tests
ir-wiener -p numenomics-ir --test wiener
ir-planner -p numenomics-ir --test planner
gpu-vnext -p numenomics-gpu --test vnext_soa_tests
core -p numenomics-core --test core_tests
ir-ddm -p numenomics-ir --test ddm_mir
LIST
echo "=== $(date -u +%T) DETFLOAT_DONE"
