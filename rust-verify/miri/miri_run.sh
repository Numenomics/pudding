#!/bin/bash
# usage: miri_run.sh <label> <rustflags>
S=${SCRATCH:?set SCRATCH to a dir holding the nm54 checkout}
cd $S/nm54
L=$1; export RUSTFLAGS="$2"; export CARGO_TARGET_DIR=$S/miri-target-$L
export MIRIFLAGS="-Zmiri-disable-isolation"
TC=+nightly-2026-11-25
cargo $TC miri setup >/dev/null 2>&1
for t in miri_philox_substream miri_dense_ar1_d6 miri_funnel_d5 miri_dplr_ar1_d140; do
  A=$(date +%s)
  timeout 5400 cargo $TC miri test -p numenomics-algo --lib transform::miri_ub::$t -- --exact --nocapture > $S/miri-$L-$t.log 2>&1
  echo "[$L] $t exit=$? secs=$(( $(date +%s)-A )) $(grep -E 'MIRI_PATHS' $S/miri-$L-$t.log | head -1) $(grep -E '^test result|Undefined Behavior|error:' $S/miri-$L-$t.log | head -2 | tr '\n' ' ')"
done
