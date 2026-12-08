#!/usr/bin/env bash
# Run on the allocated Linux x86_64 VM.
set -euo pipefail
export TIMEFORMAT='%3R s wall %3U s user %3S s sys'
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
cd /content
mkdir -p logs
set -x
case "${1:?stage}" in
  clone)
    time git clone --depth 1 https://github.com/proofs-rs/lean-miri.git
    cd lean-miri
    git rev-parse HEAD
    cat lean-toolchain upstream/.pins/{rustc,miri}.commit
    ;;
  lean)
    cd lean-miri
    time bash tools/setup-lean.sh
    export ELAN_HOME="$PWD/.elan" PATH="$PWD/.elan/bin:$PATH"
    lean --version
    lake --version
    time lake build Miri.Frontend.ImportMIR Miri.Verification.BodyVCGen native_runner
    du -sh .elan .lake/build
    ;;
  rust)
    cd lean-miri
    export ELAN_HOME="$PWD/.elan" CARGO_HOME="$PWD/.cargo" RUSTUP_HOME="$PWD/.rustup"
    export PATH="$ELAN_HOME/bin:$CARGO_HOME/bin:$PATH"
    time curl --retry 3 -fsSLo /content/rustup-init.sh https://sh.rustup.rs
    time bash /content/rustup-init.sh -y --no-modify-path --default-toolchain none
    time bash tools/setup-rustc-toolchain.sh
    rustc +miri-exporter-8eb778d04094 -vV
    du -sh .rustup .cargo
    time bash tools/build-exporter.sh
    du -sh scratch/lake/exporter*
    time bash tools/setup-miri-reference.sh
    du -sh .rustup .cargo scratch/lake/{miri-target,miri-sysroot}
    ;;
esac
