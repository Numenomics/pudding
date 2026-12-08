#!/usr/bin/env bash
set -euo pipefail
export TIMEFORMAT='%3R s wall %3U s user %3S s sys'
export CARGO_BUILD_JOBS=2
cd /content/lean-miri
export ELAN_HOME="$PWD/.elan" CARGO_HOME="$PWD/.cargo" RUSTUP_HOME="$PWD/.rustup"
export PATH="$ELAN_HOME/bin:$CARGO_HOME/bin:$PATH"
set -x
ls -la exporter/target/release/lean-miri-mir-exporter
du -sh .rustup .cargo exporter/target
rustup toolchain list; rustup default stable; cargo --version
time bash tools/setup-miri-reference.sh
du -sh .rustup .cargo scratch/lake/* 2>/dev/null || true
