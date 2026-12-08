#!/bin/bash
set -x
export HOME=/root
mkdir -p /content/logs
cd /content
T0=$(date +%s)
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain stable
source $HOME/.cargo/env
rustc --version; cargo --version
T1=$(date +%s); echo "RUSTUP_SECS=$((T1-T0))"
cargo install --locked cargo-anneal@0.2.0-alpha.16
T2=$(date +%s); echo "CARGO_INSTALL_SECS=$((T2-T1))"
cargo anneal --version
cargo anneal setup --clear-old </dev/null
T3=$(date +%s); echo "SETUP_SECS=$((T3-T2))"
echo INSTALL_DONE rc=$?
