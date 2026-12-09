#!/usr/bin/env bash
# Run from the already built lean-miri checkout on the Colab VM.
set -uo pipefail
export TIMEFORMAT='%3R s wall %3U s user %3S s sys'
export LEAN_NUM_THREADS=1
cd /content/lean-miri || exit 1
export ELAN_HOME="$PWD/.elan" CARGO_HOME="$PWD/.cargo" RUSTUP_HOME="$PWD/.rustup"
export PATH="$ELAN_HOME/bin:$CARGO_HOME/bin:$PATH"
export MIRI_SYSROOT="$PWD/scratch/lake/miri-sysroot"
export LEAN_MIRI_PREPARED_ALLOC_ID_WORLD=1
toolchain=miri-exporter-8eb778d04094
sysroot=$(rustc "+$toolchain" --print sysroot) || exit 1
# Same environment as lakefile `sysrootEnv`: the exporter finds the pinned rustc on PATH.
export PATH="$sysroot/bin:$PATH"
export LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
data=/content/bakeoff
mkdir -p "$data"/{bin,mir,lean} /content/logs
logs=/content/logs
exporter="$PWD/exporter/target/release/lean-miri-mir-exporter"
runner="$PWD/.lake/build/bin/native_runner"
reference="$PWD/scratch/lake/miri-target/debug/miri"
compiler=(-Cpanic=abort -Cdebug-assertions=no -Coverflow-checks=yes -Zmir-opt-level=0 -Zub-checks=no --edition=2024)
ui='["-Zmiri-tree-borrows"]'

record() {
    local log=$1
    shift
    {
        printf 'command:'
        printf ' %q' "$@"
        printf '\n'
        time "$@"
        local status=$?
        printf 'status=%s\n' "$status"
        return "$status"
    } >"$logs/$log.log" 2>&1
}

run_stdout() {
    local out=$1
    shift
    "$@" >"$out"
}

run_lean() {
    local id=$1 mir=$2 src=$3
    shift 3
    # The control protocol requires a 32-digit lowercase hexadecimal run id.
    local rid
    rid=$(printf '%s' "$id" | md5sum | cut -c1-32)
    timeout -k 10 900 "$runner" "$mir" --ui-source "$src" --ui-flags "$ui" "$@" \
        --control-fd 3 --control-run-id "$rid" 3>"$logs/$id.control.jsonl" >"$logs/$id.stdout"
}

native() {
    local id=$1 src=$2
    shift 2
    record "$id.native-build" timeout 180 "$sysroot/bin/rustc" "$src" "${compiler[@]}" "$@" -o "$data/bin/$id" || return
    record "$id.native-run" run_stdout "$logs/$id.native.stdout" timeout 30 "$data/bin/$id"
}

# Stages of one whole-program probe. STAGES selects a subset
# (native, miri, export, run); default all.
whole() {
    local id=$1 src="$data/inputs/$2.rs"
    shift 2
    local -a entry=(--cfg miri_entry --root miri_start)
    if [[ "${1:-}" == '--plain-main' ]]; then
        shift
        entry=()
    fi
    local -a cfg=() root=()
    if (("${#entry[@]}" > 0)); then
        cfg=("${entry[@]:0:2}")
        root=("${entry[@]:2}")
    fi
    local stages=" ${STAGES:-native miri export run} "
    if [[ "$stages" == *" native "* && "$id" != ub_control ]]; then
        native "$id" "$src" "$@"
    fi
    if [[ "$stages" == *" miri "* ]]; then
        record "$id.miri" run_stdout "$logs/$id.miri.stdout" env MIRI_SYSROOT="$MIRI_SYSROOT" \
            timeout -k 10 600 "$reference" --sysroot "$MIRI_SYSROOT" -Zmiri-tree-borrows -Zmiri-seed=0 \
            "${compiler[@]}" "${cfg[@]}" "$@" "$src"
    fi
    if [[ "$stages" == *" export "* ]]; then
        record "$id.export" timeout -k 10 600 "$exporter" --output "$data/mir/$id.json" \
            "${root[@]}" -- "$src" --crate-type=bin "${compiler[@]}" "${cfg[@]}" "$@" || return
    fi
    if [[ "$stages" == *" run "* ]]; then
        record "$id.run" run_lean "$id" "$data/mir/$id.json" "$src"
        if [[ -f "$logs/$id.native.stdout" && -f "$logs/$id.stdout" ]]; then
            record "$id.compare-native" cmp "$logs/$id.native.stdout" "$logs/$id.stdout"
        fi
        if [[ -f "$logs/$id.miri.stdout" && -f "$logs/$id.stdout" ]]; then
            record "$id.compare-miri" cmp "$logs/$id.miri.stdout" "$logs/$id.stdout"
        fi
    fi
}

single() {
    local id=$1 src="$data/inputs/$2.rs" root=$3
    local mir="$data/mir/$id.json"
    local file="$data/lean/Import_$id.lean"
    [[ -s "$mir" ]] || record "$id.export" timeout -k 10 600 "$exporter" --output "$mir" --root "$root" \
        -- "$src" --crate-type=lib "${compiler[@]}" || return

    cat >"$file" <<LEAN
import Miri.Frontend.ImportMIR
import Miri.Verification.BodyVCGen
import Miri.OperationalSafety

set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

open Miri.Frontend Miri.Verification

import_mir "$mir" as program

#check program.document
#check BodyVCGen.ProgramNoUB
#check BodyVCGen.prepareRoot

#eval match BodyVCGen.loadProgram program 0 with
  | .error msg => "failure: " ++ msg
  | .ok _ => "BodyVCGen.loadProgram accepted the selected root"
LEAN
    # Elaborate against the built library; the input path is absolute.
    record "$id.import" timeout -k 10 300 lake env lean -j1 --root="$data" "$file"
    if [[ -z "${SKIP_BODY_VC:-}" ]]; then
        record "$id.vc" env LEAN_PATH="$PWD/.lake/build/lib/lean" timeout -k 10 420 \
            tools/body-vc safety "$mir" --root "$root" --no-build --output "$data/lean/VC_$id.lean"
    fi
}

# Export one root from a lib build and generate its whole-body safety VC
# without the (long) Lean check of the generated file.
vcgen() {
    local id=$1 src="$data/inputs/$2.rs" root=$3
    local mir="$data/mir/$id.json"
    [[ -s "$mir" ]] || record "$id.export" timeout -k 10 600 "$exporter" --output "$mir" --root "$root" \
        -- "$src" --crate-type=lib "${compiler[@]}" || return
    record "$id.vcgen" env LEAN_PATH="$PWD/.lake/build/lib/lean" timeout -k 10 900 \
        tools/body-vc safety "$mir" --root "$root" --no-build --no-check --output "$data/lean/VC_$id.lean"
    record "$id.vcsize" bash -c "wc -c '$data/lean/VC_$id.lean' '$data/lean/VC_$id.mir.json'; grep -c '^def transfer_' '$data/lean/VC_$id.lean'; grep -c '^-- Body ' '$data/lean/VC_$id.lean'"
}

# Type-check a generated VC file (elaborates import_body_vc_mir and every
# specialized transfer, and prints the axioms of `safetySpec`).
vccheck() {
    local id=$1 limit=${2:-3000}
    record "$id.vccheck" bash -c "cd '$data/lean' && LEAN_PATH='$PWD/.lake/build/lib/lean' timeout -k 10 $limit lean -j1 VC_$id.lean"
}

# Run a whole-program harness whose export also selects the target function as
# a root, and ask the runner to replay the generated body VC (certificate) each
# time the target body is entered at bb0[0]. Concrete executions only.
certify() {
    local id=$1 src="$data/inputs/$2.rs" root=$3
    shift 3
    local mir="$data/mir/$id.json"
    record "$id.export" timeout -k 10 600 "$exporter" --output "$mir" --root miri_start --root "$root" \
        -- "$src" --crate-type=bin "${compiler[@]}" --cfg miri_entry "$@" || return
    # body_roots are ordered by def-path, not by --root order; select by name.
    local index
    index=$(python3 -I -c 'import json,sys; roots=json.load(open(sys.argv[1]))["body_roots"]; print([r["def_path"] for r in roots].index(sys.argv[2]))' "$mir" "$root") || return
    local rid
    rid=$(printf '%s' "$id" | md5sum | cut -c1-32)
    record "$id.run" bash -c "echo body_root_index=$index; timeout -k 10 1800 '$runner' '$mir' --ui-source '$src' --ui-flags '$ui' --check-body-vc-root $index --control-fd 3 --control-run-id $rid 3>'$logs/$id.control.jsonl' >'$logs/$id.stdout'"
    record "$id.bodyvc" bash -c "grep -c 'body_vc: outcome' '$logs/$id.run.log'; grep -c 'body_vc: no certificate' '$logs/$id.run.log'; grep -o 'body_vc: .*' '$logs/$id.run.log' | sed 's/outcome=.*; normal=/outcome=...; normal=/' | sort | uniq -c; grep -o 'body_vc: outcome=Except.error.*' '$logs/$id.run.log' | sort -u | cut -c1-400; grep -o '\"run: [a-z_]*[^\"]*' '$logs/$id.control.jsonl' | tail -1 | cut -c1-300"
}

case "${1:?stage}" in
    native)
        for id in philox soa_arithmetic soa_roundtrip bitmap pool double_float order_rank square_root; do
            native "$id" "$data/inputs/$id.rs"
        done
        native pool_threaded "$data/inputs/pool.rs" --cfg threaded
        native double_float_extreme "$data/inputs/double_float.rs" --cfg extreme
        native square_root_extreme "$data/inputs/square_root.rs" --cfg extreme
        ;;
    whole)
        shift
        for id in "$@"; do
            case "$id" in
                philox_main) whole "$id" philox --plain-main ;;
                pool_threaded) whole "$id" pool --cfg threaded ;;
                pool_alias_ub) whole "$id" pool --cfg alias_ub ;;
                double_float_extreme) whole "$id" double_float --cfg extreme ;;
                square_root_extreme) whole "$id" square_root --cfg extreme ;;
                *) whole "$id" "$id" ;;
            esac
        done
        ;;
    single)
        single philox_round philox 'Philox4x32::round'
        single philox_bump philox 'Philox4x32::bump_key'
        single philox_block philox 'Philox4x32::block'
        single soa_stride soa_arithmetic stride
        single soa_len soa_arithmetic backing_len
        single soa_index soa_arithmetic index
        single soa_new soa_roundtrip 'SoaParticleBuffer::new'
        single soa_from_aos soa_roundtrip 'SoaParticleBuffer::from_aos'
        single soa_to_aos soa_roundtrip 'SoaParticleBuffer::to_aos'
        single bitmap_word_count bitmap bitmap_word_count
        single bitmap_index bitmap bitmap_index
        single bitmap_release_index bitmap bitmap_release_index
        single pool_checkout pool checkout
        single pool_read_guard pool read_guard
        single pool_write_guard pool write_guard
        single pool_release pool release
        single float_two_sum double_float 'DoubleFloat::two_sum'
        single float_quick_two_sum double_float 'DoubleFloat::quick_two_sum'
        single float_split_f32 double_float 'DoubleFloat::split_f32'
        single float_two_prod double_float 'DoubleFloat::two_prod'
        single float_add double_float float_add
        single float_mul double_float float_mul
        single conformal_order_rank order_rank order_rank
        single square_root_allocation square_root square_root_allocation_k
        single ub_load ub_control load
        ;;
    vcgen)
        vcgen philox_round philox 'Philox4x32::round'
        vcgen philox_bump philox 'Philox4x32::bump_key'
        vcgen philox_block philox 'Philox4x32::block'
        vcgen soa_index soa_arithmetic index
        vcgen soa_stride soa_arithmetic stride
        vcgen bitmap_index bitmap bitmap_index
        vcgen soa_from_aos soa_roundtrip 'SoaParticleBuffer::from_aos'
        vcgen pool_checkout pool checkout
        vcgen pool_write_guard pool write_guard
        vcgen pool_release pool release
        vcgen float_two_prod double_float 'DoubleFloat::two_prod'
        vcgen float_add double_float float_add
        vcgen conformal_order_rank order_rank order_rank
        vcgen square_root_allocation square_root square_root_allocation_k
        vcgen ub_load ub_control load
        ;;
    vccheck)
        shift
        for id in "$@"; do vccheck "$id" "${VCCHECK_LIMIT:-3000}"; done
        ;;
    certify)
        certify philox_block_cert philox 'Philox4x32::block'
        certify ub_load_cert ub_control load
        ;;
    certone)
        shift
        certify "$@"
        ;;
    certify2)
        certify philox_round_cert philox 'Philox4x32::round'
        certify philox_bump_cert philox 'Philox4x32::bump_key'
        certify soa_index_cert soa_arithmetic index
        certify soa_stride_cert soa_arithmetic stride
        certify bitmap_index_cert bitmap bitmap_index
        certify float_two_prod_cert double_float 'DoubleFloat::two_prod'
        certify float_two_prod_extreme_cert double_float 'DoubleFloat::two_prod' --cfg extreme
        certify order_rank_cert order_rank order_rank
        certify square_root_cert square_root square_root_allocation_k
        certify square_root_extreme_cert square_root square_root_allocation_k --cfg extreme
        certify pool_write_guard_cert pool write_guard
        certify pool_read_guard_cert pool read_guard
        certify pool_release_cert pool release
        certify pool_checkout_cert pool checkout
        certify pool_threaded_write_guard_cert pool write_guard --cfg threaded
        certify pool_alias_write_guard_cert pool write_guard --cfg alias_ub
        ;;
    compare)
        # Re-run only the byte comparisons for whole-program probes.
        shift
        for id in "$@"; do
            [[ -f "$logs/$id.stdout" ]] || continue
            [[ -f "$logs/$id.native.stdout" ]] && record "$id.compare-native" cmp "$logs/$id.native.stdout" "$logs/$id.stdout"
            [[ -f "$logs/$id.miri.stdout" ]] && record "$id.compare-miri" cmp "$logs/$id.miri.stdout" "$logs/$id.stdout"
        done
        ;;
    *)
        exit 64
        ;;
esac
