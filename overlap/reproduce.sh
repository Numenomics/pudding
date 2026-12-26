#!/usr/bin/env bash
# Build the statistical reduction against the original external release.
set -euo pipefail

mode=full
if [[ ${1:-} == --core ]]; then
    mode=core
    shift
fi
if [[ $# != 2 ]]; then
    echo "Usage: bash reproduce.sh [--core] source.tar empty-directory" >&2
    exit 2
fi

root=$(cd "$(dirname "$0")" && pwd)
source_file=$(realpath "$1")
mkdir -p "$2"
work=$(cd "$2" && pwd)
if [[ -n $(find "$work" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
    echo "The build directory must be empty." >&2
    exit 2
fi

cd "$root"
python3 -B - "$source_file" "$work" <<'PY'
from pathlib import Path
import sys
import tarfile
from audit_receipt import INPUT, check_external, digest

source, work = map(Path, sys.argv[1:])
if not __debug__ or digest(source) != INPUT:
    raise SystemExit("Use the pinned arXiv v1 source with Python assertions enabled")
with tarfile.open(source) as bundle:
    if not all(item.isfile() or item.isdir() for item in bundle):
        raise SystemExit("Unexpected archive member")
    bundle.extractall(work, filter="data")
check_external(work / "anc/Lean-overlap")
PY

upstream="$work/anc/Lean-overlap"
(cd "$work/anc" && sha256sum --check SHA256SUMS > "$work/anc-verified.txt")
(cd "$upstream" && sha256sum --check SHA256SUMS > "$work/project-verified.txt")
mkdir "$work/deps"
cp "$upstream"/{lean-toolchain,lakefile.toml,lake-manifest.json} "$work/deps/"
cd "$work/deps"
export MATHLIB_NO_CACHE_ON_UPDATE=1
default_workers=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)
export PROOF_WORKERS="${PROOF_WORKERS:-$default_workers}"
lean_exe="$(lean --print-prefix)/bin/lean"
"$lean_exe" --version | grep -F 'version 4.24.0,'
lake update
python3 -B - <<'PY'
import json
from pathlib import Path

def pins(path):
    return {p["name"]: p["rev"] for p in json.loads(Path(path).read_text())["packages"]}

assert pins("lake-manifest.json") == pins("../anc/Lean-overlap/lake-manifest.json")
PY
read -r -a modules < "$root/modules.txt"
lake exe cache get "${modules[@]}" Mathlib.Analysis.Convex.SpecificFunctions.Basic \
    Mathlib.Algebra.BigOperators.Field Mathlib.Algebra.Order.BigOperators.Group.Finset

packages="$work/deps/.lake/packages"
cd "$upstream"
args=()
goal=Overlap
if [[ $mode == core ]]; then
    goal=Overlap.Construction
    args+=(--core)
fi
python3 -B drive.py "$packages/mathlib" "$lean_exe" work "$goal" | tee "$work/build.log"
if [[ $mode == full ]]; then
    grep -F 'COMPLETE 788' "$work/build.log"
    python3 -B replay.py "$packages/mathlib" "$lean_exe" work | tee "$work/replay.log"
    grep -F 'GLOBAL PASS 371 stages 788 modules 32206 declarations 1404 endpoints 0 skips' "$work/replay.log"
fi
python3 -B "$root/check.py" "${args[@]}" "$lean_exe" "$upstream" "$packages" | tee "$work/transfer.log"
