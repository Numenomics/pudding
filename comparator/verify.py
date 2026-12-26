#!/usr/bin/env python3
"""Verify comparator specifications against a pinned base git revision.

This script prevents theorem-statement and definition co-modification drift:

1. Validates every ``comparator/*.json`` spec against the trusted baseline
   (``git show <base_ref>:comparator/baseline.json`` when present, otherwise
   the local ``comparator/baseline.json``).
2. Enforces ``challenge_module == f"ComparatorChallenges.{stem}"`` (distinct
   statement-only Lean challenge module under ``lean/challenges/``) so direct
   ``lake comparator --config=<spec>`` works out of the box against a separate
   ``challenge_module != solution_module``.
3. Enforces standard-only ``permitted_axioms``, empty ``definition_names``,
   ``enable_nanoda: false``, and presence of every theorem in
   ``lean/src/Cascade/Audit.lean``. Also ensures ``lean/challenges/`` contains
   no forbidden tokens other than ``sorry``.
4. Builds and exports every challenge module from an isolated temporary git
   worktree at ``<base_ref>`` using the exact Lean v4.37.0 ``leanexport``
   target list (theorems + permitted axioms + kernel primitives + Quot).
5. Runs ``lake comparator --config=<spec> --challenge-from-export=<ref> --json``
   so the solution is built, exported, statement-compared, axiom-checked, and
   kernel-replayed inside ``bwrap`` against the immutable base-ref export.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
COMPARATOR_DIR = ROOT / "comparator"
LEAN_DIR = ROOT / "lean"
CHALLENGES_DIR = LEAN_DIR / "challenges" / "ComparatorChallenges"
BASELINE_PATH = COMPARATOR_DIR / "baseline.json"
AUDIT_PATH = LEAN_DIR / "src" / "Cascade" / "Audit.lean"

ALLOWED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ALLOWED_AXIOMS_SET = frozenset(ALLOWED_AXIOMS)
CHALLENGE_LIB = "ComparatorChallenges"
CHALLENGE_FORBIDDEN = re.compile(
    r"\b(admit|axiom|native_decide|bv_decide|unsafe|opaque|implemented_by|extern|maxHeartbeats)\b"
)

# Built-in kernel constants required by Lean v4.37.0's `lake comparator`
# (see Lake/CLI/Check.lean `primitiveTargets`).
PRIMITIVE_TARGETS = [
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.pow",
    "Nat.gcd",
    "Nat.div",
    "Nat.mod",
    "Nat.beq",
    "Nat.ble",
    "Nat.land",
    "Nat.lor",
    "Nat.xor",
    "Nat.shiftLeft",
    "Nat.shiftRight",
    "String.ofList",
    "Char.ofNat",
    "List",
    "eagerReduce",
    "Nat",
    "String",
    "String.mk",
    "Char",
    "optParam",
    "autoParam",
    "semiOutParam",
    "outParam",
]

QUOT_BUILTINS = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]


def sha256_names(names: list[str]) -> str:
    payload = ("\n".join(names) + "\n").encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def run(
    cmd: list[str],
    *,
    cwd: pathlib.Path | None = None,
    timeout: int | None = None,
    capture: bool = True,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        text=True,
        capture_output=capture,
        timeout=timeout,
    )


def git_show_json(ref: str, rel_path: str) -> dict[str, Any] | None:
    proc = run(["git", "-C", str(ROOT), "show", f"{ref}:{rel_path}"])
    if proc.returncode != 0:
        return None
    return json.loads(proc.stdout)


def resolve_commit(ref: str) -> str:
    proc = run(["git", "-C", str(ROOT), "rev-parse", "--verify", f"{ref}^{{commit}}"])
    if proc.returncode != 0:
        raise RuntimeError(f"Could not resolve base ref '{ref}': {proc.stderr.strip()}")
    return proc.stdout.strip()


def load_audited_theorems() -> set[str]:
    if not AUDIT_PATH.is_file():
        raise RuntimeError(f"Missing audit file: {AUDIT_PATH}")
    audited: set[str] = set()
    for line in AUDIT_PATH.read_text(encoding="utf-8").splitlines():
        parts = line.strip().split()
        if len(parts) >= 3 and parts[0] == "#print" and parts[1] == "axioms":
            audited.add(parts[2])
    if not audited:
        raise RuntimeError(f"No `#print axioms` declarations found in {AUDIT_PATH}")
    return audited


def load_local_specs() -> dict[str, dict[str, Any]]:
    specs: dict[str, dict[str, Any]] = {}
    for path in sorted(COMPARATOR_DIR.glob("*.json")):
        if path.name == "baseline.json":
            continue
        specs[path.name] = json.loads(path.read_text(encoding="utf-8"))
    if not specs:
        raise RuntimeError(f"No comparator spec JSON files found in {COMPARATOR_DIR}")
    return specs


def validate_baseline_schema(baseline: dict[str, Any], source: str) -> None:
    if baseline.get("schema_version") != 1:
        raise RuntimeError(f"{source}: unsupported schema_version {baseline.get('schema_version')!r}")
    if baseline.get("permitted_axioms") != ALLOWED_AXIOMS:
        raise RuntimeError(
            f"{source}: permitted_axioms must be {ALLOWED_AXIOMS}, got {baseline.get('permitted_axioms')!r}"
        )
    ref = baseline.get("challenge_ref")
    if not isinstance(ref, str) or not ref:
        raise RuntimeError(f"{source}: missing or empty challenge_ref")
    specs = baseline.get("specs")
    if not isinstance(specs, dict) or not specs:
        raise RuntimeError(f"{source}: missing or empty specs map")
    for spec_name, pin in specs.items():
        if not isinstance(pin, dict):
            raise RuntimeError(f"{source}: spec entry {spec_name!r} must be an object")
        pin_ref = pin.get("challenge_ref")
        if pin_ref is not None and (not isinstance(pin_ref, str) or not pin_ref):
            raise RuntimeError(f"{source}: spec {spec_name!r} has invalid challenge_ref {pin_ref!r}")


def load_trusted_baseline(base_ref: str | None) -> tuple[dict[str, Any], dict[str, Any], str]:
    """Load the local and trusted baselines to enforce.

    When ``base_ref`` already contains ``comparator/baseline.json``, prefer
    that version as the trusted baseline so a pull request cannot bypass drift
    checks by editing ``baseline.json`` in the same commit as a theorem change.
    Returns ``(trusted_baseline, local_baseline, base_sha)``.
    """
    local_baseline = json.loads(BASELINE_PATH.read_text(encoding="utf-8"))
    validate_baseline_schema(local_baseline, "comparator/baseline.json")

    if base_ref is not None:
        base_sha = resolve_commit(base_ref)
        remote_baseline = git_show_json(base_sha, "comparator/baseline.json")
        if remote_baseline is not None:
            validate_baseline_schema(remote_baseline, f"{base_sha}:comparator/baseline.json")
            return remote_baseline, local_baseline, base_sha
        return local_baseline, local_baseline, base_sha

    base_sha = resolve_commit(local_baseline["challenge_ref"])
    return local_baseline, local_baseline, base_sha


def effective_spec_challenge_ref(
    name: str,
    trusted_baseline: dict[str, Any],
    local_baseline: dict[str, Any],
    base_sha: str,
    explicit_base_ref: bool,
) -> str:
    """Resolve the challenge source for ``name`` (a git commit SHA or ``"local"``).

    - When ``--base-ref`` is given and ``name`` is already pinned in
      ``trusted_baseline``, always export from ``base_sha`` so a PR cannot
      weaken an already-pinned spec.
    - Otherwise, use the per-spec ``challenge_ref`` if present (falling back
      to ``local_baseline["challenge_ref"]``). The special value ``"local"``
      selects ``lake comparator`` against ``ComparatorChallenges.<stem>`` for
      a spec whose statement is being introduced or revised before its merge
      commit SHA exists on ``main``.
    """
    if explicit_base_ref and name in trusted_baseline["specs"]:
        pin = trusted_baseline["specs"][name]
        if pin.get("challenge_ref") == "local":
            return "local"
        return base_sha

    pin = local_baseline["specs"].get(name, {})
    raw_ref = pin.get("challenge_ref") or local_baseline["challenge_ref"]
    if raw_ref == "local":
        return "local"
    return resolve_commit(raw_ref)


def validate_specs(
    specs: dict[str, dict[str, Any]],
    trusted_baseline: dict[str, Any],
    local_baseline: dict[str, Any],
    base_sha: str,
    audited: set[str],
) -> None:
    errors: list[str] = []

    baseline_specs: dict[str, dict[str, Any]] = trusted_baseline["specs"]
    local_baseline_specs: dict[str, dict[str, Any]] = local_baseline["specs"]

    for name in sorted(baseline_specs):
        if name not in specs:
            errors.append(f"{name}: missing from comparator/ (pinned by trusted baseline)")
        if name not in local_baseline_specs:
            errors.append(f"{name}: missing from comparator/baseline.json (pinned by trusted baseline)")

    # Bidirectional coverage across ComparatorChallenges/*.lean, comparator/*.json,
    # and comparator/baseline.json.
    challenge_stems = {p.stem for p in CHALLENGES_DIR.glob("*.lean")}
    spec_stems = {pathlib.Path(name).stem for name in specs}
    baseline_stems = {pathlib.Path(name).stem for name in local_baseline_specs}

    for stem in sorted(challenge_stems - spec_stems):
        errors.append(
            f"ComparatorChallenges/{stem}.lean: missing comparator/{stem}.json spec"
        )
    for stem in sorted(challenge_stems - baseline_stems):
        errors.append(
            f"ComparatorChallenges/{stem}.lean: missing {stem}.json entry in comparator/baseline.json"
        )
    for stem in sorted(spec_stems - challenge_stems):
        errors.append(
            f"comparator/{stem}.json: missing lean/challenges/ComparatorChallenges/{stem}.lean"
        )
    for stem in sorted(spec_stems - baseline_stems):
        errors.append(
            f"comparator/{stem}.json: missing entry in comparator/baseline.json"
        )
    for stem in sorted(baseline_stems - spec_stems):
        errors.append(
            f"comparator/baseline.json: {stem}.json has no matching comparator/{stem}.json"
        )
    for stem in sorted(baseline_stems - challenge_stems):
        errors.append(
            f"comparator/baseline.json: {stem}.json has no matching ComparatorChallenges/{stem}.lean"
        )

    for name, spec in sorted(specs.items()):
        chal = spec.get("challenge_module")
        sol = spec.get("solution_module")
        thms = spec.get("theorem_names")
        defs = spec.get("definition_names")
        axioms = spec.get("permitted_axioms")

        if not isinstance(sol, str) or not sol:
            errors.append(f"{name}: invalid solution_module {sol!r}")
            continue
        stem = pathlib.Path(name).stem
        expected_chal = f"{CHALLENGE_LIB}.{stem}"
        if not isinstance(chal, str) or chal == sol:
            errors.append(
                f"{name}: challenge_module must differ from solution_module (got {chal!r})"
            )
        elif chal != expected_chal:
            errors.append(
                f"{name}: expected challenge_module '{expected_chal}', got {chal!r}"
            )
        chal_file = CHALLENGES_DIR / f"{stem}.lean"
        if not chal_file.is_file():
            errors.append(f"{name}: missing challenge file {chal_file.relative_to(ROOT)}")
        else:
            raw_chal = chal_file.read_text(encoding="utf-8")
            out_chars: list[str] = []
            ci, cn, depth = 0, len(raw_chal), 0
            while ci < cn:
                if depth == 0 and raw_chal[ci : ci + 2] == "--":
                    while ci < cn and raw_chal[ci] != "\n":
                        ci += 1
                    out_chars.append(" ")
                elif raw_chal[ci : ci + 2] == "/-":
                    if depth == 0:
                        out_chars.append(" ")
                    depth += 1
                    ci += 2
                elif depth > 0 and raw_chal[ci : ci + 2] == "-/":
                    depth -= 1
                    ci += 2
                else:
                    if depth == 0:
                        out_chars.append(raw_chal[ci])
                    ci += 1
            chal_text = "".join(out_chars)
            bad_tokens = sorted(set(CHALLENGE_FORBIDDEN.findall(chal_text)))
            if bad_tokens:
                errors.append(
                    f"{name}: forbidden tokens in {chal_file.relative_to(ROOT)}: {bad_tokens}"
                )

        if defs != []:
            errors.append(f"{name}: definition_names must be [], got {defs!r}")

        if spec.get("enable_nanoda", False) is not False:
            errors.append(f"{name}: enable_nanoda must be false")

        if "external_kernels" in spec:
            errors.append(f"{name}: unexpected external_kernels override")

        if not isinstance(axioms, list) or not axioms:
            errors.append(f"{name}: permitted_axioms must be a non-empty list")
        else:
            if len(axioms) != len(set(axioms)):
                errors.append(f"{name}: duplicate entries in permitted_axioms")
            extra = sorted(set(axioms) - ALLOWED_AXIOMS_SET)
            if extra:
                errors.append(f"{name}: forbidden permitted_axioms {extra}")

        if not isinstance(thms, list) or not thms or not all(isinstance(t, str) and t for t in thms):
            errors.append(f"{name}: theorem_names must be a non-empty list of strings")
            continue
        if len(thms) != len(set(thms)):
            errors.append(f"{name}: duplicate entries in theorem_names")

        missing_audit = [t for t in thms if t not in audited]
        if missing_audit:
            errors.append(f"{name}: theorems missing from Cascade/Audit.lean: {missing_audit}")

        if name in baseline_specs:
            pin = baseline_specs[name]
            if sol != pin["module"]:
                errors.append(
                    f"{name}: solution_module changed from pinned {pin['module']!r} to {sol!r}"
                )
            if len(thms) != pin["theorem_count"]:
                errors.append(
                    f"{name}: theorem count changed from pinned {pin['theorem_count']} to {len(thms)}"
                )
            digest = sha256_names(thms)
            if digest != pin["theorem_names_sha256"]:
                errors.append(
                    f"{name}: theorem_names hash changed from pinned {pin['theorem_names_sha256']} to {digest}"
                )
            # Prevent downgrading a pinned commit challenge_ref to "local".
            local_pin = local_baseline_specs.get(name, {})
            if pin.get("challenge_ref") != "local" and local_pin.get("challenge_ref") == "local":
                errors.append(
                    f"{name}: cannot downgrade pinned challenge_ref to 'local'"
                )
        else:
            # Verify newly added spec matches its local baseline.json pin as well.
            if name in local_baseline_specs:
                local_pin = local_baseline_specs[name]
                if sol != local_pin["module"]:
                    errors.append(
                        f"{name}: solution_module {sol!r} does not match baseline.json {local_pin['module']!r}"
                    )
                if len(thms) != local_pin["theorem_count"]:
                    errors.append(
                        f"{name}: theorem count {len(thms)} does not match baseline.json {local_pin['theorem_count']}"
                    )
                digest = sha256_names(thms)
                if digest != local_pin["theorem_names_sha256"]:
                    errors.append(
                        f"{name}: theorem_names hash {digest} does not match baseline.json {local_pin['theorem_names_sha256']}"
                    )
            # Also guard legacy base revisions that predate baseline.json.
            legacy = git_show_json(base_sha, f"comparator/{name}")
            if legacy is not None:
                legacy_thms = set(legacy.get("theorem_names", []))
                dropped = sorted(legacy_thms - set(thms))
                if dropped:
                    errors.append(f"{name}: dropped theorems present at {base_sha[:12]}: {dropped}")

    if errors:
        msg = "\n".join(f"  - {e}" for e in errors)
        raise RuntimeError(f"Comparator specification check failed:\n{msg}")


def export_targets(spec: dict[str, Any]) -> list[str]:
    axioms = spec["permitted_axioms"]
    targets = list(spec["theorem_names"]) + list(axioms) + PRIMITIVE_TARGETS
    if "Quot.sound" in axioms:
        targets.extend(QUOT_BUILTINS)
    # Preserve order while deduplicating.
    return list(dict.fromkeys(targets))


def module_rel_path(module: str) -> pathlib.Path:
    return pathlib.Path("lean") / "src" / pathlib.Path(*module.split(".")).with_suffix(".lean")


# File suffixes under .lake/packages/*/.lake/build/ and .git/objects/pack/ that
# are immutable build/pack artifacts and safe to hardlink into temporary
# challenge worktrees when on the same filesystem.
HARDLINK_BUILD_SUFFIXES = frozenset(
    {
        ".olean",
        ".ilean",
        ".ir",
        ".c",
        ".o",
        ".a",
        ".so",
        ".dylib",
        ".private",
        ".server",
    }
)
HARDLINK_PACK_SUFFIXES = frozenset({".pack", ".idx", ".rev"})


def parse_shard(raw: str) -> tuple[int, int]:
    parts = raw.split("/")
    if len(parts) != 2:
        raise argparse.ArgumentTypeError(
            f"Invalid --shard value {raw!r}: expected INDEX/TOTAL (e.g. 1/4)"
        )
    try:
        index = int(parts[0])
        total = int(parts[1])
    except ValueError as exc:
        raise argparse.ArgumentTypeError(
            f"Invalid --shard value {raw!r}: INDEX and TOTAL must be integers"
        ) from exc
    if total < 1 or index < 1 or index > total:
        raise argparse.ArgumentTypeError(
            f"Invalid --shard value {raw!r}: require 1 <= INDEX <= TOTAL"
        )
    return index, total


def select_shard(
    selected: list[tuple[str, dict[str, Any]]],
    shard_index: int,
    shard_total: int,
) -> list[tuple[str, dict[str, Any]]]:
    """Deterministically partition specs into balanced shards via greedy LPT."""
    if shard_total < 1 or shard_index < 1 or shard_index > shard_total:
        raise ValueError(
            f"Invalid shard {shard_index}/{shard_total}: require 1 <= INDEX <= TOTAL"
        )
    ordered = sorted(selected, key=lambda item: (-len(item[1]["theorem_names"]), item[0]))
    loads = [0] * shard_total
    buckets: list[list[tuple[str, dict[str, Any]]]] = [[] for _ in range(shard_total)]
    for name, spec in ordered:
        idx = min(range(shard_total), key=lambda i: (loads[i], len(buckets[i]), i))
        buckets[idx].append((name, spec))
        loads[idx] += len(spec["theorem_names"])
    return sorted(buckets[shard_index - 1], key=lambda item: item[0])


def _copy_packages_tree(src_root: pathlib.Path, dst_root: pathlib.Path) -> None:
    """Copy .lake/packages, hardlinking immutable build/pack files when possible."""
    dst_root.parent.mkdir(parents=True, exist_ok=True)
    same_dev = os.stat(src_root).st_dev == os.stat(dst_root.parent).st_dev
    if not same_dev:
        if shutil.which("cp") is not None:
            proc = run(["cp", "-a", "--reflink=auto", str(src_root), str(dst_root)])
            if proc.returncode == 0:
                return
            if dst_root.exists():
                shutil.rmtree(dst_root)
        shutil.copytree(src_root, dst_root, symlinks=True)
        return

    stack: list[tuple[pathlib.Path, pathlib.Path, str]] = [(src_root, dst_root, "")]
    while stack:
        src_dir, dst_dir, rel_dir = stack.pop()
        dst_dir.mkdir(parents=True, exist_ok=True)
        with os.scandir(src_dir) as it:
            for entry in it:
                src_path = pathlib.Path(entry.path)
                dst_path = dst_dir / entry.name
                rel_path = f"{rel_dir}/{entry.name}" if rel_dir else entry.name
                if entry.is_symlink():
                    os.symlink(os.readlink(src_path), dst_path)
                elif entry.is_dir(follow_symlinks=False):
                    stack.append((src_path, dst_path, rel_path))
                else:
                    suffix = src_path.suffix
                    in_build = "/.lake/build/" in f"/{rel_path}"
                    in_pack = "/.git/objects/pack/" in f"/{rel_path}"
                    should_hardlink = (in_build and suffix in HARDLINK_BUILD_SUFFIXES) or (
                        in_pack and suffix in HARDLINK_PACK_SUFFIXES
                    )
                    if should_hardlink:
                        try:
                            os.link(src_path, dst_path)
                            continue
                        except OSError:
                            pass
                    shutil.copy2(src_path, dst_path, follow_symlinks=False)


def _find_local_packages_source(lean_wt: pathlib.Path) -> pathlib.Path | None:
    """Locate a matching `.lake/packages` tree in this checkout or the primary git worktree."""
    candidates: list[pathlib.Path] = [LEAN_DIR]
    common = run(["git", "-C", str(ROOT), "rev-parse", "--git-common-dir"])
    if common.returncode == 0 and common.stdout.strip():
        common_dir = pathlib.Path(common.stdout.strip())
        if not common_dir.is_absolute():
            common_dir = (ROOT / common_dir).resolve()
        primary_lean = common_dir.parent / "lean"
        if primary_lean != LEAN_DIR:
            candidates.append(primary_lean)

    wt_toolchain = lean_wt / "lean-toolchain"
    wt_manifest = lean_wt / "lake-manifest.json"
    if not wt_toolchain.is_file() or not wt_manifest.is_file():
        return None
    wt_tc_bytes = wt_toolchain.read_bytes()
    wt_mf_bytes = wt_manifest.read_bytes()

    for cand_lean in candidates:
        src_packages = cand_lean / ".lake" / "packages"
        if not src_packages.is_dir():
            continue
        tc = cand_lean / "lean-toolchain"
        mf = cand_lean / "lake-manifest.json"
        if tc.is_file() and mf.is_file() and tc.read_bytes() == wt_tc_bytes and mf.read_bytes() == wt_mf_bytes:
            return src_packages
    return None


def seed_worktree_packages(lean_wt: pathlib.Path) -> bool:
    """Reuse `.lake/packages` from this checkout or primary worktree when toolchain & manifest match.

    Returns True iff Mathlib's ``.lake/build/lib`` already contains compiled
    ``.olean`` files in the seeded worktree (so ``lake exe cache get`` can be
    skipped).
    """
    src_packages = _find_local_packages_source(lean_wt)
    if src_packages is None:
        return False

    dst_packages = lean_wt / ".lake" / "packages"
    if dst_packages.exists():
        shutil.rmtree(dst_packages)
    _copy_packages_tree(src_packages, dst_packages)

    mathlib_lib = dst_packages / "mathlib" / ".lake" / "build" / "lib"
    return mathlib_lib.is_dir() and next(mathlib_lib.rglob("*.olean"), None) is not None


def _default_jobs() -> int:
    return max(1, min(os.cpu_count() or 1, 8))


def _local_export_cache_dir() -> pathlib.Path:
    xdg = (os.environ.get("XDG_CACHE_HOME") or "").strip()
    base = pathlib.Path(xdg).expanduser() if xdg else (pathlib.Path.home() / ".cache")
    return (base / "pudding" / "comparator-exports").resolve()


def _challenge_cache_key(base_sha: str, name: str, spec: dict[str, Any]) -> str:
    h = hashlib.sha256()
    h.update(f"schema=1\nbase_sha={base_sha}\nname={name}\nsol={spec['solution_module']}\n".encode("utf-8"))
    for rel in ("lean-toolchain", "lake-manifest.json"):
        p = LEAN_DIR / rel
        if p.is_file():
            h.update(f"{rel}\n".encode("utf-8"))
            h.update(p.read_bytes())
            h.update(b"\n")
    h.update("\n".join(export_targets(spec)).encode("utf-8"))
    return h.hexdigest()[:24]


def _export_one_challenge(
    lean_wt: pathlib.Path,
    export_dir: pathlib.Path,
    name: str,
    spec: dict[str, Any],
    timeout: int,
) -> tuple[str, pathlib.Path, int, float]:
    mod = spec["solution_module"]
    out_path = export_dir / f"{pathlib.Path(name).stem}.ndjson"
    targets = export_targets(spec)
    t_exp = time.monotonic()
    with out_path.open("w", encoding="utf-8") as fh:
        exp_proc = subprocess.run(
            ["lake", "env", "leanexport", mod, "--", *targets],
            cwd=str(lean_wt),
            stdout=fh,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout,
        )
    if exp_proc.returncode != 0 or out_path.stat().st_size == 0:
        raise RuntimeError(
            f"leanexport failed for {name} (rc={exp_proc.returncode}): {exp_proc.stderr.strip()}"
        )
    return name, out_path, out_path.stat().st_size, time.monotonic() - t_exp


def build_and_export_challenges(
    base_sha: str,
    selected: list[tuple[str, dict[str, Any]]],
    export_dir: pathlib.Path,
    *,
    keep_worktree: bool,
    timeout: int,
    jobs: int = 1,
) -> tuple[dict[str, pathlib.Path], pathlib.Path | None]:
    export_dir.mkdir(parents=True, exist_ok=True)
    wt_dir = pathlib.Path(tempfile.mkdtemp(prefix="pudding-comparator-wt-"))
    print(f"Creating clean challenge worktree at {base_sha[:12]} ({wt_dir})...")
    proc = run(["git", "-C", str(ROOT), "worktree", "add", "--detach", str(wt_dir), base_sha])
    if proc.returncode != 0:
        raise RuntimeError(f"git worktree add failed:\n{proc.stderr}")

    try:
        modules = list(dict.fromkeys(spec["solution_module"] for _, spec in selected))
        for mod in modules:
            if not (wt_dir / module_rel_path(mod)).is_file():
                raise RuntimeError(
                    f"Challenge module {mod} ({module_rel_path(mod)}) not found at {base_sha}"
                )

        lean_wt = wt_dir / "lean"
        t_seed = time.monotonic()
        seeded_mathlib = seed_worktree_packages(lean_wt)
        if seeded_mathlib:
            print(
                f"Reused local .lake/packages with populated Mathlib build in "
                f"{time.monotonic() - t_seed:.1f}s (skipping `lake exe cache get`)"
            )
        else:
            print("Fetching Mathlib cache in challenge worktree...")
            t_cache = time.monotonic()
            cache_proc = run(["lake", "exe", "cache", "get"], cwd=lean_wt, timeout=timeout, capture=False)
            if cache_proc.returncode != 0:
                raise RuntimeError(
                    f"lake exe cache get failed in challenge worktree (rc={cache_proc.returncode})"
                )
            print(f"Fetched Mathlib cache in {time.monotonic() - t_cache:.1f}s")

        print(f"Building {len(modules)} challenge module(s) in challenge worktree...")
        t_build = time.monotonic()
        build_proc = run(["lake", "build", *modules], cwd=lean_wt, timeout=timeout, capture=False)
        if build_proc.returncode != 0:
            raise RuntimeError(f"lake build failed in challenge worktree (rc={build_proc.returncode})")
        print(f"Built {len(modules)} challenge module(s) in {time.monotonic() - t_build:.1f}s")

        exports: dict[str, pathlib.Path] = {}
        eff_jobs = max(1, min(jobs, len(selected)))
        print(f"Exporting {len(selected)} challenge(s) with jobs={eff_jobs}...")
        if eff_jobs <= 1:
            for name, spec in selected:
                _, out_path, nbytes, dt = _export_one_challenge(lean_wt, export_dir, name, spec, timeout)
                print(f"  Exported {out_path.name} ({nbytes} bytes, {dt:.1f}s)")
                exports[name] = out_path
        else:
            with ThreadPoolExecutor(max_workers=eff_jobs) as pool:
                futs = [
                    pool.submit(_export_one_challenge, lean_wt, export_dir, name, spec, timeout)
                    for name, spec in selected
                ]
                for fut in futs:
                    name, out_path, nbytes, dt = fut.result()
                    print(f"  Exported {out_path.name} ({nbytes} bytes, {dt:.1f}s)")
                    exports[name] = out_path
        return exports, (wt_dir if keep_worktree else None)
    finally:
        if not keep_worktree:
            rm_proc = run(["git", "-C", str(ROOT), "worktree", "remove", "--force", str(wt_dir)])
            if rm_proc.returncode != 0:
                print(
                    f"WARNING: failed to remove temp worktree {wt_dir}: {rm_proc.stderr.strip()}",
                    file=sys.stderr,
                )


def format_failure_reason(report: dict[str, Any]) -> str:
    inner = report.get("report", {})
    reasons: list[str] = []
    for step in ("build_solution", "export_solution", "compare_statements", "check_axioms"):
        info = inner.get(step, {})
        if info.get("judgement") == "failure":
            out = info.get("output", {})
            detail = ""
            if "str" in out:
                detail = out["str"].get("string", "").strip()
            elif "proc" in out:
                stderr = out["proc"].get("stderr", "").strip()
                stdout = out["proc"].get("stdout", "").strip()
                detail = stderr or stdout
            reasons.append(f"{step}: {detail[:500]}" if detail else step)
    for kname, kinfo in inner.get("kernel_reports", {}).items():
        if kinfo.get("judgement") == "failure":
            out = kinfo.get("output", {})
            detail = out.get("str", {}).get("string", "").strip() or out.get("proc", {}).get("stderr", "").strip()
            reasons.append(f"kernel[{kname}]: {detail[:500]}" if detail else f"kernel[{kname}]")
    return "; ".join(reasons) or f"judgement={report.get('judgement')!r}"


def run_comparator(
    name: str,
    challenge_export: pathlib.Path | None,
    timeout: int,
) -> tuple[bool, str]:
    spec_path = COMPARATOR_DIR / name
    cmd = ["lake", "comparator", f"--config={spec_path}"]
    if challenge_export is not None:
        cmd.append(f"--challenge-from-export={challenge_export}")
    cmd.append("--json")
    proc = run(cmd, cwd=LEAN_DIR, timeout=timeout)
    stdout = proc.stdout.strip()
    if not stdout:
        return False, f"rc={proc.returncode}, empty stdout, stderr={proc.stderr.strip()[:500]}"
    try:
        report = json.loads(stdout)
    except json.JSONDecodeError as exc:
        return False, f"rc={proc.returncode}, invalid JSON ({exc}): {stdout[:300]}"

    inner = report.get("report", {})
    ok = (
        proc.returncode == 0
        and report.get("judgement") == "accepted"
        and report.get("sandboxed") is True
        and inner.get("compare_statements", {}).get("judgement") == "success"
        and inner.get("check_axioms", {}).get("judgement") == "success"
        and inner.get("kernel_reports", {}).get("Lean default", {}).get("judgement") == "success"
    )
    if ok:
        return True, "accepted (sandboxed, statement-matched, axioms-clean, kernel-replayed)"
    return False, format_failure_reason(report)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--base-ref",
        default=None,
        help="Git ref/commit SHA for the immutable challenge export (default: baseline.json challenge_ref)",
    )
    parser.add_argument(
        "--check-manifest-only",
        action="store_true",
        help="Validate baseline.json, comparator/*.json, and Audit.lean without running Lean",
    )
    parser.add_argument(
        "--spec",
        action="append",
        default=None,
        help="Run only the named spec (e.g., DiscoveryScreen or DiscoveryScreen.json). Repeatable.",
    )
    parser.add_argument(
        "--check-local-challenges",
        action="store_true",
        help="Run direct `lake comparator --config=<spec>` against local ComparatorChallenges.* modules",
    )
    parser.add_argument(
        "--challenge-export-dir",
        type=pathlib.Path,
        default=None,
        help="Use pre-built <dir>/<stem>.ndjson challenge exports instead of building a base-ref worktree",
    )
    parser.add_argument(
        "--export-challenges-to",
        type=pathlib.Path,
        default=None,
        help="Persist exported challenge NDJSON files in this directory",
    )
    parser.add_argument(
        "--export-challenges-only",
        action="store_true",
        help="Validate specs/baseline/Audit.lean, export commit-pinned challenges to --export-challenges-to, and exit without running lake comparator",
    )
    parser.add_argument(
        "--shard",
        type=parse_shard,
        default=None,
        metavar="INDEX/TOTAL",
        help="Run only shard INDEX of TOTAL (1-indexed, e.g. 1/4), deterministically balanced by theorem count",
    )
    parser.add_argument(
        "--keep-worktree",
        action="store_true",
        help="Do not delete the temporary challenge git worktree (for debugging)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=_default_jobs(),
        help="Concurrent workers for challenge export and lake comparator (default: min(nproc, 8))",
    )
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="Disable persistent local caching of base-ref challenge exports",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=600,
        help="Per-step timeout in seconds (default: 600)",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be >= 1")
    if args.export_challenges_only:
        if args.export_challenges_to is None:
            parser.error("--export-challenges-only requires --export-challenges-to")
        if args.challenge_export_dir is not None:
            parser.error("--export-challenges-only cannot be combined with --challenge-export-dir")
        if args.check_local_challenges:
            parser.error("--export-challenges-only cannot be combined with --check-local-challenges")
        if args.check_manifest_only:
            parser.error("--export-challenges-only cannot be combined with --check-manifest-only")
    return args


def _run_comparators(
    selected: list[tuple[str, dict[str, Any]]],
    exports: dict[str, pathlib.Path | None],
    labels: dict[str, str],
    *,
    timeout: int,
    jobs: int,
    prebuild_modules: list[str],
) -> int:
    if len(selected) > 1 and jobs > 1 and prebuild_modules:
        t_pre = time.monotonic()
        print(f"Pre-building {len(prebuild_modules)} Lean module(s) before parallel comparison...")
        pre_proc = run(["lake", "build", *prebuild_modules], cwd=LEAN_DIR, timeout=timeout, capture=False)
        if pre_proc.returncode != 0:
            raise RuntimeError(f"Pre-build `lake build` failed (rc={pre_proc.returncode})")
        print(f"Pre-built {len(prebuild_modules)} module(s) in {time.monotonic() - t_pre:.1f}s")

    def _run_one(item: tuple[str, dict[str, Any]]) -> tuple[str, bool, str, float]:
        name, _ = item
        t0 = time.monotonic()
        ok, msg = run_comparator(name, exports[name], timeout=timeout)
        return name, ok, msg, time.monotonic() - t0

    eff_jobs = max(1, min(jobs, len(selected)))
    failures = 0
    if eff_jobs <= 1:
        for name, spec in selected:
            print(f"Comparing {name} ({len(spec['theorem_names'])} theorems) against {labels[name]}...")
            _, ok, msg, elapsed = _run_one((name, spec))
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {name} ({elapsed:.1f}s): {msg}")
            if not ok:
                failures += 1
    else:
        print(f"Running {len(selected)} comparator spec(s) in parallel (jobs={eff_jobs})...")
        with ThreadPoolExecutor(max_workers=eff_jobs) as pool:
            results = list(pool.map(_run_one, selected))
        for name, ok, msg, elapsed in results:
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {name} vs {labels[name]} ({elapsed:.1f}s): {msg}")
            if not ok:
                failures += 1
    return failures


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(line_buffering=True)

    args = parse_args()
    specs = load_local_specs()
    audited = load_audited_theorems()
    trusted_baseline, local_baseline, base_sha = load_trusted_baseline(args.base_ref)
    validate_specs(specs, trusted_baseline, local_baseline, base_sha, audited)

    total_theorems = sum(len(s["theorem_names"]) for s in specs.values())
    print(
        f"OK: validated {len(specs)} comparator specs ({total_theorems} theorems) "
        f"against pinned base {base_sha[:12]} and Audit.lean"
    )
    if args.check_manifest_only:
        return 0

    if args.spec:
        wanted = {s if s.endswith(".json") else f"{s}.json" for s in args.spec}
        unknown = sorted(wanted - set(specs))
        if unknown:
            print(f"ERROR: unknown spec(s): {unknown}", file=sys.stderr)
            return 2
        selected = [(name, specs[name]) for name in sorted(wanted)]
    else:
        selected = sorted(specs.items())

    if args.shard is not None:
        shard_index, shard_total = args.shard
        all_count = len(selected)
        selected = select_shard(selected, shard_index, shard_total)
        shard_theorems = sum(len(s["theorem_names"]) for _, s in selected)
        spec_names = ", ".join(pathlib.Path(n).stem for n, _ in selected) or "(none)"
        print(
            f"Shard {shard_index}/{shard_total}: selected {len(selected)}/{all_count} spec(s) "
            f"({shard_theorems} theorems): {spec_names}"
        )

    tmp_export_dir: tempfile.TemporaryDirectory[str] | None = None
    try:
        if args.check_local_challenges:
            local_exports = {name: None for name, _ in selected}
            local_labels = {name: spec["challenge_module"] for name, spec in selected}
            prebuild = list(
                dict.fromkeys(
                    m
                    for _, spec in selected
                    for m in (spec["solution_module"], spec["challenge_module"])
                )
            )
            failures = _run_comparators(
                selected,
                local_exports,
                local_labels,
                timeout=args.timeout,
                jobs=args.jobs,
                prebuild_modules=prebuild,
            )
            if failures:
                print(
                    f"\nFAILED: {failures}/{len(selected)} local comparator spec(s) rejected",
                    file=sys.stderr,
                )
                return 1
            print(
                f"\nPASSED: all {len(selected)} spec(s) accepted against ComparatorChallenges"
            )
            return 0

        if args.challenge_export_dir is not None:
            exports: dict[str, pathlib.Path | None] = {}
            spec_refs: dict[str, str] = {}
            for name, _ in selected:
                ref = effective_spec_challenge_ref(
                    name,
                    trusted_baseline,
                    local_baseline,
                    base_sha,
                    explicit_base_ref=(args.base_ref is not None),
                )
                spec_refs[name] = ref
                if ref == "local":
                    exports[name] = None
                else:
                    p = args.challenge_export_dir / f"{pathlib.Path(name).stem}.ndjson"
                    if not p.is_file():
                        raise RuntimeError(f"Missing pre-built challenge export: {p}")
                    exports[name] = p
        else:
            use_local_cache = (
                not args.no_cache
                and args.export_challenges_to is None
                and os.environ.get("CI", "").lower() not in ("true", "1")
            )
            cache_dir = _local_export_cache_dir() if use_local_cache else None
            if cache_dir is not None:
                cache_dir.mkdir(parents=True, exist_ok=True)
            if args.export_challenges_to is not None:
                export_dir = args.export_challenges_to.resolve()
                export_dir.mkdir(parents=True, exist_ok=True)
            else:
                tmp_export_dir = tempfile.TemporaryDirectory(prefix="pudding-comparator-exports-")
                export_dir = pathlib.Path(tmp_export_dir.name)
            exports = {}
            spec_refs = {}
            by_ref: dict[str, list[tuple[str, dict[str, Any]]]] = {}
            cached_hits = 0
            for name, spec in selected:
                ref = effective_spec_challenge_ref(
                    name,
                    trusted_baseline,
                    local_baseline,
                    base_sha,
                    explicit_base_ref=(args.base_ref is not None),
                )
                spec_refs[name] = ref
                if ref == "local":
                    exports[name] = None
                else:
                    if cache_dir is not None:
                        cache_path = cache_dir / f"{pathlib.Path(name).stem}-{_challenge_cache_key(ref, name, spec)}.ndjson"
                        if cache_path.is_file() and cache_path.stat().st_size > 0:
                            exports[name] = cache_path
                            cached_hits += 1
                            continue
                    by_ref.setdefault(ref, []).append((name, spec))
            if cached_hits:
                print(f"Reused {cached_hits} cached base-ref challenge export(s) from {cache_dir}")
            for ref, group in by_ref.items():
                group_exports, kept_wt = build_and_export_challenges(
                    ref,
                    group,
                    export_dir,
                    keep_worktree=args.keep_worktree,
                    timeout=args.timeout,
                    jobs=args.jobs,
                )
                for name, out_path in group_exports.items():
                    if cache_dir is not None:
                        cache_path = cache_dir / f"{pathlib.Path(name).stem}-{_challenge_cache_key(ref, name, specs[name])}.ndjson"
                        tmp_cache = cache_path.with_suffix(f".tmp.{os.getpid()}")
                        shutil.copy2(out_path, tmp_cache)
                        os.replace(tmp_cache, cache_path)
                        exports[name] = cache_path
                    else:
                        exports[name] = out_path
                if kept_wt is not None:
                    print(f"Kept challenge worktree at: {kept_wt}")

            if args.export_challenges_only:
                exported_names = sorted(n for n, p in exports.items() if p is not None)
                local_names = sorted(n for n, p in exports.items() if p is None)
                manifest_path = export_dir / "_export_manifest.json"
                manifest_path.write_text(
                    json.dumps(
                        {
                            "base_sha": base_sha,
                            "exported_specs": {n: spec_refs[n] for n in exported_names},
                            "local_specs": local_names,
                        },
                        indent=2,
                        sort_keys=True,
                    )
                    + "\n",
                    encoding="utf-8",
                )
                print(
                    f"OK: exported {len(exported_names)} commit-pinned challenge(s) to {export_dir} "
                    f"({len(local_names)} local spec(s) deferred to comparator)"
                )
                return 0

        labels = {
            name: (spec["challenge_module"] if spec_refs[name] == "local" else spec_refs[name][:12])
            for name, spec in selected
        }
        prebuild = list(
            dict.fromkeys(
                m
                for name, spec in selected
                for m in (
                    (spec["solution_module"], spec["challenge_module"])
                    if spec_refs[name] == "local"
                    else (spec["solution_module"],)
                )
            )
        )
        failures = _run_comparators(
            selected,
            exports,
            labels,
            timeout=args.timeout,
            jobs=args.jobs,
            prebuild_modules=prebuild,
        )

        if failures:
            print(f"\nFAILED: {failures}/{len(selected)} comparator spec(s) rejected", file=sys.stderr)
            return 1
        print(f"\nPASSED: all {len(selected)} comparator spec(s) accepted")
        return 0
    finally:
        if tmp_export_dir is not None:
            tmp_export_dir.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
