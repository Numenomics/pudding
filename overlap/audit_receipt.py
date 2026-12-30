"""Offline consistency check for the saved Lean run. This does not run Lean."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

SCRIPT_DIR = Path(__file__).resolve().parent


def _load_sibling_check():
    """Load sibling `check.py` cleanly even under `python3 -I` from a trusted gate directory."""
    mod_path = SCRIPT_DIR / "check.py"
    if not mod_path.is_file():
        raise RuntimeError(f"Missing sibling overlap check module: {mod_path}")
    spec = importlib.util.spec_from_file_location("_pudding_overlap_check", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load sibling overlap check module: {mod_path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_CHECK = _load_sibling_check()
ALLOWED = _CHECK.ALLOWED
ROOT = _CHECK.ROOT
SOURCES = _CHECK.SOURCES
SPEC = _CHECK.SPEC

AUDIT = ROOT / "audit"
INPUT = "5c95814cefcec52354c21304788d82c89f2434bda7d53a76e761d4ac59ff966f"

PINNED_TOPLEVEL_FILES = (
    "lean-toolchain",
    "modules.txt",
    "reproduce.sh",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def _verify_pinned_blob(git_root, base_sha, root, rel_overlap, rel):
    git_rel = f"{rel_overlap}/{rel}" if rel_overlap != "." else rel
    show_proc = subprocess.run(
        ["git", "-C", str(git_root), "show", f"{base_sha}:{git_rel}"],
        capture_output=True,
    )
    if show_proc.returncode != 0:
        raise AssertionError(
            f"Pinned overlap file {git_rel!r} missing at base revision {base_sha[:12]}: "
            f"{show_proc.stderr.decode('utf-8', errors='replace').strip()}"
        )
    local_path = root / rel
    if local_path.is_symlink():
        raise AssertionError(f"Pinned overlap file {git_rel!r} must not be a symlink")
    if not local_path.is_file():
        raise AssertionError(f"Pinned overlap file {git_rel!r} deleted relative to {base_sha[:12]}")
    expected_sha = digest_bytes(show_proc.stdout)
    actual_sha = digest(local_path)
    if actual_sha != expected_sha:
        raise AssertionError(
            f"Pinned overlap file {git_rel!r} modified relative to {base_sha[:12]} "
            f"(expected SHA256 {expected_sha}, got {actual_sha})"
        )


def check_base_ref(base_ref, overlap_dir=None, repo_root=None):
    """Fail closed if any file under `overlap/audit/` or pinned top-level files changed vs `base_ref`."""
    root = (overlap_dir or ROOT).resolve()
    git_root = (repo_root or root.parent).resolve()
    rev_proc = subprocess.run(
        ["git", "-C", str(git_root), "rev-parse", "--verify", f"{base_ref}^{{commit}}"],
        text=True,
        capture_output=True,
    )
    if rev_proc.returncode != 0:
        raise AssertionError(f"Could not resolve base ref {base_ref!r}: {rev_proc.stderr.strip()}")
    base_sha = rev_proc.stdout.strip()

    try:
        rel_overlap = root.relative_to(git_root).as_posix()
    except ValueError as exc:
        raise AssertionError(f"overlap dir {root} is not inside git repo {git_root}") from exc

    audit_git_prefix = f"{rel_overlap}/audit" if rel_overlap != "." else "audit"
    ls_proc = subprocess.run(
        ["git", "-C", str(git_root), "ls-tree", "-r", "-z", base_sha, "--", audit_git_prefix],
        capture_output=True,
    )
    if ls_proc.returncode != 0:
        raise AssertionError(
            f"git ls-tree failed for {base_sha[:12]}:{audit_git_prefix}: "
            f"{ls_proc.stderr.decode('utf-8', errors='replace').strip()}"
        )
    base_audit_rels = set()
    for entry in ls_proc.stdout.split(b"\0"):
        if not entry:
            continue
        meta, raw_path = entry.split(b"\t", 1)
        parts = meta.decode("utf-8").split()
        if len(parts) >= 3 and parts[1] == "blob":
            git_path = raw_path.decode("utf-8")
            prefix = f"{rel_overlap}/" if rel_overlap != "." else ""
            assert git_path.startswith(prefix), git_path
            base_audit_rels.add(git_path[len(prefix) :])
    if not base_audit_rels:
        raise AssertionError(f"No pinned files found under {audit_git_prefix!r} at {base_sha[:12]}")

    audit_dir = root / "audit"
    if audit_dir.is_symlink() or not audit_dir.is_dir():
        raise AssertionError(f"Pinned overlap audit directory missing or symlinked: {audit_dir}")
    local_audit_rels = set()
    for dirpath, dirnames, filenames in os.walk(audit_dir, followlinks=False):
        cur = Path(dirpath)
        for d in sorted(dirnames):
            dpath = cur / d
            if dpath.is_symlink():
                raise AssertionError(f"Symlink directory forbidden under overlap/audit/: {dpath}")
        for f in sorted(filenames):
            fpath = cur / f
            if fpath.is_symlink():
                raise AssertionError(f"Symlink file forbidden under overlap/audit/: {fpath}")
            local_audit_rels.add(fpath.relative_to(root).as_posix())

    added_audit = sorted(local_audit_rels - base_audit_rels)
    if added_audit:
        raise AssertionError(
            f"Unexpected file(s) added under {audit_git_prefix}/ relative to {base_sha[:12]}: {added_audit}"
        )
    removed_audit = sorted(base_audit_rels - local_audit_rels)
    if removed_audit:
        raise AssertionError(
            f"Pinned file(s) deleted under {audit_git_prefix}/ relative to {base_sha[:12]}: {removed_audit}"
        )

    pinned_rels = sorted(base_audit_rels) + list(PINNED_TOPLEVEL_FILES)
    for rel in pinned_rels:
        _verify_pinned_blob(git_root, base_sha, root, rel_overlap, rel)

    print(
        f"Pinned overlap receipts and metadata match base revision {base_sha[:12]} "
        f"({len(base_audit_rels)} audit files + {len(PINNED_TOPLEVEL_FILES)} top-level files)."
    )


def check_transfer(overlap_dir=None):
    root = (overlap_dir or ROOT).resolve()
    audit = root / "audit"
    lines = (audit / "verified.txt").read_text().splitlines()
    assert "version 4.24.0," in lines[0] and lines[1] == "Using Overlap.exact_all"
    assert len(lines) == len(SOURCES) + 3
    lean_files = list(root.glob("*.lean"))
    for f in lean_files:
        assert not f.is_symlink(), f"Symlink forbidden in overlap/: {f}"
    assert {f.stem for f in lean_files} == set(SOURCES)
    total = 0
    for name, line in zip(SOURCES, lines[2:-1], strict=True):
        match = re.fullmatch(r"PASS (\w+) (\d+) claims\. Axioms (.*?) SHA256 ([a-f0-9]{64})", line)
        assert match and name == match[1], name
        source = root / (name + ".lean")
        assert digest(source) == match[4], f"Changed proof: {name}. Replay before refreshing the audit."
        count = len(re.findall(r"^(?:private )?(?:theorem|lemma) +\w+", source.read_text(), re.M))
        assert count == int(match[2]) and (count or name == "EventDefinitions"), name
        assert match[3] == "none" or set(match[3].split(", ")) <= ALLOWED, name
        total += count
    assert total == 115 and lines[-1] == "PASS 115 Lean claims, including private lemmas."
    print("Recorded transfer: 12 source hashes and 115 declarations match.")


def check_external(source=None, overlap_dir=None):
    """Optionally compare all the upstream sources to an extracted v1 release."""
    root = (overlap_dir or ROOT).resolve()
    audit = root / "audit"
    prefix = "anc/Lean-overlap/"
    hashes = dict(reversed(l.split()) for l in (audit / "input-sha256.txt").read_text().splitlines())
    data = json.loads((audit / "receipt.json").read_text())
    assert hashes["source.tar"] == INPUT
    assert data["claim"] == "Overlap.exact_all : Overlap.MainClaim"
    assert data["objects"] == 788 and data["skipped"] == 0
    assert len(data["passes"]) == 371 and {"base", "final"} <= data["passes"].keys()
    assert data["declarations"] == 32206 and data["endpoints"] == 1404
    for key in ("objects", "declarations", "endpoints"):
        assert sum(part[key] for part in data["passes"].values()) == data[key], key
    assert len(data["toolchain"]["dependencies"]) == 9
    assert len(data["toolchain"]["overlay"]) == 6
    assert "version 4.24.0," in data["toolchain"]["compiler"]
    tools = {**data["verification_tools"], "replay.py": data["replay_driver_sha256"]}
    assert digest(root / "lean-toolchain") == tools["lean-toolchain"]
    for path in ("Tools/Verify.lean", "drive.py", "replay.py", "lake-manifest.json"):
        assert hashes[prefix + path] == tools[path]
    table = data["source_and_object_sha256"]
    assert len(table) == data["objects"]
    assert table["Overlap.Problem"][0] == SPEC == hashes[prefix + "Overlap/Problem.lean"]
    assert table["Overlap"][0] == hashes[prefix + "Overlap.lean"]
    for name, pair in table.items():
        assert re.fullmatch(r"Overlap(?:\.\w+)*", name), name
        assert len(pair) == 2 and all(re.fullmatch("[0-9a-f]{64}", s) for s in pair)
        if source:
            assert digest(source / (name.replace(".", "/") + ".lean")) == pair[0], name
    if source:
        for path, expected in tools.items():
            assert digest(source / path) == expected, path
        print("Upstream sources and verification tools match the replay receipt.")
    axioms = (audit / "theorem.txt").read_text().splitlines()
    assert len(axioms) == 3
    for name, line in zip(("arithmetic", "scalar_high", "exact_all"), axioms, strict=True):
        assert line == f"'Overlap.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    print("Recorded external replay: 788 modules, 32206 declarations, 1404 endpoints, no skips.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, help="directory containing Overlap.lean")
    cli.add_argument(
        "--overlap-dir",
        type=Path,
        default=None,
        help="Path to overlap/ directory to check (defaults to script directory)",
    )
    cli.add_argument(
        "--base-ref",
        default=None,
        help="Git ref/commit SHA to verify pinned overlap/audit/* receipts and lean-toolchain against",
    )
    args = cli.parse_args()
    overlap_dir = (args.overlap_dir or ROOT).resolve()
    if args.base_ref:
        check_base_ref(args.base_ref, overlap_dir=overlap_dir)
    check_transfer(overlap_dir=overlap_dir)
    check_external(args.source, overlap_dir=overlap_dir)
