"""Offline consistency check for the saved Lean run. This does not run Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import re

from check import ALLOWED, ROOT, SOURCES, SPEC

AUDIT = ROOT / "audit"
INPUT = "5c95814cefcec52354c21304788d82c89f2434bda7d53a76e761d4ac59ff966f"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_transfer():
    lines = (AUDIT / "verified.txt").read_text().splitlines()
    assert "version 4.24.0," in lines[0] and lines[1] == "Using Overlap.exact_all"
    assert len(lines) == len(SOURCES) + 3
    assert {f.stem for f in ROOT.glob("*.lean")} == set(SOURCES)
    total = 0
    for name, line in zip(SOURCES, lines[2:-1], strict=True):
        match = re.fullmatch(r"PASS (\w+) (\d+) claims\. Axioms (.*?) SHA256 ([a-f0-9]{64})", line)
        assert match and name == match[1], name
        source = ROOT / (name + ".lean")
        assert digest(source) == match[4], f"Changed proof: {name}. Replay before refreshing the audit."
        count = len(re.findall(r"^(?:private )?(?:theorem|lemma) +\w+", source.read_text(), re.M))
        assert count == int(match[2]) and (count or name == "EventDefinitions"), name
        assert match[3] == "none" or set(match[3].split(", ")) <= ALLOWED, name
        total += count
    assert total == 115 and lines[-1] == "PASS 115 Lean claims, including private lemmas."
    print("Recorded transfer: 12 source hashes and 115 declarations match.")


def check_external(source=None):
    """Optionally compare all the upstream sources to an extracted v1 release."""
    prefix = "anc/Lean-overlap/"
    hashes = dict(reversed(l.split()) for l in (AUDIT / "input-sha256.txt").read_text().splitlines())
    data = json.loads((AUDIT / "receipt.json").read_text())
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
    assert digest(ROOT / "lean-toolchain") == tools["lean-toolchain"]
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
    axioms = (AUDIT / "theorem.txt").read_text().splitlines()
    assert len(axioms) == 3
    for name, line in zip(("arithmetic", "scalar_high", "exact_all"), axioms, strict=True):
        assert line == f"'Overlap.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    print("Recorded external replay: 788 modules, 32206 declarations, 1404 endpoints, no skips.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source", type=Path, help="directory containing Overlap.lean")
    args = cli.parse_args()
    check_transfer()
    check_external(args.source)
