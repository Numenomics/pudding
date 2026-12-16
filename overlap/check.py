"""Verify the finite-alphabet reduction against the author's rebuilt objects.

Use the 4.24.0 release and pinned dependencies of arXiv:2612.24469v1.
The optional --core run leaves Overlap.MainClaim as a hypothesis and skips
the two modules requiring the computational certificates. The default run
uses the full proof, including those certificates.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = ("EventDefinitions", "ProductLaw", "EventGraph", "EventConcentration",
           "DegreeLimit", "EventProfile", "SymmetricEvent", "EventWitness",
           "EventResidual", "TailRisk", "Rounding", "AppliedOverlap")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SPEC = "0e4c55ea4c16927f0d67a9d7d7fed03dce4a61cfe487e564a1252e24bcb27ae1"


def validate(lean, top, packages, core):
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    assert hashlib.sha256((top/"Overlap/Problem.lean").read_bytes()).hexdigest() == SPEC
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert "version 4.24.0," in version, version
    print(version, flush=True)
    print("Conditional reduction only" if core else "Using Overlap.exact_all", flush=True)
    dirs = [top/"work/extra", top/"work/compiled"]
    pins = json.loads((top/"lake-manifest.json").read_text())["packages"]
    assert len(pins) == 9
    for dep in pins:
        p = packages / dep["name"]
        assert p.is_dir()
        dirs.append(p/".lake/build/lib/lean")
    meta = json.loads((top/"work/toolchain.json").read_text())
    assert meta["dependencies"] == {p["name"]: p["rev"] for p in pins}
    assert meta == json.loads((ROOT/"audit/receipt.json").read_text())["toolchain"]
    assert sorted(x.stem for x in ROOT.glob("*.lean")) == sorted(SOURCES)
    total = 0
    with tempfile.TemporaryDirectory(prefix="finite-product-lean-") as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, [tmp]+dirs)))
        for mod in SOURCES:
            if core and mod in {"Rounding", "AppliedOverlap"}:
                continue
            src = (ROOT/(mod+".lean")).read_text()
            assert not re.search(r"\b(sorry|axiom|admit|unsafe|opaque|extern|implemented_by|native_decide|bv_decide|run_tac|sorryAx|maxHeartbeats)\b", src)
            assert not re.search(r"^#|^set_option|^macro|^elab|^syntax", src, re.M)
            assert re.findall(r"^namespace (\w+)$", src, re.M) == ["ProductEvents"]
            names = re.findall(r"^(?:private )?(?:theorem|lemma) +(\w+)", src, re.M)
            assert names or mod == "EventDefinitions"
            asserts = "\n".join("#print axioms ProductEvents."+n for n in names)
            path = Path(tmp)/(mod+".lean")
            path.write_text(src+"\n"+asserts+"\n")
            run = subprocess.run([lean,"-j1","-M5200","-DwarningAsError=true",
                "-o",mod+".olean", path.name],cwd=tmp,env=env,text=True,capture_output=True)
            out = run.stdout+run.stderr
            if run.returncode or "sorryAx" in out:
                raise RuntimeError(out)
            used = set()
            for name in names:
                tag = "ProductEvents."+name+"'"
                match = re.search(re.escape(tag)+r" depends on axioms: \[([^]]*)\]",out)
                if match is None:
                    if tag+" does not depend on any axioms" not in out:
                        raise AssertionError((tag,out[:900]))
                else:
                    used.update(x.strip() for x in match.group(1).split(","))
            assert used <= ALLOWED
            total += len(names)
            print("PASS", mod, len(names), "claims. Axioms", ", ".join(sorted(used)) or "none",
                  "SHA256", hashlib.sha256(src.encode()).hexdigest(), flush=True)
    assert total == (104 if core else 115)
    print("PASS", total, "Lean claims, including private lemmas.",flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean", type=Path)
    p.add_argument("overlap_source", type=Path)
    p.add_argument("packages", type=Path)
    p.add_argument("--core", action="store_true")
    args = p.parse_args()
    validate(args.lean.resolve(), args.overlap_source.resolve(), args.packages.resolve(),
             args.core)
