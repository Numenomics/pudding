#!/usr/bin/env python3
"""Single-command Trusted Computing Base (TCB) & documentation drift audit for pudding.

Inspired by `mirendev/proof`'s `proofreport`, this zero-dependency script computes live
counts across all six `*Audit.lean` files, `comparator/baseline.json`, `scan_tokens.py`
(including the `partial` ban), and `lean/test_plan_validator/run_tests.sh`, checks
`README.md`, `TRUSTED.md`, and `comparator/README.md` for count drift (`--check-docs`),
and optionally integrates `keithadler/lean-linter` findings (`--with-lean-linter`).
"""

from __future__ import annotations

import argparse
import ast
import importlib.util
import json
import os
import pathlib
import re
import subprocess
import sys
from typing import Any, Sequence

AUDIT_FILES: tuple[tuple[str, str, str], ...] = (
    ("Cascade", "src", "lean/src/Cascade/Audit.lean"),
    ("Foundations", "src", "lean/src/Foundations/Audit.lean"),
    ("Sbi.Prism", "src", "lean/src/Sbi/Prism/Audit.lean"),
    ("Sbi.Pfn", "src", "lean/src/Sbi/PfnAudit.lean"),
    ("NumenomicsPPL", "src", "lean/src/NumenomicsPPL/Audit.lean"),
    ("NumenomicsPlan", "plan", "lean/plan/NumenomicsPlan/Audit.lean"),
)

DEFAULT_LEAN_LINTER_CHECKS = "fake-literal,fake-operator,vacuous,diamond,trust"
DEFAULT_LEAN_LINTER_MODULES = (
    "Cascade",
    "Foundations",
    "Sbi",
    "NumenomicsPPL",
    "NumenomicsPlan",
)


def _load_scan_tokens() -> Any:
    mod_path = pathlib.Path(__file__).resolve().parent / "scan_tokens.py"
    spec = importlib.util.spec_from_file_location("_proofreport_scan_tokens", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load scan_tokens module from {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def collect_audit_counts(root: pathlib.Path, scan_tokens: Any) -> dict[str, Any]:
    per_file: dict[str, dict[str, Any]] = {}
    lean_src_total = 0
    lean_plan_total = 0
    duplicates: dict[str, list[str]] = {}

    for label, tree, rel_path in AUDIT_FILES:
        path = root / rel_path
        if not path.is_file():
            raise RuntimeError(f"Missing audit file: {rel_path}")
        src = scan_tokens.read_lean_source(path)
        decls = scan_tokens.parse_print_axioms_decls(src)
        seen: set[str] = set()
        dups: list[str] = []
        for d in decls:
            if d in seen and d not in dups:
                dups.append(d)
            seen.add(d)
        if dups:
            duplicates[rel_path] = dups
        count = len(seen)
        per_file[rel_path] = {
            "label": label,
            "tree": tree,
            "count": count,
            "raw_entries": len(decls),
            "duplicates": dups,
        }
        if tree == "src":
            lean_src_total += count
        else:
            lean_plan_total += count

    return {
        "files": per_file,
        "lean_src_total": lean_src_total,
        "lean_plan_total": lean_plan_total,
        "combined_total": lean_src_total + lean_plan_total,
        "duplicate_entries": duplicates,
    }


def collect_comparator_counts(root: pathlib.Path) -> dict[str, Any]:
    baseline_path = root / "comparator" / "baseline.json"
    if not baseline_path.is_file():
        raise RuntimeError(f"Missing comparator baseline: {baseline_path}")
    baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
    if not isinstance(baseline, dict):
        raise RuntimeError("comparator/baseline.json: top-level JSON must be an object")
    default_ref = baseline.get("challenge_ref", "")
    specs = baseline.get("specs")
    if not isinstance(specs, dict) or not specs:
        raise RuntimeError("comparator/baseline.json: `specs` must be a non-empty object")

    spec_count = len(specs)
    pinned_theorem_count = 0
    local_pin_specs: list[str] = []
    by_library: dict[str, dict[str, int]] = {}

    for spec_name, entry in sorted(specs.items()):
        if not isinstance(entry, dict):
            raise RuntimeError(
                f"comparator/baseline.json: spec entry for {spec_name!r} must be an object"
            )
        raw_tcount = entry.get("theorem_count")
        if isinstance(raw_tcount, bool) or not isinstance(raw_tcount, int) or raw_tcount < 0:
            raise RuntimeError(
                f"comparator/baseline.json: invalid theorem_count for {spec_name!r}: {raw_tcount!r}"
            )
        tcount = raw_tcount
        pinned_theorem_count += tcount
        ref = entry.get("challenge_ref", default_ref)
        if ref == "local":
            local_pin_specs.append(spec_name)
        mod = str(entry.get("module", ""))
        lib = mod.split(".", 1)[0] if mod else "unknown"
        bucket = by_library.setdefault(lib, {"specs": 0, "theorems": 0})
        bucket["specs"] += 1
        bucket["theorems"] += tcount

    return {
        "schema_version": baseline.get("schema_version"),
        "spec_count": spec_count,
        "pinned_theorem_count": pinned_theorem_count,
        "local_pin_count": len(local_pin_specs),
        "local_pin_specs": local_pin_specs,
        "by_library": by_library,
    }


def collect_scan_tokens_status(root: pathlib.Path, scan_tokens: Any) -> dict[str, Any]:
    partial_re = re.compile(r"\bpartial\b")
    per_dir: dict[str, dict[str, Any]] = {}
    all_bad: list[dict[str, Any]] = []
    total_files = 0
    partial_code_hits: dict[str, list[str]] = {}

    partial_banned = "partial" in scan_tokens.FORBIDDEN_TOKENS
    for rel_dir in ("lean/src", "lean/plan", "overlap"):
        d = root / rel_dir
        if not d.is_dir():
            raise RuntimeError(f"Missing Lean source directory: {rel_dir}")
        paths = scan_tokens._collect_scan_files(root, [rel_dir], [], [])
        bad = scan_tokens.scan_files(paths, allow_sorry=False)
        dir_bad: list[dict[str, Any]] = []
        dir_partial: list[str] = []
        for path, hits in bad:
            disp = path.relative_to(root.resolve()).as_posix()
            entry = {"file": disp, "hits": hits}
            dir_bad.append(entry)
            all_bad.append(entry)
            if partial_banned and any(h == "partial" for h in hits):
                dir_partial.append(disp)

        if not partial_banned:
            for path in paths:
                src = scan_tokens.read_lean_source(path)
                try:
                    clean = scan_tokens.strip_lean_comments(src)
                except scan_tokens.LeanLexError:
                    clean = src
                if partial_re.search(clean):
                    dir_partial.append(path.relative_to(root.resolve()).as_posix())
        partial_code_hits[rel_dir] = dir_partial
        per_dir[rel_dir] = {
            "files": len(paths),
            "bad_files": len(dir_bad),
            "partial_hits": len(dir_partial),
        }
        total_files += len(paths)

    return {
        "ok": len(all_bad) == 0,
        "partial_banned": "partial" in scan_tokens.FORBIDDEN_TOKENS,
        "total_files": total_files,
        "per_dir": per_dir,
        "bad_files": all_bad,
        "partial_hits": {k: len(v) for k, v in partial_code_hits.items()},
        "partial_hit_files": partial_code_hits,
    }


def collect_plan_validator_fixture_count(root: pathlib.Path) -> dict[str, Any]:
    script_path = root / "lean" / "test_plan_validator" / "run_tests.sh"
    if not script_path.is_file():
        raise RuntimeError(f"Missing plan_validator test runner: {script_path}")
    text = script_path.read_text(encoding="utf-8")
    m = re.search(r"<<'PY'\n(.*?)\nPY\b", text, re.S)
    if not m:
        raise RuntimeError(f"Could not locate embedded Python block in {script_path}")
    tree = ast.parse(m.group(1), filename=str(script_path))
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == "tests":
                    if not isinstance(node.value, ast.List):
                        raise RuntimeError("`tests` in run_tests.sh is not a list literal")
                    if any(isinstance(el, ast.Starred) for el in node.value.elts):
                        raise RuntimeError("`tests` in run_tests.sh must not contain starred unpacking")
                    return {
                        "script": "lean/test_plan_validator/run_tests.sh",
                        "fixture_count": len(node.value.elts),
                    }
    raise RuntimeError(f"Could not locate `tests = [...]` assignment in {script_path}")


def run_lean_linter(
    root: pathlib.Path,
    linter_bin: str,
    *,
    checks: str = DEFAULT_LEAN_LINTER_CHECKS,
    modules: Sequence[str] = DEFAULT_LEAN_LINTER_MODULES,
) -> dict[str, Any]:
    bin_path = pathlib.Path(linter_bin).expanduser().resolve()
    if not bin_path.is_file():
        raise RuntimeError(f"lean-linter binary not found: {bin_path}")
    module_list = [m for m in modules if m]
    if not module_list:
        raise RuntimeError("lean-linter requires at least one non-empty module name")
    lean_dir = root / "lean"
    cmd = ["lake", "env", str(bin_path), "--json"]
    if checks and checks.lower() != "all":
        cmd.extend(["--checks", checks])
    cmd.extend(module_list)
    env = os.environ.copy()
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{env.get('PATH', '')}{os.pathsep}{elan_bin}" if env.get("PATH") else elan_bin
    proc = subprocess.run(
        cmd,
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode not in (0, 1):
        raise RuntimeError(
            f"lean-linter failed (exit {proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}"
        )
    findings: list[dict[str, Any]] = []
    counts_by_check: dict[str, int] = {}
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            item = json.loads(line)
        except json.JSONDecodeError as exc:
            raise RuntimeError(f"lean-linter emitted invalid JSONL: {line!r}") from exc
        if not isinstance(item, dict):
            raise RuntimeError(f"lean-linter JSONL entry must be an object, got {type(item).__name__}")
        findings.append(item)
        chk = str(item.get("check", "unknown"))
        counts_by_check[chk] = counts_by_check.get(chk, 0) + 1
    if proc.returncode == 1 and not findings:
        raise RuntimeError(
            f"lean-linter exited 1 with no JSONL findings: {proc.stderr.strip() or proc.stdout.strip()}"
        )
    return {
        "binary": str(bin_path),
        "checks": checks,
        "modules": module_list,
        "exit_code": proc.returncode,
        "finding_count": len(findings),
        "counts_by_check": counts_by_check,
        "findings": findings,
    }


def _parse_int(token: str) -> int:
    return int(token.replace(",", ""))


def _line_number(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def check_docs_parity(root: pathlib.Path, report: dict[str, Any]) -> list[str]:
    """Verify live counts match README.md, TRUSTED.md, and comparator/README.md."""
    audits = report["audits"]
    files = audits["files"]
    comp = report["comparator"]
    pv = report["plan_validator"]

    cascade = files["lean/src/Cascade/Audit.lean"]["count"]
    foundations = files["lean/src/Foundations/Audit.lean"]["count"]
    sbi_prism = files["lean/src/Sbi/Prism/Audit.lean"]["count"]
    sbi_pfn = files["lean/src/Sbi/PfnAudit.lean"]["count"]
    ppl = files["lean/src/NumenomicsPPL/Audit.lean"]["count"]
    plan = files["lean/plan/NumenomicsPlan/Audit.lean"]["count"]
    src_total = audits["lean_src_total"]
    combined = audits["combined_total"]

    specs = comp["spec_count"]
    pinned = comp["pinned_theorem_count"]
    outside = src_total - pinned
    by_lib = comp["by_library"]
    cascade_specs = by_lib.get("Cascade", {}).get("specs", 0)
    cascade_pinned = by_lib.get("Cascade", {}).get("theorems", 0)
    ppl_specs = by_lib.get("NumenomicsPPL", {}).get("specs", 0)
    ppl_pinned = by_lib.get("NumenomicsPPL", {}).get("theorems", 0)
    sbi_specs = by_lib.get("Sbi", {}).get("specs", 0)
    sbi_pinned = by_lib.get("Sbi", {}).get("theorems", 0)

    fixtures = pv["fixture_count"]

    # Each rule is (rel_doc_path, description, regex_with_named_groups, expected_group_values).
    # Every match of the regex in the file is checked (catching partial updates).
    rules: list[tuple[str, str, str, dict[str, int]]] = [
        # README.md
        (
            "README.md",
            "combined audited declarations headline",
            r"\*\*(?P<combined>[\d,]+) total audited declarations\*\*",
            {"combined": combined},
        ),
        (
            "README.md",
            "lean/src audited declarations breakdown",
            r"\*\*(?P<src>[\d,]+) `lean/src/` declarations\*\*\s*"
            r"\(`Cascade` (?P<cascade>[\d,]+), `Foundations` (?P<foundations>[\d,]+), "
            r"`Sbi` (?P<sbi_prism>[\d,]+) \+ (?P<sbi_pfn>[\d,]+), `NumenomicsPPL` (?P<ppl>[\d,]+)\)",
            {
                "src": src_total,
                "cascade": cascade,
                "foundations": foundations,
                "sbi_prism": sbi_prism,
                "sbi_pfn": sbi_pfn,
                "ppl": ppl,
            },
        ),
        (
            "README.md",
            "comparator-pinned summary and library breakdown",
            r"\*\*(?P<pinned>[\d,]+) comparator-pinned theorems across (?P<specs>[\d,]+) specs\*\*\s*"
            r"\(`Cascade` (?P<cascade_pinned>[\d,]+) across (?P<cascade_specs>[\d,]+) specs, "
            r"`NumenomicsPPL` (?P<ppl_pinned>[\d,]+) across (?P<ppl_specs>[\d,]+) specs, "
            r"`Sbi` (?P<sbi_pinned>[\d,]+) across (?P<sbi_specs>[\d,]+) specs",
            {
                "pinned": pinned,
                "specs": specs,
                "cascade_pinned": cascade_pinned,
                "cascade_specs": cascade_specs,
                "ppl_pinned": ppl_pinned,
                "ppl_specs": ppl_specs,
                "sbi_pinned": sbi_pinned,
                "sbi_specs": sbi_specs,
            },
        ),
        (
            "README.md",
            "outside comparator specs count",
            r"with (?P<outside>[\d,]+) outside the comparator specs",
            {"outside": outside},
        ),
        (
            "README.md",
            "NumenomicsPlan declarations and fixture count",
            r"plus \*\*(?P<plan>[\d,]+) declarations\*\* in \[`lean/plan/NumenomicsPlan/Audit\.lean`\][^\n]*?\(`(?P<fixtures>[\d,]+)` fixture checks\)",
            {"plan": plan, "fixtures": fixtures},
        ),
        (
            "README.md",
            "Verify PPL NumenomicsPPL/NumenomicsPlan counts",
            r"`NumenomicsPPL/Audit\.lean` \((?P<ppl>[\d,]+) declarations[^\n]*?"
            r"`lean/plan/NumenomicsPlan/Audit\.lean` \((?P<plan>[\d,]+) declarations[^\n]*?"
            r"with (?P<fixtures>[\d,]+) fixture checks\)",
            {"ppl": ppl, "plan": plan, "fixtures": fixtures},
        ),
        (
            "README.md",
            "all comparator specs count",
            r"all (?P<specs>[\d,]+) comparator specs \((?P<pinned>[\d,]+) theorems\)",
            {"specs": specs, "pinned": pinned},
        ),
        (
            "README.md",
            "all audited declarations references",
            r"all (?P<combined>[\d,]+) audited declarations",
            {"combined": combined},
        ),
        (
            "README.md",
            "comparator summary footer",
            r"specifications \((?P<pinned>[\d,]+) theorems across (?P<specs>[\d,]+) `Cascade`",
            {"pinned": pinned, "specs": specs},
        ),
        # TRUSTED.md
        (
            "TRUSTED.md",
            "comparator replay pinned theorem/spec counts",
            r"replays all \*\*(?P<pinned>[\d,]+) comparator-pinned theorems\*\* \(across (?P<specs>[\d,]+) specs",
            {"pinned": pinned, "specs": specs},
        ),
        (
            "TRUSTED.md",
            "Cascade/Foundations/Sbi audit counts",
            r"`Cascade/Audit\.lean` \((?P<cascade>[\d,]+)\), `Foundations/Audit\.lean` \((?P<foundations>[\d,]+)\), "
            r"`Sbi/Prism/Audit\.lean` \((?P<sbi_prism>[\d,]+)\), and `Sbi/PfnAudit\.lean` \((?P<sbi_pfn>[\d,]+)\)",
            {
                "cascade": cascade,
                "foundations": foundations,
                "sbi_prism": sbi_prism,
                "sbi_pfn": sbi_pfn,
            },
        ),
        (
            "TRUSTED.md",
            "NumenomicsPPL + lean/src + NumenomicsPlan + combined + fixture counts",
            r"remaining (?P<ppl>[\d,]+) `NumenomicsPPL/Audit\.lean` declarations "
            r"\(bringing the audited `lean/src/` total across five `\*Audit\.lean` files to \*\*(?P<src>[\d,]+) declarations\*\* "
            r"— (?P<pinned>[\d,]+) comparator-pinned across (?P<specs>[\d,]+) specs plus (?P<outside>[\d,]+) audited[^\n]*?"
            r"plus \*\*(?P<plan>[\d,]+) audited declarations\*\*[^\n]*?"
            r"to \*\*(?P<combined>[\d,]+) declarations\*\*, verified alongside the `plan_validator` executable and its (?P<fixtures>[\d,]+)-check",
            {
                "ppl": ppl,
                "src": src_total,
                "pinned": pinned,
                "specs": specs,
                "outside": outside,
                "plan": plan,
                "combined": combined,
                "fixtures": fixtures,
            },
        ),
        (
            "TRUSTED.md",
            "comparator replay summary",
            r"\((?P<pinned>[\d,]+) comparator theorems across (?P<specs>[\d,]+) specs\)",
            {"pinned": pinned, "specs": specs},
        ),
        (
            "TRUSTED.md",
            "paranoid combined audited declarations",
            r"all (?P<combined>[\d,]+) audited declarations",
            {"combined": combined},
        ),
        (
            "TRUSTED.md",
            "paranoid pinned comparator specs",
            r"All (?P<specs>[\d,]+) pinned comparator specifications \((?P<pinned>[\d,]+) theorems",
            {"specs": specs, "pinned": pinned},
        ),
        (
            "TRUSTED.md",
            "paranoid all audited declarations bullet",
            r"All (?P<combined>[\d,]+) audited declarations",
            {"combined": combined},
        ),
        (
            "TRUSTED.md",
            "merged baseline specs count",
            r"all (?P<specs>[\d,]+) merged specs in `comparator/baseline\.json`",
            {"specs": specs - comp["local_pin_count"]},
        ),
        (
            "TRUSTED.md",
            "slean-pr fixture check count",
            r"offline fixture suite \(`(?P<fixtures>[\d,]+)` checks\)",
            {"fixtures": fixtures},
        ),
        # comparator/README.md
        (
            "comparator/README.md",
            "top-line spec and theorem count",
            r"The (?P<specs>[\d,]+) JSON files list (?P<pinned>[\d,]+) proved theorem names",
            {"specs": specs, "pinned": pinned},
        ),
        (
            "comparator/README.md",
            "NumenomicsPPL comparator count",
            r"(?P<ppl_pinned>[\d,]+) across\s+`NumenomicsPPL` modules",
            {"ppl_pinned": ppl_pinned},
        ),
        (
            "comparator/README.md",
            "Sbi comparator count",
            r"plus\s+(?P<sbi_pinned>[\d,]+)\s+across\s+all\s+standalone\s+`Sbi`\s+modules",
            {"sbi_pinned": sbi_pinned},
        ),
        (
            "comparator/README.md",
            "full audit manifest breakdown",
            r"these (?P<pinned>[\d,]+) pinned theorems sit inside \*\*(?P<src>[\d,]+) audited `lean/src/` declarations\*\* "
            r"\(`Cascade` (?P<cascade>[\d,]+), `Foundations` (?P<foundations>[\d,]+), "
            r"`Sbi` (?P<sbi_prism>[\d,]+) \+ (?P<sbi_pfn>[\d,]+), `NumenomicsPPL` (?P<ppl>[\d,]+); "
            r"\*\*(?P<outside>[\d,]+)\*\* outside comparator coverage\)",
            {
                "pinned": pinned,
                "src": src_total,
                "cascade": cascade,
                "foundations": foundations,
                "sbi_prism": sbi_prism,
                "sbi_pfn": sbi_pfn,
                "ppl": ppl,
                "outside": outside,
            },
        ),
        (
            "comparator/README.md",
            "NumenomicsPlan and combined total",
            r"audits \*\*(?P<plan>[\d,]+) declarations\*\*[^\n]*?`(?P<fixtures>[\d,]+)` `plan_validator` fixture checks[^\n]*?for \*\*(?P<combined>[\d,]+)\*\* combined audited declarations",
            {"plan": plan, "fixtures": fixtures, "combined": combined},
        ),
    ]

    errors: list[str] = []
    cache: dict[str, str | None] = {}
    for rel_doc, desc, pattern, expected in rules:
        if rel_doc not in cache:
            doc_path = root / rel_doc
            if not doc_path.is_file():
                errors.append(f"{rel_doc}: file missing")
                cache[rel_doc] = None
                continue
            content = doc_path.read_text(encoding="utf-8")
            if not content.strip():
                errors.append(f"{rel_doc}: file is empty")
                cache[rel_doc] = None
                continue
            cache[rel_doc] = content
        text = cache[rel_doc]
        if text is None:
            continue
        matches = list(re.finditer(pattern, text))
        if not matches:
            errors.append(f"{rel_doc}: missing expected count phrase ({desc})")
            continue
        for m in matches:
            lineno = _line_number(text, m.start())
            for key, live_val in expected.items():
                doc_val = _parse_int(m.group(key))
                if doc_val != live_val:
                    errors.append(
                        f"{rel_doc}:{lineno}: count drift in {desc} [{key}]: "
                        f"doc={doc_val:,}, live={live_val:,}"
                    )

    return errors


def build_report(
    root: pathlib.Path,
    *,
    check_docs: bool = False,
    allow_local_pins: bool = False,
    lean_linter_bin: str | None = None,
    lean_linter_checks: str = DEFAULT_LEAN_LINTER_CHECKS,
    lean_linter_modules: Sequence[str] = DEFAULT_LEAN_LINTER_MODULES,
) -> dict[str, Any]:
    scan_tokens = _load_scan_tokens()
    audits = collect_audit_counts(root, scan_tokens)
    comparator = collect_comparator_counts(root)
    scanner = collect_scan_tokens_status(root, scan_tokens)
    plan_validator = collect_plan_validator_fixture_count(root)

    report: dict[str, Any] = {
        "repo_root": str(root.resolve()),
        "audits": audits,
        "comparator": comparator,
        "scan_tokens": scanner,
        "plan_validator": plan_validator,
    }

    if lean_linter_bin is not None:
        report["lean_linter"] = run_lean_linter(
            root,
            lean_linter_bin,
            checks=lean_linter_checks,
            modules=lean_linter_modules,
        )

    doc_errors: list[str] = []
    if check_docs:
        doc_errors = check_docs_parity(root, report)
        report["doc_parity"] = {
            "ok": len(doc_errors) == 0,
            "errors": doc_errors,
        }

    ok = (
        scanner["ok"]
        and scanner["partial_banned"]
        and all(v == 0 for v in scanner["partial_hits"].values())
        and not audits["duplicate_entries"]
        and (allow_local_pins or comparator["local_pin_count"] == 0)
        and (len(doc_errors) == 0 if check_docs else True)
    )
    report["ok"] = ok
    return report


def format_text_report(report: dict[str, Any]) -> str:
    lines: list[str] = []
    audits = report["audits"]
    comp = report["comparator"]
    scanner = report["scan_tokens"]
    pv = report["plan_validator"]

    lines.append("=== Pudding TCB & Drift Proof Report ===")
    lines.append("")
    lines.append("1. Audited Declarations (*Audit.lean)")
    for rel_path, info in audits["files"].items():
        dup_note = f" (DUPLICATES: {len(info['duplicates'])})" if info["duplicates"] else ""
        lines.append(f"  - {rel_path:<38} {info['count']:>5,d}  [{info['label']}]{dup_note}")
    lines.append(f"  - {'lean/src/ subtotal':<38} {audits['lean_src_total']:>5,d}")
    lines.append(f"  - {'lean/plan/ subtotal':<38} {audits['lean_plan_total']:>5,d}")
    lines.append(f"  - {'Combined audited total':<38} {audits['combined_total']:>5,d}")

    lines.append("")
    lines.append("2. Comparator Baseline (comparator/baseline.json)")
    lines.append(f"  - Specs:                {comp['spec_count']:,d}")
    lines.append(f"  - Pinned theorems:      {comp['pinned_theorem_count']:,d}")
    outside = audits["lean_src_total"] - comp["pinned_theorem_count"]
    lines.append(f"  - Outside comparator:   {outside:,d} (in lean/src/)")
    lines.append(f"  - \"local\" pins:         {comp['local_pin_count']:,d}")
    for lib, stats in sorted(comp["by_library"].items()):
        lines.append(
            f"    * {lib:<16} {stats['theorems']:>5,d} theorems across {stats['specs']:>2d} specs"
        )

    lines.append("")
    lines.append("3. Static Token Scanner (comparator/scan_tokens.py)")
    lines.append(
        f"  - Status:               {'OK' if scanner['ok'] else 'FAIL'} "
        f"({scanner['total_files']:,d} files, {len(scanner['bad_files'])} violating)"
    )
    lines.append(
        f"  - `partial` ban active: {'yes' if scanner['partial_banned'] else 'NO'}"
    )
    for rel_dir, stats in scanner["per_dir"].items():
        lines.append(
            f"    * {rel_dir:<10} {stats['files']:>4d} files | "
            f"violations={stats['bad_files']} | partial={stats['partial_hits']}"
        )

    lines.append("")
    lines.append("4. Plan Validator Offline Fixtures")
    lines.append(f"  - Fixture checks:       {pv['fixture_count']:,d} ({pv['script']})")

    if "lean_linter" in report:
        ll = report["lean_linter"]
        lines.append("")
        lines.append("5. lean-linter Audit Hook")
        lines.append(f"  - Binary:               {ll['binary']}")
        lines.append(f"  - Checks:               {ll['checks']}")
        lines.append(f"  - Findings:             {ll['finding_count']:,d}")
        for chk, cnt in sorted(ll["counts_by_check"].items()):
            lines.append(f"    * {chk:<20} {cnt:,d}")

    if "doc_parity" in report:
        dp = report["doc_parity"]
        section_no = 6 if "lean_linter" in report else 5
        lines.append("")
        lines.append(f"{section_no}. Documentation Count Parity (--check-docs)")
        if dp["ok"]:
            lines.append("  - Status:               OK (README.md, TRUSTED.md, comparator/README.md match live counts)")
        else:
            lines.append(f"  - Status:               DRIFT ({len(dp['errors'])} mismatch(es))")
            for err in dp["errors"]:
                lines.append(f"    * {err}")

    lines.append("")
    lines.append(f"OVERALL: {'PASS' if report['ok'] else 'FAIL'}")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Repository root (default: parent of comparator/)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON instead of text summary",
    )
    parser.add_argument(
        "--check-docs",
        action="store_true",
        help="Fail non-zero if README.md, TRUSTED.md, or comparator/README.md counts drift from live values",
    )
    parser.add_argument(
        "--allow-local-pins",
        action="store_true",
        help="Permit brand-new PR specs with challenge_ref='local' during pre-merge checks",
    )
    parser.add_argument(
        "--with-lean-linter",
        metavar="BIN",
        default=None,
        help="Optional path to a compiled `lean-linter` binary to include live findings",
    )
    parser.add_argument(
        "--lean-linter-checks",
        default=DEFAULT_LEAN_LINTER_CHECKS,
        help=f"Comma-separated checks for --with-lean-linter (default: {DEFAULT_LEAN_LINTER_CHECKS}; use 'all' for default suite)",
    )
    parser.add_argument(
        "--lean-linter-modules",
        default=",".join(DEFAULT_LEAN_LINTER_MODULES),
        help="Comma-separated Lean modules to pass to --with-lean-linter",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    modules = tuple(m.strip() for m in args.lean_linter_modules.split(",") if m.strip())
    try:
        report = build_report(
            args.root.resolve(),
            check_docs=args.check_docs,
            allow_local_pins=args.allow_local_pins,
            lean_linter_bin=args.with_lean_linter,
            lean_linter_checks=args.lean_linter_checks,
            lean_linter_modules=modules,
        )
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(format_text_report(report))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
