#!/usr/bin/env python3
"""Scan Lean sources for forbidden tokens and verify `#print axioms` audit output.

Factored out of the CI workflows so PR runs can execute the trusted base-revision
scanner outside the PR checkout and so `comparator/test_gates.py` can mutation-test
every check directly.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import sys
from typing import Iterable, Sequence

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_TOKENS: tuple[str, ...] = (
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "unsafe",
    "opaque",
    "implemented_by",
    "extern",
    "maxHeartbeats",
    "ofReduceBool",
    "trustCompiler",
    "skipKernelTC",
    "run_cmd",
    "run_meta",
    "run_elab",
    "elab_rules",
    "macro_rules",
    "interpolatedStr",
)

CHALLENGE_FORBIDDEN_TOKENS: tuple[str, ...] = tuple(
    tok for tok in FORBIDDEN_TOKENS if tok != "sorry"
)

FORBIDDEN_RE = re.compile(r"#eval\b|\b(?:" + "|".join(FORBIDDEN_TOKENS) + r")\b")
CHALLENGE_FORBIDDEN_RE = re.compile(
    r"#eval\b|\b(?:" + "|".join(CHALLENGE_FORBIDDEN_TOKENS) + r")\b"
)

# Unconditional raw-text ban (scanned BEFORE comment/string stripping) for
# kernel-bypass options that have no legitimate appearance anywhere in source,
# strings, or comments.
RAW_FORBIDDEN_RE = re.compile(r"skipKernelTC")

# Known Lean 4 core / Meta interpolated-string prefixes. Only these prefixes
# (at a non-identifier start boundary) enter interpolated-string mode so normal
# identifiers ending in `!` (such as `k!`) are lexed as plain identifiers.
INTERP_PREFIXES: tuple[str, ...] = (
    "s!",
    "m!",
    "f!",
    "panic!",
    "dbg_trace",
    "throwError",
    "logInfo",
    "logWarning",
    "logError",
)

_IDENT_BOUNDARY_EXTRA = "_'?!»"

AXIOM_OUTPUT_RE = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.S,
)


def skip_lean_ws_and_comments(text: str, j: int) -> int:
    """Advance ``j`` past Lean whitespace and `--` / `/- ... -/` comments."""
    n = len(text)
    while j < n:
        if text[j].isspace():
            j += 1
        elif text[j : j + 2] == "--":
            while j < n and text[j] != "\n":
                j += 1
        elif text[j : j + 2] == "/-":
            d = 1
            j += 2
            while j < n and d > 0:
                if text[j : j + 2] == "/-":
                    d += 1
                    j += 2
                elif text[j : j + 2] == "-/":
                    d -= 1
                    j += 2
                else:
                    j += 1
        else:
            break
    return j


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in _IDENT_BOUNDARY_EXTRA


def _match_interp_prefix(text: str, i: int) -> int | None:
    """If ``text[i:]`` starts a known interpolated-string prefix followed by `"`, return the quote index."""
    n = len(text)
    if i > 0 and _is_ident_char(text[i - 1]):
        return None
    for prefix in INTERP_PREFIXES:
        plen = len(prefix)
        if text[i : i + plen] != prefix:
            continue
        end = i + plen
        if not prefix.endswith("!") and end < n and _is_ident_char(text[end]):
            continue
        j = skip_lean_ws_and_comments(text, end)
        if j < n and text[j] == '"':
            return j
    return None


def strip_lean_comments(text: str) -> str:
    """Strip Lean line and nested block comments while respecting string/char literals.

    String, raw-string (`r"..."`, `r#"..."#`), guillemet-identifier (`«...»`),
    char, and known interpolated-string (`s!"..."`, `m!"..."`, `f!"..."`,
    `panic!"..."`, `dbg_trace "..."`, `throwError "..."`, `logInfo "..."`,
    `logWarning "..."`, `logError "..."`) literals are tracked so comment
    openers (`--`, `/-`) inside literals cannot mask subsequent code.
    """
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    interp_stack: list[int] = []
    in_interp_str = False

    while i < n:
        if in_interp_str:
            if text[i] == "\\" and i + 1 < n:
                out.append(" ")
                i += 2
            elif text[i] == "{":
                interp_stack[-1] = 1
                in_interp_str = False
                out.append(" ")
                i += 1
            elif text[i] == '"':
                interp_stack.pop()
                in_interp_str = False
                out.append(" ")
                i += 1
            else:
                out.append(text[i])
                i += 1
            continue

        if depth == 0 and interp_stack and text[i] == "{":
            interp_stack[-1] += 1
            out.append("{")
            i += 1
        elif depth == 0 and interp_stack and text[i] == "}":
            interp_stack[-1] -= 1
            if interp_stack[-1] == 0:
                in_interp_str = True
                out.append(" ")
            else:
                out.append("}")
            i += 1
        elif depth == 0 and (quote_idx := _match_interp_prefix(text, i)) is not None:
            # Keep the prefix token itself visible (with space padding) so
            # forbidden macro keywords remain scannable, then enter interp mode.
            out.append(" ")
            interp_stack.append(0)
            in_interp_str = True
            i = quote_idx + 1
            continue
        elif depth == 0 and text[i] == "«":
            # Lean 4 French-quoted (guillemet) identifier: characters inside
            # `«...»` (such as `/-`, `--`, `"`) do not open comments or strings,
            # while identifier content itself remains visible to token scanning.
            out.append(" ")
            i += 1
            while i < n and text[i] not in "»\n":
                out.append(text[i])
                i += 1
            if i < n and text[i] == "»":
                out.append(" ")
                i += 1
        elif (
            depth == 0
            and text[i] == "r"
            and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'?!»"))
        ):
            # Lean 4 raw string literals accept ZERO or more `#` delimiters:
            # `r"..."`, `r#"..."#`, `r##"..."##`, etc., with no backslash escaping.
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                end_delim = '"' + ("#" * hashes)
                pos = text.find(end_delim, j + 1)
                end = n if pos == -1 else pos + len(end_delim)
                out.append(" ")
                i = end
                continue
            out.append(text[i])
            i += 1
        elif depth == 0 and text[i] == "'":
            prev = text[i - 1] if i > 0 else " "
            if not (prev.isalnum() or prev in "_'?!"):
                if i + 2 < n and text[i + 1] == "\\":
                    j = i + 3
                    while j < n and text[j] not in "'\n":
                        j += 1
                    if j < n and text[j] == "'":
                        out.append(" ")
                        i = j + 1
                        continue
                elif i + 2 < n and text[i + 1] not in "'\n" and text[i + 2] == "'":
                    out.append(" ")
                    i += 3
                    continue
            out.append(text[i])
            i += 1
        elif depth == 0 and text[i] == '"':
            out.append(" ")
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out.append(" ")
                    i += 2
                elif text[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append(text[i])
                    i += 1
        elif depth == 0 and text[i : i + 2] == "--":
            out.append(" ")
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            if depth == 0:
                out.append(" ")
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def scan_text(text: str, *, allow_sorry: bool = False) -> list[str]:
    """Return all forbidden token hits in ``text``.

    Combines an unconditional raw-text scan for kernel-bypass options
    (``RAW_FORBIDDEN_RE``, which cannot be hidden by any comment or string
    construct) with a comment-stripped token scan.
    """
    clean = strip_lean_comments(text)
    pattern = CHALLENGE_FORBIDDEN_RE if allow_sorry else FORBIDDEN_RE
    hits = pattern.findall(clean)
    seen = set(hits)
    for raw_hit in RAW_FORBIDDEN_RE.findall(text):
        if raw_hit not in seen:
            hits.append(raw_hit)
            seen.add(raw_hit)
    return hits


def scan_files(
    paths: Iterable[pathlib.Path], *, allow_sorry: bool = False
) -> list[tuple[pathlib.Path, list[str]]]:
    """Scan ``paths`` and return ``[(path, hits), ...]`` for files with hits."""
    bad: list[tuple[pathlib.Path, list[str]]] = []
    for path in paths:
        hits = scan_text(path.read_text(encoding="utf-8"), allow_sorry=allow_sorry)
        if hits:
            bad.append((path, hits))
    return bad


def parse_print_axioms_decls(audit_src: str) -> list[str]:
    """Extract declaration names from `#print axioms <decl>` lines in ``audit_src``."""
    clean = strip_lean_comments(audit_src)
    decls: list[str] = []
    for line in clean.splitlines():
        parts = line.strip().split()
        if len(parts) >= 3 and parts[0] == "#print" and parts[1] == "axioms":
            decls.append(parts[2])
    return decls


def verify_axiom_output(
    audit_src: str,
    output_text: str,
    *,
    required_decls: Sequence[str] = (),
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
) -> tuple[int, list[str]]:
    """Verify `lake env lean <Audit.lean>` output against expected declarations.

    Returns ``(audited_count, errors)`` where ``errors`` is empty iff:
    - every `#print axioms <decl>` in ``audit_src`` produced a matching output line,
    - no unexpected remainder text (warnings, errors, extra lines) appeared,
    - every declaration depends strictly on ``allowed_axioms``, and
    - every declaration in ``required_decls`` was audited.
    """
    expected = parse_print_axioms_decls(audit_src)
    matches = list(AXIOM_OUTPUT_RE.finditer(output_text))
    remainder = AXIOM_OUTPUT_RE.sub("", output_text).strip()

    seen: dict[str, set[str]] = {}
    errors: list[str] = []
    for m in matches:
        name = m.group(1)
        ax_body = m.group(2)
        axioms = (
            {a.strip() for a in ax_body.split(",") if a.strip()}
            if ax_body is not None
            else set()
        )
        seen[name] = axioms
        extra = sorted(axioms - allowed_axioms)
        if extra:
            errors.append(f"forbidden axioms on {name}: {extra}")

    if remainder:
        errors.append(f"unexpected output remainder: {remainder[:300]!r}")

    if len(expected) == 0:
        errors.append("no `#print axioms` declarations found in audit file")
    elif len(matches) != len(expected):
        errors.append(
            f"audited declaration count mismatch: audited={len(matches)}, expected={len(expected)}"
        )

    missing_expected = [d for d in expected if d not in seen]
    if missing_expected:
        errors.append(f"missing audited declarations in output: {missing_expected[:10]}")

    missing_required = [d for d in required_decls if d not in seen]
    if missing_required:
        errors.append(f"missing required declarations: {missing_required}")

    return len(matches), errors


def _assert_no_symlink_components(root: pathlib.Path, target: pathlib.Path) -> None:
    """Fail closed if ``target`` or any path component below ``root`` is a symlink."""
    try:
        rel = target.relative_to(root)
    except ValueError:
        if target.is_symlink():
            raise RuntimeError(f"Symlink forbidden under scanned path: {target}")
        return
    cur = root
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise RuntimeError(f"Symlink forbidden under scanned path: {cur}")


def _collect_scan_files(
    root: pathlib.Path,
    dirs: Sequence[str],
    globs: Sequence[str],
    files: Sequence[str],
) -> list[pathlib.Path]:
    found: set[pathlib.Path] = set()
    for rel_dir in dirs:
        d = root / rel_dir
        _assert_no_symlink_components(root, d)
        if not d.is_dir():
            raise RuntimeError(f"Scan directory does not exist: {d}")
        for dirpath_str, dirnames, filenames in os.walk(d, followlinks=False):
            dirpath = pathlib.Path(dirpath_str)
            for name in dirnames:
                sub = dirpath / name
                if sub.is_symlink():
                    raise RuntimeError(f"Symlink directory forbidden under scanned path: {sub}")
            for name in filenames:
                fp = dirpath / name
                if fp.is_symlink():
                    raise RuntimeError(f"Symlink file forbidden under scanned path: {fp}")
                if name.endswith(".lean"):
                    found.add(fp.resolve())
    for pattern in globs:
        for p in root.glob(pattern):
            _assert_no_symlink_components(root, p)
            if p.is_symlink():
                raise RuntimeError(f"Symlink forbidden under scanned path: {p}")
            if p.is_file():
                found.add(p.resolve())
    for rel_file in files:
        p = root / rel_file
        _assert_no_symlink_components(root, p)
        if p.is_symlink():
            raise RuntimeError(f"Symlink file forbidden under scanned path: {p}")
        if not p.is_file():
            raise RuntimeError(f"Scan file does not exist: {p}")
        found.add(p.resolve())
    return sorted(found)


def _cmd_scan(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    try:
        paths = _collect_scan_files(root, args.dir, args.glob, args.file)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    if not paths:
        print("ERROR: no Lean files matched scan targets", file=sys.stderr)
        return 1
    bad = scan_files(paths, allow_sorry=args.allow_sorry)
    if bad:
        for path, hits in bad:
            try:
                disp = path.relative_to(root).as_posix()
            except ValueError:
                disp = str(path)
            print(f"Forbidden Lean tokens in {disp}: {hits}", file=sys.stderr)
        return 1
    label = f" ({args.label})" if args.label else ""
    print(f"OK{label}: zero forbidden tokens across {len(paths)} Lean files")
    return 0


def _cmd_verify_axioms(args: argparse.Namespace) -> int:
    audit_path = pathlib.Path(args.audit_file)
    output_path = pathlib.Path(args.output_file)
    audit_src = audit_path.read_text(encoding="utf-8")
    output_text = output_path.read_text(encoding="utf-8")
    count, errors = verify_axiom_output(
        audit_src,
        output_text,
        required_decls=args.require_decl,
    )
    if errors:
        print(
            f"Audit failed for {args.audit_file}: " + "; ".join(errors),
            file=sys.stderr,
        )
        return 1
    extra = (
        f" (including all {len(args.require_decl)} required declarations)"
        if args.require_decl
        else ""
    )
    print(
        f"OK ({args.audit_file}): all {count} audited declarations{extra} "
        f"depend strictly on {sorted(ALLOWED_AXIOMS)}"
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    scan_p = sub.add_parser("scan", help="Scan Lean files for forbidden tokens")
    scan_p.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path.cwd(),
        help="Repository root used to resolve relative paths (default: cwd)",
    )
    scan_p.add_argument(
        "--dir",
        action="append",
        default=[],
        help="Directory to recursively scan for *.lean files (repeatable)",
    )
    scan_p.add_argument(
        "--glob",
        action="append",
        default=[],
        help="Glob pattern relative to --root (repeatable, e.g. 'overlap/*.lean')",
    )
    scan_p.add_argument(
        "--file",
        action="append",
        default=[],
        help="Individual Lean file relative to --root (repeatable)",
    )
    scan_p.add_argument(
        "--allow-sorry",
        action="store_true",
        help="Permit `sorry` (for statement-only ComparatorChallenges files) while still forbidding all other tokens",
    )
    scan_p.add_argument(
        "--label",
        default="",
        help="Optional label for the OK summary message",
    )
    scan_p.set_defaults(func=_cmd_scan)

    ax_p = sub.add_parser(
        "verify-axioms",
        help="Verify captured `lake env lean <Audit.lean>` output against standard axioms",
    )
    ax_p.add_argument("audit_file", help="Path to the Lean audit source file")
    ax_p.add_argument("output_file", help="Path to the captured `lake env lean` output")
    ax_p.add_argument(
        "--require-decl",
        action="append",
        default=[],
        help="Declaration name that MUST appear in the audited output (repeatable)",
    )
    ax_p.set_defaults(func=_cmd_verify_axioms)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
