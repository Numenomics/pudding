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
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent


def _load_sibling_scan_tokens() -> Any:
    """Load `scan_tokens.py` from the same directory as this script (works under `python3 -I`)."""
    mod_path = SCRIPT_DIR / "scan_tokens.py"
    if not mod_path.is_file():
        raise RuntimeError(f"Missing sibling token scanner: {mod_path}")
    spec = importlib.util.spec_from_file_location("_pudding_scan_tokens", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load sibling token scanner: {mod_path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_SCAN_TOKENS = _load_sibling_scan_tokens()


def _default_repo_root() -> pathlib.Path:
    env_root = (os.environ.get("PUDDING_REPO_ROOT") or "").strip()
    if env_root:
        return pathlib.Path(env_root).resolve()
    return SCRIPT_DIR.parent


ROOT = _default_repo_root()
COMPARATOR_DIR = ROOT / "comparator"
LEAN_DIR = ROOT / "lean"
CHALLENGES_DIR = LEAN_DIR / "challenges" / "ComparatorChallenges"
BASELINE_PATH = COMPARATOR_DIR / "baseline.json"
MIGRATION_LEDGER_PATH = COMPARATOR_DIR / "ledger" / "migration_ledger.json"
AUDIT_PATH = LEAN_DIR / "src" / "Cascade" / "Audit.lean"

NON_SPEC_JSON_FILES = frozenset({"baseline.json"})


def configure_paths(root: pathlib.Path) -> None:
    """Point module-level repo paths at ``root`` (supports trusted-gate execution and tests)."""
    global ROOT, COMPARATOR_DIR, LEAN_DIR, CHALLENGES_DIR, BASELINE_PATH, MIGRATION_LEDGER_PATH, AUDIT_PATH
    ROOT = root.resolve()
    COMPARATOR_DIR = ROOT / "comparator"
    LEAN_DIR = ROOT / "lean"
    CHALLENGES_DIR = LEAN_DIR / "challenges" / "ComparatorChallenges"
    BASELINE_PATH = COMPARATOR_DIR / "baseline.json"
    MIGRATION_LEDGER_PATH = COMPARATOR_DIR / "ledger" / "migration_ledger.json"
    AUDIT_PATH = LEAN_DIR / "src" / "Cascade" / "Audit.lean"


ALLOWED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
ALLOWED_AXIOMS_SET = frozenset(ALLOWED_AXIOMS)
CHALLENGE_LIB = "ComparatorChallenges"

# Independent checkers bundled with Lean v4.37.0 `--paranoid` (in addition to `Lean default`).
PARANOID_REQUIRED_KERNELS: tuple[str, ...] = (
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
)

# Audited Lean libraries eligible for independent `lake check --from-export` replay.
AUDIT_REPLAY_TARGETS: dict[str, tuple[list[str], list[str]]] = {
    "Cascade": (["Cascade"], ["lean/src/Cascade/Audit.lean"]),
    "Foundations": (["Foundations"], ["lean/src/Foundations/Audit.lean"]),
    "Sbi": (["Sbi"], ["lean/src/Sbi/Prism/Audit.lean", "lean/src/Sbi/PfnAudit.lean"]),
    "NumenomicsPPL": (["NumenomicsPPL"], ["lean/src/NumenomicsPPL/Audit.lean"]),
    "NumenomicsPlan": (["NumenomicsPlan"], ["lean/plan/NumenomicsPlan/Audit.lean"]),
}

# Domain sub-targets partitioning `lean/src/Cascade/Audit.lean` (zero overlap, zero omission).
CASCADE_AUDIT_NAMED_DOMAINS: tuple[str, ...] = (
    "Kernels",
    "Transforms",
    "Bridges",
    "Certificates",
    "Metrics",
)
CASCADE_AUDIT_OTHER_DOMAINS: tuple[str, ...] = (
    "Shells",
    "Specs",
)
CASCADE_AUDIT_SUBTARGETS: tuple[str, ...] = tuple(
    f"Cascade.{domain}" for domain in (*CASCADE_AUDIT_NAMED_DOMAINS, "Other")
)
ALL_AUDIT_REPLAY_TARGETS: tuple[str, ...] = tuple(
    sorted((*AUDIT_REPLAY_TARGETS.keys(), *CASCADE_AUDIT_SUBTARGETS))
)

# Source directory under `lean/` for each audited library target.
AUDIT_TARGET_SRC_DIRS: dict[str, str] = {
    "Cascade": "src",
    "Foundations": "src",
    "Sbi": "src",
    "NumenomicsPPL": "src",
    "NumenomicsPlan": "plan",
}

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


def git_path_exists(ref: str, rel_path: str) -> bool:
    proc = run(["git", "-C", str(ROOT), "cat-file", "-e", f"{ref}:{rel_path}"])
    return proc.returncode == 0


def challenge_exists_at_ref(ref: str, name: str) -> bool:
    stem = pathlib.Path(name).stem
    return git_path_exists(
        ref, f"lean/challenges/ComparatorChallenges/{stem}.lean"
    ) or git_path_exists(ref, f"comparator/{name}")


def resolve_commit(ref: str) -> str:
    proc = run(["git", "-C", str(ROOT), "rev-parse", "--verify", f"{ref}^{{commit}}"])
    if proc.returncode != 0:
        raise RuntimeError(f"Could not resolve base ref '{ref}': {proc.stderr.strip()}")
    return proc.stdout.strip()


_LEAN_DECL_MODIFIERS: frozenset[str] = frozenset(
    {
        "private",
        "protected",
        "public",
        "noncomputable",
        "nonrec",
        "scoped",
        "local",
        "partial",
        "unsafe",
        "meta",
    }
)
_LEAN_IMPORT_MODIFIERS: frozenset[str] = frozenset({"public", "private", "meta"})
_LEAN_COMMAND_OR_MOD_KEYWORDS: frozenset[str] = _LEAN_DECL_MODIFIERS | frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "example",
        "instance",
        "structure",
        "class",
        "inductive",
        "coinductive",
        "axiom",
        "opaque",
        "namespace",
        "section",
        "end",
        "mutual",
        "open",
        "export",
        "variable",
        "variables",
        "universe",
        "universes",
        "set_option",
        "attribute",
        "include",
        "omit",
        "import",
        "module",
        "prelude",
        "deriving",
        "initialize",
        "builtin_initialize",
        "notation",
        "notation3",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "syntax",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "declare_syntax_cat",
        "binder_predicate",
        "simproc",
        "dsimproc",
        "simproc_decl",
        "dsimproc_decl",
        "cbv_simproc_decl",
        "run_cmd",
        "run_meta",
        "run_elab",
        "run_tac",
        "where",
        "in",
        "by",
        "let",
        "have",
        "show",
        "match",
        "fun",
        "if",
        "then",
        "else",
        "do",
        "for",
        "return",
        "try",
        "catch",
        "finally",
        "unless",
        "while",
    }
)

# Token tuple: (kind, value, start_offset, end_offset)
# kind in {"ID", "GUILL", "NAME_LIT", "DOT", "NUM", "STR", "CHAR", "SYM"}
LeanToken = tuple[str, str, int, int]


def _is_plain_lean_ident_segment(part: str) -> bool:
    """Return True iff ``part`` is a valid plain Lean module/path identifier (no `.` or guillemets)."""
    return (
        bool(part)
        and _SCAN_TOKENS._is_lean_id_first(part[0])
        and all(_SCAN_TOKENS._is_lean_id_rest(ch) for ch in part[1:])
    )


def _consume_lean_name_at(text: str, pos: int) -> int | None:
    """Consume a Lean dotted name (plain or `«...»` segments joined by `.`) starting at ``pos``."""
    n = len(text)

    def _consume_seg(p: int) -> int | None:
        if p >= n:
            return None
        if text[p] == "«":
            close = text.find("»", p + 1)
            if close == -1:
                raise _SCAN_TOKENS.LeanLexError("unterminated guillemet identifier")
            return close + 1
        if _SCAN_TOKENS._is_lean_id_first(text[p]):
            k = p + 1
            while k < n and _SCAN_TOKENS._is_lean_id_rest(text[k]):
                k += 1
            return k
        return None

    end = _consume_seg(pos)
    if end is None:
        return None
    while end < n and text[end] == ".":
        nxt = _consume_seg(end + 1)
        if nxt is None:
            break
        end = nxt
    return end


def _tokenize_lean(text: str) -> list[LeanToken]:
    """Fail-closed Lean 4.37 token-stream lexer (strips comments/strings, keeps `«...»` & backtick name literals intact).

    Uses Lean 4's exact identifier character classes (`_is_lean_id_first` / `_is_lean_id_rest`),
    enforces the same fail-closed lexical rules as `scan_tokens.py` (rejecting lone `\\r`,
    unterminated comments/strings/raw-strings/guillemets, and operator-adjacent openers),
    lexes backtick name literals (`` `foo ``, ``` ``Foo.bar ```), `..`/`...` ranges, and full
    hex/binary/octal/decimal/scientific numeric literals (failing closed if a numeral is
    immediately adjacent to an identifier character), and preserves `«...»` guillemets as
    single `GUILL` tokens.
    """
    cr_idx = text.find("\r")
    while cr_idx != -1:
        if cr_idx + 1 >= len(text) or text[cr_idx + 1] != "\n":
            raise _SCAN_TOKENS.LeanLexError("isolated carriage return (CR) is forbidden")
        cr_idx = text.find("\r", cr_idx + 2)
    if "\r\n" in text:
        text = text.replace("\r\n", "\n")

    toks: list[LeanToken] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue

        if text[i : i + 2] == "--":
            prev = text[i - 1] if i > 0 else " "
            if i > 0 and not (prev.isspace() or prev in _SCAN_TOKENS._SAFE_COMMENT_PREV):
                raise _SCAN_TOKENS.LeanLexError(f"ambiguous line comment opener after {prev!r}")
            while i < n and text[i] != "\n":
                i += 1
            continue

        if text[i : i + 2] == "/-":
            prev = text[i - 1] if i > 0 else " "
            if i > 0 and not (prev.isspace() or prev in _SCAN_TOKENS._SAFE_COMMENT_PREV):
                raise _SCAN_TOKENS.LeanLexError(f"ambiguous block comment opener after {prev!r}")
            i = _SCAN_TOKENS._skip_lean_block_comment(text, i)
            continue

        if ch == "`":
            bt_end = i + 2 if text[i : i + 2] == "``" else i + 1
            name_end = _consume_lean_name_at(text, bt_end)
            if name_end is not None:
                toks.append(("NAME_LIT", text[i:name_end], i, name_end))
                i = name_end
                continue
            toks.append(("SYM", ch, i, i + 1))
            i += 1
            continue

        if ch == "«":
            close = text.find("»", i + 1)
            if close == -1:
                raise _SCAN_TOKENS.LeanLexError("unterminated guillemet identifier")
            toks.append(("GUILL", text[i + 1 : close], i, close + 1))
            i = close + 1
            continue

        if ch == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                prev = text[i - 1] if i > 0 else " "
                if i == 0 or prev.isspace() or prev in _SCAN_TOKENS._SAFE_LITERAL_PREV:
                    raw_end = _SCAN_TOKENS._try_skip_lean_raw_string(text, i)
                    assert raw_end is not None
                    toks.append(("STR", '""', i, raw_end))
                    i = raw_end
                    continue
                raise _SCAN_TOKENS.LeanLexError(f"ambiguous raw string opener after {prev!r}")

        if ch == '"':
            end = _SCAN_TOKENS._skip_lean_string(text, i)
            toks.append(("STR", '""', i, end))
            i = end
            continue

        if ch == "'":
            prev = text[i - 1] if i > 0 else " "
            char_end = _SCAN_TOKENS._match_lean_char_literal(text, i)
            if i == 0 or prev.isspace() or prev in _SCAN_TOKENS._SAFE_LITERAL_PREV:
                if char_end is not None:
                    toks.append(("CHAR", "''", i, char_end))
                    i = char_end
                    continue
                toks.append(("SYM", ch, i, i + 1))
                i += 1
                continue
            if char_end is not None or (i + 1 < n and text[i + 1] in ('"', "\\")):
                raise _SCAN_TOKENS.LeanLexError(f"ambiguous quote/char literal after {prev!r}")
            toks.append(("SYM", ch, i, i + 1))
            i += 1
            continue

        if _SCAN_TOKENS._is_lean_id_first(ch):
            k = i + 1
            while k < n and _SCAN_TOKENS._is_lean_id_rest(text[k]):
                k += 1
            toks.append(("ID", text[i:k], i, k))
            i = k
            continue

        if "0" <= ch <= "9":
            k = i
            if ch == "0" and i + 1 < n and text[i + 1] in "xXbBoO":
                base = text[i + 1].lower()
                digits = (
                    "0123456789abcdefABCDEF"
                    if base == "x"
                    else ("01" if base == "b" else "01234567")
                )
                k = i + 2
                has_digit = False
                while k < n and (text[k] in digits or text[k] == "_"):
                    if text[k] in digits:
                        has_digit = True
                    k += 1
                if not has_digit:
                    raise _SCAN_TOKENS.LeanLexError(
                        f"malformed base-prefixed numeric literal at offset {i}"
                    )
            else:
                prev_tight_dot = bool(toks) and toks[-1][0] == "DOT" and toks[-1][3] == i
                while k < n and ("0" <= text[k] <= "9" or text[k] == "_"):
                    k += 1
                if not prev_tight_dot and k + 1 < n and text[k] == ".":
                    if "0" <= text[k + 1] <= "9":
                        k += 1
                        while k < n and ("0" <= text[k] <= "9" or text[k] == "_"):
                            k += 1
                    elif text[k + 1] in "eE":
                        e_pos = k + 2
                        if e_pos < n and text[e_pos] in "+-":
                            e_pos += 1
                        if e_pos < n and "0" <= text[e_pos] <= "9":
                            k += 1
                if not prev_tight_dot and k < n and text[k] in "eE":
                    e_pos = k + 1
                    if e_pos < n and text[e_pos] in "+-":
                        e_pos += 1
                    if e_pos < n and "0" <= text[e_pos] <= "9":
                        k = e_pos
                        while k < n and ("0" <= text[k] <= "9" or text[k] == "_"):
                            k += 1
            if k < n and _SCAN_TOKENS._is_lean_id_first(text[k]):
                raise _SCAN_TOKENS.LeanLexError(
                    f"numeric literal immediately adjacent to identifier character {text[k]!r} at offset {k}"
                )
            toks.append(("NUM", text[i:k], i, k))
            i = k
            continue

        if text[i : i + 3] == "...":
            toks.append(("SYM", "...", i, i + 3))
            i += 3
            continue

        if text[i : i + 2] == "..":
            toks.append(("SYM", "..", i, i + 2))
            i += 2
            continue

        if ch == ".":
            toks.append(("DOT", ".", i, i + 1))
            i += 1
            continue

        toks.append(("SYM", ch, i, i + 1))
        i += 1

    return toks


def _validate_name_component(tok: LeanToken) -> str:
    kind, val, s, _ = tok
    if kind == "GUILL":
        if not val or "." in val or any(ch.isspace() for ch in val):
            raise RuntimeError(
                f"guillemet identifier component cannot be empty or contain '.' or whitespace: «{val}» (offset {s})"
            )
    return val


def _read_dotted_name(toks: list[LeanToken], idx: int) -> tuple[list[str] | None, int]:
    """Read a Lean dotted identifier `A.B.«c»` starting at ``idx`` (requiring tight `.` adjacency)."""
    if idx >= len(toks) or toks[idx][0] not in ("ID", "GUILL") or not toks[idx][1]:
        return None, idx
    parts = [_validate_name_component(toks[idx])]
    cur = idx
    while (
        cur + 2 < len(toks)
        and toks[cur + 1][0] == "DOT"
        and toks[cur][3] == toks[cur + 1][2]
        and toks[cur + 1][3] == toks[cur + 2][2]
        and toks[cur + 2][0] in ("ID", "GUILL")
        and toks[cur + 2][1]
    ):
        parts.append(_validate_name_component(toks[cur + 2]))
        cur += 2
    return parts, cur + 1


def _parse_print_axioms_from_tokens(text: str) -> list[str]:
    """Extract declaration names from active `#print axioms <decl>` commands via token stream."""
    toks = _tokenize_lean(text)
    decls: list[str] = []
    i, n = 0, len(toks)
    while i < n:
        if (
            toks[i][0] == "SYM"
            and toks[i][1] == "#"
            and i + 2 < n
            and toks[i + 1][0] == "ID"
            and toks[i + 1][1] == "print"
            and toks[i][3] == toks[i + 1][2]
            and toks[i + 2][0] == "ID"
            and toks[i + 2][1] == "axioms"
        ):
            parts, next_i = _read_dotted_name(toks, i + 3)
            if not parts:
                raise RuntimeError(
                    f"Malformed `#print axioms` command at byte offset {toks[i][2]}"
                )
            decls.append(".".join(parts))
            i = next_i
            continue
        i += 1
    return decls


def load_audited_theorems(audit_path: pathlib.Path | None = None) -> set[str]:
    """Parse active `#print axioms <decl>` entries from an Audit.lean file (ignoring comments/strings/guillemets)."""
    path = audit_path if audit_path is not None else AUDIT_PATH
    if not path.is_file():
        raise RuntimeError(f"Missing audit file: {path}")
    decls = _parse_print_axioms_from_tokens(_SCAN_TOKENS.read_lean_source(path))
    audited = set(decls)
    if not audited:
        raise RuntimeError(f"No `#print axioms` declarations found in {path}")
    return audited


def load_audited_theorems_by_library() -> dict[str, set[str]]:
    """Load audited `#print axioms` declarations keyed by top-level library in `AUDIT_REPLAY_TARGETS`."""
    by_lib: dict[str, set[str]] = {}
    for lib_name, (_, audit_rel_paths) in AUDIT_REPLAY_TARGETS.items():
        src_root = LEAN_DIR / AUDIT_TARGET_SRC_DIRS[lib_name]
        lib_dir = src_root / lib_name
        if not lib_dir.is_dir():
            if lib_name == "Cascade":
                raise RuntimeError(f"Missing required Lean library directory: {lib_dir}")
            continue
        union: set[str] = set()
        for rel in audit_rel_paths:
            union.update(load_audited_theorems(ROOT / rel))
        by_lib[lib_name] = union
    return by_lib


def parse_lean_imports(text: str, *, strict: bool = True) -> list[str]:
    """Extract header-only Lean 4.37 imports (optional `module`/`prelude`, then import statements).

    Stops immediately at the first non-header token so body constructs (including guillemets
    such as ``def «\\nimport Cascade.Orphan\\n» := 1``) can never spoof an import.
    """
    if strict:
        toks = _tokenize_lean(text)
    else:
        try:
            toks = _tokenize_lean(text)
        except Exception:
            imports: list[str] = []
            for line in text.splitlines():
                m = LEAN_IMPORT_RE.match(line)
                if m:
                    imports.append(m.group(1))
            return imports

    i, n = 0, len(toks)
    if i < n and toks[i][0] == "ID" and toks[i][1] == "module":
        i += 1
    if i < n and toks[i][0] == "ID" and toks[i][1] == "prelude":
        i += 1

    imports = []
    while i < n:
        j = i
        while j < n and toks[j][0] == "ID" and toks[j][1] in _LEAN_IMPORT_MODIFIERS:
            j += 1
        if j < n and toks[j][0] == "ID" and toks[j][1] == "import":
            j += 1
            if j < n and toks[j][0] == "ID" and toks[j][1] == "all":
                j += 1
            parts, next_i = _read_dotted_name(toks, j)
            if not parts:
                if strict:
                    raise RuntimeError(
                        f"Malformed import statement in Lean header at byte offset {toks[i][2]}"
                    )
                break
            imports.append(".".join(parts))
            i = next_i
            continue
        break
    return imports


def parse_public_lean_theorems(text: str, *, source_label: str = "<lean>") -> list[str]:
    """Fail-closed token-stream parser for all public `theorem`/`lemma` declarations in Lean 4.37 source.

    Tracks `namespace`, `section` (including modified `noncomputable`/`public`/`@[expose]`/`private`
    sections), `mutual`, and `end` frames accurately, skips balanced `@[...]` attribute lists without
    dropping declaration modifiers, supports Unicode identifiers, and fails closed on any unparseable
    `theorem`/`lemma`/`namespace`/`end` or unbalanced delimiters.
    """
    toks = _tokenize_lean(text)
    total_thm_tokens = sum(1 for tk, tv, _, _ in toks if tk == "ID" and tv in ("theorem", "lemma"))
    consumed_thm_tokens = 0
    stack: list[tuple[str, list[str]]] = []
    decls: list[str] = []
    pending_mods: list[str] = []
    depth = 0
    i, n = 0, len(toks)

    while i < n:
        kind, val, s, _ = toks[i]

        # Skip balanced `@[...]` attribute lists at top level without clearing `pending_mods`
        # (handles `@[simp]theorem`, multiline `@[simp,\n ...]`, `private @[simp] theorem`,
        # `@[expose] public section`, etc.).
        if (
            depth == 0
            and kind == "SYM"
            and val == "@"
            and i + 1 < n
            and toks[i + 1][0] == "SYM"
            and toks[i + 1][1] == "["
        ):
            bdepth = 1
            i += 2
            while i < n and bdepth > 0:
                if toks[i][0] == "ID" and toks[i][1] in ("theorem", "lemma"):
                    raise RuntimeError(
                        f"{source_label}: unexpected `{toks[i][1]}` keyword inside `@[...]` attribute list at offset {toks[i][2]}"
                    )
                if toks[i][0] == "SYM":
                    if toks[i][1] == "[":
                        bdepth += 1
                    elif toks[i][1] == "]":
                        bdepth -= 1
                i += 1
            if bdepth != 0:
                raise RuntimeError(f"{source_label}: unterminated `@[...]` attribute list at offset {s}")
            continue

        if kind == "SYM":
            if val in "([{⦃":
                depth += 1
            elif val in ")]}⦄":
                depth -= 1
                if depth < 0:
                    raise RuntimeError(
                        f"{source_label}: unmatched closing delimiter {val!r} at offset {s}"
                    )
            if depth == 0:
                pending_mods = []
            i += 1
            continue

        is_dot_proj = i > 0 and toks[i - 1][0] == "DOT" and toks[i - 1][3] == s
        if depth > 0:
            if kind == "ID" and val in ("theorem", "lemma"):
                raise RuntimeError(
                    f"{source_label}: unexpected `{val}` keyword inside nested delimiters (depth={depth}) at offset {s}"
                )
            i += 1
            continue

        if kind == "ID" and val in ("theorem", "lemma") and is_dot_proj:
            raise RuntimeError(
                f"{source_label}: unexpected dot-projected `{val}` keyword at offset {s}"
            )

        if kind == "ID" and not is_dot_proj:
            if val in _LEAN_DECL_MODIFIERS:
                pending_mods.append(val)
                i += 1
                continue

            if val == "namespace":
                parts, next_i = _read_dotted_name(toks, i + 1)
                if not parts:
                    raise RuntimeError(
                        f"{source_label}: failed to parse `namespace` name at offset {s}"
                    )
                stack.append(("ns", parts))
                pending_mods = []
                i = next_i
                continue

            if val == "section":
                nxt = toks[i + 1] if i + 1 < n else None
                if nxt is not None and (
                    nxt[0] == "GUILL"
                    or (nxt[0] == "ID" and nxt[1] not in _LEAN_COMMAND_OR_MOD_KEYWORDS)
                ):
                    parts, next_i = _read_dotted_name(toks, i + 1)
                    if not parts:
                        raise RuntimeError(
                            f"{source_label}: failed to parse `section` name at offset {s}"
                        )
                    stack.append(("sec", parts))
                    i = next_i
                else:
                    stack.append(("sec", []))
                    i += 1
                pending_mods = []
                continue

            if val == "mutual":
                stack.append(("mutual", []))
                pending_mods = []
                i += 1
                continue

            if val == "end":
                nxt = toks[i + 1] if i + 1 < n else None
                if nxt is not None and (
                    nxt[0] == "GUILL"
                    or (nxt[0] == "ID" and nxt[1] not in _LEAN_COMMAND_OR_MOD_KEYWORDS)
                ):
                    end_parts, next_i = _read_dotted_name(toks, i + 1)
                    if not end_parts:
                        raise RuntimeError(
                            f"{source_label}: failed to parse `end` target at offset {s}"
                        )
                    remaining = list(end_parts)
                    while remaining:
                        if not stack:
                            raise RuntimeError(
                                f"{source_label}: unmatched `end {'.'.join(end_parts)}` on empty scope stack at offset {s}"
                            )
                        skind, sparts = stack[-1]
                        if not sparts:
                            raise RuntimeError(
                                f"{source_label}: `end {'.'.join(end_parts)}` cannot close anonymous `{skind}` frame at offset {s}"
                            )
                        if sparts == remaining[-len(sparts) :]:
                            stack.pop()
                            remaining = remaining[: -len(sparts)]
                        elif len(sparts) > len(remaining) and sparts[-len(remaining) :] == remaining:
                            stack[-1] = (skind, sparts[: -len(remaining)])
                            remaining = []
                        else:
                            raise RuntimeError(
                                f"{source_label}: `end {'.'.join(end_parts)}` does not match open `{skind} {'.'.join(sparts)}` at offset {s}"
                            )
                    i = next_i
                else:
                    if not stack:
                        raise RuntimeError(
                            f"{source_label}: bare `end` on empty scope stack at offset {s}"
                        )
                    stack.pop()
                    i += 1
                pending_mods = []
                continue

            if val in ("theorem", "lemma"):
                parts, next_i = _read_dotted_name(toks, i + 1)
                if not parts:
                    raise RuntimeError(
                        f"{source_label}: failed to parse `{val}` declaration name at offset {s}"
                    )
                consumed_thm_tokens += 1
                is_priv = "private" in pending_mods
                pending_mods = []
                if not is_priv:
                    if parts[0] == "_root_":
                        if len(parts) < 2:
                            raise RuntimeError(
                                f"{source_label}: invalid `_root_` declaration name at offset {s}"
                            )
                        fqn = ".".join(parts[1:])
                    else:
                        ns_parts = [pt for skind, sparts in stack if skind == "ns" for pt in sparts]
                        fqn = ".".join(ns_parts + parts)
                    decls.append(fqn)
                i = next_i
                continue

        pending_mods = []
        i += 1

    if depth != 0:
        raise RuntimeError(f"{source_label}: unbalanced delimiters at EOF (depth={depth})")
    if consumed_thm_tokens != total_thm_tokens:
        raise RuntimeError(
            f"{source_label}: unconsumed `theorem`/`lemma` keyword token(s) "
            f"(consumed={consumed_thm_tokens}, total={total_thm_tokens})"
        )
    return decls


def _collect_local_lean_modules(lean_src: pathlib.Path) -> dict[str, tuple[pathlib.Path, list[str]]]:
    """Map every local Lean module under ``lean_src`` to ``(path, direct_imports)`` (rejecting symlinks & invalid names)."""
    mods: dict[str, tuple[pathlib.Path, list[str]]] = {}
    for dirpath, dirnames, filenames in os.walk(lean_src, followlinks=False):
        cur_dir = pathlib.Path(dirpath)
        dirnames.sort()
        filenames.sort()
        for d in dirnames:
            dpath = cur_dir / d
            if dpath.is_symlink():
                raise RuntimeError(f"Symlink directory forbidden under lean/src: {dpath.relative_to(ROOT)}")
        for fname in filenames:
            if not fname.endswith(".lean"):
                continue
            p = cur_dir / fname
            if p.is_symlink():
                raise RuntimeError(f"Symlink Lean file forbidden: {p.relative_to(ROOT)}")
            rel_parts = p.relative_to(lean_src).with_suffix("").parts
            for part in rel_parts:
                if not _is_plain_lean_ident_segment(part):
                    raise RuntimeError(
                        f"Invalid Lean module path component {part!r} in {p.relative_to(ROOT)}"
                    )
            mod = ".".join(rel_parts)
            if mod in mods:
                raise RuntimeError(
                    f"Duplicate Lean module key {mod!r}: {mods[mod][0].relative_to(ROOT)} and {p.relative_to(ROOT)}"
                )
            imps = parse_lean_imports(_SCAN_TOKENS.read_lean_source(p), strict=True)
            mods[mod] = (p, imps)
    return mods


def _transitive_imports(
    roots: list[str], local_mods: dict[str, tuple[pathlib.Path, list[str]]]
) -> set[str]:
    visited: set[str] = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in visited or mod not in local_mods:
            continue
        visited.add(mod)
        _, imps = local_mods[mod]
        for imp in imps:
            if imp in local_mods and imp not in visited:
                stack.append(imp)
    return visited


def validate_audit_completeness() -> dict[str, int]:
    """Enforce zero unimported/unrecognized `.lean` files and zero unlisted public theorems.

    Always checks `Cascade` under `lean/src/`; also checks `Foundations`, `Sbi`, and
    `NumenomicsPPL` under `lean/src/` and `NumenomicsPlan` under `lean/plan/` whenever
    their source directories exist. Checks EVERY `.lean` file under each present source
    root — including root `<Lib>.lean` files and `*Audit.lean` files — and fails closed
    on any unrecognized `.lean` file outside the covered library trees.
    Returns ``{audit_rel_path: unique_audited_decl_count}`` for checked audit files.
    """
    errors: list[str] = []
    audit_counts: dict[str, int] = {}

    libs_by_src_dir: dict[str, list[str]] = {}
    for lib_name in AUDIT_REPLAY_TARGETS:
        libs_by_src_dir.setdefault(AUDIT_TARGET_SRC_DIRS[lib_name], []).append(lib_name)

    for src_dir_name, lib_names in libs_by_src_dir.items():
        src_root = LEAN_DIR / src_dir_name
        if not src_root.is_dir():
            if src_dir_name == "src":
                raise RuntimeError(f"Missing Lean source directory: {src_root}")
            continue

        local_mods = _collect_local_lean_modules(src_root)
        covered_paths: set[pathlib.Path] = set()

        for lib_name in lib_names:
            root_mods, audit_rel_paths = AUDIT_REPLAY_TARGETS[lib_name]
            lib_dir = src_root / lib_name
            if not lib_dir.is_dir():
                if lib_name == "Cascade":
                    errors.append(
                        f"Missing required Lean library directory: {lib_dir.relative_to(ROOT)}"
                    )
                continue

            audit_paths = [ROOT / rel for rel in audit_rel_paths]
            audit_mods = {
                ".".join(p.relative_to(src_root).with_suffix("").parts) for p in audit_paths
            }

            audited_union: set[str] = set()
            for rel, apath in zip(audit_rel_paths, audit_paths):
                if not apath.is_file():
                    errors.append(f"{lib_name}: missing audit file {rel}")
                    continue
                decls = load_audited_theorems(apath)
                audit_counts[rel] = len(decls)
                audited_union.update(decls)

            lib_files = [
                p
                for mod, (p, _) in sorted(local_mods.items())
                if mod.startswith(f"{lib_name}.")
            ]
            root_files = [
                local_mods[root_mod][0]
                for root_mod in root_mods
                if root_mod in local_mods
            ]
            covered_paths.update(lib_files)
            covered_paths.update(root_files)

            lib_mods = {
                ".".join(p.relative_to(src_root).with_suffix("").parts) for p in lib_files
            }
            non_audit_mods = lib_mods - audit_mods

            # 1. Every .lean file under lean/<src_dir>/<lib>/ must be transitively imported
            #    by <lib>.lean and (for non-audit modules) by <lib>'s *Audit.lean file(s).
            for root_mod in root_mods:
                if root_mod not in local_mods:
                    errors.append(
                        f"{lib_name}: missing root module lean/{src_dir_name}/{root_mod}.lean"
                    )
                else:
                    reach_root = _transitive_imports([root_mod], local_mods)
                    unimported_root = sorted(lib_mods - reach_root)
                    if unimported_root:
                        errors.append(
                            f"{lib_name}: {len(unimported_root)} `.lean` module(s) not transitively "
                            f"imported by {root_mod}.lean: {unimported_root[:20]}"
                        )

            present_audit_mods = [m for m in sorted(audit_mods) if m in local_mods]
            if present_audit_mods:
                reach_audit = _transitive_imports(present_audit_mods, local_mods)
                unimported_audit = sorted(non_audit_mods - reach_audit)
                if unimported_audit:
                    errors.append(
                        f"{lib_name}: {len(unimported_audit)} `.lean` module(s) not transitively "
                        f"imported by {', '.join(present_audit_mods)}: {unimported_audit[:20]}"
                    )

            # 2. Every public `theorem`/`lemma` in ANY file of `<lib>` — including root
            #    `<lib>.lean` AND `*Audit.lean` itself — must appear in `*Audit.lean`.
            missing_public: list[str] = []
            for p in sorted(set(lib_files) | set(root_files)):
                rel_posix = p.relative_to(ROOT).as_posix()
                pub_decls = parse_public_lean_theorems(
                    _SCAN_TOKENS.read_lean_source(p), source_label=rel_posix
                )
                for fqn in pub_decls:
                    if fqn not in audited_union:
                        missing_public.append(f"{fqn} ({rel_posix})")
            if missing_public:
                errors.append(
                    f"{lib_name}: {len(missing_public)} public theorem(s)/lemma(s) missing from "
                    f"{', '.join(audit_rel_paths)}: {missing_public[:20]}"
                )

        # 3. Reject any unrecognized `.lean` file under `lean/<src_dir>/` outside covered library trees.
        uncovered = sorted(
            p.relative_to(ROOT).as_posix()
            for _, (p, _) in local_mods.items()
            if p not in covered_paths
        )
        if uncovered:
            errors.append(
                f"Unrecognized `.lean` file(s) under lean/{src_dir_name}/ outside audited libraries "
                f"{sorted(lib_names)}: {uncovered[:20]}"
            )

    if errors:
        msg = "\n".join(f"  - {e}" for e in errors)
        raise RuntimeError(f"Audit completeness check failed:\n{msg}")
    return audit_counts


def _git_show_text_strict(ref: str, rel_path: str) -> str | None:
    """Return blob contents at ``ref:rel_path``, None only if absent, failing closed on git errors."""
    ls_proc = run(["git", "-C", str(ROOT), "ls-tree", "-z", ref, "--", rel_path])
    if ls_proc.returncode != 0:
        raise RuntimeError(
            f"git ls-tree failed for {ref}:{rel_path}: {ls_proc.stderr.strip()}"
        )
    if not ls_proc.stdout:
        return None
    show_proc = run(["git", "-C", str(ROOT), "show", f"{ref}:{rel_path}"])
    if show_proc.returncode != 0:
        raise RuntimeError(
            f"git show failed for existing file {ref}:{rel_path}: {show_proc.stderr.strip()}"
        )
    return show_proc.stdout


def _known_audit_rel_paths() -> frozenset[str]:
    return frozenset(
        rel_path
        for _, (_, audit_rel_paths) in AUDIT_REPLAY_TARGETS.items()
        for rel_path in audit_rel_paths
    )


def _is_valid_spec_filename(name: Any) -> bool:
    return (
        isinstance(name, str)
        and bool(name)
        and name.endswith(".json")
        and "/" not in name
        and "\\" not in name
        and ".." not in name
        and pathlib.Path(name).name == name
        and name not in NON_SPEC_JSON_FILES
    )


def _is_valid_dotted_module(mod: Any) -> bool:
    if not isinstance(mod, str) or not mod:
        return False
    parts = mod.split(".")
    return all(_is_plain_lean_ident_segment(part) for part in parts)


def empty_migration_ledger() -> dict[str, Any]:
    return {
        "schema_version": 1,
        "base_sha": "",
        "module_moves": [],
        "audit_moves": [],
        "authorized_prunes": [],
        "authorized_spec_prunes": [],
    }


def ledger_is_active(ledger: dict[str, Any]) -> bool:
    return bool(
        ledger.get("module_moves")
        or ledger.get("audit_moves")
        or ledger.get("authorized_prunes")
        or ledger.get("authorized_spec_prunes")
    )


def validate_migration_ledger_schema(
    raw: Any, source: str = "comparator/ledger/migration_ledger.json"
) -> dict[str, Any]:
    """Validate and normalize ``comparator/ledger/migration_ledger.json`` strictly (fail closed)."""
    if not isinstance(raw, dict):
        raise RuntimeError(f"{source}: top-level JSON must be an object")

    required_keys = {
        "schema_version",
        "base_sha",
        "module_moves",
        "audit_moves",
        "authorized_prunes",
    }
    allowed_keys = required_keys | {"authorized_spec_prunes"}
    missing_keys = sorted(required_keys - set(raw.keys()))
    if missing_keys:
        raise RuntimeError(f"{source}: missing required key(s): {missing_keys}")
    extra_keys = sorted(set(raw.keys()) - allowed_keys)
    if extra_keys:
        raise RuntimeError(f"{source}: unexpected key(s): {extra_keys}")

    schema_ver = raw.get("schema_version")
    if isinstance(schema_ver, bool) or schema_ver != 1:
        raise RuntimeError(f"{source}: unsupported schema_version {schema_ver!r}")

    base_sha = raw.get("base_sha")
    if not isinstance(base_sha, str):
        raise RuntimeError(f"{source}: base_sha must be a string, got {type(base_sha).__name__}")

    module_moves = raw.get("module_moves")
    audit_moves = raw.get("audit_moves")
    authorized_prunes = raw.get("authorized_prunes")
    authorized_spec_prunes = raw.get("authorized_spec_prunes", [])

    for field_name, val in (
        ("module_moves", module_moves),
        ("audit_moves", audit_moves),
        ("authorized_prunes", authorized_prunes),
        ("authorized_spec_prunes", authorized_spec_prunes),
    ):
        if not isinstance(val, list):
            raise RuntimeError(f"{source}: '{field_name}' must be a list")

    known_audits = _known_audit_rel_paths()

    seen_old_specs: set[str] = set()
    seen_new_specs: set[str] = set()
    norm_module_moves: list[dict[str, Any]] = []
    for idx, entry in enumerate(module_moves):
        if not isinstance(entry, dict):
            raise RuntimeError(f"{source}: module_moves[{idx}] must be an object")
        req = {"old_spec", "new_spec", "old_module", "new_module"}
        allowed = req | {"theorem_renames"}
        if not req.issubset(entry.keys()):
            raise RuntimeError(
                f"{source}: module_moves[{idx}] missing key(s): {sorted(req - set(entry.keys()))}"
            )
        if not set(entry.keys()).issubset(allowed):
            raise RuntimeError(
                f"{source}: module_moves[{idx}] unexpected key(s): {sorted(set(entry.keys()) - allowed)}"
            )
        old_spec = entry["old_spec"]
        new_spec = entry["new_spec"]
        old_module = entry["old_module"]
        new_module = entry["new_module"]
        if not _is_valid_spec_filename(old_spec):
            raise RuntimeError(f"{source}: module_moves[{idx}].old_spec invalid: {old_spec!r}")
        if not _is_valid_spec_filename(new_spec):
            raise RuntimeError(f"{source}: module_moves[{idx}].new_spec invalid: {new_spec!r}")
        if not _is_valid_dotted_module(old_module):
            raise RuntimeError(f"{source}: module_moves[{idx}].old_module invalid: {old_module!r}")
        if not _is_valid_dotted_module(new_module):
            raise RuntimeError(f"{source}: module_moves[{idx}].new_module invalid: {new_module!r}")
        if old_spec in seen_old_specs:
            raise RuntimeError(f"{source}: duplicate module_moves old_spec {old_spec!r}")
        if new_spec in seen_new_specs:
            raise RuntimeError(f"{source}: duplicate module_moves new_spec {new_spec!r}")
        seen_old_specs.add(old_spec)
        seen_new_specs.add(new_spec)

        raw_renames = entry.get("theorem_renames", {})
        if not isinstance(raw_renames, dict):
            raise RuntimeError(f"{source}: module_moves[{idx}].theorem_renames must be an object")
        renames: dict[str, str] = {}
        seen_targets: set[str] = set()
        for k, v in raw_renames.items():
            if not isinstance(k, str) or not k.strip() or not isinstance(v, str) or not v.strip():
                raise RuntimeError(
                    f"{source}: module_moves[{idx}].theorem_renames entries must map non-empty strings"
                )
            if v in seen_targets:
                raise RuntimeError(
                    f"{source}: module_moves[{idx}].theorem_renames maps multiple theorems to {v!r}"
                )
            seen_targets.add(v)
            renames[k] = v

        norm_module_moves.append(
            {
                "old_spec": old_spec,
                "new_spec": new_spec,
                "old_module": old_module,
                "new_module": new_module,
                "theorem_renames": renames,
            }
        )

    claimed_audit_decls: dict[str, set[str]] = {}
    norm_audit_moves: list[dict[str, Any]] = []
    for idx, entry in enumerate(audit_moves):
        if not isinstance(entry, dict):
            raise RuntimeError(f"{source}: audit_moves[{idx}] must be an object")
        req = {"old_audit", "new_audit", "decls"}
        if set(entry.keys()) != req:
            raise RuntimeError(
                f"{source}: audit_moves[{idx}] must have exact keys {sorted(req)}, got {sorted(entry.keys())}"
            )
        old_audit = entry["old_audit"]
        new_audit = entry["new_audit"]
        decls = entry["decls"]
        if not isinstance(old_audit, str) or old_audit not in known_audits:
            raise RuntimeError(
                f"{source}: audit_moves[{idx}].old_audit unknown: {old_audit!r}"
            )
        if not isinstance(new_audit, str) or new_audit not in known_audits:
            raise RuntimeError(
                f"{source}: audit_moves[{idx}].new_audit unknown: {new_audit!r}"
            )
        if old_audit == new_audit:
            raise RuntimeError(
                f"{source}: audit_moves[{idx}] old_audit and new_audit must differ ({old_audit!r})"
            )
        if not isinstance(decls, list) or not decls or not all(isinstance(d, str) and d.strip() for d in decls):
            raise RuntimeError(
                f"{source}: audit_moves[{idx}].decls must be a non-empty list of non-empty strings"
            )
        if len(decls) != len(set(decls)):
            raise RuntimeError(f"{source}: audit_moves[{idx}].decls contains duplicate entries")
        claimed = claimed_audit_decls.setdefault(old_audit, set())
        overlap = sorted(claimed & set(decls))
        if overlap:
            raise RuntimeError(
                f"{source}: audit_moves[{idx}] duplicates decl(s) from {old_audit}: {overlap}"
            )
        claimed.update(decls)
        norm_audit_moves.append(
            {"old_audit": old_audit, "new_audit": new_audit, "decls": list(decls)}
        )

    norm_prunes: list[dict[str, Any]] = []
    for idx, entry in enumerate(authorized_prunes):
        if not isinstance(entry, dict):
            raise RuntimeError(f"{source}: authorized_prunes[{idx}] must be an object")
        req = {"audit", "decls", "reason"}
        if set(entry.keys()) != req:
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}] must have exact keys {sorted(req)}, got {sorted(entry.keys())}"
            )
        audit = entry["audit"]
        decls = entry["decls"]
        reason = entry["reason"]
        if not isinstance(audit, str) or audit not in known_audits:
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}].audit unknown: {audit!r}"
            )
        if not isinstance(decls, list) or not decls or not all(isinstance(d, str) and d.strip() for d in decls):
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}].decls must be a non-empty list of non-empty strings"
            )
        if len(decls) != len(set(decls)):
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}].decls contains duplicate entries"
            )
        if not isinstance(reason, str) or not reason.strip():
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}].reason must be a non-empty string"
            )
        claimed = claimed_audit_decls.setdefault(audit, set())
        overlap = sorted(claimed & set(decls))
        if overlap:
            raise RuntimeError(
                f"{source}: authorized_prunes[{idx}] overlaps previously claimed decl(s) in {audit}: {overlap}"
            )
        claimed.update(decls)
        norm_prunes.append({"audit": audit, "decls": list(decls), "reason": reason})

    seen_pruned_specs: set[str] = set()
    norm_spec_prunes: list[dict[str, Any]] = []
    for idx, entry in enumerate(authorized_spec_prunes):
        if not isinstance(entry, dict):
            raise RuntimeError(f"{source}: authorized_spec_prunes[{idx}] must be an object")
        req = {"spec", "reason"}
        if set(entry.keys()) != req:
            raise RuntimeError(
                f"{source}: authorized_spec_prunes[{idx}] must have exact keys {sorted(req)}, got {sorted(entry.keys())}"
            )
        spec_name = entry["spec"]
        reason = entry["reason"]
        if not _is_valid_spec_filename(spec_name):
            raise RuntimeError(
                f"{source}: authorized_spec_prunes[{idx}].spec invalid: {spec_name!r}"
            )
        if not isinstance(reason, str) or not reason.strip():
            raise RuntimeError(
                f"{source}: authorized_spec_prunes[{idx}].reason must be a non-empty string"
            )
        if spec_name in seen_pruned_specs:
            raise RuntimeError(
                f"{source}: duplicate authorized_spec_prunes entry for {spec_name!r}"
            )
        if spec_name in seen_old_specs or spec_name in seen_new_specs:
            raise RuntimeError(
                f"{source}: spec {spec_name!r} cannot appear in both module_moves and authorized_spec_prunes"
            )
        seen_pruned_specs.add(spec_name)
        norm_spec_prunes.append({"spec": spec_name, "reason": reason})

    return {
        "schema_version": 1,
        "base_sha": base_sha,
        "module_moves": norm_module_moves,
        "audit_moves": norm_audit_moves,
        "authorized_prunes": norm_prunes,
        "authorized_spec_prunes": norm_spec_prunes,
    }


def load_migration_ledger(path: pathlib.Path | None = None) -> dict[str, Any]:
    """Load and schema-validate ``comparator/ledger/migration_ledger.json`` (returns empty ledger if absent)."""
    ledger_path = path if path is not None else MIGRATION_LEDGER_PATH
    if ledger_path.parent.is_symlink() or ledger_path.is_symlink():
        raise RuntimeError(
            f"Symlink migration ledger is forbidden: {ledger_path}"
        )
    if not ledger_path.is_file():
        return empty_migration_ledger()
    try:
        raw = json.loads(ledger_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"comparator/ledger/migration_ledger.json: invalid JSON ({exc})") from exc
    return validate_migration_ledger_schema(raw, source="comparator/ledger/migration_ledger.json")


def validate_migration_ledger(
    ledger: dict[str, Any],
    *,
    base_sha: str | None,
    explicit_base_ref: bool,
    forbid_active_migration: bool = False,
) -> dict[str, Any]:
    """Enforce single-use ``base_sha`` binding and ``--forbid-active-migration`` on the ledger."""
    norm = validate_migration_ledger_schema(ledger)
    active = ledger_is_active(norm)
    if forbid_active_migration and active:
        raise RuntimeError(
            "comparator/ledger/migration_ledger.json: active migration entries are forbidden "
            "(--forbid-active-migration)"
        )
    if active:
        if not explicit_base_ref or not base_sha:
            raise RuntimeError(
                "comparator/ledger/migration_ledger.json: active migration entries require an explicit "
                "--base-ref whose resolved commit SHA matches ledger base_sha"
            )
        if not norm["base_sha"] or norm["base_sha"] != base_sha:
            raise RuntimeError(
                f"comparator/ledger/migration_ledger.json: base_sha mismatch "
                f"(ledger={norm['base_sha']!r}, resolved --base-ref={base_sha!r})"
            )
    return norm


def resolve_module_move_overrides(
    migration_ledger: dict[str, Any] | None,
    trusted_baseline: dict[str, Any],
    base_sha: str,
) -> dict[str, tuple[str, dict[str, Any]]]:
    """Map ``new_spec -> (old_spec, base_old_spec_json)`` for validated ``module_moves`` entries."""
    if not migration_ledger or not migration_ledger.get("module_moves"):
        return {}
    overrides: dict[str, tuple[str, dict[str, Any]]] = {}
    baseline_specs: dict[str, dict[str, Any]] = trusted_baseline["specs"]
    for move in migration_ledger["module_moves"]:
        old_spec = move["old_spec"]
        new_spec = move["new_spec"]
        old_module = move["old_module"]
        if old_spec not in baseline_specs:
            raise RuntimeError(
                f"module_moves: old_spec {old_spec!r} is not pinned in trusted baseline"
            )
        pin = baseline_specs[old_spec]
        if pin["module"] != old_module:
            raise RuntimeError(
                f"module_moves: old_module {old_module!r} for {old_spec!r} does not match "
                f"pinned baseline module {pin['module']!r}"
            )
        base_old_spec = git_show_json(base_sha, f"comparator/{old_spec}")
        if not isinstance(base_old_spec, dict):
            raise RuntimeError(
                f"module_moves: unable to load comparator/{old_spec} at {base_sha[:12]}"
            )
        old_thms = base_old_spec.get("theorem_names")
        if (
            base_old_spec.get("solution_module") != old_module
            or not isinstance(old_thms, list)
            or len(old_thms) != pin["theorem_count"]
            or sha256_names(old_thms) != pin["theorem_names_sha256"]
        ):
            raise RuntimeError(
                f"module_moves: comparator/{old_spec} at {base_sha[:12]} does not match trusted baseline pin"
            )
        overrides[new_spec] = (old_spec, base_old_spec)
    return overrides


def validate_audit_shrinkage(
    base_sha: str,
    *,
    migration_ledger: dict[str, Any] | None = None,
) -> None:
    """Fail closed if any `#print axioms` declaration in any `*Audit.lean` was dropped vs ``base_sha``.

    When an active, ``base_sha``-bound ``migration_ledger`` is provided:
    - ``audit_moves`` permits moving enumerated declarations from ``old_audit`` to ``new_audit``
      only if every moved declaration is present in ``new_audit`` at HEAD.
    - ``authorized_prunes`` permits dropping only the exact enumerated declarations from
      ``audit`` when ``reason`` is non-empty; any unlisted drop still fails closed.
    - ``module_moves[].theorem_renames`` permits retiring an old theorem name from its source
      library audit only when the renamed target theorem is present in the destination library
      audit at HEAD.
    """
    ledger = (
        validate_migration_ledger(
            migration_ledger,
            base_sha=base_sha,
            explicit_base_ref=True,
        )
        if migration_ledger is not None
        else empty_migration_ledger()
    )

    errors: list[str] = []
    base_decls_by_audit: dict[str, set[str] | None] = {}
    head_decls_by_audit: dict[str, set[str] | None] = {}

    for _, (_, audit_rel_paths) in AUDIT_REPLAY_TARGETS.items():
        for rel_path in audit_rel_paths:
            base_text = _git_show_text_strict(base_sha, rel_path)
            base_decls_by_audit[rel_path] = (
                set(_parse_print_axioms_from_tokens(base_text))
                if base_text is not None
                else None
            )
            head_path = ROOT / rel_path
            if head_path.is_file():
                head_decls_by_audit[rel_path] = load_audited_theorems(head_path)
            else:
                head_decls_by_audit[rel_path] = None

    exempt_from_audit: dict[str, set[str]] = {rel: set() for rel in base_decls_by_audit}

    # 1. Cross-audit conservation for `audit_moves`.
    for move in ledger["audit_moves"]:
        old_audit = move["old_audit"]
        new_audit = move["new_audit"]
        decls = move["decls"]
        old_base = base_decls_by_audit.get(old_audit)
        if old_base is None:
            errors.append(
                f"audit_moves: old_audit {old_audit} did not exist at {base_sha[:12]}"
            )
            continue
        not_in_base = sorted(set(decls) - old_base)
        if not_in_base:
            errors.append(
                f"audit_moves: declaration(s) not present in {old_audit} at {base_sha[:12]}: "
                f"{not_in_base[:20]}"
            )
        new_head = head_decls_by_audit.get(new_audit)
        if new_head is None:
            errors.append(
                f"audit_moves: destination audit {new_audit} does not exist at HEAD"
            )
            continue
        missing_in_new = sorted(set(decls) - new_head)
        if missing_in_new:
            errors.append(
                f"audit_moves: {len(missing_in_new)} moved declaration(s) missing from "
                f"{new_audit} at HEAD (1-for-1 conservation violated): {missing_in_new[:20]}"
            )
            continue
        if not not_in_base:
            exempt_from_audit[old_audit].update(decls)

    # 2. Explicit `authorized_prunes` (SHA-bound + non-empty reason already verified).
    for prune in ledger["authorized_prunes"]:
        audit = prune["audit"]
        decls = prune["decls"]
        audit_base = base_decls_by_audit.get(audit)
        if audit_base is None:
            errors.append(
                f"authorized_prunes: audit {audit} did not exist at {base_sha[:12]}"
            )
            continue
        not_in_base = sorted(set(decls) - audit_base)
        if not_in_base:
            errors.append(
                f"authorized_prunes: declaration(s) not present in {audit} at {base_sha[:12]}: "
                f"{not_in_base[:20]}"
            )
            continue
        exempt_from_audit[audit].update(decls)

    # 3. 1-for-1 conservation for `module_moves[].theorem_renames`.
    for move in ledger["module_moves"]:
        renames = move.get("theorem_renames") or {}
        if not renames:
            continue
        old_lib = move["old_module"].split(".", 1)[0]
        new_lib = move["new_module"].split(".", 1)[0]
        if old_lib not in AUDIT_REPLAY_TARGETS:
            errors.append(
                f"module_moves ({move['old_spec']} -> {move['new_spec']}): old_module library "
                f"{old_lib!r} is not in AUDIT_REPLAY_TARGETS ({sorted(AUDIT_REPLAY_TARGETS)})"
            )
            continue
        if new_lib not in AUDIT_REPLAY_TARGETS:
            errors.append(
                f"module_moves ({move['old_spec']} -> {move['new_spec']}): new_module library "
                f"{new_lib!r} is not in AUDIT_REPLAY_TARGETS ({sorted(AUDIT_REPLAY_TARGETS)})"
            )
            continue
        new_lib_head: set[str] = set()
        for rel in AUDIT_REPLAY_TARGETS[new_lib][1]:
            if head_decls_by_audit.get(rel):
                new_lib_head.update(head_decls_by_audit[rel] or set())
        for old_thm, new_thm in sorted(renames.items()):
            if new_thm not in new_lib_head:
                errors.append(
                    f"module_moves ({move['old_spec']} -> {move['new_spec']}): renamed theorem "
                    f"{new_thm!r} missing from {new_lib} audit at HEAD"
                )
                continue
            for old_rel in AUDIT_REPLAY_TARGETS[old_lib][1]:
                old_base = base_decls_by_audit.get(old_rel)
                if old_base is not None and old_thm in old_base:
                    exempt_from_audit[old_rel].add(old_thm)

    for rel_path, base_decls in base_decls_by_audit.items():
        if base_decls is None:
            continue
        head_decls = head_decls_by_audit[rel_path]
        exempt = exempt_from_audit[rel_path]
        if head_decls is None:
            unaccounted = sorted(base_decls - exempt)
            if unaccounted:
                errors.append(
                    f"{rel_path}: audit file deleted (had {len(unaccounted)} unaccounted "
                    f"declaration(s) at {base_sha[:12]})"
                )
            continue
        dropped = sorted(base_decls - head_decls - exempt)
        if dropped:
            errors.append(
                f"{rel_path}: audit shrinkage — {len(dropped)} `#print axioms` declaration(s) "
                f"dropped vs {base_sha[:12]}: {dropped[:20]}"
            )
    if errors:
        msg = "\n".join(f"  - {e}" for e in errors)
        raise RuntimeError(f"Audit shrinkage check failed:\n{msg}")


def load_local_specs() -> dict[str, dict[str, Any]]:
    specs: dict[str, dict[str, Any]] = {}
    for path in sorted(COMPARATOR_DIR.glob("*.json")):
        if path.name in NON_SPEC_JSON_FILES:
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
    if ref == "local":
        raise RuntimeError(f"{source}: top-level challenge_ref cannot be 'local'")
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
    *,
    move_by_new_spec: dict[str, Any] | None = None,
) -> str:
    """Resolve the challenge source for ``name`` (a git commit SHA or ``"local"``).

    - When ``--base-ref`` is given and ``name`` is already in ``trusted_baseline``,
      is the destination of a ``module_moves`` entry, OR its challenge/spec file
      already exists at ``base_sha``, ALWAYS export from ``base_sha`` (even if a
      legacy baseline entry said ``"local"``), so a PR can never co-edit a pinned
      challenge statement and its proof.
    - ``"local"`` is only permitted for brand-new specs that do not yet exist at
      ``--base-ref`` (or local pre-merge runs without ``--base-ref``).
    """
    if explicit_base_ref:
        if (
            name in trusted_baseline["specs"]
            or (move_by_new_spec is not None and name in move_by_new_spec)
            or challenge_exists_at_ref(base_sha, name)
        ):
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
    audited: set[str] | dict[str, set[str]],
    *,
    explicit_base_ref: bool = False,
    forbid_local_pins: bool = False,
    migration_ledger: dict[str, Any] | None = None,
    forbid_active_migration: bool = False,
) -> None:
    errors: list[str] = []

    ledger = (
        validate_migration_ledger(
            migration_ledger,
            base_sha=base_sha,
            explicit_base_ref=explicit_base_ref,
            forbid_active_migration=forbid_active_migration,
        )
        if migration_ledger is not None
        else empty_migration_ledger()
    )

    baseline_specs: dict[str, dict[str, Any]] = trusted_baseline["specs"]
    local_baseline_specs: dict[str, dict[str, Any]] = local_baseline["specs"]

    moves_by_old: dict[str, dict[str, Any]] = {}
    moves_by_new: dict[str, dict[str, Any]] = {}
    move_base_old_specs: dict[str, dict[str, Any]] = {}
    for move in ledger["module_moves"]:
        old_spec = move["old_spec"]
        new_spec = move["new_spec"]
        old_module = move["old_module"]
        new_module = move["new_module"]
        moves_by_old[old_spec] = move
        moves_by_new[new_spec] = move

        if old_spec not in baseline_specs:
            errors.append(
                f"module_moves: old_spec {old_spec!r} is not pinned in trusted baseline"
            )
            continue
        pin = baseline_specs[old_spec]
        if pin["module"] != old_module:
            errors.append(
                f"module_moves: old_module {old_module!r} for {old_spec!r} does not match "
                f"pinned baseline module {pin['module']!r}"
            )
        base_old_spec = git_show_json(base_sha, f"comparator/{old_spec}")
        if not isinstance(base_old_spec, dict):
            errors.append(
                f"module_moves: unable to load comparator/{old_spec} at {base_sha[:12]}"
            )
            continue
        old_thms = base_old_spec.get("theorem_names")
        if (
            base_old_spec.get("solution_module") != old_module
            or not isinstance(old_thms, list)
            or len(old_thms) != pin["theorem_count"]
            or sha256_names(old_thms) != pin["theorem_names_sha256"]
        ):
            errors.append(
                f"module_moves: comparator/{old_spec} at {base_sha[:12]} does not match trusted baseline pin"
            )
            continue
        move_base_old_specs[new_spec] = base_old_spec

        if new_spec != old_spec:
            if new_spec in baseline_specs:
                errors.append(
                    f"module_moves: new_spec {new_spec!r} already exists in trusted baseline"
                )
            if old_spec in specs:
                errors.append(
                    f"module_moves: old_spec {old_spec!r} still exists in comparator/ after move to {new_spec!r}"
                )
            if old_spec in local_baseline_specs:
                errors.append(
                    f"module_moves: old_spec {old_spec!r} still exists in comparator/baseline.json after move to {new_spec!r}"
                )
            old_chal = CHALLENGES_DIR / f"{pathlib.Path(old_spec).stem}.lean"
            if old_chal.exists():
                errors.append(
                    f"module_moves: old challenge file {old_chal.relative_to(ROOT)} still exists after move to {new_spec!r}"
                )
        if new_spec not in specs:
            errors.append(
                f"module_moves: new_spec {new_spec!r} is missing from comparator/"
            )
        if new_spec not in local_baseline_specs:
            errors.append(
                f"module_moves: new_spec {new_spec!r} is missing from comparator/baseline.json"
            )

    authorized_pruned_specs: set[str] = set()
    for prune in ledger["authorized_spec_prunes"]:
        spec_name = prune["spec"]
        if spec_name not in baseline_specs:
            errors.append(
                f"authorized_spec_prunes: {spec_name!r} is not pinned in trusted baseline"
            )
            continue
        authorized_pruned_specs.add(spec_name)
        if spec_name in specs:
            errors.append(
                f"authorized_spec_prunes: {spec_name!r} still exists in comparator/"
            )
        if spec_name in local_baseline_specs:
            errors.append(
                f"authorized_spec_prunes: {spec_name!r} still exists in comparator/baseline.json"
            )
        pruned_chal = CHALLENGES_DIR / f"{pathlib.Path(spec_name).stem}.lean"
        if pruned_chal.exists():
            errors.append(
                f"authorized_spec_prunes: challenge file {pruned_chal.relative_to(ROOT)} still exists"
            )

    for name in sorted(baseline_specs):
        if name in authorized_pruned_specs:
            continue
        if name in moves_by_old and moves_by_old[name]["new_spec"] != name:
            continue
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
        if chal_file.is_symlink():
            errors.append(f"{name}: challenge file must not be a symlink: {chal_file.relative_to(ROOT)}")
        elif not chal_file.is_file():
            errors.append(f"{name}: missing challenge file {chal_file.relative_to(ROOT)}")
        else:
            raw_chal = chal_file.read_text(encoding="utf-8")
            bad_tokens = sorted(set(_SCAN_TOKENS.scan_text(raw_chal, allow_sorry=True)))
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

        sol_lib = sol.split(".", 1)[0]
        if isinstance(audited, dict):
            if sol_lib not in AUDIT_REPLAY_TARGETS:
                errors.append(
                    f"{name}: solution_module {sol!r} belongs to unknown library {sol_lib!r} "
                    f"(expected one of {sorted(AUDIT_REPLAY_TARGETS)})"
                )
                continue
            if sol_lib not in audited:
                errors.append(
                    f"{name}: missing audit declarations for library {sol_lib!r} "
                    f"({AUDIT_REPLAY_TARGETS[sol_lib][1]})"
                )
                continue
            lib_audited = audited[sol_lib]
            audit_label = (
                "Cascade/Audit.lean"
                if sol_lib == "Cascade"
                else ", ".join(AUDIT_REPLAY_TARGETS[sol_lib][1])
            )
        else:
            lib_audited = audited
            audit_label = "Cascade/Audit.lean"

        missing_audit = [t for t in thms if t not in lib_audited]
        if missing_audit:
            errors.append(f"{name}: theorems missing from {audit_label}: {missing_audit}")

        if name in moves_by_new:
            move = moves_by_new[name]
            old_spec = move["old_spec"]
            if sol != move["new_module"]:
                errors.append(
                    f"{name}: solution_module {sol!r} does not match module_moves.new_module {move['new_module']!r}"
                )
            base_old_spec = move_base_old_specs.get(name)
            if base_old_spec is not None:
                old_thms: list[str] = base_old_spec["theorem_names"]
                renames: dict[str, str] = move.get("theorem_renames", {})
                unknown_rename_keys = sorted(set(renames.keys()) - set(old_thms))
                if unknown_rename_keys:
                    errors.append(
                        f"{name}: module_moves.theorem_renames contains key(s) absent from {old_spec}: {unknown_rename_keys}"
                    )
                expected_thms = [renames.get(t, t) for t in old_thms]
                if len(set(expected_thms)) != len(expected_thms):
                    errors.append(
                        f"{name}: module_moves.theorem_renames collapses distinct theorems from {old_spec}"
                    )
                missing_moved = sorted(set(expected_thms) - set(thms))
                if missing_moved:
                    errors.append(
                        f"{name}: module_moves from {old_spec} dropped theorem(s): {missing_moved}"
                    )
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
                old_pin = baseline_specs.get(old_spec, {})
                if forbid_local_pins and local_pin.get("challenge_ref") == "local":
                    errors.append(
                        f"{name}: 'local' challenge_ref is forbidden; pin to a merged commit SHA"
                    )
                elif old_pin.get("challenge_ref") != "local" and local_pin.get("challenge_ref") == "local":
                    errors.append(
                        f"{name}: cannot downgrade pinned challenge_ref to 'local' via module_moves"
                    )
        elif name in baseline_specs:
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
            if forbid_local_pins and local_pin.get("challenge_ref") == "local":
                errors.append(
                    f"{name}: 'local' challenge_ref is forbidden; pin to a merged commit SHA"
                )
            elif pin.get("challenge_ref") != "local" and local_pin.get("challenge_ref") == "local":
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
                if local_pin.get("challenge_ref") == "local":
                    if forbid_local_pins:
                        errors.append(
                            f"{name}: 'local' challenge_ref is forbidden; pin to a merged commit SHA"
                        )
                    elif explicit_base_ref and challenge_exists_at_ref(base_sha, name):
                        errors.append(
                            f"{name}: challenge file already exists at {base_sha[:12]}; "
                            "'local' challenge_ref is only allowed for brand-new specs"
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


def _module_olean_path(module: str) -> pathlib.Path | None:
    """Locate the compiled `.olean` artifact for ``module`` under ``LEAN_DIR/.lake/build`` if present."""
    rel = pathlib.Path(*module.split(".")).with_suffix(".olean")
    for base in (LEAN_DIR / ".lake" / "build" / "lib" / "lean", LEAN_DIR / ".lake" / "build" / "lib"):
        candidate = base / rel
        if candidate.is_file():
            return candidate
    return None


def estimate_spec_weight(name: str, spec: dict[str, Any]) -> int:
    """Return replay runtime weight (seconds) for LPT shard balancing.

    Uses empirical CI durations from ``SPEC_RUNTIME_WEIGHTS`` when recorded.
    For unrecorded or newly renamed specs, calibrates weight from the compiled
    ``.olean`` size and theorem count (``max(20, int(45 * olean_mb + 1.2 * n_thms))``),
    falling back to a theorem-count estimate when ``.olean`` files are absent.
    """
    if name in SPEC_RUNTIME_WEIGHTS:
        return SPEC_RUNTIME_WEIGHTS[name]
    n_thms = len(spec["theorem_names"])
    sol_mod = spec.get("solution_module")
    if isinstance(sol_mod, str) and sol_mod:
        olean_path = _module_olean_path(sol_mod)
        if olean_path is not None:
            try:
                olean_mb = olean_path.stat().st_size / (1024.0 * 1024.0)
                return max(20, int(45.0 * olean_mb + 1.2 * n_thms))
            except OSError:
                pass
    return max(20, int(2.0 * n_thms))


def select_shard(
    selected: list[tuple[str, dict[str, Any]]],
    shard_index: int,
    shard_total: int,
) -> list[tuple[str, dict[str, Any]]]:
    """Deterministically partition specs into balanced shards via greedy LPT.

    Uses measured CI replay weights (in seconds) when known so heavy specs are
    spread evenly across shards; unknown or renamed specs use ``.olean`` size
    plus theorem count when build artifacts exist, falling back cleanly offline.
    """
    if shard_total < 1 or shard_index < 1 or shard_index > shard_total:
        raise ValueError(
            f"Invalid shard {shard_index}/{shard_total}: require 1 <= INDEX <= TOTAL"
        )

    weights = {name: estimate_spec_weight(name, spec) for name, spec in selected}
    ordered = sorted(selected, key=lambda item: (-weights[item[0]], item[0]))
    loads = [0] * shard_total
    buckets: list[list[tuple[str, dict[str, Any]]]] = [[] for _ in range(shard_total)]
    for name, spec in ordered:
        idx = min(range(shard_total), key=lambda i: (loads[i], len(buckets[i]), i))
        buckets[idx].append((name, spec))
        loads[idx] += weights[name]
    return sorted(buckets[shard_index - 1], key=lambda item: item[0])


# Empirical CI replay durations (seconds on ubuntu-latest) used to balance shards.
SPEC_RUNTIME_WEIGHTS: dict[str, int] = {
    "PplKroneckerGpV010.json": 260,
    "PplV010StructuralPasses.json": 166,
    "PplTridiagonalSsm.json": 135,
    "PplV010OmelyanSymplectic.json": 131,
    "PplV011TargetEssStopping.json": 120,
    "PplDenseGp.json": 117,
    "SbiPrismSupportBijection.json": 112,
    "SbiPrismChartMixtureFlow.json": 120,
    "SbiPrismExactRuntimeIdentities.json": 95,
    "SbiPrismStackingAndPriorShift.json": 65,
    "SbiPrismStructuredSummary.json": 55,
    "PplTruncCensSoundness.json": 110,
    "PplLogQuad.json": 104,
    "PplBijectorsV010.json": 98,
    "PplDistributionsV010.json": 97,
    "PplWoodburyMatVecDot.json": 89,
    "PplHoistedGramHsgp.json": 88,
    "SbiPfnCore.json": 88,
    "SbiPfnV2.json": 75,
    "SbiPfnArSufficientStats.json": 55,
    "SbiPfnFastRuntimeIdentities.json": 45,
    "SkippingWalnutsGeneralMetric.json": 87,
    "SkippingWalnuts.json": 86,
    "PplLoweringAlgebraV09.json": 83,
    "CoordinateSymmetry.json": 77,
    "FactorizedLiftAndFrozenIsV06.json": 77,
    "ChildFunnels.json": 74,
    "PplAlgRewrite.json": 74,
    "SbiCalibration.json": 68,
    "BasinEvidence.json": 67,
    "PplV010EllipticalAsis.json": 64,
    "MultiChartTailBridge.json": 55,
    "PplV010MamsGuard.json": 54,
    "HiddenMarkov.json": 51,
    "RefereeRisk.json": 50,
    "WalnutsNutsBridge.json": 46,
    "PrincipledFixesV063.json": 40,
    "AdaptiveWalnutsV06.json": 35,
    "PplHmmMarginal.json": 34,
    "StraightLine.json": 34,
    "PplV010MixtureImhSuwaTodo.json": 33,
    "SplitHarmonicWindow.json": 33,
    "MultiDriverCgtt.json": 30,
    "SelectedWindow.json": 29,
    "MultiParentFunnelAndBasinV06.json": 29,
    "CascadeV070.json": 27,
    "AntitheticDefensiveV06.json": 27,
    "DiscoveryScreen.json": 26,
    "PplHmmTimeVarying.json": 26,
    "SharpTruncatedTvV06.json": 24,
    "SchurCollapseV06.json": 20,
    "StructuralPassAndContractV06.json": 18,
    "IntraLogSumExpAndTreeV06.json": 17,
}

LEAN_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)"
)


def _git_ls_tree_blobs(ref: str, tree_path: str) -> dict[str, str]:
    """Return {rel_path: blob_sha} for all files under ``tree_path`` at ``ref``."""
    proc = run(["git", "-C", str(ROOT), "ls-tree", "-r", ref, "--", tree_path])
    if proc.returncode != 0:
        raise RuntimeError(f"git ls-tree failed for {ref}:{tree_path}: {proc.stderr.strip()}")
    blobs: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        if "\t" not in line:
            continue
        meta, path = line.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            blobs[path] = parts[2]
    return blobs


def _git_show_text(ref: str, rel_path: str) -> str | None:
    proc = run(["git", "-C", str(ROOT), "show", f"{ref}:{rel_path}"])
    if proc.returncode != 0:
        return None
    return proc.stdout


def compute_base_export_key(
    specs: dict[str, dict[str, Any]],
    trusted_baseline: dict[str, Any],
    local_baseline: dict[str, Any],
    base_sha: str,
    explicit_base_ref: bool,
    *,
    challenge_overrides: dict[str, tuple[str, dict[str, Any]]] | None = None,
) -> str:
    """Compute a content-addressed SHA-256 key for commit-pinned challenge exports.

    Hashes the Lean toolchain/manifest/lakefile, comparator specs/script, and the
    exact git blob SHAs of every commit-pinned challenge module plus its full
    transitive local Lean import closure at its resolved challenge ref. Adding an
    unrelated proof file on ``main`` leaves the key unchanged (enabling cache hits),
    while editing any pinned module or any of its transitive imports busts the key.
    """
    h = hashlib.sha256()
    h.update(b"comparator-exports-content-v2\n")
    h.update(f"primitives:{','.join(PRIMITIVE_TARGETS)}\n".encode("utf-8"))
    h.update(f"quot:{','.join(QUOT_BUILTINS)}\n".encode("utf-8"))

    overrides = challenge_overrides or {}

    # Group commit-pinned specs by their resolved challenge ref. Only commit-pinned
    # specs produce .ndjson files in /tmp/comparator-exports; local specs are
    # deferred to `lake comparator` and do not affect exported base files.
    by_ref: dict[str, list[tuple[str, dict[str, Any]]]] = {}
    for name, spec in sorted(specs.items()):
        ref = effective_spec_challenge_ref(
            name,
            trusted_baseline,
            local_baseline,
            base_sha,
            explicit_base_ref,
            move_by_new_spec=overrides,
        )
        if ref != "local":
            export_spec = overrides[name][1] if name in overrides else spec
            by_ref.setdefault(ref, []).append((name, export_spec))
            targets = export_targets(export_spec)
            h.update(
                f"pinned-spec:{name}:{export_spec['solution_module']}:{sha256_names(targets)}\n".encode("utf-8")
            )

    for ref, group in sorted(by_ref.items()):
        # Include Lean build configuration files at `ref`.
        for cfg_path in ("lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lakefile.lean"):
            blobs = _git_ls_tree_blobs(ref, cfg_path)
            if cfg_path in blobs:
                h.update(f"cfg:{cfg_path}:{blobs[cfg_path]}\n".encode("utf-8"))

        src_blobs = _git_ls_tree_blobs(ref, "lean/src")
        # Map Lean module name -> repo-relative path under lean/src.
        mod_to_path: dict[str, str] = {}
        for rel_path in src_blobs:
            if rel_path.startswith("lean/src/") and rel_path.endswith(".lean"):
                mod_name = rel_path[len("lean/src/") : -len(".lean")].replace("/", ".")
                mod_to_path[mod_name] = rel_path

        visited: set[str] = set()
        stack: list[str] = [spec["solution_module"] for _, spec in group]
        while stack:
            mod = stack.pop()
            if mod in visited:
                continue
            rel_path = mod_to_path.get(mod)
            if rel_path is None:
                # Fail open to raw commit SHA if a root module cannot be resolved.
                h.update(f"fallback-ref:{ref}:{mod}\n".encode("utf-8"))
                continue
            visited.add(mod)
            text = _git_show_text(ref, rel_path)
            if text is None:
                h.update(f"fallback-ref:{ref}:{mod}\n".encode("utf-8"))
                continue
            for imp in parse_lean_imports(text, strict=False):
                if imp in mod_to_path and imp not in visited:
                    stack.append(imp)

        for mod in sorted(visited):
            rel_path = mod_to_path[mod]
            h.update(f"mod:{mod}:{src_blobs[rel_path]}\n".encode("utf-8"))

    return h.hexdigest()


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


def _challenge_cache_key(
    base_sha: str,
    name: str,
    spec: dict[str, Any],
    *,
    override: tuple[str, dict[str, Any]] | None = None,
) -> str:
    export_spec = override[1] if override is not None else spec
    old_name = override[0] if override is not None else name
    h = hashlib.sha256()
    h.update(
        f"schema=1\nbase_sha={base_sha}\nname={name}\nold_name={old_name}\nsol={export_spec['solution_module']}\n".encode(
            "utf-8"
        )
    )
    for rel in ("lean-toolchain", "lake-manifest.json"):
        p = LEAN_DIR / rel
        if p.is_file():
            h.update(f"{rel}\n".encode("utf-8"))
            h.update(p.read_bytes())
            h.update(b"\n")
    h.update("\n".join(export_targets(export_spec)).encode("utf-8"))
    return h.hexdigest()[:24]


def build_and_export_challenges(
    base_sha: str,
    selected: list[tuple[str, dict[str, Any]]],
    export_dir: pathlib.Path,
    *,
    keep_worktree: bool,
    timeout: int,
    jobs: int | None = None,
    challenge_overrides: dict[str, tuple[str, dict[str, Any]]] | None = None,
) -> tuple[dict[str, pathlib.Path], pathlib.Path | None]:
    export_dir.mkdir(parents=True, exist_ok=True)
    wt_dir = pathlib.Path(tempfile.mkdtemp(prefix="pudding-comparator-wt-"))
    print(f"Creating clean challenge worktree at {base_sha[:12]} ({wt_dir})...")
    proc = run(["git", "-C", str(ROOT), "worktree", "add", "--detach", str(wt_dir), base_sha])
    if proc.returncode != 0:
        raise RuntimeError(f"git worktree add failed:\n{proc.stderr}")

    overrides = challenge_overrides or {}

    try:
        modules = list(
            dict.fromkeys(
                (overrides[name][1] if name in overrides else spec)["solution_module"]
                for name, spec in selected
            )
        )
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
        print_lock = threading.Lock()
        max_workers = jobs if jobs is not None else (os.cpu_count() or 4)
        export_workers = max(1, min(len(selected), max_workers))
        print(f"Exporting {len(selected)} challenge(s) with {export_workers} worker(s)...")

        def _export_one(item: tuple[str, dict[str, Any]]) -> tuple[str, pathlib.Path]:
            name, spec = item
            export_spec = overrides[name][1] if name in overrides else spec
            mod = export_spec["solution_module"]
            out_path = export_dir / f"{pathlib.Path(name).stem}.ndjson"
            targets = export_targets(export_spec)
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
            with print_lock:
                print(
                    f"  Exported {out_path.name} ({mod}, {len(export_spec['theorem_names'])} theorems, "
                    f"{out_path.stat().st_size} bytes, {time.monotonic() - t_exp:.1f}s)"
                )
            return name, out_path

        t_exp_all = time.monotonic()
        with ThreadPoolExecutor(max_workers=export_workers) as pool:
            futures = [pool.submit(_export_one, item) for item in selected]
            for fut in as_completed(futures):
                name, out_path = fut.result()
                exports[name] = out_path
        print(f"Exported {len(exports)} challenge(s) in {time.monotonic() - t_exp_all:.1f}s")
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
    for step in (
        "build_report",
        "build_solution",
        "export_solution",
        "compare_statements",
        "check_axioms",
    ):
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


def _check_kernel_reports(
    kernel_reports: dict[str, Any], *, paranoid: bool
) -> tuple[bool, list[str], list[str]]:
    """Validate kernel replay verdicts in a `lake comparator` or `lake check` JSON report."""
    required = PARANOID_REQUIRED_KERNELS if paranoid else ("Lean default",)
    passed: list[str] = []
    problems: list[str] = []
    for kname, kinfo in sorted(kernel_reports.items()):
        if isinstance(kinfo, dict) and kinfo.get("judgement") == "success":
            passed.append(kname)
        else:
            problems.append(f"kernel[{kname}]={kinfo.get('judgement') if isinstance(kinfo, dict) else kinfo!r}")
    for req in required:
        if req not in kernel_reports:
            problems.append(f"missing required kernel {req!r}")
    return (len(problems) == 0), passed, problems


def run_comparator(
    name: str,
    challenge_export: pathlib.Path | None,
    timeout: int,
    *,
    paranoid: bool = False,
) -> tuple[bool, str]:
    spec_path = COMPARATOR_DIR / name
    cmd = ["lake", "comparator", f"--config={spec_path}"]
    if challenge_export is not None:
        cmd.append(f"--challenge-from-export={challenge_export}")
    if paranoid:
        cmd.append("--paranoid")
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
    kernels_ok, passed_kernels, kernel_problems = _check_kernel_reports(
        inner.get("kernel_reports", {}), paranoid=paranoid
    )
    ok = (
        proc.returncode == 0
        and report.get("judgement") == "accepted"
        and report.get("sandboxed") is True
        and inner.get("compare_statements", {}).get("judgement") == "success"
        and inner.get("check_axioms", {}).get("judgement") == "success"
        and kernels_ok
    )
    if ok:
        k_desc = ", ".join(passed_kernels)
        return True, f"accepted (sandboxed, statement-matched, axioms-clean, kernels=[{k_desc}])"
    reason = format_failure_reason(report)
    if kernel_problems and "kernel[" not in reason:
        reason = f"{reason}; {'; '.join(kernel_problems)}"
    return False, reason


_NON_THEOREM_DECL_KEYWORDS: frozenset[str] = frozenset(
    {"def", "abbrev", "opaque", "structure", "inductive", "coinductive", "class", "instance"}
)


def _parse_public_non_theorem_decls(text: str, *, source_label: str = "<lean>") -> list[str]:
    """Extract top-level public non-theorem declaration FQNs for domain attribution."""
    toks = _tokenize_lean(text)
    stack: list[tuple[str, list[str]]] = []
    decls: list[str] = []
    pending_mods: list[str] = []
    depth = 0
    i, n = 0, len(toks)

    while i < n:
        kind, val, s, _ = toks[i]
        if (
            depth == 0
            and kind == "SYM"
            and val == "@"
            and i + 1 < n
            and toks[i + 1][0] == "SYM"
            and toks[i + 1][1] == "["
        ):
            bdepth = 1
            i += 2
            while i < n and bdepth > 0:
                if toks[i][0] == "SYM":
                    if toks[i][1] == "[":
                        bdepth += 1
                    elif toks[i][1] == "]":
                        bdepth -= 1
                i += 1
            continue

        if kind == "SYM":
            if val in "([{⦃":
                depth += 1
            elif val in ")]}⦄":
                depth = max(0, depth - 1)
            if depth == 0:
                pending_mods = []
            i += 1
            continue

        is_dot_proj = i > 0 and toks[i - 1][0] == "DOT" and toks[i - 1][3] == s
        if depth > 0 or is_dot_proj:
            i += 1
            continue

        if kind == "ID":
            if val in _LEAN_DECL_MODIFIERS:
                pending_mods.append(val)
                i += 1
                continue
            if val == "namespace":
                parts, next_i = _read_dotted_name(toks, i + 1)
                if parts:
                    stack.append(("ns", parts))
                    i = next_i
                else:
                    i += 1
                pending_mods = []
                continue
            if val == "section":
                nxt = toks[i + 1] if i + 1 < n else None
                if nxt is not None and (
                    nxt[0] == "GUILL"
                    or (nxt[0] == "ID" and nxt[1] not in _LEAN_COMMAND_OR_MOD_KEYWORDS)
                ):
                    parts, next_i = _read_dotted_name(toks, i + 1)
                    stack.append(("sec", parts or []))
                    i = next_i if parts else i + 1
                else:
                    stack.append(("sec", []))
                    i += 1
                pending_mods = []
                continue
            if val == "mutual":
                stack.append(("mutual", []))
                pending_mods = []
                i += 1
                continue
            if val == "end":
                nxt = toks[i + 1] if i + 1 < n else None
                if nxt is not None and (
                    nxt[0] == "GUILL"
                    or (nxt[0] == "ID" and nxt[1] not in _LEAN_COMMAND_OR_MOD_KEYWORDS)
                ):
                    end_parts, next_i = _read_dotted_name(toks, i + 1)
                    remaining = list(end_parts or [])
                    while remaining and stack:
                        skind, sparts = stack[-1]
                        if sparts == remaining[-len(sparts) :]:
                            stack.pop()
                            remaining = remaining[: -len(sparts)]
                        elif len(sparts) > len(remaining) and sparts[-len(remaining) :] == remaining:
                            stack[-1] = (skind, sparts[: -len(remaining)])
                            remaining = []
                        else:
                            break
                    i = next_i if end_parts else i + 1
                else:
                    if stack:
                        stack.pop()
                    i += 1
                pending_mods = []
                continue
            if val in _NON_THEOREM_DECL_KEYWORDS:
                parts, next_i = _read_dotted_name(toks, i + 1)
                is_priv = "private" in pending_mods
                pending_mods = []
                if parts and not is_priv:
                    if parts[0] == "_root_":
                        if len(parts) >= 2:
                            decls.append(".".join(parts[1:]))
                    else:
                        ns_parts = [pt for skind, sparts in stack if skind == "ns" for pt in sparts]
                        decls.append(".".join(ns_parts + parts))
                i = next_i if parts else i + 1
                continue

        pending_mods = []
        i += 1

    return decls


def partition_cascade_audit_decls() -> dict[str, tuple[list[str], list[str]]]:
    """Partition ``lean/src/Cascade/Audit.lean`` across ``CASCADE_AUDIT_SUBTARGETS``.

    Maps every audited declaration in ``Cascade/Audit.lean`` to the domain
    directory under ``lean/src/Cascade/<Domain>/`` that defines it
    (``Cascade.Kernels``, ``Cascade.Transforms``, ``Cascade.Bridges``,
    ``Cascade.Certificates``, ``Cascade.Metrics``, and ``Cascade.Other`` for
    explicitly registered secondary directories ``Shells`` and ``Specs`` plus
    root ``Cascade`` modules). Fails closed on any unrecognized subdirectory
    under ``lean/src/Cascade/`` and enforces strict disjointness and complete
    coverage (zero overlap, zero omission).
    """
    audit_path = ROOT / "lean" / "src" / "Cascade" / "Audit.lean"
    if not audit_path.is_file():
        raise RuntimeError(f"Missing audit file for Cascade: {audit_path}")
    raw_decls = _parse_print_axioms_from_tokens(_SCAN_TOKENS.read_lean_source(audit_path))
    if not raw_decls:
        raise RuntimeError(f"No `#print axioms` declarations found in {audit_path}")
    ordered_decls = list(dict.fromkeys(raw_decls))
    audited_set = set(ordered_decls)

    src_root = LEAN_DIR / "src"
    local_mods = _collect_local_lean_modules(src_root)

    decl_owner: dict[str, tuple[str, str]] = {}
    for mod, (path, _) in sorted(local_mods.items()):
        if mod == "Cascade.Audit":
            continue
        if mod == "Cascade":
            bucket = "Cascade.Other"
        elif mod.startswith("Cascade."):
            parts = mod.split(".")
            if len(parts) == 2:
                bucket = "Cascade.Other"
            else:
                subdir = parts[1]
                if subdir in CASCADE_AUDIT_NAMED_DOMAINS:
                    bucket = f"Cascade.{subdir}"
                elif subdir in CASCADE_AUDIT_OTHER_DOMAINS:
                    bucket = "Cascade.Other"
                else:
                    raise RuntimeError(
                        f"Unrecognized Cascade domain subdirectory {subdir!r} in module {mod!r}; "
                        f"expected one of {sorted((*CASCADE_AUDIT_NAMED_DOMAINS, *CASCADE_AUDIT_OTHER_DOMAINS))}"
                    )
        else:
            continue
        src = _SCAN_TOKENS.read_lean_source(path)
        pub_thms = parse_public_lean_theorems(src, source_label=mod)
        pub_others = _parse_public_non_theorem_decls(src, source_label=mod)
        for fqn in (*pub_thms, *pub_others):
            if fqn not in audited_set:
                continue
            prev = decl_owner.get(fqn)
            if prev is not None and prev[0] != bucket:
                raise RuntimeError(
                    f"Cascade audit partition ambiguity: {fqn!r} declared in both "
                    f"{prev[1]} ({prev[0]}) and {mod} ({bucket})"
                )
            decl_owner.setdefault(fqn, (bucket, mod))

    bucket_decls: dict[str, list[str]] = {sub: [] for sub in CASCADE_AUDIT_SUBTARGETS}
    bucket_mods: dict[str, set[str]] = {sub: set() for sub in CASCADE_AUDIT_SUBTARGETS}
    fallback_other_root = False

    for decl in ordered_decls:
        owner = decl_owner.get(decl)
        if owner is None:
            bucket_decls["Cascade.Other"].append(decl)
            fallback_other_root = True
        else:
            bucket, mod = owner
            bucket_decls[bucket].append(decl)
            bucket_mods[bucket].add(mod)

    # Verify exact partition invariant (zero overlap, zero omission).
    seen: set[str] = set()
    for sub in CASCADE_AUDIT_SUBTARGETS:
        sub_set = set(bucket_decls[sub])
        overlap = sorted(seen & sub_set)
        if overlap:
            raise RuntimeError(f"Cascade audit partition overlap in {sub}: {overlap[:20]}")
        seen.update(sub_set)
    if seen != audited_set:
        missing = sorted(audited_set - seen)
        extra = sorted(seen - audited_set)
        raise RuntimeError(
            f"Cascade audit partition mismatch (missing={missing[:10]}, extra={extra[:10]})"
        )

    result: dict[str, tuple[list[str], list[str]]] = {}
    for sub in CASCADE_AUDIT_SUBTARGETS:
        mods = ["Cascade"] if (sub == "Cascade.Other" and fallback_other_root) else sorted(bucket_mods[sub])
        result[sub] = (mods, bucket_decls[sub])
    return result


def load_audit_target_decls(target_name: str) -> tuple[list[str], list[str]]:
    """Return ``(lake_modules, declaration_names)`` for an audit replay target."""
    if target_name in CASCADE_AUDIT_SUBTARGETS:
        return partition_cascade_audit_decls()[target_name]
    if target_name not in AUDIT_REPLAY_TARGETS:
        raise RuntimeError(
            f"Unknown audit target {target_name!r}; expected one of {list(ALL_AUDIT_REPLAY_TARGETS)}"
        )
    modules, audit_rel_paths = AUDIT_REPLAY_TARGETS[target_name]
    decls: list[str] = []
    for rel_path in audit_rel_paths:
        audit_path = ROOT / rel_path
        if not audit_path.is_file():
            raise RuntimeError(f"Missing audit file for {target_name}: {audit_path}")
        found = _parse_print_axioms_from_tokens(_SCAN_TOKENS.read_lean_source(audit_path))
        if not found:
            raise RuntimeError(f"No `#print axioms` declarations found in {audit_path}")
        decls.extend(found)
    return list(modules), list(dict.fromkeys(decls))


def run_audit_replay(
    target_name: str,
    *,
    timeout: int,
    paranoid: bool = False,
    skip_build: bool = False,
) -> tuple[bool, str]:
    """Export all audited declarations for ``target_name`` and replay via `lake check --from-export`."""
    modules, decls = load_audit_target_decls(target_name)
    if not decls:
        return True, f"accepted 0 audited decls (empty sub-target {target_name})"
    if not skip_build:
        t_build = time.monotonic()
        print(f"Building {target_name} ({', '.join(modules)}) for audit replay...")
        build_proc = run(["lake", "build", *modules], cwd=LEAN_DIR, timeout=timeout, capture=False)
        if build_proc.returncode != 0:
            return False, f"lake build {' '.join(modules)} failed (rc={build_proc.returncode})"
        print(f"Built {target_name} in {time.monotonic() - t_build:.1f}s")

    targets = list(dict.fromkeys(QUOT_BUILTINS + PRIMITIVE_TARGETS + decls))
    with tempfile.TemporaryDirectory(prefix=f"pudding-audit-replay-{target_name}-") as tmpdir:
        export_path = pathlib.Path(tmpdir) / f"{target_name}.ndjson"
        t_exp = time.monotonic()
        with export_path.open("w", encoding="utf-8") as fh:
            exp_proc = subprocess.run(
                ["lake", "env", "leanexport", *modules, "--", *targets],
                cwd=str(LEAN_DIR),
                stdout=fh,
                stderr=subprocess.PIPE,
                text=True,
                timeout=timeout,
            )
        if exp_proc.returncode != 0 or export_path.stat().st_size == 0:
            return (
                False,
                f"leanexport failed for {target_name} (rc={exp_proc.returncode}): {exp_proc.stderr.strip()[:500]}",
            )
        print(
            f"Exported {len(decls)} audited declaration(s) for {target_name} "
            f"({export_path.stat().st_size} bytes, {time.monotonic() - t_exp:.1f}s)"
        )

        cmd = ["lake", "check", f"--from-export={export_path}"]
        if paranoid:
            cmd.append("--paranoid")
        cmd.append("--json")
        t_chk = time.monotonic()
        proc = run(cmd, cwd=LEAN_DIR, timeout=timeout)
        stdout = proc.stdout.strip()
        if not stdout:
            return False, f"lake check rc={proc.returncode}, empty stdout, stderr={proc.stderr.strip()[:500]}"
        try:
            report = json.loads(stdout)
        except json.JSONDecodeError as exc:
            return False, f"lake check rc={proc.returncode}, invalid JSON ({exc}): {stdout[:300]}"

        inner = report.get("report", {})
        kernels_ok, passed_kernels, kernel_problems = _check_kernel_reports(
            inner.get("kernel_reports", {}), paranoid=paranoid
        )
        ok = (
            proc.returncode == 0
            and report.get("judgement") == "accepted"
            and report.get("sandboxed") is True
            and inner.get("check_axioms", {}).get("judgement") == "success"
            and kernels_ok
        )
        elapsed = time.monotonic() - t_chk
        if ok:
            k_desc = ", ".join(passed_kernels)
            return (
                True,
                f"accepted {len(decls)} audited decls in {elapsed:.1f}s "
                f"(sandboxed, axioms-clean, kernels=[{k_desc}])",
            )
        reason = format_failure_reason(report)
        if kernel_problems and "kernel[" not in reason:
            reason = f"{reason}; {'; '.join(kernel_problems)}"
        return False, reason


CORE_COMPARATOR_PATHS = frozenset(
    {
        "lean/lean-toolchain",
        "lean/lake-manifest.json",
        "lean/lakefile.toml",
        "lean/lakefile.lean",
        "comparator/verify.py",
        "comparator/scan_tokens.py",
        "comparator/baseline.json",
        "comparator/ledger/migration_ledger.json",
        ".github/workflows/verify.yml",
        ".github/workflows/paranoid.yml",
    }
)


def _spec_affected_files(
    name: str, spec: dict[str, Any], local_mods: dict[str, tuple[str, list[str]]]
) -> set[str]:
    """Return all repo-relative files in a spec's transitive Lean import closure."""
    stem = pathlib.Path(name).stem
    files = {
        f"comparator/{name}",
        f"lean/challenges/ComparatorChallenges/{stem}.lean",
    }
    visited: set[str] = set()
    stack: list[str] = [spec["solution_module"]]
    chal_file = CHALLENGES_DIR / f"{stem}.lean"
    if chal_file.is_file():
        for imp in parse_lean_imports(_SCAN_TOKENS.read_lean_source(chal_file), strict=True):
            if imp in local_mods:
                stack.append(imp)
    while stack:
        mod = stack.pop()
        if mod in visited or mod not in local_mods:
            continue
        visited.add(mod)
        rel_path, imps = local_mods[mod]
        files.add(rel_path)
        for imp in imps:
            if imp in local_mods and imp not in visited:
                stack.append(imp)
    return files


def detect_changed_specs(
    specs: dict[str, dict[str, Any]],
    base_sha: str,
) -> list[str]:
    """Return spec names whose transitive closure changed relative to ``base_sha``.

    Fails open (returns all specs) if ``git diff`` cannot be resolved or if any
    core Lean/comparator/workflow configuration file changed.
    """
    proc = run(["git", "-C", str(ROOT), "diff", "--name-only", f"{base_sha}...HEAD"])
    if proc.returncode != 0:
        return sorted(specs)
    changed = {line.strip() for line in proc.stdout.splitlines() if line.strip()}
    if not changed:
        return []
    if changed & CORE_COMPARATOR_PATHS:
        return sorted(specs)

    lean_src = LEAN_DIR / "src"
    local_mods: dict[str, tuple[str, list[str]]] = {}
    for p in lean_src.rglob("*.lean"):
        mod = ".".join(p.relative_to(lean_src).with_suffix("").parts)
        imps = parse_lean_imports(_SCAN_TOKENS.read_lean_source(p), strict=True)
        local_mods[mod] = (p.relative_to(ROOT).as_posix(), imps)

    affected: list[str] = []
    for name, spec in sorted(specs.items()):
        closure = _spec_affected_files(name, spec, local_mods)
        if changed & closure:
            affected.append(name)
    return affected


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=pathlib.Path,
        default=None,
        help="Repository root to verify (defaults to $PUDDING_REPO_ROOT or parent of comparator/)",
    )
    parser.add_argument(
        "--base-ref",
        default=None,
        help="Git ref/commit SHA for the immutable challenge export (default: baseline.json challenge_ref)",
    )
    parser.add_argument(
        "--forbid-local-pins",
        action="store_true",
        help="Reject any 'local' challenge_ref entries in comparator/baseline.json",
    )
    parser.add_argument(
        "--forbid-active-migration",
        action="store_true",
        help="Fail closed if comparator/ledger/migration_ledger.json contains any active migration entries",
    )
    parser.add_argument(
        "--paranoid",
        action="store_true",
        help="Enable Lean 4.37 independent multi-kernel replay (leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron)",
    )
    parser.add_argument(
        "--replay-audits",
        action="store_true",
        help="Export and replay audited declarations from Foundations, Sbi, NumenomicsPPL, Cascade, and NumenomicsPlan via `lake check --from-export`",
    )
    parser.add_argument(
        "--audit-target",
        action="append",
        choices=list(ALL_AUDIT_REPLAY_TARGETS),
        default=None,
        help="Restrict --replay-audits to the named library or Cascade.<Domain> sub-target (repeatable; default: all top-level libraries)",
    )
    parser.add_argument(
        "--skip-build",
        action="store_true",
        help="Skip `lake build` before exporting in --replay-audits (requires pre-built .olean files)",
    )
    parser.add_argument(
        "--check-manifest-only",
        action="store_true",
        help="Validate baseline.json, comparator/*.json, and Audit.lean without running Lean",
    )
    parser.add_argument(
        "--print-base-export-key",
        action="store_true",
        help="Print a content-addressed SHA-256 cache key for commit-pinned base challenge exports and exit",
    )
    parser.add_argument(
        "--changed-only",
        action="store_true",
        help="Restrict selected specs to those whose transitive Lean import closure changed vs --base-ref (fails open to all specs on core config edits)",
    )
    parser.add_argument(
        "--print-changed-specs",
        action="store_true",
        help="Print the comma-separated list of specs affected vs --base-ref (empty if none) and exit",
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
    if args.audit_target and not args.replay_audits:
        parser.error("--audit-target requires --replay-audits")
    if args.skip_build and not args.replay_audits:
        parser.error("--skip-build requires --replay-audits")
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
    paranoid: bool = False,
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
        ok, msg = run_comparator(name, exports[name], timeout=timeout, paranoid=paranoid)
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
    if args.repo_root is not None:
        configure_paths(args.repo_root)

    if args.forbid_active_migration:
        validate_migration_ledger(
            load_migration_ledger(),
            base_sha=None,
            explicit_base_ref=False,
            forbid_active_migration=True,
        )

    if args.replay_audits:
        targets = args.audit_target or sorted(AUDIT_REPLAY_TARGETS)
        failures = 0
        for target_name in targets:
            t0 = time.monotonic()
            ok, msg = run_audit_replay(
                target_name,
                timeout=args.timeout,
                paranoid=args.paranoid,
                skip_build=args.skip_build,
            )
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] audit-replay:{target_name} ({time.monotonic() - t0:.1f}s): {msg}")
            if not ok:
                failures += 1
        if failures:
            print(
                f"\nFAILED: {failures}/{len(targets)} audit replay target(s) rejected",
                file=sys.stderr,
            )
            return 1
        print(f"\nPASSED: all {len(targets)} audit replay target(s) accepted")
        return 0

    specs = load_local_specs()
    audited = load_audited_theorems_by_library()
    trusted_baseline, local_baseline, base_sha = load_trusted_baseline(args.base_ref)
    migration_ledger = validate_migration_ledger(
        load_migration_ledger(),
        base_sha=base_sha,
        explicit_base_ref=(args.base_ref is not None),
        forbid_active_migration=args.forbid_active_migration,
    )
    validate_specs(
        specs,
        trusted_baseline,
        local_baseline,
        base_sha,
        audited,
        explicit_base_ref=(args.base_ref is not None),
        forbid_local_pins=args.forbid_local_pins,
        migration_ledger=migration_ledger,
        forbid_active_migration=args.forbid_active_migration,
    )
    audit_counts = validate_audit_completeness()
    if args.base_ref is not None:
        validate_audit_shrinkage(base_sha, migration_ledger=migration_ledger)

    challenge_overrides = (
        resolve_module_move_overrides(migration_ledger, trusted_baseline, base_sha)
        if args.base_ref is not None and migration_ledger.get("module_moves")
        else {}
    )

    if args.print_base_export_key:
        print(
            compute_base_export_key(
                specs,
                trusted_baseline,
                local_baseline,
                base_sha,
                explicit_base_ref=(args.base_ref is not None),
                challenge_overrides=challenge_overrides,
            )
        )
        return 0

    total_theorems = sum(len(s["theorem_names"]) for s in specs.values())
    total_audited = sum(audit_counts.values())
    print(
        f"OK: validated {len(specs)} comparator specs ({total_theorems} theorems), "
        f"{total_audited} audited declarations across {len(audit_counts)} *Audit.lean file(s) "
        f"against pinned base {base_sha[:12]}"
    )
    if args.print_changed_specs:
        affected = detect_changed_specs(specs, base_sha) if args.base_ref else sorted(specs)
        print("CHANGED_SPECS=" + ",".join(affected))
        return 0
    if args.check_manifest_only:
        return 0

    if args.spec:
        wanted = {s if s.endswith(".json") else f"{s}.json" for s in args.spec}
        unknown = sorted(wanted - set(specs))
        if unknown:
            print(f"ERROR: unknown spec(s): {unknown}", file=sys.stderr)
            return 2
        selected = [(name, specs[name]) for name in sorted(wanted)]
    elif args.changed_only and args.base_ref:
        affected_names = detect_changed_specs(specs, base_sha)
        selected = [(name, specs[name]) for name in affected_names]
        print(
            f"PR change filter vs {base_sha[:12]}: {len(selected)}/{len(specs)} spec(s) affected"
        )
        if not selected:
            print("PASSED: no comparator specs affected by this PR")
            return 0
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
                paranoid=args.paranoid,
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
                    move_by_new_spec=challenge_overrides,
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
                    move_by_new_spec=challenge_overrides,
                )
                spec_refs[name] = ref
                if ref == "local":
                    exports[name] = None
                else:
                    if cache_dir is not None:
                        cache_path = cache_dir / f"{pathlib.Path(name).stem}-{_challenge_cache_key(ref, name, spec, override=challenge_overrides.get(name))}.ndjson"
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
                    challenge_overrides=challenge_overrides,
                )
                for name, out_path in group_exports.items():
                    if cache_dir is not None:
                        cache_path = cache_dir / f"{pathlib.Path(name).stem}-{_challenge_cache_key(ref, name, specs[name], override=challenge_overrides.get(name))}.ndjson"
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
            paranoid=args.paranoid,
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
