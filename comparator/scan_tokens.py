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
    "native",
    "bv_decide",
    "unsafe",
    "opaque",
    "partial",
    "implemented_by",
    "extern",
    "maxHeartbeats",
    "ofReduceBool",
    "trustCompiler",
    "skipKernelTC",
    "proofAsSorry",
    "byAsSorry",
    "terminalTacticsAsSorry",
    "sorryAsAxiom",
    "guard_msgs",
    "Lean",
    "IO",
    "run_cmd",
    "run_meta",
    "run_elab",
    "run_tac",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "notation3",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "binder_predicate",
    "initialize",
    "builtin_initialize",
    "by_elab",
    "grind_propagator",
    "NormNumExt",
    "PositivityExt",
    "BaseIO",
    "EIO",
    "timeit",
    "allocprof",
    "modifyEnv",
    "interpolatedStr",
    "dbg_trace",
)

CHALLENGE_FORBIDDEN_TOKENS: tuple[str, ...] = tuple(
    tok for tok in FORBIDDEN_TOKENS if tok != "sorry"
)

# Forbidden attribute names inside balanced `@[...]` or `attribute [...]` lists.
_FORBIDDEN_ATTR_NAMES: frozenset[str] = frozenset(
    {"init", "builtin_init", "norm_num", "positivity"}
)

# Extra structural patterns banned outright (instead of trying to lex every
# Lean interpolated-string / logging / trace / metaprogramming construct):
# - `#eval`, `#guard_msgs`, `#guard`, `#check_failure`, `#exit`
# - `+native` (e.g., `decide +native`)
# - `<ident>!"..."` / `<ident>! "..."` (interpolated-string / bang-string macros like `s!`, `m!`, `f!`, `println!`, `panic!`, `k!`)
# - `throwError*`, `throwNamed*`, `log{Info,Warning,Error,Named}*`
# - `trace[...]`
# - `dbgTrace*`
# - `addDecl*` (`addDecl`, `addDeclCore`, ...)
# - `*_elab` (`command_elab`, `term_elab`, `tactic_elab`, `by_elab`, ...)
# - `*simproc*` (`simproc`, `dsimproc`, `simproc_decl`, `dsimproc_decl`, `cbv_simproc_decl`, ...)
# - `debug.*`, `warn.*`, `linter.sorry` options
# Note: `@[...]` and `attribute [...]` lists are scanned by the balanced-bracket
# parser `_scan_attribute_lists` (handling strings, nested `[...]`, comments, and
# `«...»` guillemets, and failing closed on unterminated attribute lists).
_ATTR_RAW_SIMPLE_PATTERN = (
    r"(?:@|\battribute\b)\s*\[[^\]]*"
    r"(?:(?<!\w)|«)(?:(?:builtin_)?init|norm_num|positivity)(?!\w)"
)

_EXTRA_FORBIDDEN_PATTERNS: tuple[str, ...] = (
    r"#eval\b",
    r"#guard_msgs\b",
    r"#guard\b",
    r"#check_failure\b",
    r"#exit\b",
    r"\+native\b",
    r"\b\w+!\s*\"",
    r"\bthrowError\w*\b",
    r"\b(?:throw|log)Named\w+\b",
    r"\blog(?:Info|Warning|Error)\w*\b",
    r"\btrace\s*\[",
    r"\bdbgTrace\w*\b",
    r"\baddDecl\w*\b",
    r"\b\w+_elab\b",
    r"\b\w*simproc\w*\b",
    r"\bdebug\s*\.",
    r"\bwarn\s*\.",
    r"\blinter\s*\.\s*(?:«)?sorry\b",
)


def _compile_forbidden_re(tokens: tuple[str, ...]) -> re.Pattern[str]:
    parts = list(_EXTRA_FORBIDDEN_PATTERNS) + [r"\b(?:" + "|".join(tokens) + r")\b"]
    return re.compile("|".join(parts), re.S)


FORBIDDEN_RE = _compile_forbidden_re(FORBIDDEN_TOKENS)
CHALLENGE_FORBIDDEN_RE = _compile_forbidden_re(CHALLENGE_FORBIDDEN_TOKENS)

# Unconditional raw-text ban (scanned BEFORE comment/string stripping) for
# high-risk build-time code execution, error-swallowing, compiler/FFI escape,
# kernel-bypass, and sorry-injection constructs that have zero legitimate
# occurrences anywhere in repo sources, strings, or comments.
RAW_FORBIDDEN_RE = re.compile(
    r"#eval\b"
    r"|#guard_msgs\b"
    r"|#guard\b"
    r"|#check_failure\b"
    r"|#exit\b"
    r"|\bguard_msgs\b"
    r"|\bbinder_predicate\b"
    r"|\bnotation3\b"
    r"|\bimplemented_by\b"
    r"|\bextern\b"
    r"|\+native\b"
    r"|\btrustCompiler\b"
    r"|\brun_(?:cmd|meta|elab|tac)\b"
    r"|\bbuiltin_initialize\b"
    r"|\b\w*simproc\w*\b"
    r"|" + _ATTR_RAW_SIMPLE_PATTERN + r""
    r"|\bgrind_propagator\b"
    r"|\bNormNumExt\b"
    r"|\bPositivityExt\b"
    r"|\bIO\b"
    r"|\bBaseIO\b"
    r"|\bEIO\b"
    r"|\btimeit\b"
    r"|\ballocprof\b"
    r"|\bdbgTrace\w*\b"
    r"|\baddDecl\w*\b"
    r"|\bmodifyEnv\b"
    r"|\bunsafe\b"
    r"|skipKernelTC"
    r"|proofAsSorry"
    r"|byAsSorry"
    r"|terminalTacticsAsSorry"
    r"|sorryAsAxiom"
    r"|\bdebug\."
    r"|\bwarn\s*\.",
    re.S,
)

# Lean build diagnostics indicating `sorry` or `sorryAx` usage (covers both
# backtick-quoted ``uses `sorry` `` in Lean >=4.37 and single-quoted `uses 'sorry'`).
BUILD_SORRY_RE = re.compile(r"uses ['`]sorry['`]|\bsorryAx\b")

AXIOM_OUTPUT_RE = re.compile(
    r"^'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.M | re.S,
)

_HEX_DIGITS: frozenset[str] = frozenset("0123456789abcdefABCDEF")
_CHAR_SIMPLE_ESCAPES: frozenset[str] = frozenset("\\\"'rnt")
_SAFE_LITERAL_PREV: frozenset[str] = frozenset("([{,;")
_SAFE_COMMENT_PREV: frozenset[str] = frozenset("()[]{},;\"'")


def _is_lean_letter_like(ch: str) -> bool:
    """Match Lean 4 `Init.Meta.Defs.isLetterLike` exactly."""
    cp = ord(ch)
    return (
        (0x03B1 <= cp <= 0x03C9 and cp != 0x03BB)  # Lower Greek except λ
        or (0x0391 <= cp <= 0x03A9 and cp != 0x03A0 and cp != 0x03A3)  # Upper Greek except Π, Σ
        or (0x03CA <= cp <= 0x03FB)  # Coptic letters
        or (0x1F00 <= cp <= 0x1FFE)  # Polytonic Greek Extended
        or (0x2100 <= cp <= 0x214F)  # Letterlike symbols
        or (0x1D49C <= cp <= 0x1D59F)  # Script, Double-struck, Fraktur
        or (0x00C0 <= cp <= 0x00FF and cp != 0x00D7 and cp != 0x00F7)  # Latin-1 except ×, ÷
        or (0x0100 <= cp <= 0x017F)  # Latin Extended-A
    )


def _is_lean_subscript_alnum(ch: str) -> bool:
    """Match Lean 4 `Init.Meta.Defs.isSubScriptAlnum` exactly."""
    cp = ord(ch)
    return (
        (0x2080 <= cp <= 0x2089)  # Subscript digits ₀..₉
        or (0x2090 <= cp <= 0x209C)  # Subscript letters
        or (0x1D62 <= cp <= 0x1D6A)  # Greek/Latin subscripts
        or cp == 0x2C7C  # Subscript j
    )


def _is_ascii_alpha(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z")


def _is_ascii_alnum(ch: str) -> bool:
    return _is_ascii_alpha(ch) or ("0" <= ch <= "9")


def _is_lean_id_first(ch: str) -> bool:
    """Match Lean 4 `Init.Meta.Defs.isIdFirst` (rejecting superscripts like `²`, digits, `λ`, etc.)."""
    return _is_ascii_alpha(ch) or ch == "_" or _is_lean_letter_like(ch)


def _is_lean_id_rest(ch: str) -> bool:
    """Match Lean 4 `Init.Meta.Defs.isIdRest`."""
    return (
        _is_ascii_alnum(ch)
        or ch in "_'!?"
        or _is_lean_letter_like(ch)
        or _is_lean_subscript_alnum(ch)
    )


def read_lean_source(path: pathlib.Path) -> str:
    """Read a Lean source file without Python universal-newline translation of lone CR (`\\r`)."""
    return path.read_bytes().decode("utf-8")


class LeanLexError(ValueError):
    """Raised when Lean source contains an unterminated or lexically ambiguous construct."""

    def __init__(self, message: str, *, partial_clean: str = "") -> None:
        super().__init__(message)
        self.partial_clean = partial_clean


def _match_lean_char_literal(text: str, i: int) -> int | None:
    """Return end index (exclusive) if ``text[i:]`` starts with a valid Lean 4 char literal.

    Matches `Lean.Parser.charLitFnAux` (including literal newline characters inside `'...'`).
    """
    n = len(text)
    if i + 2 >= n or text[i] != "'":
        return None
    c1 = text[i + 1]
    if c1 == "\\":
        if i + 3 >= n:
            return None
        esc = text[i + 2]
        if esc in _CHAR_SIMPLE_ESCAPES and text[i + 3] == "'":
            return i + 4
        if (
            esc == "x"
            and i + 5 < n
            and text[i + 3] in _HEX_DIGITS
            and text[i + 4] in _HEX_DIGITS
            and text[i + 5] == "'"
        ):
            return i + 6
        if (
            esc == "u"
            and i + 7 < n
            and all(ch in _HEX_DIGITS for ch in text[i + 3 : i + 7])
            and text[i + 7] == "'"
        ):
            return i + 8
        return None
    if c1 != "'" and text[i + 2] == "'":
        return i + 3
    return None


def strip_lean_comments(text: str) -> str:
    """Strip Lean line and nested block comments strictly following Lean 4.37.0 rules.

    Matches `Lean/Parser/Basic.lean` rules for:
    - rejecting isolated carriage returns (`\\r` not followed by `\\n`) and normalizing CRLF,
    - block comments and doc comments (`/-`, `/--`, `/-!` consume the opener plus one
      character before entering `finishCommentBlock`, so `/-/-` has depth 1 and `/--/` does
      not close itself),
    - character literals (including literal newline characters inside `'...'`),
    - Lean identifier character classes (`isIdFirst` / `isIdRest`, excluding superscripts like
      `²`, standalone digits, and `λ`),
    - multiline guillemet identifiers (`«...»`), and raw strings (`r#*"..."#*`).

    Fails closed by raising ``LeanLexError`` on isolated `\\r`, unterminated comments/literals,
    and quote/raw-string/comment openers immediately adjacent to non-delimiter characters.
    """
    cr_idx = text.find("\r")
    while cr_idx != -1:
        if cr_idx + 1 >= len(text) or text[cr_idx + 1] != "\n":
            raise LeanLexError("isolated carriage return (CR) is forbidden")
        cr_idx = text.find("\r", cr_idx + 2)
    if "\r\n" in text:
        text = text.replace("\r\n", "\n")

    out: list[str] = []
    i, n, depth = 0, len(text), 0

    while i < n:
        if depth > 0:
            # Matches `finishCommentBlock`: inside an active block comment, nested
            # `/-` increments depth by 1 (advancing 2 chars) and `-/` decrements by 1.
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
            continue

        ch = text[i]

        if ch == "«":
            # Lean 4 French-quoted (guillemet) identifier: may span newlines;
            # characters inside `«...»` (such as `/-`, `--`, `"`) do not open
            # comments or strings, while content remains visible to scanning.
            out.append(" ")
            i += 1
            while i < n and text[i] != "»":
                out.append(text[i])
                i += 1
            if i >= n:
                raise LeanLexError(
                    "unterminated guillemet identifier",
                    partial_clean="".join(out),
                )
            out.append(" ")
            i += 1
            continue

        if ch == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                prev = text[i - 1] if i > 0 else " "
                if i == 0 or prev.isspace() or prev in _SAFE_LITERAL_PREV:
                    hashes = j - (i + 1)
                    end_delim = '"' + ("#" * hashes)
                    pos = text.find(end_delim, j + 1)
                    if pos == -1:
                        raise LeanLexError(
                            "unterminated raw string literal",
                            partial_clean="".join(out),
                        )
                    out.append('""')
                    i = pos + len(end_delim)
                    continue
                raise LeanLexError(
                    f"ambiguous raw string opener after {prev!r}",
                    partial_clean="".join(out),
                )

        if ch == "'":
            prev = text[i - 1] if i > 0 else " "
            char_end = _match_lean_char_literal(text, i)
            if i == 0 or prev.isspace() or prev in _SAFE_LITERAL_PREV:
                if char_end is not None:
                    out.append(" ")
                    i = char_end
                    continue
                out.append(ch)
                i += 1
                continue
            if char_end is not None or (i + 1 < n and text[i + 1] in ('"', "\\")):
                raise LeanLexError(
                    f"ambiguous quote/char literal after {prev!r}",
                    partial_clean="".join(out),
                )
            out.append(ch)
            i += 1
            continue

        if ch == '"':
            out.append('"')
            i += 1
            closed = False
            while i < n:
                if text[i] == "\\":
                    if i + 1 >= n:
                        break
                    out.append(" ")
                    i += 2
                elif text[i] == '"':
                    out.append('"')
                    i += 1
                    closed = True
                    break
                else:
                    out.append(text[i])
                    i += 1
            if not closed:
                raise LeanLexError(
                    "unterminated string literal",
                    partial_clean="".join(out),
                )
            continue

        if text[i : i + 2] == "--":
            prev = text[i - 1] if i > 0 else " "
            if i > 0 and not (prev.isspace() or prev in _SAFE_COMMENT_PREV):
                raise LeanLexError(
                    f"ambiguous line comment opener after {prev!r}",
                    partial_clean="".join(out),
                )
            out.append(" ")
            while i < n and text[i] != "\n":
                i += 1
            continue

        if text[i : i + 2] == "/-":
            prev = text[i - 1] if i > 0 else " "
            if i > 0 and not (prev.isspace() or prev in _SAFE_COMMENT_PREV):
                raise LeanLexError(
                    f"ambiguous block comment opener after {prev!r}",
                    partial_clean="".join(out),
                )
            if i + 2 >= n:
                raise LeanLexError(
                    "unterminated block comment",
                    partial_clean="".join(out),
                )
            # Matches `Lean.Parser.whitespace` (`Basic.lean:578-585`) and doc-comment
            # tokens (`/--`, `/-!`): always consumes `/-` plus the 1 following char
            # before entering `finishCommentBlock 1` (so `/-/-` has depth 1 and `/--/`
            # does not self-close).
            out.append(" ")
            depth = 1
            i += 3
            continue

        if _is_lean_id_first(ch):
            k = i + 1
            while k < n and _is_lean_id_rest(text[k]):
                k += 1
            out.append(text[i:k])
            i = k
            continue

        out.append(ch)
        i += 1

    if depth > 0:
        raise LeanLexError(
            "unterminated block comment",
            partial_clean="".join(out),
        )

    return "".join(out)


def _skip_lean_block_comment(text: str, i: int) -> int:
    """Advance past a Lean block/doc comment starting at ``text[i:i+2] == '/-'``."""
    n = len(text)
    if i + 2 >= n:
        raise LeanLexError("unterminated block comment")
    depth = 1
    i += 3
    while i < n and depth > 0:
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            i += 1
    if depth > 0:
        raise LeanLexError("unterminated block comment")
    return i


def _skip_lean_string(text: str, i: int) -> int:
    """Advance past a Lean string literal starting at ``text[i] == '"'``."""
    n = len(text)
    i += 1
    while i < n:
        if text[i] == "\\":
            if i + 1 >= n:
                break
            i += 2
        elif text[i] == '"':
            return i + 1
        else:
            i += 1
    raise LeanLexError("unterminated string literal")


def _try_skip_lean_raw_string(text: str, i: int) -> int | None:
    """If ``text[i:]`` starts a Lean raw string ``r#*"..."#*``, return end index."""
    n = len(text)
    if text[i] != "r":
        return None
    j = i + 1
    while j < n and text[j] == "#":
        j += 1
    if j >= n or text[j] != '"':
        return None
    hashes = j - (i + 1)
    end_delim = '"' + ("#" * hashes)
    pos = text.find(end_delim, j + 1)
    if pos == -1:
        raise LeanLexError("unterminated raw string literal")
    return pos + len(end_delim)


def _scan_attribute_lists(text: str) -> list[str]:
    """Scan balanced `@[...]` and `attribute [...]` lists for forbidden attributes.

    Properly ignores brackets inside string literals (`"..."`), raw strings
    (`r#*"..."#*`), char literals (`'...'`), guillemet identifiers (`«...»`),
    and Lean comments (`--`, `/- ... -/`), tracks nested `[...]` depth, and
    raises ``LeanLexError("unterminated attribute list")`` if unclosed.
    """
    if "\r\n" in text:
        text = text.replace("\r\n", "\n")

    hits: list[str] = []
    n = len(text)
    i = 0

    def _scan_balanced_bracket_body(start_bracket: int) -> int:
        idx = start_bracket + 1
        bdepth = 1
        while idx < n and bdepth > 0:
            ch = text[idx]
            if text[idx : idx + 2] == "/-":
                idx = _skip_lean_block_comment(text, idx)
                continue
            if text[idx : idx + 2] == "--":
                while idx < n and text[idx] != "\n":
                    idx += 1
                continue
            if ch == '"':
                idx = _skip_lean_string(text, idx)
                continue
            if ch == "r":
                raw_end = _try_skip_lean_raw_string(text, idx)
                if raw_end is not None:
                    idx = raw_end
                    continue
            if ch == "'":
                char_end = _match_lean_char_literal(text, idx)
                if char_end is not None:
                    idx = char_end
                    continue
            if ch == "«":
                close = text.find("»", idx + 1)
                if close == -1:
                    raise LeanLexError("unterminated guillemet identifier")
                inner = text[idx + 1 : close]
                if inner in _FORBIDDEN_ATTR_NAMES:
                    hits.append(f"<forbidden-attr:{inner}>")
                idx = close + 1
                continue
            if ch == "[":
                bdepth += 1
                idx += 1
                continue
            if ch == "]":
                bdepth -= 1
                idx += 1
                continue
            if _is_lean_id_first(ch):
                k = idx + 1
                while k < n and _is_lean_id_rest(text[k]):
                    k += 1
                ident = text[idx:k]
                if ident in _FORBIDDEN_ATTR_NAMES:
                    hits.append(f"<forbidden-attr:{ident}>")
                idx = k
                continue
            idx += 1
        if bdepth > 0:
            raise LeanLexError("unterminated attribute list")
        return idx

    def _skip_ws_and_comments(pos: int) -> int:
        while pos < n:
            if text[pos].isspace():
                pos += 1
            elif text[pos : pos + 2] == "--":
                while pos < n and text[pos] != "\n":
                    pos += 1
            elif text[pos : pos + 2] == "/-":
                pos = _skip_lean_block_comment(text, pos)
            else:
                break
        return pos

    while i < n:
        ch = text[i]
        if text[i : i + 2] == "/-":
            i = _skip_lean_block_comment(text, i)
            continue
        if text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "«":
            close = text.find("»", i + 1)
            if close == -1:
                raise LeanLexError("unterminated guillemet identifier")
            i = close + 1
            continue
        if ch == "r":
            raw_end = _try_skip_lean_raw_string(text, i)
            if raw_end is not None:
                i = raw_end
                continue
        if ch == "'":
            char_end = _match_lean_char_literal(text, i)
            if char_end is not None:
                i = char_end
                continue
        if ch == '"':
            i = _skip_lean_string(text, i)
            continue
        if ch == "@":
            j = _skip_ws_and_comments(i + 1)
            if j < n and text[j] == "[":
                i = _scan_balanced_bracket_body(j)
                continue
            i += 1
            continue
        if _is_lean_id_first(ch):
            k = i + 1
            while k < n and _is_lean_id_rest(text[k]):
                k += 1
            if text[i:k] == "attribute":
                j = _skip_ws_and_comments(k)
                if j < n and text[j] == "[":
                    i = _scan_balanced_bracket_body(j)
                    continue
            i = k
            continue
        i += 1

    return hits


def scan_text(text: str, *, allow_sorry: bool = False) -> list[str]:
    """Return all forbidden token hits in ``text``.

    Combines an unconditional raw-text scan for high-risk build-time / escape
    constructs (``RAW_FORBIDDEN_RE``, which cannot be hidden by any comment or
    string construct), a balanced-bracket attribute-list scan
    (``_scan_attribute_lists``), and a fail-closed comment-stripped token scan.
    """
    pattern = CHALLENGE_FORBIDDEN_RE if allow_sorry else FORBIDDEN_RE
    hits: list[str] = []
    seen: set[str] = set()

    def _add(hit: str) -> None:
        if hit not in seen:
            hits.append(hit)
            seen.add(hit)

    try:
        clean = strip_lean_comments(text)
    except LeanLexError as exc:
        for h in pattern.findall(exc.partial_clean):
            _add(h)
        _add(f"<lex-error:{exc}>")
    else:
        for h in pattern.findall(clean):
            _add(h)
        try:
            for attr_hit in _scan_attribute_lists(text):
                _add(attr_hit)
        except LeanLexError as exc:
            _add(f"<lex-error:{exc}>")

    for raw_hit in RAW_FORBIDDEN_RE.findall(text):
        _add(raw_hit)
    return hits


def check_build_output_for_sorry(output_text: str) -> list[str]:
    """Return all lines in Lean/Lake build output that report `sorry` or `sorryAx`."""
    return [line for line in output_text.splitlines() if BUILD_SORRY_RE.search(line)]


def scan_files(
    paths: Iterable[pathlib.Path], *, allow_sorry: bool = False
) -> list[tuple[pathlib.Path, list[str]]]:
    """Scan ``paths`` and return ``[(path, hits), ...]`` for files with hits."""
    bad: list[tuple[pathlib.Path, list[str]]] = []
    for path in paths:
        hits = scan_text(read_lean_source(path), allow_sorry=allow_sorry)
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
    targets: Sequence[str] = (),
) -> list[pathlib.Path]:
    resolved_dirs = list(dirs)
    resolved_files = list(files)
    for rel_target in targets:
        p = root / rel_target
        _assert_no_symlink_components(root, p)
        if p.is_symlink():
            raise RuntimeError(f"Symlink forbidden under scanned path: {p}")
        if p.is_dir():
            resolved_dirs.append(rel_target)
        elif p.is_file():
            resolved_files.append(rel_target)
        else:
            raise RuntimeError(f"Scan target does not exist: {p}")
    found: set[pathlib.Path] = set()
    for rel_dir in resolved_dirs:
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
    for rel_file in resolved_files:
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
        paths = _collect_scan_files(root, args.dir, args.glob, args.file, args.targets)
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
    audit_src = read_lean_source(audit_path)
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


def _cmd_check_build_log(args: argparse.Namespace) -> int:
    log_path = pathlib.Path(args.log_file)
    log_text = log_path.read_text(encoding="utf-8", errors="replace")
    bad_lines = check_build_output_for_sorry(log_text)
    if bad_lines:
        print(
            f"Build log {args.log_file} reported sorry / sorryAx usage:",
            file=sys.stderr,
        )
        for line in bad_lines[:20]:
            print(f"  {line}", file=sys.stderr)
        return 1
    print(f"OK ({args.log_file}): zero sorry / sorryAx diagnostics in build output")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    scan_p = sub.add_parser("scan", help="Scan Lean files for forbidden tokens")
    scan_p.add_argument(
        "targets",
        nargs="*",
        default=[],
        help="Optional positional directories or Lean files relative to --root",
    )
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

    log_p = sub.add_parser(
        "check-build-log",
        help="Fail non-zero if captured Lean/Lake build output reports `sorry` or `sorryAx`",
    )
    log_p.add_argument("log_file", help="Path to the captured `lake build` output log")
    log_p.set_defaults(func=_cmd_check_build_log)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
