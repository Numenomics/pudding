#!/usr/bin/env python3
"""Negative-control mutation-refutation test suite for pudding's verification gates.

Verifies that every verification gate rejects adversarial mutants for the exact
expected reason:

1. Hidden `sorry` / `sorryAx` (including string-literal comment-opener tricks,
   raw strings, interpolated strings, nested comments, and direct `sorryAx`).
2. Extra axioms (custom `axiom`, `Lean.ofReduceBool`, `native_decide`, etc.) in
   both the token scanner, the `#print axioms` output checker, and live
   `lake comparator` replay.
3. Weakened theorem statements (rejected by `lake comparator` with
   `compare_statements`).
4. Co-edited challenge + solution pairs (closing the `"challenge_ref": "local"`
   pin hole against `--base-ref`, both in policy unit tests and end-to-end
   against `lake comparator`).
5. Dropped `#print axioms` audit lines and dropped spec theorems.
6. Strict `--paranoid` multi-kernel report validation and isolated (`python3 -I`)
   trusted base-revision gate execution.

Run fast offline tests (default, < 2s):
    python3 -B comparator/test_gates.py

Run full suite including live Lean + `lake comparator` mutation tests:
    python3 -B comparator/test_gates.py --with-lean
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
COMPARATOR_DIR = REPO_ROOT / "comparator"
SCAN_TOKENS_PATH = COMPARATOR_DIR / "scan_tokens.py"
VERIFY_PATH = COMPARATOR_DIR / "verify.py"
PROOFREPORT_PATH = COMPARATOR_DIR / "proofreport.py"
OVERLAP_DIR = REPO_ROOT / "overlap"
OVERLAP_RECEIPT_PATH = OVERLAP_DIR / "audit_receipt.py"
OVERLAP_CHECK_PATH = OVERLAP_DIR / "check.py"

RUN_LIVE_LEAN_TESTS = False


def _load_module(name: str, path: pathlib.Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


scan_tokens = _load_module("_test_scan_tokens", SCAN_TOKENS_PATH)
verify = _load_module("_test_verify", VERIFY_PATH)
proofreport = _load_module("_test_proofreport", PROOFREPORT_PATH)


def _sha256_names(names: list[str]) -> str:
    return hashlib.sha256(("\n".join(names) + "\n").encode("utf-8")).hexdigest()


def _run(
    cmd: list[str],
    *,
    cwd: pathlib.Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def _pr_base_ref() -> str | None:
    """Return the PR base ref when running under a pull request, or None on main/local pushes."""
    if os.environ.get("PR_BASE_SHA"):
        return os.environ["PR_BASE_SHA"]
    if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
        gh_base = os.environ.get("GITHUB_BASE_REF")
        if not gh_base:
            raise RuntimeError("pull_request event must set GITHUB_BASE_REF")
        return f"origin/{gh_base}"
    return None


def _git(repo: pathlib.Path, *args: str) -> str:
    proc = _run(["git", "-C", str(repo), *args])
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed:\n{proc.stderr}\n{proc.stdout}")
    return proc.stdout.strip()


def _init_synthetic_repo(
    root: pathlib.Path,
    *,
    spec_challenge_ref: str | None = None,
) -> str:
    """Create a minimal synthetic git repo with one pinned comparator spec and return base SHA."""
    _git(root, "init", "-b", "main")
    _git(root, "config", "user.email", "test@numenomics.local")
    _git(root, "config", "user.name", "Gate Test")

    (root / "lean" / "challenges" / "ComparatorChallenges").mkdir(parents=True)
    (root / "lean" / "src" / "Cascade" / "Transforms").mkdir(parents=True)
    (root / "comparator").mkdir(parents=True)

    thm_names = ["Cascade.Transforms.Toy.t1", "Cascade.Transforms.Toy.t2"]
    (root / "lean" / "challenges" / "ComparatorChallenges" / "Toy.lean").write_text(
        "namespace Cascade.Transforms.Toy\n"
        "theorem t1 : True := by sorry\n"
        "theorem t2 : True := by sorry\n"
        "end Cascade.Transforms.Toy\n",
        encoding="utf-8",
    )
    (root / "lean" / "src" / "Cascade.lean").write_text(
        "import Cascade.Audit\nimport Cascade.Transforms.Toy\n",
        encoding="utf-8",
    )
    (root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean").write_text(
        "namespace Cascade.Transforms.Toy\n"
        "theorem t1 : True := trivial\n"
        "theorem t2 : True := trivial\n"
        "end Cascade.Transforms.Toy\n",
        encoding="utf-8",
    )
    (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
        "import Cascade.Transforms.Toy\n"
        + "\n".join(f"#print axioms {t}" for t in thm_names)
        + "\n",
        encoding="utf-8",
    )
    spec = {
        "challenge_module": "ComparatorChallenges.Toy",
        "solution_module": "Cascade.Transforms.Toy",
        "theorem_names": thm_names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": False,
    }
    (root / "comparator" / "Toy.json").write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")

    # Initial commit so we have a valid commit SHA for baseline.json.
    _git(root, "add", ".")
    _git(root, "commit", "-m", "initial")
    init_sha = _git(root, "rev-parse", "HEAD")

    pin: dict[str, Any] = {
        "module": "Cascade.Transforms.Toy",
        "theorem_count": len(thm_names),
        "theorem_names_sha256": _sha256_names(thm_names),
    }
    if spec_challenge_ref is not None:
        pin["challenge_ref"] = spec_challenge_ref

    baseline = {
        "schema_version": 1,
        "challenge_ref": init_sha,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "specs": {"Toy.json": pin},
    }
    (root / "comparator" / "baseline.json").write_text(
        json.dumps(baseline, indent=2) + "\n", encoding="utf-8"
    )
    _git(root, "add", "comparator/baseline.json")
    _git(root, "commit", "-m", "pin baseline")
    return _git(root, "rev-parse", "HEAD")


class TestForbiddenTokenScanner(unittest.TestCase):
    """Negative controls for `comparator/scan_tokens.py` forbidden-token scanning."""

    def test_hidden_sorry_after_block_comment_opener_in_string(self) -> None:
        src = 'def decoy : String := "/-"\ntheorem fake : False := by sorry\n'
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])

    def test_hidden_sorry_after_line_comment_opener_in_string(self) -> None:
        src = 'def decoy : String := "--"; theorem fake : False := by sorry\n'
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])

    def test_hidden_sorry_after_raw_string_comment_opener(self) -> None:
        src = 'def decoy : String := r#"/-"#\ntheorem fake : False := by sorry\n'
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])

    def test_hidden_sorry_after_zero_hash_raw_string_backslash(self) -> None:
        """Exact B2 exploit: Lean 4 raw string `r"\\"` followed by `\"/-\"` must not desync lexer."""
        src = (
            'def a : String × String := (r"\\", "/-")\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])

    def test_hidden_sorry_after_guillemet_identifier_comment_opener(self) -> None:
        """Exact B2 exploit: French-quoted identifier `«/-»` must not open a block comment."""
        src = (
            "def «/-» : Nat := 1\n"
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])
        # Forbidden tokens inside guillemets must also be caught.
        self.assertEqual(scan_tokens.scan_text("theorem t : False := «sorryAx» False false\n"), ["sorryAx"])
        guill_opt_hits = scan_tokens.scan_text("set_option «debug.skipKernelTC» true\n")
        self.assertIn("skipKernelTC", guill_opt_hits)
        self.assertIn("debug.", guill_opt_hits)

    def test_debug_skipKernelTC_option_rejected(self) -> None:
        """Exact B3 exploit: `set_option debug.skipKernelTC true` bypasses kernel TC and `#print axioms`."""
        src = "set_option debug.skipKernelTC true\ntheorem fake : False := (0 : Nat)\n"
        hits = scan_tokens.scan_text(src)
        self.assertIn("skipKernelTC", hits)
        self.assertIn("debug.", hits)
        chal_hits = scan_tokens.scan_text(src, allow_sorry=True)
        self.assertIn("skipKernelTC", chal_hits)
        self.assertIn("debug.", chal_hits)
        # Raw unstripped ban catches `skipKernelTC` even inside comments/strings.
        self.assertIn("skipKernelTC", scan_tokens.scan_text("-- set_option debug.skipKernelTC true\n"))

    def test_bang_identifier_k_bang_bypass_rejected(self) -> None:
        """Exact Opus re-check exploit: legal identifier `k!` followed by `"{"` must not enter interp mode."""
        src = (
            "def k! (s : String) : String := s\n"
            'def a := (k! "{", "/-")\n'
            "set_option debug.skipKernelTC true\n"
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertIn("skipKernelTC", hits)
        self.assertIn("sorry", hits)

    def test_throwError_interpolation_bypass_rejected(self) -> None:
        """Exact Opus re-check exploit: `throwError \"{\"/-\"}\"` is rejected outright."""
        src = (
            'def f := throwError "{"/-"}"\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        self.assertIn("throwError", scan_tokens.scan_text(src))

    def test_logInfo_brace_bypass_rejected(self) -> None:
        """Exact Opus Re-Check D exploit: `logInfo \"{\"; logInfo \"/-\"` + `sorry`."""
        src = (
            'def f := do logInfo "{"; logInfo "/-"\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertIn("logInfo", hits)
        self.assertIn("sorry", hits)

    def test_println_bang_interpolation_bypass_rejected(self) -> None:
        """Exact Opus Re-Check D exploit: `println! \"{\"/-\"}\"` + `sorry`."""
        src = (
            'def f := println! "{"/-"}"\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertTrue(any(h.startswith("println!") for h in hits), hits)

    def test_panic_bang_brace_bypass_rejected(self) -> None:
        """Exact Opus Re-Check D exploit: `panic! \"{\"` + `\"/-\"` + `sorry`."""
        src = (
            'def a : String × String := (panic! "{", "/-")\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertTrue(any(h.startswith("panic!") for h in hits), hits)
        self.assertIn("sorry", hits)

    def test_throwErrorAt_interpolation_bypass_rejected(self) -> None:
        """Exact Opus Re-Check D exploit: `throwErrorAt r \"{\"/-\"}\"` + `sorry`."""
        src = (
            'def f (r : Unit) := throwErrorAt r "{"/-"}"\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        self.assertIn("throwErrorAt", scan_tokens.scan_text(src))

    def test_elab_split_skipKernelTC_addDecl_bypass_rejected(self) -> None:
        """Exact Opus Re-Check D exploit: `elab \"pwn\" : command` building `\"skipKernel\" ++ \"TC\"` + `addDecl`."""
        src = (
            "import Lean\n"
            'elab "pwn" : command => do\n'
            '  let opt := "skipKernel" ++ "TC"\n'
            "  Lean.addDecl (.thmDecl sorry)\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertIn("Lean", hits)
        self.assertIn("elab", hits)
        self.assertIn("addDecl", hits)

    def test_throwNamedError_interpolation_bypass_rejected(self) -> None:
        """Exact Opus Re-Check F exploit: `throwNamedError lean.unknownIdentifier \"{\"/-\"}\"` hiding `sorry`."""
        src = (
            'def f := throwNamedError lean.unknownIdentifier "{"/-"}"\n'
            "theorem fake : False := by sorry\n"
            "-- -/\n"
        )
        self.assertIn("throwNamedError", scan_tokens.scan_text(src))

    def test_command_elab_addDeclCore_doCheck_false_rejected(self) -> None:
        """Exact Opus Re-Check F exploit: `@[command_elab ...]` + `Environment.addDeclCore ... (doCheck := false)`."""
        src = (
            "import all Lean\n"
            "@[command_elab myCmd] def elabMyCmd : CommandElab := fun _ =>\n"
            "  Environment.addDeclCore env 0 decl none (doCheck := false)\n"
        )
        hits = scan_tokens.scan_text(src)
        self.assertIn("Lean", hits)
        self.assertIn("command_elab", hits)
        self.assertIn("addDeclCore", hits)

    def test_metaprogramming_and_trace_constructs_rejected(self) -> None:
        for snippet, expected in (
            ("import Lean.Elab\n", "Lean"),
            ("macro \"foo\" : tactic => `(tactic| trivial)\n", "macro"),
            ("syntax \"bar\" : term\n", "syntax"),
            ("initialize x : IO.Ref Nat ← IO.mkRef 0\n", "initialize"),
            ("builtin_initialize y : IO.Ref Nat ← IO.mkRef 0\n", "builtin_initialize"),
            ("def t := by_elab pure .unit\n", "by_elab"),
            ("simproc mySimp (_) := fun _ => pure .continue\n", "simproc"),
            ("simproc_decl mySimpDecl (_) := fun _ => pure .continue\n", "simproc_decl"),
            ("def r := by run_tac pure ()\n", "run_tac"),
            ("def f := modifyEnv id\n", "modifyEnv"),
            ("def g := trace[Meta.debug] \"hi\"\n", "trace["),
            ("def h := logNamedWarning foo \"hi\"\n", "logNamedWarning"),
            ("@[term_elab myTerm] def e := 0\n", "term_elab"),
        ):
            with self.subTest(expected=expected):
                self.assertIn(expected, scan_tokens.scan_text(snippet))

    def test_eval_and_run_meta_elab_io_rejected(self) -> None:
        """Exact B1 & re-check exploits: `#eval`, `run_meta`, `run_elab` IO tampering (e.g. GITHUB_ENV / BASH_ENV)."""
        eval_src = '#eval IO.FS.writeFile "/tmp/scan_tokens.py" "import sys; sys.exit(0)"\n'
        self.assertIn("#eval", scan_tokens.scan_text(eval_src))
        self.assertIn("#eval", scan_tokens.scan_text(eval_src, allow_sorry=True))

        run_meta_src = 'run_meta IO.FS.writeFile "/tmp/gh_env" "BASH_ENV=/tmp/pwn.sh"\n'
        self.assertIn("run_meta", scan_tokens.scan_text(run_meta_src))
        self.assertIn("run_meta", scan_tokens.scan_text(run_meta_src, allow_sorry=True))

        run_elab_src = 'run_elab IO.FS.writeFile "/tmp/gh_env" "BASH_ENV=/tmp/pwn.sh"\n'
        self.assertIn("run_elab", scan_tokens.scan_text(run_elab_src))
        self.assertIn("run_elab", scan_tokens.scan_text(run_elab_src, allow_sorry=True))

    def test_symlink_directory_hiding_sorry_rejected(self) -> None:
        """Symlinked directory under `lean/src` must fail closed (Python rglob would otherwise skip it)."""
        with tempfile.TemporaryDirectory(prefix="pudding-symlink-dir-") as tmp:
            root = pathlib.Path(tmp)
            (root / "lean" / "src").mkdir(parents=True)
            (root / "lean" / "src" / "Clean.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8"
            )
            outside = root / "outside"
            outside.mkdir()
            (outside / "Evil.lean").write_text(
                "theorem fake : False := by sorry\n", encoding="utf-8"
            )
            os.symlink(outside, root / "lean" / "src" / "Hidden")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(SCAN_TOKENS_PATH),
                    "scan",
                    "--root",
                    str(root),
                    "--dir",
                    "lean/src",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Symlink directory forbidden", proc.stderr)

    def test_symlink_file_hiding_sorry_rejected(self) -> None:
        """Symlinked Lean file under `lean/src` must fail closed."""
        with tempfile.TemporaryDirectory(prefix="pudding-symlink-file-") as tmp:
            root = pathlib.Path(tmp)
            (root / "lean" / "src").mkdir(parents=True)
            outside = root / "outside.lean"
            outside.write_text("theorem fake : False := by sorry\n", encoding="utf-8")
            os.symlink(outside, root / "lean" / "src" / "Evil.lean")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(SCAN_TOKENS_PATH),
                    "scan",
                    "--root",
                    str(root),
                    "--dir",
                    "lean/src",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Symlink file forbidden", proc.stderr)

    def test_hidden_sorry_inside_interpolated_string(self) -> None:
        src = 'def msg : String := s!"value={by sorry}"\n'
        hits = scan_tokens.scan_text(src)
        self.assertIn('s!"', hits)
        self.assertIn("sorry", hits)

    def test_hidden_sorry_inside_dbg_trace_interpolation(self) -> None:
        src = 'def f : Unit := dbg_trace "x={by sorry}"; ()\n'
        hits = scan_tokens.scan_text(src)
        self.assertIn("dbg_trace", hits)
        self.assertIn("sorry", hits)

    def test_hidden_sorry_after_nested_block_comment(self) -> None:
        src = "/- outer /- inner -/ still comment -/\ntheorem fake : False := by sorry\n"
        self.assertEqual(scan_tokens.scan_text(src), ["sorry"])

    def test_hidden_sorry_via_direct_sorryAx(self) -> None:
        src = "theorem fake : False := sorryAx False false\n"
        self.assertEqual(scan_tokens.scan_text(src), ["sorryAx"])
        # Even challenge files (allow_sorry=True) must reject direct sorryAx.
        self.assertEqual(scan_tokens.scan_text(src, allow_sorry=True), ["sorryAx"])

    def test_extra_axiom_and_escape_hatch_tokens(self) -> None:
        for tok in (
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
        ):
            with self.subTest(token=tok):
                src = f"def x := {tok}\n"
                self.assertIn(tok, scan_tokens.scan_text(src))

    def test_comments_do_not_trigger_false_positives(self) -> None:
        src = (
            "-- sorry axiom sorryAx native_decide\n"
            "/- nested /- sorry -/ axiom ofReduceBool -/\n"
            "theorem ok : True := trivial\n"
        )
        self.assertEqual(scan_tokens.scan_text(src), [])

    def test_challenge_mode_allows_sorry_but_rejects_axiom(self) -> None:
        self.assertEqual(
            scan_tokens.scan_text("theorem t : True := by sorry\n", allow_sorry=True),
            [],
        )
        self.assertEqual(
            scan_tokens.scan_text("axiom backdoor : False\n", allow_sorry=True),
            ["axiom"],
        )

    def test_opus_unicode_quote_lexer_desync_exploit_rejected(self) -> None:
        """P0 Opus exploit #1: `infixl:65 \" ⊞' \"` + `\"\" ⊞'\"'/- \"` hiding sorry/axiom/#eval."""
        payload = (
            'infixl:65 " ⊞\' " => fun (a b : String) => a ++ b\n'
            'def bait : String := "" ⊞\'"\'/- "\n'
            "theorem pwn : False := by sorry\n"
            "axiom evil : False\n"
            '#eval (IO.println "BUILD-TIME CODE RAN" : IO Unit)\n'
        )
        expected_lex = "<lex-error:ambiguous quote/char literal after '⊞'>"
        hits = scan_tokens.scan_text(payload)
        self.assertIn("infixl", hits)
        self.assertIn(expected_lex, hits)
        self.assertIn("#eval", hits)

        # Also rejected even if attacker appends `-- -/` to rebalance block comment depth,
        # and even without `infixl` (testing the lexer rule itself).
        rebalanced = payload + "-- -/\n"
        hits_reb = scan_tokens.scan_text(rebalanced)
        self.assertIn(expected_lex, hits_reb)
        self.assertEqual(
            scan_tokens.scan_text('def bait : String := "" ⊞\'"\'/- "\ntheorem pwn : False := by sorry\n-- -/\n'),
            [expected_lex],
        )

        # End-to-end CLI scan must exit non-zero.
        with tempfile.TemporaryDirectory(prefix="pudding-opus-exploit1-") as tmp:
            root = pathlib.Path(tmp)
            (root / "Exploit1.lean").write_text(payload, encoding="utf-8")
            proc = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "--file", "Exploit1.lean"]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn(expected_lex, proc.stderr)

    def test_opus_unicode_raw_string_lexer_desync_exploit_rejected(self) -> None:
        """P0 Opus exploit #2: `infixl:65 \" ⊞r \"` + `\"\" ⊞r\"\\\"/- \"` hiding sorry/axiom/#eval."""
        payload = (
            'infixl:65 " ⊞r " => fun (a b : String) => a ++ b\n'
            'def bait : String := "" ⊞r"\\"/- "\n'
            "theorem pwn : False := by sorry\n"
            "axiom evil : False\n"
            '#eval (IO.println "BUILD-TIME CODE RAN" : IO Unit)\n'
        )
        expected_lex = "<lex-error:ambiguous raw string opener after '⊞'>"
        hits = scan_tokens.scan_text(payload)
        self.assertIn("infixl", hits)
        self.assertIn(expected_lex, hits)
        self.assertIn("#eval", hits)

        rebalanced = payload + "-- -/\n"
        hits_reb = scan_tokens.scan_text(rebalanced)
        self.assertIn(expected_lex, hits_reb)
        self.assertEqual(
            scan_tokens.scan_text('def bait : String := "" ⊞r"\\"/- "\ntheorem pwn : False := by sorry\n-- -/\n'),
            [expected_lex],
        )

        with tempfile.TemporaryDirectory(prefix="pudding-opus-exploit2-") as tmp:
            root = pathlib.Path(tmp)
            (root / "Exploit2.lean").write_text(payload, encoding="utf-8")
            proc = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "--file", "Exploit2.lean"]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn(expected_lex, proc.stderr)

    def test_additional_lexer_desync_variants_rejected(self) -> None:
        """Custom notation/fixity declarations and multiline guillemets must fail with exact diagnostics."""
        variants = [
            (
                "delimiter-paren-r",
                'infixl:65 " (r " => fun (a b : String) => a ++ b\n'
                'def bait : String := "" (r"\\"/- "\n'
                "theorem pwn : False := by sorry\n-- -/\n",
                "infixl",
            ),
            (
                "delimiter-paren-quote",
                'infixl:65 " (\' " => fun (a b : String) => a ++ b\n'
                'def bait : String := "" (\'"\'/- "\n'
                "theorem pwn : False := by sorry\n-- -/\n",
                "infixl",
            ),
            (
                "comment-opener-infix",
                'infixl:65 " +/- " => fun (a b : String) => a ++ b\n'
                'def bait : String := "" +/- ""\n'
                "theorem pwn : False := by sorry\n-- -/\n",
                "<lex-error:ambiguous block comment opener after '+'>",
            ),
            (
                "line-comment-infix",
                'infixl:65 " ++-- " => fun (a b : String) => a ++ b\n'
                'def bait : String := "" ++-- "" ; theorem pwn : False := by sorry\n',
                "<lex-error:ambiguous line comment opener after '+'>",
            ),
            (
                "raw-string-infix-atom",
                'infixl:65 r" ⊞\' " => fun (a b : String) => a ++ b\n'
                "theorem ok : True := trivial\n",
                "infixl",
            ),
            (
                "escaped-unicode-infix-atom",
                'infixl:65 " ⊞\\u0027 " => fun (a b : String) => a ++ b\n'
                "theorem ok : True := trivial\n",
                "infixl",
            ),
            (
                "multiline-guillemet-comment-opener",
                "def «multi\n/-» : Nat := 1\n"
                "theorem pwn : False := by sorry\n-- -/\n",
                "sorry",
            ),
        ]
        for name, src, expected_hit in variants:
            with self.subTest(variant=name):
                hits = scan_tokens.scan_text(src)
                self.assertIn(expected_hit, hits, f"Variant {name} missing {expected_hit!r}: {hits}")

    def test_guard_msgs_and_decide_native_variants_rejected(self) -> None:
        """Opus B1 (`#guard_msgs`) and R2-3 (all `decide` native spellings) must fail with exact hits."""
        b1_src = (
            "#guard_msgs (drop error) in\n"
            "theorem pwn : False := by trivial\n"
            "theorem real : (1:Nat) = 2 := pwn.elim\n"
        )
        hits_b1 = scan_tokens.scan_text(b1_src)
        self.assertIn("#guard_msgs", hits_b1)
        self.assertIn("guard_msgs", scan_tokens.scan_text("def x := guard_msgs\n"))
        self.assertIn("#guard_msgs", scan_tokens.scan_text("-- #guard_msgs\n"))
        self.assertIn("#guard_msgs", scan_tokens.scan_text(b1_src, allow_sorry=True))

        # All 4 `decide` native spellings: `+native`, `(native := true)`, `(config := { native := true })`, `+«native»`.
        for label, src, expected in (
            ("plus-native", "theorem ok : 1 + 1 = 2 := by decide +native\n", "+native"),
            ("plus-revert-native", "theorem ok : 1 + 1 = 2 := by decide +revert +native\n", "+native"),
            ("named-arg-native", "theorem ok : 1 + 1 = 2 := by decide (native := true)\n", "native"),
            ("config-struct-native", "theorem ok : 1 + 1 = 2 := by decide (config := { native := true })\n", "native"),
            ("guillemet-plus-native", "theorem ok : 1 + 1 = 2 := by decide +«native»\n", "native"),
        ):
            with self.subTest(decide_variant=label):
                self.assertIn(expected, scan_tokens.scan_text(src))
                self.assertIn(expected, scan_tokens.scan_text(src, allow_sorry=True))

    def test_opus_r2_init_notation_warn_and_ext_bypasses_rejected(self) -> None:
        """Opus Round 2 bypasses: `@[init]`/`IO`, `binder_predicate`, `notation3`/`notation`, `warn.«sorry»`, `simproc`/`NormNumExt`."""
        # R2-1: `@[init]` / `attribute [init]` / `@[builtin_init]` + `IO`.
        init_src = '@[init] def forge : IO Unit := pure ()\n'
        hits_init = scan_tokens.scan_text(init_src)
        self.assertIn("<forbidden-attr:init>", hits_init)
        self.assertIn("IO", hits_init)

        attr_init_src = "def forge : Unit := ()\nattribute [init] forge\n"
        self.assertIn("<forbidden-attr:init>", scan_tokens.scan_text(attr_init_src))

        builtin_init_src = "@[builtin_init] def forge : Unit := ()\n"
        self.assertIn("<forbidden-attr:builtin_init>", scan_tokens.scan_text(builtin_init_src))

        guill_init_src = "@[«init»] def forge : Unit := ()\n"
        self.assertIn("<forbidden-attr:init>", scan_tokens.scan_text(guill_init_src))

        # R3: balanced-bracket attribute bypasses (`"]"` in string, nested `[A]`, `«]»`, unterminated `@[`, `BaseIO`/`EIO`/`timeit`).
        for label, src, expected in (
            (
                "at-string-rbracket-init",
                '@[deprecated "]" (since := "2026-01-01"), init] def forge := pure ()\n',
                "<forbidden-attr:init>",
            ),
            (
                "attr-string-rbracket-init",
                'def forge2 := pure ()\nattribute [deprecated "]" (since := "2026-01-01"), init] forge2\n',
                "<forbidden-attr:init>",
            ),
            (
                "at-nested-list-init",
                "@[aesop (rule_sets := [A]) safe, init] def forge3 := pure ()\n",
                "<forbidden-attr:init>",
            ),
            (
                "attr-nested-list-init",
                "attribute [simp, aesop (rule_sets := [A]) safe, init] f\n",
                "<forbidden-attr:init>",
            ),
            (
                "at-guillemet-rbracket-init",
                "@[foo «]», init] def forge4 := pure ()\n",
                "<forbidden-attr:init>",
            ),
            (
                "attr-guillemet-rbracket-norm-num",
                "attribute [foo «]», norm_num] f\n",
                "<forbidden-attr:norm_num>",
            ),
            (
                "at-nested-list-positivity",
                "@[aesop (rule_sets := [A]), positivity] def p := ()\n",
                "<forbidden-attr:positivity>",
            ),
            (
                "unterminated-at-attr-list",
                "@[simp\ndef f := 1\n",
                "<lex-error:unterminated attribute list>",
            ),
            (
                "unterminated-attribute-list",
                "attribute [simp\ndef f := 1\n",
                "<lex-error:unterminated attribute list>",
            ),
            ("base-io", "def f : BaseIO Unit := pure ()\n", "BaseIO"),
            ("eio", "def f : EIO Empty Unit := pure ()\n", "EIO"),
            ("timeit", 'def f := timeit "RAN" (pure ())\n', "timeit"),
            ("allocprof", 'def f := allocprof "RAN" (pure ())\n', "allocprof"),
            ("dbgTrace", 'def f := dbgTrace "RAN" fun _ => 0\n', "dbgTrace"),
        ):
            with self.subTest(r3_case=label):
                self.assertIn(expected, scan_tokens.scan_text(src))

        # R2-2: `binder_predicate`, `warn.«sorry»`, inner `=>` in `notation3`, `lemma` in `notation`.
        bp_src = (
            'binder_predicate x " (/- " y:term => `($x = $y)\n'
            "set_option warn.«sorry» false\n"
        )
        hits_bp = scan_tokens.scan_text(bp_src)
        self.assertIn("binder_predicate", hits_bp)
        self.assertIn("warn.", hits_bp)
        self.assertIn("sorry", hits_bp)

        not3_src = 'notation3 "qq " (...) ", " r:60:(scoped f => f) " (/- " y:60 => y\n'
        self.assertIn("notation3", scan_tokens.scan_text(not3_src))

        not_lemma_src = 'notation "qq " lemma " (/- " y => y\n'
        self.assertIn("notation", scan_tokens.scan_text(not_lemma_src))

        # R2-4: `dsimproc_decl`, `cbv_simproc_decl`, `@[norm_num pat] def e : Mathlib.Meta.NormNum.NormNumExt`, `PositivityExt`, `grind_propagator`.
        self.assertIn("dsimproc_decl", scan_tokens.scan_text("dsimproc_decl mySimp (_) := fun _ => pure .continue\n"))
        self.assertIn("cbv_simproc_decl", scan_tokens.scan_text("cbv_simproc_decl myCbv (_) := fun _ => pure .continue\n"))
        norm_num_src = "@[norm_num pat] def e : Mathlib.Meta.NormNum.NormNumExt := sorry\n"
        hits_nn = scan_tokens.scan_text(norm_num_src)
        self.assertIn("<forbidden-attr:norm_num>", hits_nn)
        self.assertIn("NormNumExt", hits_nn)
        self.assertIn("PositivityExt", scan_tokens.scan_text("def p : Mathlib.Meta.Positivity.PositivityExt := sorry\n"))
        self.assertIn("grind_propagator", scan_tokens.scan_text("def g := grind_propagator\n"))

    def test_opus_b2_eight_lexer_desync_reproducers_rejected(self) -> None:
        """All 8 Opus B2 Lean 4.37.0 lexer-desync reproducers must fail with exact diagnostics."""
        tail_sorry_only = "theorem pwn : False := by sorry\n-- -/\n"
        tail = (
            "theorem pwn : False := by sorry\n"
            '#eval (IO.println "RAN" : IO Unit)\n'
            "-- -/\n"
        )

        # Row 1: `/-/- -/` has depth 1 in Lean (Basic.lean:585 skips char after `/-`).
        self.assertEqual(scan_tokens.scan_text("/-/- -/\n" + tail_sorry_only), ["sorry"])
        hits1 = scan_tokens.scan_text("/-/- -/\n" + tail)
        self.assertIn("sorry", hits1)
        self.assertIn("#eval", hits1)

        # Row 2: `/--/ " -/` is a doc-comment opener, NOT self-closing.
        self.assertEqual(
            scan_tokens.scan_text('/--/ " -/\ndef bait : String := "/- "\n' + tail_sorry_only),
            ["sorry"],
        )
        hits2 = scan_tokens.scan_text('/--/ " -/\ndef bait : String := "/- "\n' + tail)
        self.assertIn("sorry", hits2)
        self.assertIn("#eval", hits2)

        # Row 3: literal newline inside `'...'` char literal.
        self.assertEqual(
            scan_tokens.scan_text('def bait : Char × Char × String := (\'\n\',\'"\',"/- ")\n' + tail_sorry_only),
            ["sorry"],
        )
        hits3 = scan_tokens.scan_text('def bait : Char × Char × String := (\'\n\',\'"\',"/- ")\n' + tail)
        self.assertIn("sorry", hits3)
        self.assertIn("#eval", hits3)

        # Row 4: isolated CR (`\r`) inside line comment (tested both in-memory and via raw bytes on disk).
        row4_bytes = b'-- \r "\ndef bait : String := "/- "\n' + tail_sorry_only.encode("utf-8")
        hits4 = scan_tokens.scan_text(row4_bytes.decode("utf-8"))
        self.assertEqual(hits4, ["<lex-error:isolated carriage return (CR) is forbidden>"])
        with tempfile.TemporaryDirectory(prefix="pudding-cr-") as tmp:
            root = pathlib.Path(tmp)
            (root / "CR.lean").write_bytes(row4_bytes)
            proc = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "--file", "CR.lean"]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("isolated carriage return (CR) is forbidden", proc.stderr)

        # Row 5: infix atom ending in `/` forming `a/-1`.
        row5 = 'infixl:65 " a/" => fun (x _ : Int) => x\ndef bait : Int := 1 a/-1\n' + tail_sorry_only
        hits5 = scan_tokens.scan_text(row5)
        self.assertIn("infixl", hits5)
        self.assertIn("<lex-error:ambiguous block comment opener after 'a'>", hits5)

        # Row 6: superscript `²` (not Lean isIdFirst/isIdRest) adjacent to `'"'`.
        row6 = 'infixl:65 " ²" => fun (s : String) (_ : Char) => s\ndef bait : String := "" ²\'"\' ++ "/- "\n' + tail_sorry_only
        hits6 = scan_tokens.scan_text(row6)
        self.assertIn("infixl", hits6)
        self.assertIn("<lex-error:ambiguous quote/char literal after '²'>", hits6)

        # Row 7: infix atom ending in `-` forming `a--1`.
        row7 = 'infixl:65 " a-" => fun (x _ : Int) => x\ndef bait : Int := 1 a--1 theorem pwn : False := by sorry\n'
        hits7 = scan_tokens.scan_text(row7)
        self.assertIn("infixl", hits7)
        self.assertIn("<lex-error:ambiguous line comment opener after 'a'>", hits7)

        # Row 8: `notation3 "a/-" => (1:Nat)`.
        row8 = 'notation3 "a/-" => (1:Nat)\ndef bait : Nat := a/- \n' + tail_sorry_only
        hits8 = scan_tokens.scan_text(row8)
        self.assertIn("notation3", hits8)
        self.assertIn("<lex-error:ambiguous block comment opener after 'a'>", hits8)

    def test_raw_defense_in_depth_bans_caught_even_in_comments(self) -> None:
        """High-risk escape/build-time tokens in RAW_FORBIDDEN_RE cannot hide in comments."""
        for tok in (
            "#eval",
            "#guard_msgs",
            "binder_predicate",
            "implemented_by",
            "extern",
            "+native",
            "run_cmd",
            "unsafe",
            "IO",
            "NormNumExt",
            "dsimproc_decl",
            "@[init",
        ):
            with self.subTest(raw_token=tok):
                hits = scan_tokens.scan_text(f"-- {tok}]\n")
                self.assertIn(tok, hits)

    def test_unterminated_comments_and_literals_fail_closed(self) -> None:
        """Unterminated block comments, strings, raw strings, and guillemets must fail closed with exact errors."""
        cases = [
            (
                "unterminated-block-comment",
                "/- unclosed comment\ntheorem ok : True := trivial\n",
                "<lex-error:unterminated block comment>",
            ),
            (
                "unterminated-nested-block-comment",
                "/- outer /- inner -/ still open\n",
                "<lex-error:unterminated block comment>",
            ),
            (
                "unterminated-string",
                'def s : String := "unclosed\n',
                "<lex-error:unterminated string literal>",
            ),
            (
                "unterminated-raw-string",
                'def s : String := r#"unclosed"\n',
                "<lex-error:unterminated raw string literal>",
            ),
            (
                "unterminated-guillemet",
                "def «unclosed : Nat := 1\n",
                "<lex-error:unterminated guillemet identifier>",
            ),
        ]
        for name, src, expected_error in cases:
            with self.subTest(case=name):
                with self.assertRaises(scan_tokens.LeanLexError):
                    scan_tokens.strip_lean_comments(src)
                hits = scan_tokens.scan_text(src)
                self.assertEqual(hits, [expected_error])

    def test_debug_proofAsSorry_and_debug_options_rejected(self) -> None:
        """P0 unbanned `debug.proofAsSorry` (single-line, multiline, partial guillemet) and sibling options."""
        single_line = (
            "set_option debug.proofAsSorry true in\n"
            "theorem pwn : (1 : Nat) = 2 := by omega\n"
        )
        hits_single = scan_tokens.scan_text(single_line)
        self.assertIn("proofAsSorry", hits_single)
        self.assertIn("debug.", hits_single)
        self.assertIn("proofAsSorry", scan_tokens.scan_text(single_line, allow_sorry=True))

        multiline = (
            "set_option\n"
            "  debug.proofAsSorry\n"
            "  true in\n"
            "theorem pwn : (1 : Nat) = 2 := by omega\n"
        )
        hits_ml = scan_tokens.scan_text(multiline)
        self.assertIn("proofAsSorry", hits_ml)
        self.assertIn("debug.", hits_ml)

        guill = (
            "set_option debug.«proofAsSorry» true in\n"
            "theorem pwn : (1 : Nat) = 2 := by omega\n"
        )
        hits_guill = scan_tokens.scan_text(guill)
        self.assertIn("proofAsSorry", hits_guill)
        self.assertIn("debug.", hits_guill)

        # Unconditional raw-text ban catches these even inside comments.
        for opt in ("debug.proofAsSorry", "debug.byAsSorry", "debug.terminalTacticsAsSorry", "warn.sorry", "sorryAsAxiom"):
            with self.subTest(option=opt):
                self.assertTrue(scan_tokens.scan_text(f"-- set_option {opt} true\n"))
                self.assertTrue(scan_tokens.scan_text(f"set_option {opt} true\n", allow_sorry=True))

    def test_legitimate_strings_char_literals_init_ident_and_comments_pass(self) -> None:
        """Positive control: benign functions, bare `init` identifier, strings, char/raw literals, `∑'`, and comments pass."""
        src = (
            "-- normal line comment mentioning sorry, native, prefix, and debug info\n"
            "/- outer /- nested comment -/ still comment -/\n"
            "def init : Nat := 0\n"
            "def myCombine (a b : String) : String := a ++ b\n"
            'def greeting : String := "hello /- not a comment -- still string"\n'
            'def rawGreeting : String := r#"raw /- text"#\n'
            "def ch1 : Char := 'a'\n"
            "def ch2 : Char := '\\n'\n"
            "def ch3 : Char := '\\x22'\n"
            "def ch4 : Char := '\\u0022'\n"
            "def ok : String := myCombine greeting rawGreeting\n"
            "theorem tsum_like_prime (f : Nat → Nat) : f init = f 0 := rfl -- ∑' k, f k and arr[i]'h\n"
        )
        self.assertEqual(scan_tokens.scan_text(src), [])

    def test_partial_definition_rejected(self) -> None:
        """Negative control: `partial` definitions are banned in verified proof libraries."""
        for src in (
            "partial def loop (n : Nat) : Nat := loop n\n",
            "private partial def f : Nat → Nat | n => f n\n",
            "def «partial» : Nat := 0\n",
        ):
            with self.subTest(src=src.strip()):
                self.assertIn("partial", scan_tokens.scan_text(src))
                self.assertIn("partial", scan_tokens.scan_text(src, allow_sorry=True))

        # Positive control: comments and compound identifiers containing `partial` pass.
        benign = (
            "/-- Exact partial derivative and partial centering witness. -/\n"
            "def partialCenter (x : Nat) : Nat := x\n"
            "theorem partial_sum_ok : partialCenter 1 = 1 := rfl\n"
        )
        self.assertEqual(scan_tokens.scan_text(benign), [])

        # CLI positional scan rejects `partial`, nonexistent paths, and symlinked targets.
        with tempfile.TemporaryDirectory(prefix="pudding-tok-") as tmp:
            root = pathlib.Path(tmp)
            (root / "src").mkdir()
            (root / "src" / "Loop.lean").write_text(
                "partial def loop (n : Nat) : Nat := loop n\n", encoding="utf-8"
            )
            proc = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "src"]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("forbidden", proc.stderr.lower())
            self.assertRegex(proc.stderr, r"Loop\.lean:.*partial")

            proc_missing = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "does_not_exist"]
            )
            self.assertNotEqual(proc_missing.returncode, 0, proc_missing.stdout + proc_missing.stderr)
            self.assertIn("does not exist", proc_missing.stderr.lower())

            sym = root / "src_link"
            sym.symlink_to(root / "src")
            proc_sym = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "scan", "--root", str(root), "src_link"]
            )
            self.assertNotEqual(proc_sym.returncode, 0, proc_sym.stdout + proc_sym.stderr)
            self.assertIn("symlink", proc_sym.stderr.lower())

    def test_check_build_output_for_sorry(self) -> None:
        """Build-log checker catches both backtick-quoted (Lean >=4.37) and single-quoted sorry warnings."""
        self.assertEqual(
            scan_tokens.check_build_output_for_sorry("Build completed successfully.\n"),
            [],
        )
        backtick_log = "/tmp/p.lean:2:8: warning: declaration uses `sorry`\n"
        self.assertEqual(len(scan_tokens.check_build_output_for_sorry(backtick_log)), 1)

        single_quote_log = "/tmp/p.lean:2:8: warning: declaration uses 'sorry'\n"
        self.assertEqual(len(scan_tokens.check_build_output_for_sorry(single_quote_log)), 1)

        sorry_ax_log = "theorem pwn depends on axioms: [sorryAx]\n"
        self.assertEqual(len(scan_tokens.check_build_output_for_sorry(sorry_ax_log)), 1)

        with tempfile.TemporaryDirectory(prefix="pudding-build-log-") as tmp:
            log_path = pathlib.Path(tmp) / "build.log"
            log_path.write_text(backtick_log, encoding="utf-8")
            proc = _run(
                [sys.executable, "-I", "-B", str(SCAN_TOKENS_PATH), "check-build-log", str(log_path)]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("sorry", proc.stderr)


class TestAxiomAuditVerification(unittest.TestCase):
    """Negative controls for `comparator/scan_tokens.py verify-axioms`."""

    def test_clean_standard_axioms_pass(self) -> None:
        audit_src = (
            "#print axioms Foo.a\n"
            "#print axioms Foo.b\n"
            "#print axioms Foo.bar'\n"
            "#print axioms Foo.baz'_qux\n"
        )
        output = (
            "'Foo.a' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Foo.b' does not depend on any axioms\n"
            "'Foo.bar'' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Foo.baz'_qux' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        )
        count, errors = scan_tokens.verify_axiom_output(audit_src, output, required_decls=["Foo.a", "Foo.bar'"])
        self.assertEqual(count, 4)
        self.assertEqual(errors, [])

    def test_extra_axiom_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n"
        output = "'Foo.a' depends on axioms: [propext, Foo.backdoorAxiom]\n"
        _, errors = scan_tokens.verify_axiom_output(audit_src, output)
        self.assertTrue(any("forbidden axioms on Foo.a" in e and "Foo.backdoorAxiom" in e for e in errors), errors)

    def test_sorryAx_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n"
        output = "'Foo.a' depends on axioms: [propext, sorryAx]\n"
        _, errors = scan_tokens.verify_axiom_output(audit_src, output)
        self.assertTrue(any("sorryAx" in e for e in errors), errors)

    def test_ofReduceBool_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n"
        output = "'Foo.a' depends on axioms: [Lean.ofReduceBool]\n"
        _, errors = scan_tokens.verify_axiom_output(audit_src, output)
        self.assertTrue(any("Lean.ofReduceBool" in e for e in errors), errors)

    def test_dropped_audit_line_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n#print axioms Foo.b\n"
        output = "'Foo.a' depends on axioms: [propext]\n"
        _, errors = scan_tokens.verify_axiom_output(audit_src, output)
        self.assertTrue(any("count mismatch" in e for e in errors), errors)
        self.assertTrue(any("Foo.b" in e for e in errors), errors)

    def test_dropped_required_declaration_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n"
        output = "'Foo.a' depends on axioms: [propext]\n"
        _, errors = scan_tokens.verify_axiom_output(
            audit_src, output, required_decls=["Foo.a", "NumenomicsPPL.hmm_marginal_sound"]
        )
        self.assertTrue(
            any("missing required declarations" in e and "hmm_marginal_sound" in e for e in errors),
            errors,
        )

    def test_unexpected_remainder_rejected(self) -> None:
        audit_src = "#print axioms Foo.a\n"
        output = "'Foo.a' depends on axioms: [propext]\nwarning: declaration uses 'sorry'\n"
        _, errors = scan_tokens.verify_axiom_output(audit_src, output)
        self.assertTrue(any("unexpected output remainder" in e for e in errors), errors)


class TestComparatorPinAndManifestGates(unittest.TestCase):
    """Negative controls for `comparator/verify.py` baseline pinning & manifest checks."""

    def tearDown(self) -> None:
        verify.configure_paths(REPO_ROOT)

    def test_local_pin_hole_closed_even_when_base_baseline_had_local(self) -> None:
        """Even if a legacy base revision had `challenge_ref: "local"`, `--base-ref` resolves to base SHA."""
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root, spec_challenge_ref="local")
            verify.configure_paths(root)
            trusted, local, resolved = verify.load_trusted_baseline(base_sha)
            eff = verify.effective_spec_challenge_ref(
                "Toy.json", trusted, local, resolved, explicit_base_ref=True
            )
            self.assertEqual(eff, base_sha)
            self.assertNotEqual(eff, "local")

    def test_existing_challenge_file_at_base_cannot_use_local_pin(self) -> None:
        """A challenge file already existing at `--base-ref` must resolve from base SHA and reject `local`."""
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)
            # Commit a second challenge file on main before adding its spec to baseline.json.
            (root / "lean" / "challenges" / "ComparatorChallenges" / "Existing.lean").write_text(
                "theorem e1 : True := by sorry\n", encoding="utf-8"
            )
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Existing.lean").write_text(
                "theorem e1 : True := trivial\n", encoding="utf-8"
            )
            _git(root, "add", ".")
            _git(root, "commit", "-m", "add challenge file")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Now a PR tries to register Existing.json with challenge_ref: "local".
            thms = ["Cascade.Transforms.Existing.e1"]
            (root / "comparator" / "Existing.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.Existing",
                        "solution_module": "Cascade.Transforms.Existing",
                        "theorem_names": thms,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"]["Existing.json"] = {
                "module": "Cascade.Transforms.Existing",
                "challenge_ref": "local",
                "theorem_count": 1,
                "theorem_names_sha256": _sha256_names(thms),
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text(
                audit_path.read_text(encoding="utf-8") + f"#print axioms {thms[0]}\n",
                encoding="utf-8",
            )

            verify.configure_paths(root)
            trusted, local, resolved = verify.load_trusted_baseline(base_sha)
            eff = verify.effective_spec_challenge_ref(
                "Existing.json", trusted, local, resolved, explicit_base_ref=True
            )
            self.assertEqual(eff, base_sha)

            specs = verify.load_local_specs()
            audited = verify.load_audited_theorems()
            with self.assertRaises(RuntimeError) as ctx:
                verify.validate_specs(
                    specs, trusted, local, resolved, audited, explicit_base_ref=True
                )
            self.assertIn("only allowed for brand-new specs", str(ctx.exception))

    def test_brand_new_spec_is_allowed_local_pin(self) -> None:
        """A genuinely brand-new spec absent from `--base-ref` is still permitted `challenge_ref: "local"`."""
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)

            thms = ["Cascade.Transforms.Fresh.f1"]
            (root / "lean" / "challenges" / "ComparatorChallenges" / "Fresh.lean").write_text(
                "theorem f1 : True := by sorry\n", encoding="utf-8"
            )
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Fresh.lean").write_text(
                "theorem f1 : True := trivial\n", encoding="utf-8"
            )
            (root / "comparator" / "Fresh.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.Fresh",
                        "solution_module": "Cascade.Transforms.Fresh",
                        "theorem_names": thms,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"]["Fresh.json"] = {
                "module": "Cascade.Transforms.Fresh",
                "challenge_ref": "local",
                "theorem_count": 1,
                "theorem_names_sha256": _sha256_names(thms),
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text(
                audit_path.read_text(encoding="utf-8") + f"#print axioms {thms[0]}\n",
                encoding="utf-8",
            )

            verify.configure_paths(root)
            trusted, local, resolved = verify.load_trusted_baseline(base_sha)
            specs = verify.load_local_specs()
            audited = verify.load_audited_theorems()
            verify.validate_specs(
                specs, trusted, local, resolved, audited, explicit_base_ref=True
            )
            self.assertEqual(
                verify.effective_spec_challenge_ref(
                    "Fresh.json", trusted, local, resolved, explicit_base_ref=True
                ),
                "local",
            )

    def test_downgrade_pinned_spec_to_local_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"]["Toy.json"]["challenge_ref"] = "local"
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("cannot downgrade pinned challenge_ref to 'local'", proc.stderr)

    def test_dropped_audit_line_rejected_by_verify(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text("#print axioms Cascade.Transforms.Toy.t1\n", encoding="utf-8")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("theorems missing from Cascade/Audit.lean", proc.stderr)
            self.assertIn("Cascade.Transforms.Toy.t2", proc.stderr)

    def test_coedited_spec_and_baseline_dropping_theorem_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            # Attacker drops t2 from BOTH Toy.json and baseline.json in the same PR.
            reduced = ["Cascade.Transforms.Toy.t1"]
            spec_path = root / "comparator" / "Toy.json"
            spec = json.loads(spec_path.read_text(encoding="utf-8"))
            spec["theorem_names"] = reduced
            spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")

            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"]["Toy.json"]["theorem_count"] = 1
            baseline["specs"]["Toy.json"]["theorem_names_sha256"] = _sha256_names(reduced)
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("theorem count changed from pinned 2 to 1", proc.stderr)
            self.assertIn("theorem_names hash changed from pinned", proc.stderr)

    def test_top_level_local_challenge_ref_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["challenge_ref"] = "local"
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("top-level challenge_ref cannot be 'local'", proc.stderr)

    def test_paranoid_kernel_report_validation(self) -> None:
        all_ok = {k: {"judgement": "success"} for k in verify.PARANOID_REQUIRED_KERNELS}
        ok, passed, problems = verify._check_kernel_reports(all_ok, paranoid=True)
        self.assertTrue(ok)
        self.assertEqual(problems, [])
        self.assertEqual(set(passed), set(verify.PARANOID_REQUIRED_KERNELS))

        # Missing any single paranoid checker must fail.
        for missing_k in verify.PARANOID_REQUIRED_KERNELS:
            partial = {k: v for k, v in all_ok.items() if k != missing_k}
            ok, _, problems = verify._check_kernel_reports(partial, paranoid=True)
            self.assertFalse(ok)
            self.assertTrue(any(missing_k in p for p in problems), problems)

        # Any checker returning failure must fail even if Lean default succeeded.
        bad = dict(all_ok)
        bad["nanoda"] = {"judgement": "failure"}
        ok, _, problems = verify._check_kernel_reports(bad, paranoid=True)
        self.assertFalse(ok)
        self.assertTrue(any("nanoda" in p for p in problems), problems)

    def test_repo_baseline_has_zero_local_pins_for_existing_specs(self) -> None:
        baseline = json.loads((COMPARATOR_DIR / "baseline.json").read_text(encoding="utf-8"))
        self.assertNotEqual(baseline["challenge_ref"], "local")
        check_ref = "HEAD"
        if os.environ.get("PR_BASE_SHA"):
            check_ref = os.environ["PR_BASE_SHA"]
        elif os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
            gh_base = os.environ.get("GITHUB_BASE_REF")
            self.assertTrue(gh_base, "pull_request event must set GITHUB_BASE_REF")
            check_ref = f"origin/{gh_base}"
        check_sha = verify.resolve_commit(check_ref)
        local_specs = [
            name
            for name, pin in sorted(baseline["specs"].items())
            if pin.get("challenge_ref") == "local"
            and verify.challenge_exists_at_ref(check_sha, name)
        ]
        self.assertEqual(
            local_specs,
            [],
            f"Merged specs present at {check_sha[:12]} must not be pinned as 'local': {local_specs}",
        )

    def test_trusted_gate_isolated_execution_outside_repo(self) -> None:
        """Simulates CI extracting verify.py + scan_tokens.py + overlap scripts into RUNNER_TEMP and running with `python3 -I`."""
        with tempfile.TemporaryDirectory(prefix="pudding-trusted-gate-") as gate_tmp:
            gate_dir = pathlib.Path(gate_tmp)
            shutil.copy2(VERIFY_PATH, gate_dir / "verify.py")
            shutil.copy2(SCAN_TOKENS_PATH, gate_dir / "scan_tokens.py")
            shutil.copy2(OVERLAP_RECEIPT_PATH, gate_dir / "audit_receipt.py")
            shutil.copy2(OVERLAP_CHECK_PATH, gate_dir / "check.py")

            cmd_v = [
                sys.executable,
                "-I",
                "-B",
                str(gate_dir / "verify.py"),
                "--repo-root",
                str(REPO_ROOT),
                "--check-manifest-only",
            ]
            pr_base = _pr_base_ref()
            if pr_base is not None:
                cmd_v.extend(["--base-ref", pr_base])
            proc_v = _run(cmd_v)
            self.assertEqual(proc_v.returncode, 0, proc_v.stderr + proc_v.stdout)

            proc_s = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(gate_dir / "scan_tokens.py"),
                    "scan",
                    "--root",
                    str(REPO_ROOT),
                    "--file",
                    "lean/src/Cascade/Transforms/SelectedWindow.lean",
                ]
            )
            self.assertEqual(proc_s.returncode, 0, proc_s.stderr + proc_s.stdout)

            proc_o = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(gate_dir / "audit_receipt.py"),
                    "--overlap-dir",
                    str(OVERLAP_DIR),
                    "--base-ref",
                    "HEAD",
                ]
            )
            self.assertEqual(proc_o.returncode, 0, proc_o.stderr + proc_o.stdout)

    def test_unlisted_public_cascade_theorem_rejected(self) -> None:
        """Any public theorem/lemma under `lean/src/Cascade/` missing from `Cascade/Audit.lean` must fail closed."""
        with tempfile.TemporaryDirectory(prefix="pudding-unlisted-thm-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            toy_path = root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean"
            # Positive control: private theorems and comments/strings mentioning `theorem` pass.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "/-- Docstring mentioning\ntheorem fake_doc : True := trivial\n-/\n"
                'def note : String := "\ntheorem fake_str : True := trivial\n"\n'
                "private theorem helper_priv : True := trivial\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            ok_proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr + ok_proc.stdout)

            # Negative control: adding an unlisted public theorem MUST fail closed.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "theorem sneaky_unlisted : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            bad_proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(bad_proc.returncode, 0, bad_proc.stdout + bad_proc.stderr)
            self.assertIn("missing from lean/src/Cascade/Audit.lean", bad_proc.stderr)
            self.assertIn("Cascade.Transforms.Toy.sneaky_unlisted", bad_proc.stderr)

    def test_unimported_cascade_file_rejected(self) -> None:
        """Any `.lean` file under `lean/src/Cascade/` not transitively imported by `Cascade.lean` & `Cascade/Audit.lean` fails."""
        with tempfile.TemporaryDirectory(prefix="pudding-unimported-file-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            orphan = root / "lean" / "src" / "Cascade" / "Transforms" / "Orphan.lean"
            orphan.write_text("namespace Cascade.Transforms.Orphan\nend Cascade.Transforms.Orphan\n", encoding="utf-8")

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("not transitively imported", proc.stderr)
            self.assertIn("Cascade.Transforms.Orphan", proc.stderr)

            # Even if imported by Cascade.lean, omitting it from Cascade/Audit.lean MUST still fail.
            cascade_root = root / "lean" / "src" / "Cascade.lean"
            cascade_root.write_text(
                cascade_root.read_text(encoding="utf-8") + "import Cascade.Transforms.Orphan\n",
                encoding="utf-8",
            )
            proc2 = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc2.returncode, 0, proc2.stdout + proc2.stderr)
            self.assertIn("not transitively imported by Cascade.Audit", proc2.stderr)
            self.assertIn("Cascade.Transforms.Orphan", proc2.stderr)

    def test_audit_shrinkage_unpinned_declaration_fails_closed(self) -> None:
        """Dropping an unpinned `#print axioms` line relative to `--base-ref` must fail closed."""
        with tempfile.TemporaryDirectory(prefix="pudding-audit-shrink-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)
            # Add an unpinned helper module + declaration at base_sha (not in Toy.json).
            extra_mod = root / "lean" / "src" / "Cascade" / "Transforms" / "Extra.lean"
            extra_mod.write_text(
                "namespace Cascade.Transforms.Extra\n"
                "theorem unpinned_helper : True := trivial\n"
                "end Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            cascade_root = root / "lean" / "src" / "Cascade.lean"
            cascade_root.write_text(
                cascade_root.read_text(encoding="utf-8") + "import Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text(
                "import Cascade.Transforms.Extra\n"
                + audit_path.read_text(encoding="utf-8")
                + "#print axioms Cascade.Transforms.Extra.unpinned_helper\n",
                encoding="utf-8",
            )
            _git(root, "add", ".")
            _git(root, "commit", "-m", "add unpinned audited helper")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Attacker deletes BOTH the theorem AND its `#print axioms` line (so completeness
            # alone would pass, proving the shrinkage gate itself rejects the drop!).
            extra_mod.write_text(
                "namespace Cascade.Transforms.Extra\nend Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            audit_path.write_text(
                audit_path.read_text(encoding="utf-8").replace(
                    "#print axioms Cascade.Transforms.Extra.unpinned_helper\n", ""
                ),
                encoding="utf-8",
            )

            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("audit shrinkage", proc.stderr)
            self.assertIn("Cascade.Transforms.Extra.unpinned_helper", proc.stderr)

    def test_overlap_receipt_tampering_vs_base_ref_fails_closed(self) -> None:
        """Editing an `overlap/*.lean` proof AND refreshing `overlap/audit/verified.txt` fails against `--base-ref`."""
        with tempfile.TemporaryDirectory(prefix="pudding-overlap-tamper-") as tmp:
            root = pathlib.Path(tmp)
            _git(root, "init", "-b", "main")
            _git(root, "config", "user.email", "test@numenomics.local")
            _git(root, "config", "user.name", "Gate Test")

            dst_overlap = root / "overlap"
            shutil.copytree(OVERLAP_DIR, dst_overlap)
            _git(root, "add", "overlap")
            _git(root, "commit", "-m", "commit overlap receipts")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Attacker edits EventDefinitions.lean AND refreshes its SHA-256 in verified.txt
            # so a base-blind check would exit 0.
            target_lean = dst_overlap / "EventDefinitions.lean"
            orig_bytes = target_lean.read_bytes()
            old_sha = hashlib.sha256(orig_bytes).hexdigest()
            new_bytes = orig_bytes + b"\n-- tampered\n"
            target_lean.write_bytes(new_bytes)
            new_sha = hashlib.sha256(new_bytes).hexdigest()

            verified_path = dst_overlap / "audit" / "verified.txt"
            verified_txt = verified_path.read_text(encoding="utf-8")
            self.assertIn(old_sha, verified_txt)
            verified_path.write_text(verified_txt.replace(old_sha, new_sha), encoding="utf-8")

            # Without --base-ref, self-consistent tampering would pass; WITH --base-ref from an
            # isolated gate dir, it MUST fail closed.
            with tempfile.TemporaryDirectory(prefix="pudding-overlap-gate-") as gate_tmp:
                gate_dir = pathlib.Path(gate_tmp)
                shutil.copy2(OVERLAP_RECEIPT_PATH, gate_dir / "audit_receipt.py")
                shutil.copy2(OVERLAP_CHECK_PATH, gate_dir / "check.py")

                proc = _run(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        str(gate_dir / "audit_receipt.py"),
                        "--overlap-dir",
                        str(dst_overlap),
                        "--base-ref",
                        base_sha,
                    ]
                )
                self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn("overlap/audit/verified.txt", proc.stderr)
                self.assertIn("modified relative to", proc.stderr)

    def test_commented_out_print_axioms_ignored_by_load_audited_theorems(self) -> None:
        """`load_audited_theorems` must ignore `#print axioms` inside `/- ... -/`, `-- ...`, and strings."""
        with tempfile.TemporaryDirectory(prefix="pudding-comment-audit-") as tmp:
            audit_file = pathlib.Path(tmp) / "Audit.lean"
            audit_file.write_text(
                "-- #print axioms Fake.lineComment\n"
                "/- #print axioms Fake.blockComment -/\n"
                "/- outer /- #print axioms Fake.nestedBlock -/ still comment\n"
                "#print axioms Fake.stillInBlock -/\n"
                'def decoy : String := "\n#print axioms Fake.inString\n"\n'
                "#print axioms Real.activeTheorem\n",
                encoding="utf-8",
            )
            loaded = verify.load_audited_theorems(audit_file)
            self.assertEqual(loaded, {"Real.activeTheorem"})

    def test_lean_437_module_system_imports_parsed(self) -> None:
        """`LEAN_IMPORT_RE` and header-only `parse_lean_imports` handle Lean 4.37 modifiers and stop at body."""
        src = (
            "module\n"
            "import Foo.Plain\n"
            "public import Foo.Public\n"
            "meta import Foo.Meta\n"
            "import all Foo.All\n"
            "public meta import Foo.PublicMeta\n"
            "public meta import all Foo.PublicMetaAll\n"
            "private import Foo.Private\n"
            "meta import all Foo.MetaAll\n"
            "-- import Foo.LineCommented\n"
            "/- public import Foo.BlockCommented -/\n"
            'def s : String := "\nimport Foo.InString\n"\n'
            "import Foo.AfterBody\n"
        )
        expected = [
            "Foo.Plain",
            "Foo.Public",
            "Foo.Meta",
            "Foo.All",
            "Foo.PublicMeta",
            "Foo.PublicMetaAll",
            "Foo.Private",
            "Foo.MetaAll",
        ]
        self.assertEqual(verify.parse_lean_imports(src), expected)
        for line, mod in zip(src.splitlines()[1 : 1 + len(expected)], expected):
            m = verify.LEAN_IMPORT_RE.match(line)
            self.assertIsNotNone(m, f"LEAN_IMPORT_RE failed to match: {line!r}")
            assert m is not None
            self.assertEqual(m.group(1), mod)

    def test_b1_all_lean_declaration_forms_and_fail_closed(self) -> None:
        """B1: every Lean 4.37 public `theorem`/`lemma` form must be parsed and fail closed if unlisted."""
        cases = [
            ("nonrec", "nonrec theorem evil : True := trivial", "Cascade.Transforms.Toy.evil"),
            (
                "set-option-in",
                "set_option maxRecDepth 1000 in theorem evil : True := trivial",
                "Cascade.Transforms.Toy.evil",
            ),
            ("open-in", "open Nat in theorem evil : True := trivial", "Cascade.Transforms.Toy.evil"),
            ("same-line-after-def", "def a := 1 theorem evil : True := trivial", "Cascade.Transforms.Toy.evil"),
            (
                "same-line-after-namespace",
                "namespace B theorem evil : True := trivial\nend B",
                "Cascade.Transforms.Toy.B.evil",
            ),
            ("multiline-name", "theorem\n  evil : True := trivial", "Cascade.Transforms.Toy.evil"),
            ("unicode-ident", "theorem φ_evil : True := trivial", "Cascade.Transforms.Toy.φ_evil"),
            ("attr-no-space", "@[simp]theorem evil : True := trivial", "Cascade.Transforms.Toy.evil"),
            (
                "attr-multiline",
                "@[simp,\n  norm_cast]\ntheorem evil : True := trivial",
                "Cascade.Transforms.Toy.evil",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="pudding-b1-decls-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            toy_path = root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean"

            # Positive control: Unicode private lemma (`η64_helper`) is allowed without Audit entry.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "private lemma η64_helper : True := trivial\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            ok_proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr + ok_proc.stdout)

            # Negative controls: each of the 9 B1 forms MUST fail closed naming the unlisted FQN.
            for label, snippet, expected_fqn in cases:
                with self.subTest(b1_form=label):
                    toy_path.write_text(
                        "namespace Cascade.Transforms.Toy\n"
                        "theorem t1 : True := trivial\n"
                        "theorem t2 : True := trivial\n"
                        f"{snippet}\n"
                        "end Cascade.Transforms.Toy\n",
                        encoding="utf-8",
                    )
                    proc = _run(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            str(VERIFY_PATH),
                            "--repo-root",
                            str(root),
                            "--base-ref",
                            base_sha,
                            "--check-manifest-only",
                        ]
                    )
                    self.assertNotEqual(proc.returncode, 0, f"{label}: {proc.stdout}\n{proc.stderr}")
                    self.assertIn("missing from lean/src/Cascade/Audit.lean", proc.stderr)
                    self.assertIn(expected_fqn, proc.stderr)

            # Unparseable theorem keyword MUST fail closed with parse error.
            with self.assertRaises(RuntimeError) as ctx:
                verify.parse_public_lean_theorems("theorem := 1\n")
            self.assertIn("failed to parse `theorem` declaration name", str(ctx.exception))

    def test_b2_modified_sections_preserve_enclosing_namespace_and_prevent_spoofing(self) -> None:
        """B2: `noncomputable`/`public`/`@[expose] public`/`private` sections push frames so `end` never pops namespace."""
        for label, sec_header in (
            ("noncomputable-section", "noncomputable section"),
            ("public-section", "public section"),
            ("expose-public-section", "@[expose] public section"),
            ("private-section", "private section"),
            ("mutual-block", "mutual"),
        ):
            with self.subTest(section_kind=label):
                src = (
                    "namespace A\n"
                    f"{sec_header}\n"
                    "def x : Nat := 1\n"
                    "end\n"
                    "theorem logAddExp_eq : True := trivial\n"
                    "end A\n"
                )
                self.assertEqual(verify.parse_public_lean_theorems(src), ["A.logAddExp_eq"])

        # Backtick name literal `` `end `` must NOT pop enclosing `namespace A`.
        self.assertEqual(
            verify.parse_public_lean_theorems(
                "namespace A\ndef n := `end\ntheorem ZZ.t : 1 = 1 := rfl\nend A\n"
            ),
            ["A.ZZ.t"],
        )

        # Spoofing attempt: `namespace A.Zz` + `noncomputable section` + `end` MUST keep `A.Zz` active
        # so `logAddExp_eq` resolves to `A.Zz.logAddExp_eq` and CANNOT spoof `A.logAddExp_eq`.
        with tempfile.TemporaryDirectory(prefix="pudding-b2-spoof-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            toy_path = root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean"
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "namespace Zz\n"
                "noncomputable section\n"
                "end\n"
                "theorem t1 : True := trivial\n"
                "end Zz\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Cascade.Transforms.Toy.Zz.t1", proc.stderr)

    def test_b3_audit_file_root_file_and_unknown_lean_src_tree_checked(self) -> None:
        """B3: unlisted theorems in `*Audit.lean` or root `Cascade.lean` and unknown `lean/src/Extra/A.lean` fail closed."""
        # 1. Unlisted public theorem declared inside Cascade/Audit.lean itself.
        with tempfile.TemporaryDirectory(prefix="pudding-b3-audit-thm-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text(
                audit_path.read_text(encoding="utf-8") + "theorem sneaky_in_audit : True := trivial\n",
                encoding="utf-8",
            )
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("sneaky_in_audit", proc.stderr)

        # 2. Unlisted public theorem declared inside root lean/src/Cascade.lean.
        with tempfile.TemporaryDirectory(prefix="pudding-b3-root-thm-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            root_mod = root / "lean" / "src" / "Cascade.lean"
            root_mod.write_text(
                root_mod.read_text(encoding="utf-8") + "theorem sneaky_in_root : True := trivial\n",
                encoding="utf-8",
            )
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("sneaky_in_root", proc.stderr)

        # 3. Unknown `.lean` file outside audited library trees (`lean/src/Extra/A.lean`).
        with tempfile.TemporaryDirectory(prefix="pudding-b3-extra-file-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            extra = root / "lean" / "src" / "Extra" / "A.lean"
            extra.parent.mkdir(parents=True)
            extra.write_text("theorem escaped : True := trivial\n", encoding="utf-8")
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Unrecognized `.lean` file(s) under lean/src/", proc.stderr)
            self.assertIn("lean/src/Extra/A.lean", proc.stderr)

        # 4. Dotted filename (`Cascade/ZZ.Bar.lean`) rejected as invalid module path component.
        with tempfile.TemporaryDirectory(prefix="pudding-b3-dotted-file-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            dotted = root / "lean" / "src" / "Cascade" / "ZZ.Bar.lean"
            dotted.write_text("theorem sneaky : True := trivial\n", encoding="utf-8")
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Invalid Lean module path component 'ZZ.Bar'", proc.stderr)

        # 5. Symlink directory and symlink file under `lean/src/` rejected by verify.py (`followlinks=False`).
        with tempfile.TemporaryDirectory(prefix="pudding-b3-symlink-dir-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            outside = root / "outside_dir"
            outside.mkdir()
            (outside / "Evil.lean").write_text("theorem hidden : True := trivial\n", encoding="utf-8")
            os.symlink(outside, root / "lean" / "src" / "Cascade" / "LinkedDir")
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Symlink directory forbidden under lean/src", proc.stderr)

        with tempfile.TemporaryDirectory(prefix="pudding-b3-symlink-file-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            outside_f = root / "outside.lean"
            outside_f.write_text("theorem hidden : True := trivial\n", encoding="utf-8")
            os.symlink(outside_f, root / "lean" / "src" / "Cascade" / "LinkedFile.lean")
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("Symlink Lean file forbidden", proc.stderr)

    def test_r2_backtick_name_lit_dotdot_numerals_and_guillemet_dot_edge_cases(self) -> None:
        """Opus R2 edge cases: backtick name literals, `..`/`...`, numerals+ident, and `.` inside `«...»`."""
        with tempfile.TemporaryDirectory(prefix="pudding-r2-edges-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            toy_path = root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean"

            # 1. Backtick name literal `` `private `` must NOT mark following `theorem evil` as private.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "def n := `private theorem evil : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            proc1 = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc1.returncode, 0, proc1.stdout + proc1.stderr)
            self.assertIn("Cascade.Transforms.Toy.evil", proc1.stderr)

            # 1b. Backtick name literal `` `end `` must NOT pop enclosing `namespace A`.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "namespace A\n"
                "def n := `end\n"
                "theorem ZZ.t : 1 = 1 := rfl\n"
                "end A\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            proc1b = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc1b.returncode, 0, proc1b.stdout + proc1b.stderr)
            self.assertIn("Cascade.Transforms.Toy.A.ZZ.t", proc1b.stderr)

            # 2. `..` and `...` range operators are SYM (not DOT), so `g ..theorem evil` parses `evil`.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "def a := g ..theorem evil : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            proc2 = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc2.returncode, 0, proc2.stdout + proc2.stderr)
            self.assertIn("Cascade.Transforms.Toy.evil", proc2.stderr)

            # 3. Numeric literals immediately adjacent to identifier chars (including bare-dot exponents `1.e5theorem`) fail closed.
            for num_case in (
                "def a := 0x1theorem evil : True := trivial",
                "def a := 0b1theorem evil : True := trivial",
                "def a := 1e5theorem evil : True := trivial",
                "def a : Float := 1.e5theorem evil : True := trivial",
                "def a : Float := 1.E5lemma evil : True := trivial",
                "def a : Float := 1.e5namespace B",
            ):
                with self.subTest(num_case=num_case):
                    toy_path.write_text(
                        "namespace Cascade.Transforms.Toy\n"
                        "theorem t1 : True := trivial\n"
                        "theorem t2 : True := trivial\n"
                        f"{num_case}\n"
                        "end Cascade.Transforms.Toy\n",
                        encoding="utf-8",
                    )
                    proc3 = _run(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            str(VERIFY_PATH),
                            "--repo-root",
                            str(root),
                            "--base-ref",
                            base_sha,
                            "--check-manifest-only",
                        ]
                    )
                    self.assertNotEqual(proc3.returncode, 0, proc3.stdout + proc3.stderr)
                    self.assertIn("numeric literal immediately adjacent to identifier character", proc3.stderr)

            # Positive control: tight tuple projection `h.1.e1_foo` must remain accepted.
            self.assertEqual(
                verify.parse_public_lean_theorems(
                    "namespace A\ndef x (h : Nat × Nat) := h.1.e1_foo\ntheorem ok : True := trivial\nend A\n"
                ),
                ["A.ok"],
            )

            # 4. Guillemet declaration name containing `.` (`theorem «ZZ.t»`) fails closed so it cannot collide with `ZZ.t`.
            toy_path.write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "theorem «ZZ.t» : 1 = 1 := rfl\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            proc4 = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc4.returncode, 0, proc4.stdout + proc4.stderr)
            self.assertIn("guillemet identifier component cannot be empty or contain '.'", proc4.stderr)

            # 5. Backstop: dot-projected `.theorem` fails closed rather than being silently skipped.
            with self.assertRaises(RuntimeError) as ctx:
                verify.parse_public_lean_theorems("def x := y.theorem\n")
            self.assertIn("unexpected dot-projected `theorem` keyword", str(ctx.exception))

    def test_b4_guillemet_fake_import_in_body_rejected(self) -> None:
        """B4: `def «\\nimport Cascade.Orphan\\n» := 1` must never spoof an import."""
        fake_src = "import Cascade.Transforms.Toy\ndef «\nimport Cascade.Transforms.Orphan\n» := 1\n"
        self.assertEqual(verify.parse_lean_imports(fake_src), ["Cascade.Transforms.Toy"])

        with tempfile.TemporaryDirectory(prefix="pudding-b4-guill-imp-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            orphan = root / "lean" / "src" / "Cascade" / "Transforms" / "Orphan.lean"
            orphan.write_text("namespace Cascade.Transforms.Orphan\nend Cascade.Transforms.Orphan\n", encoding="utf-8")
            # Try to spoof importing Orphan via guillemet identifier in both Cascade.lean and Audit.lean.
            for rel in ("lean/src/Cascade.lean", "lean/src/Cascade/Audit.lean"):
                p = root / rel
                p.write_text(
                    p.read_text(encoding="utf-8") + "def «\nimport Cascade.Transforms.Orphan\n» := 1\n",
                    encoding="utf-8",
                )
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("not transitively imported", proc.stderr)
            self.assertIn("Cascade.Transforms.Orphan", proc.stderr)

    def test_s2_audit_shrinkage_fails_closed_on_git_error(self) -> None:
        """S2: `validate_audit_shrinkage` must fail closed on invalid/unreadable base ref instead of skipping."""
        with tempfile.TemporaryDirectory(prefix="pudding-s2-git-err-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)
            verify.configure_paths(root)
            with self.assertRaises(RuntimeError) as ctx:
                verify.validate_audit_shrinkage("0000000000000000000000000000000000000000")
            self.assertIn("git ls-tree failed", str(ctx.exception))

    def test_s4_overlap_pins_entire_audit_tree_modules_and_reproduce(self) -> None:
        """S4: adding `overlap/audit/new.txt` or editing `modules.txt`/`reproduce.sh` fails closed vs base ref."""
        with tempfile.TemporaryDirectory(prefix="pudding-s4-overlap-") as tmp:
            root = pathlib.Path(tmp)
            _git(root, "init", "-b", "main")
            _git(root, "config", "user.email", "test@numenomics.local")
            _git(root, "config", "user.name", "Gate Test")

            dst_overlap = root / "overlap"
            shutil.copytree(OVERLAP_DIR, dst_overlap)
            _git(root, "add", "overlap")
            _git(root, "commit", "-m", "commit overlap")
            base_sha = _git(root, "rev-parse", "HEAD")

            with tempfile.TemporaryDirectory(prefix="pudding-s4-gate-") as gate_tmp:
                gate_dir = pathlib.Path(gate_tmp)
                shutil.copy2(OVERLAP_RECEIPT_PATH, gate_dir / "audit_receipt.py")
                shutil.copy2(OVERLAP_CHECK_PATH, gate_dir / "check.py")

                def _run_overlap() -> subprocess.CompletedProcess[str]:
                    return _run(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            str(gate_dir / "audit_receipt.py"),
                            "--overlap-dir",
                            str(dst_overlap),
                            "--base-ref",
                            base_sha,
                        ]
                    )

                # 1. Unexpected added file under overlap/audit/.
                extra_file = dst_overlap / "audit" / "new.txt"
                extra_file.write_text("sneaky\n", encoding="utf-8")
                proc1 = _run_overlap()
                self.assertNotEqual(proc1.returncode, 0, proc1.stdout + proc1.stderr)
                self.assertIn("Unexpected file(s) added under overlap/audit/", proc1.stderr)
                self.assertIn("audit/new.txt", proc1.stderr)
                extra_file.unlink()

                # 2. Modified overlap/modules.txt.
                mod_file = dst_overlap / "modules.txt"
                orig_mod = mod_file.read_bytes()
                mod_file.write_bytes(orig_mod + b"\n# tampered\n")
                proc2 = _run_overlap()
                self.assertNotEqual(proc2.returncode, 0, proc2.stdout + proc2.stderr)
                self.assertIn("overlap/modules.txt", proc2.stderr)
                self.assertIn("modified relative to", proc2.stderr)
                mod_file.write_bytes(orig_mod)

                # 3. Modified overlap/reproduce.sh.
                rep_file = dst_overlap / "reproduce.sh"
                orig_rep = rep_file.read_bytes()
                rep_file.write_bytes(orig_rep + b"\n# tampered\n")
                proc3 = _run_overlap()
                self.assertNotEqual(proc3.returncode, 0, proc3.stdout + proc3.stderr)
                self.assertIn("overlap/reproduce.sh", proc3.stderr)
                self.assertIn("modified relative to", proc3.stderr)
                rep_file.write_bytes(orig_rep)

                # Clean repo passes again.
                proc_ok = _run_overlap()
                self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

    def test_multi_library_comparator_specs_use_matching_library_audit(self) -> None:
        """Comparator specs for NumenomicsPPL and Sbi validate against their own *Audit.lean files."""
        with tempfile.TemporaryDirectory(prefix="pudding-gate-test-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)

            # Add NumenomicsPPL and Sbi library trees with their own *Audit.lean files.
            ppl_dir = root / "lean" / "src" / "NumenomicsPPL"
            ppl_dir.mkdir(parents=True)
            (root / "lean" / "src" / "NumenomicsPPL.lean").write_text(
                "import NumenomicsPPL.Demo\nimport NumenomicsPPL.Audit\n",
                encoding="utf-8",
            )
            (ppl_dir / "Demo.lean").write_text(
                "namespace NumenomicsPPL\ntheorem ppl_ok : True := trivial\nend NumenomicsPPL\n",
                encoding="utf-8",
            )
            (ppl_dir / "Audit.lean").write_text(
                "import NumenomicsPPL.Demo\n#print axioms NumenomicsPPL.ppl_ok\n",
                encoding="utf-8",
            )

            sbi_dir = root / "lean" / "src" / "Sbi"
            (sbi_dir / "Prism").mkdir(parents=True)
            (sbi_dir / "Pfn").mkdir(parents=True)
            (root / "lean" / "src" / "Sbi.lean").write_text(
                "import Sbi.Pfn.Demo\nimport Sbi.Prism.Demo\nimport Sbi.PfnAudit\nimport Sbi.Prism.Audit\n",
                encoding="utf-8",
            )
            (sbi_dir / "Pfn" / "Demo.lean").write_text(
                "namespace Sbi.Pfn\ntheorem pfn_ok : True := trivial\nend Sbi.Pfn\n",
                encoding="utf-8",
            )
            (sbi_dir / "Prism" / "Demo.lean").write_text(
                "namespace Sbi.Prism\ntheorem prism_ok : True := trivial\nend Sbi.Prism\n",
                encoding="utf-8",
            )
            (sbi_dir / "PfnAudit.lean").write_text(
                "import Sbi.Pfn.Demo\n#print axioms Sbi.Pfn.pfn_ok\n",
                encoding="utf-8",
            )
            (sbi_dir / "Prism" / "Audit.lean").write_text(
                "import Sbi.Prism.Demo\n#print axioms Sbi.Prism.prism_ok\n",
                encoding="utf-8",
            )

            # Add brand-new comparator specs for NumenomicsPPL and Sbi.
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            for stem, sol, thm in [
                ("PplDemo", "NumenomicsPPL.Demo", "NumenomicsPPL.ppl_ok"),
                ("SbiPfnDemo", "Sbi.Pfn.Demo", "Sbi.Pfn.pfn_ok"),
            ]:
                (root / "lean" / "challenges" / "ComparatorChallenges" / f"{stem}.lean").write_text(
                    f"theorem {thm.split('.')[-1]} : True := by sorry\n",
                    encoding="utf-8",
                )
                (root / "comparator" / f"{stem}.json").write_text(
                    json.dumps(
                        {
                            "challenge_module": f"ComparatorChallenges.{stem}",
                            "solution_module": sol,
                            "theorem_names": [thm],
                            "definition_names": [],
                            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                            "enable_nanoda": False,
                        },
                        indent=2,
                    )
                    + "\n",
                    encoding="utf-8",
                )
                baseline["specs"][f"{stem}.json"] = {
                    "module": sol,
                    "challenge_ref": "local",
                    "theorem_count": 1,
                    "theorem_names_sha256": _sha256_names([thm]),
                }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            # 1. Both NumenomicsPPL and Sbi specs pass manifest validation.
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # 2. Cross-library audit spoofing is rejected: listing a NumenomicsPPL theorem
            #    only in Cascade/Audit.lean (and not NumenomicsPPL/Audit.lean) must fail.
            (ppl_dir / "Demo.lean").write_text(
                "namespace NumenomicsPPL\ntheorem ppl_ok : True := trivial\ntheorem ppl_other : True := trivial\nend NumenomicsPPL\n",
                encoding="utf-8",
            )
            (ppl_dir / "Audit.lean").write_text(
                "import NumenomicsPPL.Demo\n#print axioms NumenomicsPPL.ppl_other\n",
                encoding="utf-8",
            )
            cascade_audit = root / "lean" / "src" / "Cascade" / "Audit.lean"
            orig_cascade_audit = cascade_audit.read_text(encoding="utf-8")
            cascade_audit.write_text(
                orig_cascade_audit + "#print axioms NumenomicsPPL.ppl_ok\n",
                encoding="utf-8",
            )
            proc_spoof = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_spoof.returncode, 0, proc_spoof.stdout + proc_spoof.stderr)
            self.assertIn(
                "theorems missing from lean/src/NumenomicsPPL/Audit.lean",
                proc_spoof.stderr,
            )
            self.assertIn("NumenomicsPPL.ppl_ok", proc_spoof.stderr)

            # 3. Unknown library solution_module is rejected.
            cascade_audit.write_text(orig_cascade_audit, encoding="utf-8")
            (ppl_dir / "Audit.lean").write_text(
                "import NumenomicsPPL.Demo\n#print axioms NumenomicsPPL.ppl_ok\n#print axioms NumenomicsPPL.ppl_other\n",
                encoding="utf-8",
            )
            bad_spec = root / "comparator" / "PplDemo.json"
            spec_obj = json.loads(bad_spec.read_text(encoding="utf-8"))
            spec_obj["solution_module"] = "UnknownLib.Demo"
            bad_spec.write_text(json.dumps(spec_obj, indent=2) + "\n", encoding="utf-8")
            baseline["specs"]["PplDemo.json"]["module"] = "UnknownLib.Demo"
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")
            proc_unknown = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_unknown.returncode, 0, proc_unknown.stdout + proc_unknown.stderr)
            self.assertIn("unknown library 'UnknownLib'", proc_unknown.stderr)

    def test_numenomics_plan_audit_completeness_and_shrinkage(self) -> None:
        """`lean/plan/NumenomicsPlan` enforces completeness, unrecognized-file rejection, and anti-shrinkage."""
        with tempfile.TemporaryDirectory(prefix="pudding-plan-audit-") as tmp:
            root = pathlib.Path(tmp) / "repo"
            root.mkdir()
            base_sha = _init_synthetic_repo(root)

            plan_dir = root / "lean" / "plan" / "NumenomicsPlan"
            plan_dir.mkdir(parents=True)
            (root / "lean" / "plan" / "NumenomicsPlan.lean").write_text(
                "import NumenomicsPlan.Demo\nimport NumenomicsPlan.Audit\n",
                encoding="utf-8",
            )
            (plan_dir / "Demo.lean").write_text(
                "namespace NumenomicsPlan\ntheorem plan_a : True := trivial\ntheorem plan_b : True := trivial\nend NumenomicsPlan\n",
                encoding="utf-8",
            )
            plan_audit = plan_dir / "Audit.lean"
            plan_audit.write_text(
                "import NumenomicsPlan.Demo\n"
                "#print axioms NumenomicsPlan.plan_a\n"
                "#print axioms NumenomicsPlan.plan_b\n",
                encoding="utf-8",
            )
            _git(root, "add", "lean/plan")
            _git(root, "commit", "-m", "add NumenomicsPlan")
            plan_base_sha = _git(root, "rev-parse", "HEAD").strip()

            # 1. Clean NumenomicsPlan passes manifest, completeness, and shrinkage checks.
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    plan_base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # 2. Unlisted public theorem in lean/plan/NumenomicsPlan is rejected.
            (plan_dir / "Demo.lean").write_text(
                "namespace NumenomicsPlan\n"
                "theorem plan_a : True := trivial\n"
                "theorem plan_b : True := trivial\n"
                "theorem plan_unlisted : True := trivial\n"
                "end NumenomicsPlan\n",
                encoding="utf-8",
            )
            proc_unlisted = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    plan_base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_unlisted.returncode, 0, proc_unlisted.stdout + proc_unlisted.stderr)
            self.assertIn("NumenomicsPlan.plan_unlisted", proc_unlisted.stderr)

            # 3. Unrecognized file under lean/plan/ is rejected.
            (plan_dir / "Demo.lean").write_text(
                "namespace NumenomicsPlan\ntheorem plan_a : True := trivial\ntheorem plan_b : True := trivial\nend NumenomicsPlan\n",
                encoding="utf-8",
            )
            rogue = root / "lean" / "plan" / "Rogue.lean"
            rogue.write_text("theorem rogue : True := trivial\n", encoding="utf-8")
            proc_rogue = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    plan_base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_rogue.returncode, 0, proc_rogue.stdout + proc_rogue.stderr)
            self.assertIn("lean/plan/Rogue.lean", proc_rogue.stderr)
            rogue.unlink()

            # 4. Dropping a `#print axioms` line from lean/plan/NumenomicsPlan/Audit.lean fails shrinkage.
            (plan_dir / "Demo.lean").write_text(
                "namespace NumenomicsPlan\ntheorem plan_a : True := trivial\nend NumenomicsPlan\n",
                encoding="utf-8",
            )
            plan_audit.write_text(
                "import NumenomicsPlan.Demo\n#print axioms NumenomicsPlan.plan_a\n",
                encoding="utf-8",
            )
            proc_shrink = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    plan_base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_shrink.returncode, 0, proc_shrink.stdout + proc_shrink.stderr)
            self.assertIn("audit shrinkage", proc_shrink.stderr)
            self.assertIn("NumenomicsPlan.plan_b", proc_shrink.stderr)


class TestProofReport(unittest.TestCase):
    """Unit tests for `comparator/proofreport.py` TCB & doc-drift audit."""

    def test_live_report_and_json_mode(self) -> None:
        # On a PR adding brand-new specs, `"challenge_ref": "local"` is permitted until merged;
        # existing-spec local pins are already forbidden by test_repo_baseline_has_zero_local_pins_for_existing_specs.
        is_pr = bool(os.environ.get("PR_BASE_SHA")) or os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
        report = proofreport.build_report(REPO_ROOT, check_docs=True, allow_local_pins=is_pr)
        self.assertTrue(report["ok"], report)
        self.assertEqual(len(report["audits"]["files"]), 6)
        self.assertGreater(report["audits"]["combined_total"], 5000)
        self.assertEqual(
            report["audits"]["combined_total"],
            report["audits"]["lean_src_total"] + report["audits"]["lean_plan_total"],
        )
        if not is_pr:
            self.assertEqual(report["comparator"]["local_pin_count"], 0)
        self.assertTrue(report["scan_tokens"]["ok"])
        self.assertTrue(report["scan_tokens"]["partial_banned"])
        self.assertEqual(report["scan_tokens"]["partial_hits"]["lean/src"], 0)
        self.assertEqual(report["scan_tokens"]["partial_hits"]["lean/plan"], 0)
        self.assertEqual(report["scan_tokens"]["partial_hits"]["overlap"], 0)
        self.assertGreaterEqual(report["plan_validator"]["fixture_count"], 91)
        self.assertTrue(report["doc_parity"]["ok"], report["doc_parity"]["errors"])

        cli_args = [sys.executable, "-B", str(PROOFREPORT_PATH), "--root", str(REPO_ROOT), "--json", "--check-docs"]
        if is_pr:
            cli_args.append("--allow-local-pins")
        proc = _run(cli_args)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"])
        self.assertEqual(payload["audits"]["combined_total"], report["audits"]["combined_total"])

    def test_check_docs_catches_count_drift(self) -> None:
        report = proofreport.build_report(REPO_ROOT, check_docs=False)
        with tempfile.TemporaryDirectory(prefix="pudding-doc-drift-") as tmp:
            tmp_root = pathlib.Path(tmp)
            (tmp_root / "comparator").mkdir()
            for rel in ("README.md", "TRUSTED.md", "comparator/README.md"):
                shutil.copy2(REPO_ROOT / rel, tmp_root / rel)

            # Mutate the combined audited count in README.md and fixture count in TRUSTED.md.
            combined = report["audits"]["combined_total"]
            readme = (tmp_root / "README.md").read_text(encoding="utf-8")
            drifted_readme = readme.replace(
                f"**{combined:,} total audited declarations**",
                f"**{combined - 17:,} total audited declarations**",
                1,
            )
            self.assertNotEqual(readme, drifted_readme)
            (tmp_root / "README.md").write_text(drifted_readme, encoding="utf-8")

            fixtures = report["plan_validator"]["fixture_count"]
            trusted = (tmp_root / "TRUSTED.md").read_text(encoding="utf-8")
            drifted_trusted = trusted.replace(
                f"offline fixture suite (`{fixtures}` checks)",
                f"offline fixture suite (`{fixtures - 5}` checks)",
                1,
            )
            self.assertNotEqual(trusted, drifted_trusted)
            (tmp_root / "TRUSTED.md").write_text(drifted_trusted, encoding="utf-8")

            errors = proofreport.check_docs_parity(tmp_root, report)
            joined = "\n".join(errors)
            self.assertTrue(errors, "Expected doc drift errors")
            self.assertIn("README.md", joined)
            self.assertIn(f"doc={combined - 17:,}, live={combined:,}", joined)
            self.assertIn("TRUSTED.md", joined)
            self.assertIn(f"doc={fixtures - 5:,}, live={fixtures:,}", joined)

    def test_rejects_empty_specs_and_empty_docs(self) -> None:
        report = proofreport.build_report(REPO_ROOT, check_docs=False)
        with tempfile.TemporaryDirectory(prefix="pudding-empty-failclosed-") as tmp:
            tmp_root = pathlib.Path(tmp)
            (tmp_root / "comparator").mkdir()
            # 1. Missing or empty `specs` in baseline.json must fail closed.
            for payload in ("{}", '{"specs": {}}'):
                (tmp_root / "comparator" / "baseline.json").write_text(payload, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, "non-empty object"):
                    proofreport.collect_comparator_counts(tmp_root)

            # 2. Empty documentation files must fail `--check-docs` explicitly.
            for rel in ("README.md", "TRUSTED.md", "comparator/README.md"):
                (tmp_root / rel).write_text("", encoding="utf-8")
            errors = proofreport.check_docs_parity(tmp_root, report)
            joined = "\n".join(errors)
            self.assertIn("README.md: file is empty", joined)
            self.assertIn("TRUSTED.md: file is empty", joined)
            self.assertIn("comparator/README.md: file is empty", joined)

    def test_with_lean_linter_hook_parses_jsonl_and_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-mock-linter-") as tmp:
            tmp_dir = pathlib.Path(tmp)
            (tmp_dir / "lean").mkdir()
            fake_lake_dir = tmp_dir / "bin"
            fake_lake_dir.mkdir()
            fake_lake = fake_lake_dir / "lake"
            fake_lake.write_text("#!/usr/bin/env bash\nshift\nexec \"$@\"\n", encoding="utf-8")
            fake_lake.chmod(0o755)

            orig_path = os.environ.get("PATH", "")
            os.environ["PATH"] = f"{fake_lake_dir}{os.pathsep}{orig_path}"
            try:
                # 1. Exit 1 with valid JSONL finding parses cleanly.
                fake_ok = tmp_dir / "fake-linter-ok"
                fake_ok.write_text(
                    "#!/usr/bin/env python3\n"
                    "import json, sys\n"
                    'print(json.dumps({"check": "vacuous", "declaration": "Demo.t", "line": 7, "message": "trivial", "module": "Demo"}))\n'
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                fake_ok.chmod(0o755)
                ll = proofreport.run_lean_linter(tmp_dir, str(fake_ok), modules=("Demo",))
                self.assertEqual(ll["finding_count"], 1)
                self.assertEqual(ll["counts_by_check"], {"vacuous": 1})

                # 2. Exit 1 with empty stdout / stderr error MUST fail closed (never report 0 findings).
                fake_err = tmp_dir / "fake-linter-err"
                fake_err.write_text(
                    "#!/usr/bin/env python3\n"
                    "import sys\n"
                    'print("error: unknown check bogus", file=sys.stderr)\n'
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                fake_err.chmod(0o755)
                with self.assertRaisesRegex(RuntimeError, "exited 1 with no JSONL findings"):
                    proofreport.run_lean_linter(tmp_dir, str(fake_err), modules=("Demo",))

                # 3. Non-object JSONL line and empty modules fail closed.
                fake_bad_json = tmp_dir / "fake-linter-bad-json"
                fake_bad_json.write_text(
                    "#!/usr/bin/env python3\n"
                    "print('[1, 2, 3]')\n",
                    encoding="utf-8",
                )
                fake_bad_json.chmod(0o755)
                with self.assertRaisesRegex(RuntimeError, "must be an object"):
                    proofreport.run_lean_linter(tmp_dir, str(fake_bad_json), modules=("Demo",))

                with self.assertRaisesRegex(RuntimeError, "at least one non-empty module"):
                    proofreport.run_lean_linter(tmp_dir, str(fake_ok), modules=())
            finally:
                os.environ["PATH"] = orig_path


class TestMigrationLedgerAndShardingGates(unittest.TestCase):
    """Negative controls for migration_ledger.json, .olean shard calibration, and Cascade.* audit sub-targets."""

    def tearDown(self) -> None:
        verify.configure_paths(REPO_ROOT)

    def _ledger_path(self, root: pathlib.Path) -> pathlib.Path:
        p = root / "comparator" / "ledger" / "migration_ledger.json"
        p.parent.mkdir(parents=True, exist_ok=True)
        return p

    def test_repo_committed_migration_ledger_is_empty_and_strict_check_passes(self) -> None:
        ledger_path = COMPARATOR_DIR / "ledger" / "migration_ledger.json"
        self.assertTrue(ledger_path.is_file(), "Missing comparator/ledger/migration_ledger.json")
        verify.configure_paths(REPO_ROOT)
        ledger = verify.load_migration_ledger(ledger_path)
        self.assertEqual(ledger["schema_version"], 1)

        pr_base = _pr_base_ref()
        if pr_base is None:
            self.assertFalse(verify.ledger_is_active(ledger))
            self.assertEqual(ledger["base_sha"], "")
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(REPO_ROOT),
                    "--check-manifest-only",
                    "--forbid-local-pins",
                    "--forbid-active-migration",
                ]
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        else:
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(REPO_ROOT),
                    "--check-manifest-only",
                    "--base-ref",
                    pr_base,
                ]
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_pr_mode_active_ledger_passes_repo_and_trusted_gate_checks(self) -> None:
        """PRs carrying a valid base_sha-bound active migration ledger pass both repo-level gate tests."""
        wt_dir = pathlib.Path(tempfile.mkdtemp(prefix="pudding-pr-ledger-wt-"))
        try:
            _git(REPO_ROOT, "worktree", "add", "--detach", str(wt_dir), "HEAD")
            _git(wt_dir, "config", "user.email", "test@numenomics.local")
            _git(wt_dir, "config", "user.name", "Gate Test")

            # Add an unpinned helper module at the simulated PR base commit.
            extra_mod = wt_dir / "lean" / "src" / "Cascade" / "Transforms" / "TempPruneDemo.lean"
            extra_mod.write_text(
                "namespace Cascade.Transforms.TempPruneDemo\n"
                "theorem temp_demo_thm : True := trivial\n"
                "end Cascade.Transforms.TempPruneDemo\n",
                encoding="utf-8",
            )
            cascade_root = wt_dir / "lean" / "src" / "Cascade.lean"
            orig_cascade_root = cascade_root.read_text(encoding="utf-8")
            cascade_root.write_text(
                orig_cascade_root + "import Cascade.Transforms.TempPruneDemo\n",
                encoding="utf-8",
            )
            cascade_audit = wt_dir / "lean" / "src" / "Cascade" / "Audit.lean"
            orig_cascade_audit = cascade_audit.read_text(encoding="utf-8")
            cascade_audit.write_text(
                "import Cascade.Transforms.TempPruneDemo\n"
                + orig_cascade_audit
                + "#print axioms Cascade.Transforms.TempPruneDemo.temp_demo_thm\n",
                encoding="utf-8",
            )
            _git(wt_dir, "add", ".")
            _git(wt_dir, "-c", "core.hooksPath=/dev/null", "commit", "-m", "base commit with temp module")
            base_sha = _git(wt_dir, "rev-parse", "HEAD")

            # Simulate a PR removing TempPruneDemo with an active base_sha-bound migration ledger.
            extra_mod.unlink()
            cascade_root.write_text(orig_cascade_root, encoding="utf-8")
            cascade_audit.write_text(orig_cascade_audit, encoding="utf-8")
            self._ledger_path(wt_dir).write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": ["Cascade.Transforms.TempPruneDemo.temp_demo_thm"],
                                "reason": "Remove temporary helper module in PR",
                            }
                        ],
                        "authorized_spec_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )

            with (
                mock.patch.dict(os.environ, {"PR_BASE_SHA": base_sha}, clear=False),
                mock.patch.object(sys.modules[__name__], "REPO_ROOT", wt_dir),
                mock.patch.object(sys.modules[__name__], "COMPARATOR_DIR", wt_dir / "comparator"),
                mock.patch.object(sys.modules[__name__], "OVERLAP_DIR", wt_dir / "overlap"),
            ):
                self.test_repo_committed_migration_ledger_is_empty_and_strict_check_passes()
                TestComparatorPinAndManifestGates(
                    "test_trusted_gate_isolated_execution_outside_repo"
                ).test_trusted_gate_isolated_execution_outside_repo()
        finally:
            verify.configure_paths(REPO_ROOT)
            _run(["git", "-C", str(REPO_ROOT), "worktree", "remove", "--force", str(wt_dir)])
            if wt_dir.exists():
                shutil.rmtree(wt_dir, ignore_errors=True)

    def test_authorized_prunes_exact_passes_and_unlisted_drop_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-prune-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)

            # Add an unpinned module with 3 audited declarations at base_sha.
            extra_mod = root / "lean" / "src" / "Cascade" / "Transforms" / "Extra.lean"
            extra_mod.write_text(
                "namespace Cascade.Transforms.Extra\n"
                "theorem u1 : True := trivial\n"
                "theorem u2 : True := trivial\n"
                "theorem u3 : True := trivial\n"
                "end Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Transforms.Toy\nimport Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            audit_path = root / "lean" / "src" / "Cascade" / "Audit.lean"
            audit_path.write_text(
                "import Cascade.Transforms.Toy\n"
                "import Cascade.Transforms.Extra\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n"
                "#print axioms Cascade.Transforms.Extra.u1\n"
                "#print axioms Cascade.Transforms.Extra.u2\n"
                "#print axioms Cascade.Transforms.Extra.u3\n",
                encoding="utf-8",
            )
            _git(root, "add", ".")
            _git(root, "commit", "-m", "add extra unpinned decls")
            base_sha = _git(root, "rev-parse", "HEAD")

            # 1. Drop u1 cleanly with exact SHA-bound authorized_prunes entry -> PASSES.
            extra_mod.write_text(
                "namespace Cascade.Transforms.Extra\n"
                "theorem u2 : True := trivial\n"
                "theorem u3 : True := trivial\n"
                "end Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            audit_path.write_text(
                "import Cascade.Transforms.Toy\n"
                "import Cascade.Transforms.Extra\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n"
                "#print axioms Cascade.Transforms.Extra.u2\n"
                "#print axioms Cascade.Transforms.Extra.u3\n",
                encoding="utf-8",
            )
            ledger_path = self._ledger_path(root)
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": ["Cascade.Transforms.Extra.u1"],
                                "reason": "Remove superseded helper theorem u1",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # 2. Drop 1 extra unlisted declaration u2 -> FAILS CLOSED.
            extra_mod.write_text(
                "namespace Cascade.Transforms.Extra\n"
                "theorem u3 : True := trivial\n"
                "end Cascade.Transforms.Extra\n",
                encoding="utf-8",
            )
            audit_path.write_text(
                "import Cascade.Transforms.Toy\n"
                "import Cascade.Transforms.Extra\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n"
                "#print axioms Cascade.Transforms.Extra.u3\n",
                encoding="utf-8",
            )
            proc_extra = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_extra.returncode, 0, proc_extra.stdout + proc_extra.stderr)
            self.assertIn("audit shrinkage", proc_extra.stderr)
            self.assertIn("Cascade.Transforms.Extra.u2", proc_extra.stderr)

            # 3. Empty reason in authorized_prunes -> FAILS CLOSED.
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": [
                                    "Cascade.Transforms.Extra.u1",
                                    "Cascade.Transforms.Extra.u2",
                                ],
                                "reason": "   ",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_blank_reason = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_blank_reason.returncode, 0)
            self.assertIn("reason must be a non-empty string", proc_blank_reason.stderr)

    def test_authorized_spec_prunes_passes_exact_and_unlisted_spec_drop_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-spec-prune-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)

            # Commit a second pinned comparator spec `ExtraSpec.json`.
            extra_thm = ["Cascade.Transforms.ExtraSpec.e1"]
            (root / "lean" / "challenges" / "ComparatorChallenges" / "ExtraSpec.lean").write_text(
                "namespace Cascade.Transforms.ExtraSpec\ntheorem e1 : True := by sorry\nend Cascade.Transforms.ExtraSpec\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Transforms" / "ExtraSpec.lean").write_text(
                "namespace Cascade.Transforms.ExtraSpec\ntheorem e1 : True := trivial\nend Cascade.Transforms.ExtraSpec\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Transforms.Toy\nimport Cascade.Transforms.ExtraSpec\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Transforms.Toy\n"
                "import Cascade.Transforms.ExtraSpec\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n"
                "#print axioms Cascade.Transforms.ExtraSpec.e1\n",
                encoding="utf-8",
            )
            (root / "comparator" / "ExtraSpec.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.ExtraSpec",
                        "solution_module": "Cascade.Transforms.ExtraSpec",
                        "theorem_names": extra_thm,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"]["ExtraSpec.json"] = {
                "module": "Cascade.Transforms.ExtraSpec",
                "theorem_count": 1,
                "theorem_names_sha256": _sha256_names(extra_thm),
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")
            _git(root, "add", ".")
            _git(root, "commit", "-m", "add ExtraSpec")
            base_sha = _git(root, "rev-parse", "HEAD")

            # Remove ExtraSpec cleanly and authorize in migration_ledger.json.
            (root / "comparator" / "ExtraSpec.json").unlink()
            (root / "lean" / "challenges" / "ComparatorChallenges" / "ExtraSpec.lean").unlink()
            (root / "lean" / "src" / "Cascade" / "Transforms" / "ExtraSpec.lean").unlink()
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Transforms.Toy\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n",
                encoding="utf-8",
            )
            del baseline["specs"]["ExtraSpec.json"]
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            ledger_path = self._ledger_path(root)
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": extra_thm,
                                "reason": "Retire redundant ExtraSpec module",
                            }
                        ],
                        "authorized_spec_prunes": [
                            {
                                "spec": "ExtraSpec.json",
                                "reason": "Retire redundant ExtraSpec comparator spec",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # Removing authorized_spec_prunes entry while ExtraSpec.json is deleted -> FAILS CLOSED.
            ledger_data = json.loads(ledger_path.read_text(encoding="utf-8"))
            ledger_data["authorized_spec_prunes"] = []
            ledger_path.write_text(json.dumps(ledger_data, indent=2) + "\n", encoding="utf-8")
            proc_fail = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_fail.returncode, 0)
            self.assertIn("ExtraSpec.json: missing from comparator/", proc_fail.stderr)

    def test_mismatched_base_sha_missing_base_ref_and_malformed_schema_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-sha-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            ledger_path = self._ledger_path(root)

            # 1. Mismatched base_sha -> FAILS CLOSED.
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": "0" * 40,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": ["Cascade.Transforms.Toy.t1"],
                                "reason": "Test wrong base_sha",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_bad_sha = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_bad_sha.returncode, 0)
            self.assertIn("base_sha mismatch", proc_bad_sha.stderr)

            # 2. Matching base_sha but missing --base-ref CLI flag -> FAILS CLOSED.
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": ["Cascade.Transforms.Toy.t1"],
                                "reason": "Test missing --base-ref",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_no_ref = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_no_ref.returncode, 0)
            self.assertIn("require an explicit --base-ref", proc_no_ref.stderr)

            # 3. Malformed schema (unexpected key / wrong schema_version) -> FAILS CLOSED.
            for payload, expected_err in [
                (
                    {
                        "schema_version": 2,
                        "base_sha": "",
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [],
                    },
                    "unsupported schema_version",
                ),
                (
                    {
                        "schema_version": 1,
                        "base_sha": "",
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [],
                        "extra_field": True,
                    },
                    "unexpected key",
                ),
            ]:
                ledger_path.write_text(json.dumps(payload) + "\n", encoding="utf-8")
                proc_bad = _run(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        str(VERIFY_PATH),
                        "--repo-root",
                        str(root),
                        "--base-ref",
                        base_sha,
                        "--check-manifest-only",
                    ]
                )
                self.assertNotEqual(proc_bad.returncode, 0)
                self.assertIn(expected_err, proc_bad.stderr)

    def test_forbid_active_migration_rejects_nonempty_and_accepts_empty(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-forbid-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            ledger_path = self._ledger_path(root)

            # 1. Empty ledger passes --forbid-active-migration.
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": "",
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_empty = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                    "--forbid-active-migration",
                ]
            )
            self.assertEqual(proc_empty.returncode, 0, proc_empty.stdout + proc_empty.stderr)

            # 2. Active ledger is rejected by --forbid-active-migration even with matching base_sha.
            for field, entry in [
                (
                    "authorized_prunes",
                    {
                        "audit": "lean/src/Cascade/Audit.lean",
                        "decls": ["Cascade.Transforms.Toy.t1"],
                        "reason": "Active prune",
                    },
                ),
                (
                    "authorized_spec_prunes",
                    {"spec": "Toy.json", "reason": "Active spec prune"},
                ),
                (
                    "audit_moves",
                    {
                        "old_audit": "lean/src/Cascade/Audit.lean",
                        "new_audit": "lean/src/Foundations/Audit.lean",
                        "decls": ["Cascade.Transforms.Toy.t1"],
                    },
                ),
                (
                    "module_moves",
                    {
                        "old_spec": "Toy.json",
                        "new_spec": "Toy.json",
                        "old_module": "Cascade.Transforms.Toy",
                        "new_module": "Cascade.Kernels.Toy",
                    },
                ),
            ]:
                payload = {
                    "schema_version": 1,
                    "base_sha": base_sha,
                    "module_moves": [],
                    "audit_moves": [],
                    "authorized_prunes": [],
                    "authorized_spec_prunes": [],
                }
                payload[field] = [entry]
                ledger_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
                proc_active = _run(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        str(VERIFY_PATH),
                        "--repo-root",
                        str(root),
                        "--base-ref",
                        base_sha,
                        "--check-manifest-only",
                        "--forbid-active-migration",
                    ]
                )
                self.assertNotEqual(proc_active.returncode, 0, f"Expected failure for active {field}")
                self.assertIn("--forbid-active-migration", proc_active.stderr)

    def test_audit_moves_conservation_passes_and_missing_target_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-audit-move-") as tmp:
            root = pathlib.Path(tmp)
            _init_synthetic_repo(root)

            # Add an unpinned Cascade helper module + Foundations library at base_sha.
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Movable.lean").write_text(
                "namespace SharedHelper\n"
                "theorem m1 : True := trivial\n"
                "theorem m2 : True := trivial\n"
                "end SharedHelper\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Transforms.Toy\nimport Cascade.Transforms.Movable\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Transforms.Toy\n"
                "import Cascade.Transforms.Movable\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n"
                "#print axioms SharedHelper.m1\n"
                "#print axioms SharedHelper.m2\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Foundations").mkdir(parents=True)
            (root / "lean" / "src" / "Foundations.lean").write_text(
                "import Foundations.Base\nimport Foundations.Audit\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Foundations" / "Base.lean").write_text(
                "namespace Foundations\ntheorem f0 : True := trivial\nend Foundations\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Foundations" / "Audit.lean").write_text(
                "import Foundations.Base\n#print axioms Foundations.f0\n",
                encoding="utf-8",
            )
            _git(root, "add", ".")
            _git(root, "commit", "-m", "add Movable and Foundations")
            base_sha = _git(root, "rev-parse", "HEAD")

            # 1. Move SharedHelper.{m1, m2} from Cascade to Foundations with 1-for-1 conservation -> PASSES.
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Movable.lean").unlink()
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Transforms.Toy\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Foundations" / "Movable.lean").write_text(
                "namespace SharedHelper\n"
                "theorem m1 : True := trivial\n"
                "theorem m2 : True := trivial\n"
                "end SharedHelper\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Foundations.lean").write_text(
                "import Foundations.Base\nimport Foundations.Movable\nimport Foundations.Audit\n",
                encoding="utf-8",
            )
            found_audit = root / "lean" / "src" / "Foundations" / "Audit.lean"
            found_audit.write_text(
                "import Foundations.Base\n"
                "import Foundations.Movable\n"
                "#print axioms Foundations.f0\n"
                "#print axioms SharedHelper.m1\n"
                "#print axioms SharedHelper.m2\n",
                encoding="utf-8",
            )
            self._ledger_path(root).write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [
                            {
                                "old_audit": "lean/src/Cascade/Audit.lean",
                                "new_audit": "lean/src/Foundations/Audit.lean",
                                "decls": ["SharedHelper.m1", "SharedHelper.m2"],
                            }
                        ],
                        "authorized_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # 2. Drop SharedHelper.m2 from destination Foundations/Audit.lean -> FAILS CLOSED.
            (root / "lean" / "src" / "Foundations" / "Movable.lean").write_text(
                "namespace SharedHelper\ntheorem m1 : True := trivial\nend SharedHelper\n",
                encoding="utf-8",
            )
            found_audit.write_text(
                "import Foundations.Base\n"
                "import Foundations.Movable\n"
                "#print axioms Foundations.f0\n"
                "#print axioms SharedHelper.m1\n",
                encoding="utf-8",
            )
            proc_missing = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_missing.returncode, 0)
            self.assertIn("1-for-1 conservation violated", proc_missing.stderr)
            self.assertIn("SharedHelper.m2", proc_missing.stderr)

    def test_module_moves_accepts_valid_move_and_rejects_theorem_drop(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-mod-move-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)

            # Move Toy.json (Cascade.Transforms.Toy) -> MovedToy.json (Cascade.Kernels.MovedToy)
            # preserving both theorem names.
            (root / "comparator" / "Toy.json").unlink()
            (root / "lean" / "challenges" / "ComparatorChallenges" / "Toy.lean").unlink()
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean").unlink()

            (root / "lean" / "src" / "Cascade" / "Kernels").mkdir(parents=True)
            (root / "lean" / "src" / "Cascade" / "Kernels" / "MovedToy.lean").write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Kernels.MovedToy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Kernels.MovedToy\n"
                "#print axioms Cascade.Transforms.Toy.t1\n"
                "#print axioms Cascade.Transforms.Toy.t2\n",
                encoding="utf-8",
            )
            (root / "lean" / "challenges" / "ComparatorChallenges" / "MovedToy.lean").write_text(
                "namespace Cascade.Transforms.Toy\n"
                "theorem t1 : True := by sorry\n"
                "theorem t2 : True := by sorry\n"
                "end Cascade.Transforms.Toy\n",
                encoding="utf-8",
            )
            moved_thms = ["Cascade.Transforms.Toy.t1", "Cascade.Transforms.Toy.t2"]
            moved_spec_path = root / "comparator" / "MovedToy.json"
            moved_spec_path.write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.MovedToy",
                        "solution_module": "Cascade.Kernels.MovedToy",
                        "theorem_names": moved_thms,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"] = {
                "MovedToy.json": {
                    "module": "Cascade.Kernels.MovedToy",
                    "theorem_count": 2,
                    "theorem_names_sha256": _sha256_names(moved_thms),
                }
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            ledger_path = self._ledger_path(root)
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [
                            {
                                "old_spec": "Toy.json",
                                "new_spec": "MovedToy.json",
                                "old_module": "Cascade.Transforms.Toy",
                                "new_module": "Cascade.Kernels.MovedToy",
                            }
                        ],
                        "audit_moves": [],
                        "authorized_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )

            # 1. Valid move passes manifest validation and resolves base export from old_spec/old_module.
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            verify.configure_paths(root)
            trusted, local, resolved = verify.load_trusted_baseline(base_sha)
            ledger = verify.validate_migration_ledger(
                verify.load_migration_ledger(), base_sha=resolved, explicit_base_ref=True
            )
            overrides = verify.resolve_module_move_overrides(ledger, trusted, resolved)
            self.assertIn("MovedToy.json", overrides)
            self.assertEqual(overrides["MovedToy.json"][0], "Toy.json")
            self.assertEqual(overrides["MovedToy.json"][1]["solution_module"], "Cascade.Transforms.Toy")
            eff_ref = verify.effective_spec_challenge_ref(
                "MovedToy.json", trusted, local, resolved, True, move_by_new_spec=overrides
            )
            self.assertEqual(eff_ref, resolved)
            export_key = verify.compute_base_export_key(
                verify.load_local_specs(),
                trusted,
                local,
                resolved,
                True,
                challenge_overrides=overrides,
            )
            self.assertEqual(len(export_key), 64)

            # 2. Dropping a theorem during the move (even with updated baseline.json) -> FAILS CLOSED.
            dropped_thms = ["Cascade.Transforms.Toy.t1"]
            moved_spec_path.write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.MovedToy",
                        "solution_module": "Cascade.Kernels.MovedToy",
                        "theorem_names": dropped_thms,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline["specs"]["MovedToy.json"] = {
                "module": "Cascade.Kernels.MovedToy",
                "theorem_count": 1,
                "theorem_names_sha256": _sha256_names(dropped_thms),
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")
            proc_drop = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_drop.returncode, 0)
            self.assertIn("dropped theorem(s)", proc_drop.stderr)
            self.assertIn("Cascade.Transforms.Toy.t2", proc_drop.stderr)

    def test_module_moves_theorem_renames_valid_and_noninjective_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-ledger-rename-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)

            (root / "comparator" / "Toy.json").unlink()
            (root / "lean" / "challenges" / "ComparatorChallenges" / "Toy.lean").unlink()
            (root / "lean" / "src" / "Cascade" / "Transforms" / "Toy.lean").unlink()

            (root / "lean" / "src" / "Cascade" / "Kernels").mkdir(parents=True)
            (root / "lean" / "src" / "Cascade" / "Kernels" / "RenamedToy.lean").write_text(
                "namespace Cascade.Kernels.RenamedToy\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "end Cascade.Kernels.RenamedToy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade.lean").write_text(
                "import Cascade.Audit\nimport Cascade.Kernels.RenamedToy\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Kernels.RenamedToy\n"
                "#print axioms Cascade.Kernels.RenamedToy.t1\n"
                "#print axioms Cascade.Kernels.RenamedToy.t2\n",
                encoding="utf-8",
            )
            (root / "lean" / "challenges" / "ComparatorChallenges" / "RenamedToy.lean").write_text(
                "namespace Cascade.Kernels.RenamedToy\n"
                "theorem t1 : True := by sorry\n"
                "theorem t2 : True := by sorry\n"
                "end Cascade.Kernels.RenamedToy\n",
                encoding="utf-8",
            )
            new_thms = ["Cascade.Kernels.RenamedToy.t1", "Cascade.Kernels.RenamedToy.t2"]
            (root / "comparator" / "RenamedToy.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "ComparatorChallenges.RenamedToy",
                        "solution_module": "Cascade.Kernels.RenamedToy",
                        "theorem_names": new_thms,
                        "definition_names": [],
                        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                        "enable_nanoda": False,
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            baseline_path = root / "comparator" / "baseline.json"
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            baseline["specs"] = {
                "RenamedToy.json": {
                    "module": "Cascade.Kernels.RenamedToy",
                    "theorem_count": 2,
                    "theorem_names_sha256": _sha256_names(new_thms),
                }
            }
            baseline_path.write_text(json.dumps(baseline, indent=2) + "\n", encoding="utf-8")

            ledger_path = self._ledger_path(root)
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [
                            {
                                "old_spec": "Toy.json",
                                "new_spec": "RenamedToy.json",
                                "old_module": "Cascade.Transforms.Toy",
                                "new_module": "Cascade.Kernels.RenamedToy",
                                "theorem_renames": {
                                    "Cascade.Transforms.Toy.t1": "Cascade.Kernels.RenamedToy.t1",
                                    "Cascade.Transforms.Toy.t2": "Cascade.Kernels.RenamedToy.t2",
                                },
                            }
                        ],
                        "audit_moves": [],
                        "authorized_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_ok = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout + proc_ok.stderr)

            # Non-injective theorem_renames collapsing two theorems into one -> FAILS CLOSED.
            ledger_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [
                            {
                                "old_spec": "Toy.json",
                                "new_spec": "RenamedToy.json",
                                "old_module": "Cascade.Transforms.Toy",
                                "new_module": "Cascade.Kernels.RenamedToy",
                                "theorem_renames": {
                                    "Cascade.Transforms.Toy.t1": "Cascade.Kernels.RenamedToy.t1",
                                    "Cascade.Transforms.Toy.t2": "Cascade.Kernels.RenamedToy.t1",
                                },
                            }
                        ],
                        "audit_moves": [],
                        "authorized_prunes": [],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc_dup = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--base-ref",
                    base_sha,
                    "--check-manifest-only",
                ]
            )
            self.assertNotEqual(proc_dup.returncode, 0)
            self.assertIn("maps multiple theorems to", proc_dup.stderr)

    def test_olean_calibrated_shard_weights_and_offline_fallback(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pudding-olean-weight-") as tmp:
            root = pathlib.Path(tmp)
            verify.configure_paths(root)

            spec_a = {
                "solution_module": "Cascade.Kernels.UnrecordedHeavy",
                "theorem_names": [f"t{i}" for i in range(10)],
            }
            spec_b = {
                "solution_module": "Cascade.Kernels.UnrecordedHeavy2",
                "theorem_names": [f"u{i}" for i in range(10)],
            }
            spec_small = {
                "solution_module": "Cascade.Kernels.UnrecordedSmall",
                "theorem_names": ["s1", "s2"],
            }

            # 1. Offline fallback (no .olean files present): max(20, int(2 * n_thms)).
            self.assertEqual(verify.estimate_spec_weight("UnrecordedHeavy.json", spec_a), 20)
            self.assertEqual(
                verify.estimate_spec_weight(
                    "UnrecordedMedium.json",
                    {"solution_module": "Cascade.Kernels.M", "theorem_names": [f"m{i}" for i in range(25)]},
                ),
                50,
            )

            # 2. Known empirical spec weight is preserved unchanged.
            self.assertEqual(
                verify.estimate_spec_weight("PplKroneckerGpV010.json", spec_a),
                verify.SPEC_RUNTIME_WEIGHTS["PplKroneckerGpV010.json"],
            )

            # 3. With 2.0 MiB .olean artifacts present: max(20, int(45 * 2.0 + 1.2 * 10)) = 102.
            olean_dir = root / "lean" / ".lake" / "build" / "lib" / "lean" / "Cascade" / "Kernels"
            olean_dir.mkdir(parents=True)
            two_mb = b"\x00" * (2 * 1024 * 1024)
            (olean_dir / "UnrecordedHeavy.olean").write_bytes(two_mb)
            (olean_dir / "UnrecordedHeavy2.olean").write_bytes(two_mb)
            (olean_dir / "UnrecordedSmall.olean").write_bytes(b"\x00" * 1024)

            self.assertEqual(verify.estimate_spec_weight("UnrecordedHeavy.json", spec_a), 102)
            self.assertEqual(verify.estimate_spec_weight("UnrecordedSmall.json", spec_small), 20)

            # 4. LPT sharding separates the two 2 MiB heavy unknown specs onto different shards.
            items = [
                ("UnrecordedHeavy.json", spec_a),
                ("UnrecordedHeavy2.json", spec_b),
                ("UnrecordedSmall.json", spec_small),
            ]
            s1 = [n for n, _ in verify.select_shard(items, 1, 2)]
            s2 = [n for n, _ in verify.select_shard(items, 2, 2)]
            self.assertNotEqual(
                "UnrecordedHeavy.json" in s1,
                "UnrecordedHeavy2.json" in s1,
                f"Heavy .olean specs should split across shards: s1={s1}, s2={s2}",
            )
            self.assertEqual(sorted(s1 + s2), sorted(n for n, _ in items))

    def test_cascade_subtargets_partition_live_audit_zero_overlap_zero_omission(self) -> None:
        verify.configure_paths(REPO_ROOT)
        full_mods, full_decls = verify.load_audit_target_decls("Cascade")
        self.assertEqual(full_mods, ["Cascade"])
        self.assertGreater(len(full_decls), 0)

        parts = verify.partition_cascade_audit_decls()
        self.assertEqual(tuple(parts.keys()), verify.CASCADE_AUDIT_SUBTARGETS)

        seen: set[str] = set()
        total_count = 0
        for subtarget in verify.CASCADE_AUDIT_SUBTARGETS:
            mods, decls = verify.load_audit_target_decls(subtarget)
            self.assertGreater(len(decls), 0, f"Expected non-empty sub-target {subtarget}")
            self.assertGreater(len(mods), 0, f"Expected non-empty module list for {subtarget}")
            self.assertEqual(len(decls), len(set(decls)), f"Duplicate decls inside {subtarget}")
            overlap = seen & set(decls)
            self.assertEqual(overlap, set(), f"Overlap detected in {subtarget}: {sorted(overlap)[:10]}")
            seen.update(decls)
            total_count += len(decls)

        self.assertEqual(total_count, len(full_decls))
        self.assertEqual(seen, set(full_decls))

        # FloatLib dependency must be isolated to Cascade.Certificates.
        self.assertIn("Cascade.Certificates.FloatLibLogAddExp", parts["Cascade.Certificates"][0])
        for sub in ("Cascade.Kernels", "Cascade.Transforms", "Cascade.Bridges", "Cascade.Metrics", "Cascade.Other"):
            self.assertNotIn("Cascade.Certificates.FloatLibLogAddExp", parts[sub][0])
            self.assertNotIn("Cascade", parts[sub][0])

        # Existing top-level targets remain 100% backwards-compatible.
        for lib in ("Cascade", "Foundations", "Sbi", "NumenomicsPPL", "NumenomicsPlan"):
            mods, decls = verify.load_audit_target_decls(lib)
            self.assertEqual(mods, [lib])
            self.assertGreater(len(decls), 0)

    def test_single_line_multi_print_axioms_not_dropped_by_audit_target_loader(self) -> None:
        """Token-stream audit target loading must not drop a second `#print axioms` on the same line."""
        with tempfile.TemporaryDirectory(prefix="pudding-multiline-audit-") as tmp:
            root = pathlib.Path(tmp)
            (root / "lean" / "src" / "Cascade" / "Kernels").mkdir(parents=True)
            (root / "lean" / "src" / "Cascade" / "Kernels" / "A.lean").write_text(
                "namespace Cascade.Kernels.A\n"
                "theorem t1 : True := trivial\n"
                "theorem t2 : True := trivial\n"
                "end Cascade.Kernels.A\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Kernels.A\n"
                "#print axioms Cascade.Kernels.A.t1 #print axioms Cascade.Kernels.A.t2\n",
                encoding="utf-8",
            )
            verify.configure_paths(root)
            _, full_decls = verify.load_audit_target_decls("Cascade")
            self.assertEqual(full_decls, ["Cascade.Kernels.A.t1", "Cascade.Kernels.A.t2"])
            kern_mods, kern_decls = verify.load_audit_target_decls("Cascade.Kernels")
            self.assertEqual(kern_mods, ["Cascade.Kernels.A"])
            self.assertEqual(kern_decls, ["Cascade.Kernels.A.t1", "Cascade.Kernels.A.t2"])

    def test_unknown_cascade_domain_subdir_fails_closed(self) -> None:
        """Unrecognized `lean/src/Cascade/<NewDir>/` subdirectory must fail closed in partitioning."""
        with tempfile.TemporaryDirectory(prefix="pudding-unknown-subdir-") as tmp:
            root = pathlib.Path(tmp)
            (root / "lean" / "src" / "Cascade" / "Kernels").mkdir(parents=True)
            (root / "lean" / "src" / "Cascade" / "Unregistered").mkdir(parents=True)
            (root / "lean" / "src" / "Cascade" / "Kernels" / "A.lean").write_text(
                "namespace Cascade.Kernels.A\ntheorem t1 : True := trivial\nend Cascade.Kernels.A\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Unregistered" / "B.lean").write_text(
                "namespace Cascade.Unregistered.B\ntheorem u1 : True := trivial\nend Cascade.Unregistered.B\n",
                encoding="utf-8",
            )
            (root / "lean" / "src" / "Cascade" / "Audit.lean").write_text(
                "import Cascade.Kernels.A\n"
                "import Cascade.Unregistered.B\n"
                "#print axioms Cascade.Kernels.A.t1\n"
                "#print axioms Cascade.Unregistered.B.u1\n",
                encoding="utf-8",
            )
            verify.configure_paths(root)
            with self.assertRaisesRegex(RuntimeError, "Unrecognized Cascade domain subdirectory 'Unregistered'"):
                verify.partition_cascade_audit_decls()

    def test_forbid_active_migration_enforced_with_replay_audits(self) -> None:
        """`--forbid-active-migration` must fail closed before `--replay-audits` early return."""
        with tempfile.TemporaryDirectory(prefix="pudding-replay-forbid-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            self._ledger_path(root).write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "base_sha": base_sha,
                        "module_moves": [],
                        "audit_moves": [],
                        "authorized_prunes": [
                            {
                                "audit": "lean/src/Cascade/Audit.lean",
                                "decls": ["Cascade.Transforms.Toy.t1"],
                                "reason": "Active migration during replay",
                            }
                        ],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            proc = _run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(VERIFY_PATH),
                    "--repo-root",
                    str(root),
                    "--replay-audits",
                    "--audit-target",
                    "Cascade",
                    "--forbid-active-migration",
                ]
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("--forbid-active-migration", proc.stderr)

    def test_module_moves_theorem_renames_unknown_library_fails_closed(self) -> None:
        """`validate_audit_shrinkage` must fail closed if `module_moves.theorem_renames` references an unknown library."""
        with tempfile.TemporaryDirectory(prefix="pudding-unknown-lib-rename-") as tmp:
            root = pathlib.Path(tmp)
            base_sha = _init_synthetic_repo(root)
            verify.configure_paths(root)
            bad_ledger = {
                "schema_version": 1,
                "base_sha": base_sha,
                "module_moves": [
                    {
                        "old_spec": "Toy.json",
                        "new_spec": "MovedToy.json",
                        "old_module": "Cascade.Transforms.Toy",
                        "new_module": "UnknownLib.MovedToy",
                        "theorem_renames": {
                            "Cascade.Transforms.Toy.t1": "UnknownLib.MovedToy.t1",
                        },
                    }
                ],
                "audit_moves": [],
                "authorized_prunes": [],
                "authorized_spec_prunes": [],
            }
            with self.assertRaisesRegex(RuntimeError, "not in AUDIT_REPLAY_TARGETS"):
                verify.validate_audit_shrinkage(base_sha, migration_ledger=bad_ledger)


class TestLiveLeanComparatorMutants(unittest.TestCase):
    """End-to-end negative-control mutants executed against real Lean + `lake comparator` inside `bwrap`.

    Enabled via `--with-lean`. Operates exclusively on an isolated temporary git
    worktree so the repository checkout is never mutated.
    """

    wt_dir: pathlib.Path
    exports_dir: pathlib.Path
    base_sha: str
    orig_sol: str
    orig_chal: str
    orig_audit: str
    orig_baseline: str
    env: dict[str, str]

    @classmethod
    def setUpClass(cls) -> None:
        if not RUN_LIVE_LEAN_TESTS:
            raise unittest.SkipTest("Pass --with-lean to run live Lean/comparator mutation tests")

        cls.env = os.environ.copy()
        extra_paths = [
            str(pathlib.Path.home() / ".elan" / "bin"),
            str(pathlib.Path.home() / ".local" / "bin"),
        ]
        cls.env["PATH"] = ":".join(extra_paths + [cls.env.get("PATH", "")])
        if shutil.which("lake", path=cls.env["PATH"]) is None:
            raise RuntimeError("`lake` not found on PATH for --with-lean tests")
        if shutil.which("bwrap", path=cls.env["PATH"]) is None:
            raise RuntimeError("`bwrap` not found on PATH for --with-lean tests")

        cls.wt_dir = pathlib.Path(tempfile.mkdtemp(prefix="pudding-mutant-wt-"))
        cls.exports_dir = pathlib.Path(tempfile.mkdtemp(prefix="pudding-mutant-exports-"))
        try:
            cls.base_sha = _git(REPO_ROOT, "rev-parse", "HEAD")
            proc = _run(["git", "-C", str(REPO_ROOT), "worktree", "add", "--detach", str(cls.wt_dir), cls.base_sha])
            if proc.returncode != 0:
                raise RuntimeError(f"git worktree add failed: {proc.stderr}")

            # Seed .lake/packages from this checkout so no network fetch is needed.
            verify.configure_paths(REPO_ROOT)
            lean_wt = cls.wt_dir / "lean"
            if not verify.seed_worktree_packages(lean_wt):
                raise RuntimeError(
                    "Local lean/.lake/packages with Mathlib .oleans is required for --with-lean "
                    "(run `cd lean && lake exe cache get` first)"
                )

            # Build SelectedWindow once and export the immutable base challenge.
            build_proc = _run(
                ["lake", "build", "Cascade.Transforms.SelectedWindow"],
                cwd=lean_wt,
                env=cls.env,
                timeout=600,
            )
            if build_proc.returncode != 0:
                raise RuntimeError(f"lake build SelectedWindow failed:\n{build_proc.stderr}\n{build_proc.stdout}")

            spec = json.loads((COMPARATOR_DIR / "SelectedWindow.json").read_text(encoding="utf-8"))
            targets = verify.export_targets(spec)
            exp_path = cls.exports_dir / "SelectedWindow.ndjson"
            with exp_path.open("w", encoding="utf-8") as fh:
                exp_proc = subprocess.run(
                    ["lake", "env", "leanexport", "Cascade.Transforms.SelectedWindow", "--", *targets],
                    cwd=str(lean_wt),
                    env=cls.env,
                    stdout=fh,
                    stderr=subprocess.PIPE,
                    text=True,
                    timeout=600,
                )
            if exp_proc.returncode != 0 or exp_path.stat().st_size == 0:
                raise RuntimeError(f"leanexport SelectedWindow failed: {exp_proc.stderr}")

            cls.orig_sol = (lean_wt / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean").read_text(
                encoding="utf-8"
            )
            cls.orig_chal = (
                lean_wt / "challenges" / "ComparatorChallenges" / "SelectedWindow.lean"
            ).read_text(encoding="utf-8")
            cls.orig_audit = (lean_wt / "src" / "Cascade" / "Audit.lean").read_text(encoding="utf-8")
            cls.orig_baseline = (cls.wt_dir / "comparator" / "baseline.json").read_text(encoding="utf-8")
        except Exception:
            cls._cleanup()
            raise

    @classmethod
    def _cleanup(cls) -> None:
        if hasattr(cls, "wt_dir") and cls.wt_dir.exists():
            _run(["git", "-C", str(REPO_ROOT), "worktree", "remove", "--force", str(cls.wt_dir)])
            shutil.rmtree(cls.wt_dir, ignore_errors=True)
        if hasattr(cls, "exports_dir") and cls.exports_dir.exists():
            shutil.rmtree(cls.exports_dir, ignore_errors=True)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._cleanup()

    def tearDown(self) -> None:
        lean_wt = self.wt_dir / "lean"
        (lean_wt / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean").write_text(
            self.orig_sol, encoding="utf-8"
        )
        (lean_wt / "challenges" / "ComparatorChallenges" / "SelectedWindow.lean").write_text(
            self.orig_chal, encoding="utf-8"
        )
        (lean_wt / "src" / "Cascade" / "Audit.lean").write_text(self.orig_audit, encoding="utf-8")
        (self.wt_dir / "comparator" / "baseline.json").write_text(
            self.orig_baseline, encoding="utf-8"
        )
        _run(["git", "-C", str(self.wt_dir), "reset", "--hard", self.base_sha])

    def _run_verify(self, *extra_args: str) -> subprocess.CompletedProcess[str]:
        return _run(
            [
                sys.executable,
                "-I",
                "-B",
                str(VERIFY_PATH),
                "--repo-root",
                str(self.wt_dir),
                "--base-ref",
                self.base_sha,
                "--spec",
                "SelectedWindow",
                "--challenge-export-dir",
                str(self.exports_dir),
                "--jobs",
                "1",
                *extra_args,
            ],
            env=self.env,
            timeout=600,
        )

    def _weaken_geometric_levels_le(self, text: str, proof: str) -> str:
        target = (
            "theorem geometric_levels_le {q δ : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ) (n : ℕ) :\n"
            "    ∑ k : Fin n, δ * ((1 - q) * q ^ (k : ℕ)) ≤ δ := by"
        )
        idx = text.find(target)
        self.assertNotEqual(idx, -1, "Expected geometric_levels_le theorem header")
        prefix = text[:idx]
        return (
            prefix
            + "theorem geometric_levels_le {q δ : ℝ} (_hq : q ∈ Ico (0 : ℝ) 1) (_hδ : 0 ≤ δ) (_n : ℕ) :\n"
            + f"    True := {proof}\n\nend Cascade.Transforms.SelectedWindow\n"
        )

    def test_mutant_weakened_statement_rejected(self) -> None:
        sol_path = self.wt_dir / "lean" / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean"
        sol_path.write_text(self._weaken_geometric_levels_le(self.orig_sol, "trivial"), encoding="utf-8")

        proc = self._run_verify()
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("compare_statements", combined)

    def test_mutant_coedited_challenge_and_solution_rejected(self) -> None:
        """Co-editing BOTH challenge and solution identically MUST fail against pinned base ref."""
        sol_path = self.wt_dir / "lean" / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean"
        chal_path = self.wt_dir / "lean" / "challenges" / "ComparatorChallenges" / "SelectedWindow.lean"
        sol_path.write_text(self._weaken_geometric_levels_le(self.orig_sol, "trivial"), encoding="utf-8")
        chal_path.write_text(self._weaken_geometric_levels_le(self.orig_chal, "by sorry"), encoding="utf-8")

        proc = self._run_verify()
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("compare_statements", combined)

    def test_mutant_extra_axiom_rejected(self) -> None:
        """Proving the exact original statement using a custom axiom fails BOTH token scan and check_axioms."""
        sol_path = self.wt_dir / "lean" / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean"
        target = (
            "  rw [Fin.sum_univ_eq_sum_range (fun k => δ * ((1 - q) * q ^ k)), ← Finset.mul_sum,\n"
            "    ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]\n"
            "  exact mul_le_of_le_one_right hδ (sub_le_self _ (pow_nonneg hq.1 n))"
        )
        self.assertIn(target, self.orig_sol)
        mutated = self.orig_sol.replace(
            "theorem geometric_levels_le",
            "private axiom mutant_backdoor {P : Prop} : P\n\ntheorem geometric_levels_le",
        ).replace(target, "  exact mutant_backdoor")
        sol_path.write_text(mutated, encoding="utf-8")

        # 1. Token scanner catches `axiom`.
        self.assertIn("axiom", scan_tokens.scan_text(mutated))

        # 2. Comparator independently catches the unpermitted axiom via `check_axioms`.
        proc = self._run_verify()
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("check_axioms", combined)

    def test_mutant_hidden_sorry_rejected(self) -> None:
        """Hiding `sorryAx` after a fake block-comment opener in a string fails BOTH token scan and check_axioms."""
        sol_path = self.wt_dir / "lean" / "src" / "Cascade" / "Transforms" / "SelectedWindow.lean"
        target = (
            "  rw [Fin.sum_univ_eq_sum_range (fun k => δ * ((1 - q) * q ^ k)), ← Finset.mul_sum,\n"
            "    ← Finset.mul_sum, mul_comm (1 - q), geom_sum_mul_neg]\n"
            "  exact mul_le_of_le_one_right hδ (sub_le_self _ (pow_nonneg hq.1 n))"
        )
        self.assertIn(target, self.orig_sol)
        mutated = self.orig_sol.replace(
            "theorem geometric_levels_le",
            'private def _decoyMask : String := "/-"\n\ntheorem geometric_levels_le',
        ).replace(target, "  exact sorryAx _ false")
        sol_path.write_text(mutated, encoding="utf-8")

        # 1. Token scanner catches `sorryAx` even after `"/-"`.
        self.assertIn("sorryAx", scan_tokens.scan_text(mutated))

        # 2. Comparator independently rejects `sorryAx` via `check_axioms`.
        proc = self._run_verify()
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("check_axioms", combined)

    def test_mutant_dropped_audit_line_rejected(self) -> None:
        audit_path = self.wt_dir / "lean" / "src" / "Cascade" / "Audit.lean"
        line = "#print axioms Cascade.Transforms.SelectedWindow.geometric_levels_le\n"
        self.assertIn(line, self.orig_audit)
        audit_path.write_text(self.orig_audit.replace(line, ""), encoding="utf-8")

        proc = _run(
            [
                sys.executable,
                "-I",
                "-B",
                str(VERIFY_PATH),
                "--repo-root",
                str(self.wt_dir),
                "--base-ref",
                self.base_sha,
                "--check-manifest-only",
            ],
            env=self.env,
        )
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, combined)
        self.assertIn("theorems missing from Cascade/Audit.lean", combined)
        self.assertIn("Cascade.Transforms.SelectedWindow.geometric_levels_le", combined)


def main() -> int:
    global RUN_LIVE_LEAN_TESTS
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--with-lean",
        action="store_true",
        help="Also run end-to-end live Lean + `lake comparator` mutation tests inside an isolated temp worktree",
    )
    args, remaining = parser.parse_known_args()
    RUN_LIVE_LEAN_TESTS = args.with_lean

    unittest_argv = [sys.argv[0], *remaining]
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
