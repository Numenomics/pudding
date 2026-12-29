# Trusted Computing Base (TCB)

This document makes explicit what a green verification run on `Numenomics/pudding` trusts, what it checks independently, and what lies outside the proof kernel boundary.

## 1. Proof Checkers & Multi-Kernel Replay

- **Standard PR and `main` gate (`.github/workflows/verify.yml`, `.github/workflows/verify-ppl.yml`):**
  - Replays the **444 comparator-pinned theorems** (across 22 specs) inside `bwrap` with the official Lean `v4.37.0` C++ kernel (`Lean default`, pinned in [`lean/lean-toolchain`](lean/lean-toolchain)) against immutable base-revision exports.
  - Checks the remaining **2,785 audited declarations** across `Cascade`, `Foundations`, `Sbi`, and `NumenomicsPPL` (3,229 total declarations across all five `*Audit.lean` files) by compiling with Lean `v4.37.0`, verifying `#print axioms` output against the three standard axioms (`propext`, `Quot.sound`, `Classical.choice`), and scanning all source trees with `comparator/scan_tokens.py` (which forbids `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `opaque`, `implemented_by`, `extern`, `maxHeartbeats`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`, `#eval`, Lean metaprogramming/environment-mutation constructs — `\bLean\b`, `elab`, `*_elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `initialize`, `builtin_initialize`, `simproc`, `dsimproc`, `simproc_decl`, `addDecl*`, `modifyEnv`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `interpolatedStr` — interpolated/logging/trace calls — `<ident>!"..."`, `throwError*`, `throwNamed*`, `log{Info,Warning,Error,Named}*`, `trace[...]`, `dbg_trace` — and symlinks, plus an unconditional raw-text ban on `skipKernelTC`).
  - **Best-effort scanner vs. real soundness guarantee:** `comparator/scan_tokens.py` is **best-effort static defense-in-depth** — a lexical scanner cannot replicate Lean's full elaborator and macro expander. The real soundness guarantee is independent kernel replay outside the elaborator (`lake comparator` on PR/`main` for the 444 comparator theorems, and `lake comparator --paranoid` + `lake check --from-export --paranoid` across all 6 kernels for all 3,229 declarations in `.github/workflows/paranoid.yml`).
- **Independent multi-kernel replay (`.github/workflows/paranoid.yml`):**
  - Runs weekly (and on `workflow_dispatch`) with `lake comparator --paranoid` and `lake check --from-export --paranoid`.
  - In addition to `Lean default`, every proof export must be accepted by **all five** independent checkers bundled in Lean `v4.37.0`:
    1. `Lean paranoid` (`leanchecker-paranoid`)
    2. `lean4lean`
    3. `nanoda`
    4. `con-leche`
    5. `con-ron`
  - Covers both:
    - All 22 pinned comparator specifications (444 theorems) compared against their immutable base-revision challenge exports.
    - All 3,229 audited declarations across `Cascade`, `Foundations`, `Sbi`, and `NumenomicsPPL`, exported via `leanexport` and independently replayed through `lake check --from-export --paranoid`.

## 2. Exporter, Sandbox, and Dependency Manifest

- **Exporter (`leanexport`):** Bundled with the pinned Lean `v4.37.0` toolchain; converts compiled `.olean` artifacts into NDJSON proof exports for kernel replay and statement comparison.
- **Sandbox (`bubblewrap` / `bwrap`):** `lake comparator` and `lake check` execute untrusted solution builds, exports, and external kernels inside a `bwrap` sandbox with `/` mounted read-only, user home directories masked, only `.lake` writable, and an empty network namespace during build, export, and replay. `verify.py` rejects any report where `sandboxed` is not `true`.
- **Toolchain & package dependencies:** [`lean/lean-toolchain`](lean/lean-toolchain), [`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lake-manifest.json`](lean/lake-manifest.json), and upstream Mathlib/Lake dependencies are trusted. Any PR modifying these files triggers full comparator verification (fail-open change detection).

## 3. Verification Gate Scripts & Trusted Execution

- **Gate scripts:** [`comparator/verify.py`](comparator/verify.py), [`comparator/scan_tokens.py`](comparator/scan_tokens.py), [`comparator/baseline.json`](comparator/baseline.json), and the workflow definitions in `.github/workflows/`.
- **Trusted base-revision execution & ordering on PRs:**
  - On `pull_request` runs, `.github/workflows/verify.yml` and `.github/workflows/verify-ppl.yml` extract `comparator/verify.py` and `comparator/scan_tokens.py` from `github.event.pull_request.base.sha` into a runner-temp directory outside the PR checkout (`chmod 0444`), failing closed if extraction from `base.sha` fails, record their SHA-256 hashes in immutable workflow step outputs, and execute all static checks (`verify.py --check-manifest-only` and `scan_tokens.py scan`) with `python3 -I -B` **before any untrusted PR code** (`lake build`, `overlap/audit_receipt.py`, or `comparator/test_gates.py`) runs.
  - After `lake build`, post-build verification re-extracts `scan_tokens.py` from `github.event.pull_request.base.sha` into a fresh temporary directory, verifies its SHA-256 against the pre-build immutable step output, re-scans the Lean source tree, and verifies `#print axioms` outputs. Note that this single-job re-extraction is **defense-in-depth**, not complete OS/process isolation: because untrusted PR builds share the same runner environment (e.g., `GITHUB_ENV` / `BASH_ENV`), full untrusted-PR build isolation requires splitting untrusted compilation and verification into separate jobs (tracked as a follow-up item).
  - `verify.py` loads `comparator/baseline.json` from `--base-ref` (not the PR checkout) and resolves any spec whose challenge file exists at `--base-ref` from the immutable base commit SHA. `"challenge_ref": "local"` is only permitted for brand-new specs whose challenge file does not yet exist at `--base-ref`, and all 22 merged specs in `comparator/baseline.json` are pinned to merged commit SHAs.
- **GitHub Actions workflow & `CODEOWNERS` boundary:** On same-repo `pull_request` events, GitHub Actions executes `.github/workflows/*.yml` from the PR head branch. Manual review via [`.github/CODEOWNERS`](.github/CODEOWNERS) guards changes to workflow YAML, gate scripts, Lean toolchain/manifests, `overlap/` checkers, and `*Audit.lean` files — **note that `CODEOWNERS` is advisory unless GitHub branch protection / repository rulesets on `main` enforce "Require review from Code Owners" and disallow self-approval/bypass**.
- **Negative-control mutation suite:** [`comparator/test_gates.py`](comparator/test_gates.py) verifies that the gates reject weakened statements, co-edited challenge+solution pairs, extra axioms, hidden `sorry`/`sorryAx` (including raw-string `r"\"`, guillemet `«/-»`, bang-string/interpolation `k!`/`println!`/`panic!`/`logInfo`/`throwError*`/`throwNamed*`, `elab`/`command_elab`+`addDecl*`, and symlink traversal bypasses), `set_option debug.skipKernelTC true`, `#eval`/`run_meta`/`run_elab`/`run_tac`, and dropped audit lines for the expected diagnostic reasons.

## 4. `slean` PR Fast Path (`verify-ppl.yml`)

- On `pull_request` events affecting `NumenomicsPPL`, `.github/workflows/verify-ppl.yml` may build with `vjeux/slean` (a third-party fast Lean compiler fork) for low-latency PR feedback, falling back to stock Lean `v4.37.0` if no matching release is available.
- **`slean` is not part of the authoritative TCB:**
  - On pushes to `main` that match the workflow paths, `lean-main` uses the official stock `leanprover/lean4:v4.37.0` toolchain to verify the full `NumenomicsPPL/Audit.lean` axiom output. The gate requires 13 named declarations covering nine certified `SoundRewrite` passes, residual composition, and three dense GP results (fiber preservation, Matheron reconstruction and the marginal derivative).
  - `.github/workflows/paranoid.yml` independently replays all audited `NumenomicsPPL` declarations with `lake check --from-export --paranoid` across all 6 kernels.

## 5. Separate Hypergraph Reduction (`overlap/`)

- The finite-alphabet projection and rounding proofs in [`overlap/`](overlap/README.md) target Lean `v4.24.0` to match their upstream dependency.
- Regular CI validates source SHA-256 hashes, declaration counts, and recorded replay receipts offline via [`overlap/audit_receipt.py`](overlap/audit_receipt.py) and scans `overlap/*.lean` with `comparator/scan_tokens.py`.

## 6. Out of Scope: The Rust-to-Lean Modeling Gap

- **What Lean proves:** Mathematical properties of formalized models (real-valued densities, measures, matrices, transition kernels, idealized IR ASTs) corresponding to algorithms implemented in [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics) and [`Numenomics/apin`](https://github.com/Numenomics/apin).
- **What Lean does *not* prove automatically:**
  - That Rust source code in `numenomics` or `apin` refines the Lean mathematical definitions without translation bugs, indexing mistakes, or missing preconditions.
  - That IEEE-754 `f64` floating-point execution matches exact real (`ℝ`) arithmetic, except where explicit rounding, interval, or perturbation bounds are formalized (e.g., `CertFloatingPoint`, `DekkerDoubleFloat`, `DekkerFastTwoSumFaithful`, `FpRewrite`, `NumericalKernels`).
  - That WGSL shader compilation preserves the written parenthesization of `b - (s - a)` without algebraic reassociation or FMA fusion under WGSL §15.7; `DekkerDoubleFloat` and `DekkerFastTwoSumFaithful` assume non-reassociation and no FMA fusion (not yet tested empirically on GPU hardware; a real-adapter WGSL probe is proposed in `numenomics#320`). Furthermore, these results assume an unbounded exponent (`Fmt p` — no subnormals, flush-to-zero, overflow, or NaN), `IsFaithful` models any deterministic, value-dependent faithful choice of bracketing float (not independent per-operation rounding of equal exact values), exactness theorems (`DekkerDoubleFloat` and `quickTwoSum_exact_of_ulpGrid`) require round-to-nearest (`IsRN`) which WGSL §15.7 does not guarantee (under faithful rounding only the stated explicit `O(u²)` bounds hold), and faithful-rounding coverage is currently for `df_add` only (`df_two_prod` and `df_mul` are not yet proved under faithful rounding).
  - That a theorem statement in `lean/challenges/ComparatorChallenges/*.lean` or `lean/src/*/Specs/*.lean` captures the intended mathematical meaning rather than a vacuous or overly weak specification.
- **Mitigations outside this TCB:** Specification review by humans, pinned challenge baselines preventing silent statement drift, deductive Rust MIR verification (`cargo-anneal`), dynamic memory/UB checks (Miri), and property/differential tests in `numenomics`.
