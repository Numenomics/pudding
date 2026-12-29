# Trusted Computing Base (TCB)

This document makes explicit what a green verification run on `Numenomics/pudding` trusts, what it checks independently, and what lies outside the proof kernel boundary.

## 1. Proof Checkers & Multi-Kernel Replay

- **Standard PR and `main` gate (`.github/workflows/verify.yml`, `.github/workflows/verify-ppl.yml`):**
  - Replays proofs with the official Lean `v4.37.0` C++ kernel (`Lean default`, pinned in [`lean/lean-toolchain`](lean/lean-toolchain)).
  - Enforces that every audited theorem and comparator specification depends strictly on the three standard Lean/Mathlib axioms: `propext`, `Quot.sound`, and `Classical.choice`. No custom axioms, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` are permitted.
- **Independent multi-kernel replay (`.github/workflows/paranoid.yml`):**
  - Runs weekly (and on `workflow_dispatch`) with `lake comparator --paranoid` and `lake check --from-export --paranoid`.
  - In addition to `Lean default`, every proof export must be accepted by **all five** independent checkers bundled in Lean `v4.37.0`:
    1. `leanchecker-paranoid`
    2. `lean4lean`
    3. `nanoda`
    4. `con-leche`
    5. `con-ron`
  - Covers both:
    - All 22 pinned comparator specifications (444 theorems) compared against their immutable base-revision challenge exports.
    - All audited declarations across `Cascade`, `Foundations`, `Sbi`, and `NumenomicsPPL` (2,892 declarations across all five `Audit.lean` files), exported via `leanexport` and independently replayed through `lake check --from-export --paranoid`.

## 2. Exporter, Sandbox, and Dependency Manifest

- **Exporter (`leanexport`):** Bundled with the pinned Lean `v4.37.0` toolchain; converts compiled `.olean` artifacts into NDJSON proof exports for kernel replay and statement comparison.
- **Sandbox (`bubblewrap` / `bwrap`):** `lake comparator` and `lake check` execute untrusted solution builds, exports, and external kernels inside a `bwrap` sandbox with `/` mounted read-only, user home directories masked, only `.lake` writable, and an empty network namespace during build, export, and replay. `verify.py` rejects any report where `sandboxed` is not `true`.
- **Toolchain & package dependencies:** [`lean/lean-toolchain`](lean/lean-toolchain), [`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lake-manifest.json`](lean/lake-manifest.json), and upstream Mathlib/Lake dependencies are trusted. Any PR modifying these files triggers full comparator verification (fail-open change detection).

## 3. Verification Gate Scripts & Trusted Execution

- **Gate scripts:** [`comparator/verify.py`](comparator/verify.py), [`comparator/scan_tokens.py`](comparator/scan_tokens.py), [`comparator/baseline.json`](comparator/baseline.json), and the workflow definitions in `.github/workflows/`.
- **Trusted base-revision execution on PRs:**
  - On `pull_request` runs, `.github/workflows/verify.yml` and `.github/workflows/verify-ppl.yml` extract `comparator/verify.py` and `comparator/scan_tokens.py` from `github.event.pull_request.base.sha` into a runner-temp directory outside the PR checkout and execute them with `python3 -I -B` (isolated mode so the PR working tree cannot shadow stdlib or gate modules).
  - `verify.py` loads `comparator/baseline.json` from `--base-ref` (not the PR checkout) and resolves any spec whose challenge file exists at `--base-ref` from the immutable base commit SHA. `"challenge_ref": "local"` is only permitted for brand-new specs whose challenge file does not yet exist at `--base-ref`, and all 22 merged specs in `comparator/baseline.json` are pinned to merged commit SHAs.
- **GitHub Actions workflow boundary:** On same-repo `pull_request` events, GitHub Actions executes `.github/workflows/*.yml` from the PR head branch. Manual review via [`.github/CODEOWNERS`](.github/CODEOWNERS) and branch protection is therefore required to guard changes to workflow YAML and gate scripts themselves.
- **Negative-control mutation suite:** [`comparator/test_gates.py`](comparator/test_gates.py) verifies that the gates reject weakened statements, co-edited challenge+solution pairs, extra axioms, hidden `sorry`/`sorryAx` (including string/comment-delimiter edge cases), and dropped audit lines for the expected diagnostic reasons.

## 4. `slean` PR Fast Path (`verify-ppl.yml`)

- On `pull_request` events affecting `NumenomicsPPL`, `.github/workflows/verify-ppl.yml` may build with `vjeux/slean` (a third-party fast Lean compiler fork) for low-latency PR feedback, falling back to stock Lean `v4.37.0` if no matching release is available.
- **`slean` is not part of the authoritative TCB:**
  - Every push to `main` runs `lean-main` with the official stock `leanprover/lean4:v4.37.0` toolchain and verifies the full `NumenomicsPPL/Audit.lean` axiom output (including all 8 certified `SoundRewrite` passes).
  - `.github/workflows/paranoid.yml` independently replays all audited `NumenomicsPPL` declarations with `lake check --from-export --paranoid` across all 6 kernels.

## 5. Separate Hypergraph Reduction (`overlap/`)

- The finite-alphabet projection and rounding proofs in [`overlap/`](overlap/README.md) target Lean `v4.24.0` to match their upstream dependency.
- Regular CI validates source SHA-256 hashes, declaration counts, and recorded replay receipts offline via [`overlap/audit_receipt.py`](overlap/audit_receipt.py) and scans `overlap/*.lean` with `comparator/scan_tokens.py`.

## 6. Out of Scope: The Rust-to-Lean Modeling Gap

- **What Lean proves:** Mathematical properties of formalized models (real-valued densities, measures, matrices, transition kernels, idealized IR ASTs) corresponding to algorithms implemented in [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics) and [`Numenomics/apin`](https://github.com/Numenomics/apin).
- **What Lean does *not* prove automatically:**
  - That Rust source code in `numenomics` or `apin` refines the Lean mathematical definitions without translation bugs, indexing mistakes, or missing preconditions.
  - That IEEE-754 `f64` floating-point execution matches exact real (`ℝ`) arithmetic, except where explicit rounding, interval, or perturbation bounds are formalized (e.g., `CertFloatingPoint`, `DekkerDoubleFloat`, `FpRewrite`, `NumericalKernels`).
  - That a theorem statement in `lean/challenges/ComparatorChallenges/*.lean` or `lean/src/*/Specs/*.lean` captures the intended mathematical meaning rather than a vacuous or overly weak specification.
- **Mitigations outside this TCB:** Specification review by humans, pinned challenge baselines preventing silent statement drift, deductive Rust MIR verification (`cargo-anneal`), dynamic memory/UB checks (Miri), and property/differential tests in `numenomics`.
