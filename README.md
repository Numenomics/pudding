# Pudding

*The proof is in the pudding.* Mechanized Lean 4 Mathlib mathematical proofs for [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics), [`Numenomics/apin`](https://github.com/Numenomics/apin), and the [Numenomics research papers](https://papers.numenomics.com).

> Deductive MIR verification (`cargo-anneal`) and dynamic memory/concurrency checks (Miri) live directly alongside the Rust source in [`numenomics/crates/numenomics-kernels`](https://github.com/Numenomics/numenomics/tree/main/crates/numenomics-kernels).

## Verify in 2 minutes

Everything a skeptic needs to audit the proof base and Trusted Computing Base (TCB):

- **[`TRUSTED.md`](TRUSTED.md) — Explicit Trusted Computing Base:**
  - **5,668 total audited declarations** across six `*Audit.lean` files: **5,322 `lean/src/` declarations** (`Cascade` 3,058, `Foundations` 690, `Sbi` 131 + 61, `NumenomicsPPL` 1,382) — including **1,789 comparator-pinned theorems across 58 specs** (`Cascade` 610 across 24 specs, `NumenomicsPPL` 990 across 24 specs, `Sbi` 189 across 10 specs; 52/58 passing direct `ComparatorChallenges.*` replay and 58/58 passing pinned base-ref `verify.py`) pinned in [`comparator/baseline.json`](comparator/baseline.json), with 3,533 outside the comparator specs — plus **346 declarations** in [`lean/plan/NumenomicsPlan/Audit.lean`](lean/plan/NumenomicsPlan/Audit.lean) covering the verified `plan_validator` executable (`122` fixture checks) and inference-plan/rewrite-witness/differential-reference/SBI-contract checkers. CI fails closed on any unlisted public `theorem`/`lemma`, any unimported `.lean` module across all five libraries (`lean/src/` and `lean/plan/`), or any dropped `#print axioms` declaration (audit shrinkage) vs `PR_BASE_SHA`.
  - **Fail-closed `PR_BASE_SHA` extraction:** On PRs, [`.github/workflows/verify.yml`](.github/workflows/verify.yml) and [`.github/workflows/verify-ppl.yml`](.github/workflows/verify-ppl.yml) extract [`comparator/verify.py`](comparator/verify.py), [`comparator/scan_tokens.py`](comparator/scan_tokens.py), [`overlap/audit_receipt.py`](overlap/audit_receipt.py), and [`overlap/check.py`](overlap/check.py) from `github.event.pull_request.base.sha` into a read-only runner-temp directory outside the PR checkout (failing closed if extraction fails) and run static manifest/completeness/shrinkage checks, token scans, and base-pinned `overlap/` receipt checks before any untrusted PR build.
  - **Static token & metaprogramming scanner:** [`comparator/scan_tokens.py`](comparator/scan_tokens.py) rejects `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `native`/`+native`, `bv_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, `extern`, `maxHeartbeats`, `ofReduceBool`, `trustCompiler`, `skipKernelTC`, `proofAsSorry`, `byAsSorry`, `terminalTacticsAsSorry`, `sorryAsAxiom`, `debug.*`, `warn.*`, `linter.sorry`, `#eval`, `#guard_msgs`/`guard_msgs`, `#guard`, `#check_failure`, `#exit`, custom syntax/notation (`notation`, `notation3`, `infix*`, `prefix`, `postfix`, `binder_predicate`), Lean metaprogramming / IO / environment-mutation constructs (`\bLean\b`, `\bIO\b`, `BaseIO`, `EIO`, `timeit`, `allocprof`, `elab`, `*_elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `initialize`, `builtin_initialize`, balanced-bracket `@[... init / builtin_init / norm_num / positivity ...]` and `attribute [... ...]`, `*simproc*`, `grind_propagator`, `NormNumExt`, `PositivityExt`, `addDecl*`, `modifyEnv`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `interpolatedStr`), interpolated/logging/trace calls, isolated `\r`, unterminated/ambiguous lexer constructs, and symlinks as defense-in-depth alongside independent kernel replay.
- **[`lean/src/NumenomicsPPL/`](lean/src/NumenomicsPPL/), [`lean/plan/NumenomicsPlan/`](lean/plan/NumenomicsPlan/) & [`.github/workflows/verify-ppl.yml`](.github/workflows/verify-ppl.yml) — Compiler rewrite soundness & plan validator:**
  - Certified `SoundRewrite` passes covering **HMM** marginalization & LOO deletion (`HmmMarginal.lean`, `HmmTimeVarying.lean`), **LogQuad** conjugate block elimination (`LogQuad.lean`, `LogQuadMv.lean`, `LogQuadNonCentered.lean`, `LogQuadMultiObsMasked.lean`), **Dense GP** (`#186`: `DenseGp.lean`, `DenseGpDensity.lean`, `DenseGpKernel.lean`, `DenseGpMatheron.lean`, `DenseGpDerivative.lean`), **HSGP / Woodbury / Tridiagonal SSM** (`HoistedGramHsgp.lean`, `WoodburyMatVecDot.lean`, `TridiagonalSsm.lean`), **Residual Composition** (`ResidualComposition.lean`), **Non-Centering** (`NonCenter.lean`), `v0.10.0` samplers, bijectors, truncation/censoring, distributions, structural passes, Kronecker/Matérn GP PSD, and Omelyan-MN2 symplectic invariance (`V010MixtureImhSuwaTodo.lean`, `V010MamsGuard.lean`, `V010EllipticalAsis.lean`, `BijectorsV010.lean`, `TruncCensSoundness.lean`, `DistributionsV010.lean`, `V010StructuralPasses.lean`, `KroneckerGpV010.lean`, `V010OmelyanSymplectic.lean`), concrete non-vacuity witnesses (`VacuityWitnesses.lean`), `v0.11.0` optional-stopping, adaptive-horizon `target_ess`, `AutoTopology`, `DiscardAndDouble`, `W=4` lockstep product invariance, `MN2` isokinetic MAMS rollout, and nested-$\widehat{R}$ decomposition (`V011TargetEssStopping.lean`), 1D/2D circulant spectral whitening, periodic FAHMC preconditioning, and Student-t-dominated 3rd-order skew-t Edgeworth proposals (`V011CirculantSkewT.lean`), `Spin+(D, 1)` cancellation-free conformal Möbius bijections and stereographic conformal MAMS (`V011ConformalMobius.lean`), neural MCMC exactness for `EpistemicBarker1NFE` Householder-rotated defensive mixtures, `Indep-MTM` $K$-try reuse, and `FreezeGuard` rotated Householder-HMC (`V011NeuralMcmc.lean`), IFT VJP + BDF1/BDF2 A-stability/L-stability + exact 1D Otsu decomposition + `Rank1Batch` SYRK/GEMM equivalence (`V011IftOtsu.lean`), and PFN v2 row-permutation-invariant Mesa-Newton SPD/Cholesky whitening, `asinh`-bounded bijective affine coupling flows, Schur-complement Student-t scale-mixture laws, and dyadic split-conformal rank bounds (`V011PfnV2SchurMesa.lean`).
  - PRs use `slean` for fast feedback (non-authoritative); pushes to `main` verify the full `NumenomicsPPL/Audit.lean` (1,382 declarations, requiring 13 named soundness theorems) and `lean/plan/NumenomicsPlan/Audit.lean` (346 declarations, requiring 39 named plan/witness/contract/diff-ref/SBI soundness theorems, plus the `plan_validator` offline CI suite with 122 fixture checks) with stock Lean `v4.37.0`.
- **[`.github/workflows/paranoid.yml`](.github/workflows/paranoid.yml) — Independent multi-kernel replay (`--paranoid`):**
  - Runs weekly (Sunday 04:00 UTC) and on `workflow_dispatch` inside `bwrap` sandboxes (read-only `/`, no network). Replays all 58 comparator specs (1,789 theorems) via `lake comparator --paranoid`, all 5,668 audited declarations across all five libraries (`lean/src/` and `lean/plan/`) via `lake check --from-export --paranoid`, and the full negative-control mutation suite (`comparator/test_gates.py --with-lean`).
  - In addition to `Lean default` (Lean `v4.37.0` C++ kernel), every export must pass all five independent checkers bundled in Lean `v4.37.0`: `Lean paranoid` (`leanchecker-paranoid`), `lean4lean`, `nanoda`, `con-leche`, and `con-ron`.

### Local 1-command replay

`--check-manifest-only` and offline `test_gates.py` run in seconds. The `--paranoid` kernel replays require Lean/`elan` plus `cd lean && lake exe cache get` (and `bwrap` on Linux) and take longer.

```bash
# Single-command TCB & doc-count drift audit
python3 -B comparator/proofreport.py --check-docs

# Fast offline check of baseline pins, spec policies, challenge files, and Audit.lean coverage
python3 -B comparator/verify.py --check-manifest-only

# Multi-kernel --paranoid replay of a single comparator spec (requires bwrap on Linux)
python3 -B comparator/verify.py --paranoid --spec DiscoveryScreen

# Multi-kernel --paranoid replay of all 5,668 audited declarations across all five libraries
python3 -B comparator/verify.py --replay-audits --paranoid --timeout 9000

# Negative-control mutation suite (add --with-lean for live lake comparator mutants)
python3 -B comparator/test_gates.py
```

See [`comparator/README.md`](comparator/README.md) for the full 58-spec table, base-ref challenge exports, and manual `leanexport` / `lake check` commands.

## Lean 4 libraries (`lean/src/`)

The four libraries use Lean and Mathlib `v4.37.0`.

- **`Cascade`** (`lean/src/Cascade/`):
  - `Transforms/` — Multi-driver CGTT bijections, [rank bounds for individual and stacked Hessian commutators](lean/src/Cascade/Transforms/DiscoveryScreen.lean), rotation-equivariant third-derivative Gram driver recovery and Gaussian $\chi^2$ threshold (`ConditionalGaussianRisk`), funnel pullbacks, affine/shear maps, triangular Gaussian back solves and SV precision (`SparseGaussian`), implicit Laplace transport, wall/ordinal charts, Schur hoisting, Girsanov–Wiener reductions, and one-sided bridge `log Z` evidence bounds, tilted Gaussian moments, and Student-t Gamma ratio shifts (`OneSidedBridgeEvidence`, pure Mathlib adapted from `constantterm/gln@9924a353`, Apache-2.0).
  - `Metrics/` — Statistical Fisher metric promotion, clipped generalized-eigenvalue spectral damping, and capped warmup guards (`FisherDamping`), plus generalized SPD unitriangular LDL factorization and rank-free Gram orthogonal equivalence (`SpdLdlGram`, pure Mathlib adapted from `constantterm/gln@9924a353`, Apache-2.0).
  - `Kernels/` — Split-harmonic `ROW-MHMC` antithetic windows, WALNUTS and NUTS orbit composition, randomized non-finite-trial skipping WALNUTS with variable-depth stopped doubling tree invariance (`SkippingWalnuts`) and its general SPD inverse-mass + parameterized palindromic `OmelyanMn2` lift with discharged multivariate correlated Gaussian momentum refresh (`SkippingWalnutsGeneralMetric`), MAMS spherical geometry, symmetric rapidity saturation guard, and frozen LAPS-warmup post-warmup invariance (`MamsRapidityGuard`), delayed acceptance, Suwa–Todo lifting, Sticky Zig-Zag and SPDMP generators, `CDO-Kinetic` flows, and Block CSIR.
  - `Bridges/` — `C^2` radial tail-lightening multi-chart DEO bridges, waste-free tempered SMC and Feynman–Kac unbiasedness, `StateGraph` MBAR/GLS cycle holonomy (`CycleGraphHolonomy`), coupled $L$-lag telescoping and censoring limits (`CoupledCensoring`), defensive importance sampling, and Philox substream bijectivity.
  - `Certificates/` — CROWN-OS\* interval enclosures, Stein-SOS dyadic expectation bounds, finite-sample PSIS midpoint bias and self-normalized ratio reversal (`PsisFiniteSample`), Dekker double-float and outward-rounded interval arithmetic, scoped `FloatLib` IEEE-754 binary64 `log_add_exp` / `log_sum_exp` and real-widened rounded `log Z` enclosures (`FloatLibLogAddExp`), total-variation meeting bounds, and `apin` Referee v2 split-reference risk, variance floor, paired cancellation, and unnormalized IS risk (`RefereeRisk`, `RefereeWeightedRisk`).
  - `Shells/` — Conditional-shell, radial-tail, and guarded-leapfrog rational models and counterexamples.
  - `Specs/` — Frozen proposition specifications and non-vacuity witnesses.
- **`Foundations`** (`lean/src/Foundations/`): Reusable probability, Bayesian inference, decision theory, exponential families, information geometry, concentration, Markov chain ergodicity, Langevin diffusions, variational bounds, sequential Monte Carlo, RQMC theory, and quantitative SBC finite-sample limits and contest certificates (`QuantitativeSbc`).
  - [Finite posterior calculations](lean/src/Foundations/Posterior/README.md) include whole-batch selection, marked-path and paired-run comparisons, rejection envelopes, finite sweeps and the cost of reporting a finite distribution.
- **`Sbi`** (`lean/src/Sbi/`): `Prism` simulation-based inference (`Sbi/Prism/`: support bijections, chart-mixture rational-quadratic flows, permutation-invariant summaries, EM stacking, and prior shift), split-conformal calibration (`Sbi/Calibration.lean`), and `DeFinettiEpistemicPFN` projective predictive laws and integer certificates (`Sbi/Pfn/`).
- **`NumenomicsPPL`** (`lean/src/NumenomicsPPL/`): Denotational measure semantics and certified `SoundRewrite` compiler passes (`IR`, `SoundRewrite`, `FpRewrite`, `PassCerts`, `AlgRewrite` — proof-carrying EqSat/SICM algebraic rewrites, distributive weighted-quadratic group hoisting, hoisted Gram sufficient statistics, and `σ`-cancellation), exact time-homogeneous and time-inhomogeneous HMM forward/FFBS discrete marginalization and LOO deletion (`HmmMarginal`, `HmmTimeVarying`), conjugate univariate, multivariate, non-centered, and masked multi-observation Gaussian block elimination (`LogQuad`, `LogQuadMv`, `LogQuadNonCentered`, `LogQuadMultiObsMasked`), dense RBF, hoisted-Gram HSGP, dynamic-scale Woodbury, tridiagonal Gaussian SSM, separable Kronecker / Matérn-PSD, and 1D/2D circulant-embedding spectral whitening + periodic FAHMC Gaussian process marginalization and gradients (`DenseGp`, `HoistedGramHsgp`, `WoodburyMatVecDot`, `TridiagonalSsm`, `KroneckerGpV010`, `V011CirculantSkewT`), sequential elimination (`ResidualComposition`), hierarchical non-centering and grouped sufficient statistics (`NonCenter`), lowering algebra (`LoweringAlgebraV09`), structural passes (`V010StructuralPasses` — non-Gaussian conjugacy, Thin-QR, Helmert collapse, partial centering), samplers, proposals, and guards (`V010MixtureImhSuwaTodo`, `V010MamsGuard`, `V010EllipticalAsis`, `V010OmelyanSymplectic`, `V011TargetEssStopping`, `V011CirculantSkewT`, `V011ConformalMobius`, `V011NeuralMcmc`, `V011IftOtsu`, `V011PfnV2SchurMesa`), truncation/censoring (`TruncCensSoundness`), distributions (`DistributionsV010`), numerically stable and constrained bijectors/kernels (`BijectorStability`, `DependentBijector`, `OrderedSoftplus`, `BijectorsV010`, `NumericalKernels`, `V011ConformalMobius`, `V011PfnV2SchurMesa`), right-censored Wiener first-passage survival and lapse mixtures (`WienerSurvival`), and leapfrog/SOA reversibility (`SoaReversibility`).

[`comparator/`](comparator/README.md) holds the `lake comparator` specifications (1,789 theorems across 58 `Cascade`, `NumenomicsPPL`, `Sbi`, and Referee v2 modules), separate statement-only `ComparatorChallenges.*` modules under [`lean/challenges/`](lean/challenges/), and [`comparator/verify.py`](comparator/verify.py), which checks every theorem statement and referenced definition against an immutable base-ref export pinned in [`comparator/baseline.json`](comparator/baseline.json).

## Build and audit

```bash
cd lean
lake exe cache get
lake build Cascade Foundations Sbi NumenomicsPPL NumenomicsPPL.Audit

# Axiom audits (only propext, Classical.choice, and Quot.sound are permitted)
lake env lean src/Cascade/Audit.lean
lake env lean src/Foundations/Audit.lean
lake env lean src/Sbi/Prism/Audit.lean
lake env lean src/Sbi/PfnAudit.lean
lake env lean src/NumenomicsPPL/Audit.lean
```

[CI](.github/workflows/verify.yml) and [Verify PPL](.github/workflows/verify-ppl.yml) enforce the full [`comparator/scan_tokens.py`](comparator/scan_tokens.py) ban across `lean/src/` and `overlap/` and verify `#print axioms` output against `propext`, `Classical.choice`, and `Quot.sound` only. See [`TRUSTED.md`](TRUSTED.md) for the complete TCB and what lies outside the proof kernel boundary.

## Separate hypergraph reduction

The [finite-alphabet projection and rounding proofs](overlap/README.md) use Lean 4.24.0 to match the external theorem they import. Their source and pinned audit record live in `overlap/`. Regular CI checks the recorded source hashes and replay inventory offline. The separate reproduction commands rebuild the conditional reduction or the complete upstream proof and all 115 local declarations.

## Archived research methods

[`methods/`](methods/README.md) keeps 15 dropped research candidates from the papers repository, with their written proofs and Python checkers. CI does not build or check them.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
