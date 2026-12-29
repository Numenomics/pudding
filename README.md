# Pudding

*The proof is in the pudding.* Mechanized Lean 4 Mathlib mathematical proofs for [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics), [`Numenomics/apin`](https://github.com/Numenomics/apin), and the [Numenomics research papers](https://papers.numenomics.com).

> Deductive MIR verification (`cargo-anneal`) and dynamic memory/concurrency checks (Miri) live directly alongside the Rust source in [`numenomics/crates/numenomics-kernels`](https://github.com/Numenomics/numenomics/tree/main/crates/numenomics-kernels).

## Lean 4 libraries (`lean/src/`)

The four libraries use Lean and Mathlib `v4.37.0`.

- **`Cascade`** (`lean/src/Cascade/`):
  - `Transforms/` — Multi-driver CGTT bijections, [rank bounds for individual and stacked Hessian commutators](lean/src/Cascade/Transforms/DiscoveryScreen.lean), rotation-equivariant third-derivative Gram driver recovery and Gaussian $\chi^2$ threshold (`ConditionalGaussianRisk`), funnel pullbacks, affine/shear maps, triangular Gaussian back solves and SV precision (`SparseGaussian`), implicit Laplace transport, wall/ordinal charts, Schur hoisting, and Girsanov–Wiener reductions.
  - `Kernels/` — Split-harmonic `ROW-MHMC` antithetic windows, WALNUTS and NUTS orbit composition, MAMS spherical geometry, delayed acceptance, Suwa–Todo lifting, Sticky Zig-Zag and SPDMP generators, `CDO-Kinetic` flows, and Block CSIR.
  - `Bridges/` — `C^2` radial tail-lightening multi-chart DEO bridges, waste-free tempered SMC and Feynman–Kac unbiasedness, `StateGraph` MBAR/GLS cycle holonomy (`CycleGraphHolonomy`), coupled $L$-lag telescoping and censoring limits (`CoupledCensoring`), defensive importance sampling, and Philox substream bijectivity.
  - `Certificates/` — CROWN-OS\* interval enclosures, Stein-SOS dyadic expectation bounds, finite-sample PSIS midpoint bias and self-normalized ratio reversal (`PsisFiniteSample`), Dekker double-float and outward-rounded interval arithmetic, total-variation meeting bounds, and `apin` Referee v2 split-reference risk, variance floor, paired cancellation, and unnormalized IS risk (`RefereeRisk`, `RefereeWeightedRisk`).
  - `Shells/` — Conditional-shell, radial-tail, and guarded-leapfrog rational models and counterexamples.
  - `Specs/` — Frozen proposition specifications and non-vacuity witnesses.
- **`Foundations`** (`lean/src/Foundations/`): Reusable probability, Bayesian inference, decision theory, exponential families, information geometry, concentration, Markov chain ergodicity, Langevin diffusions, variational bounds, sequential Monte Carlo, RQMC theory, and quantitative SBC finite-sample limits and contest certificates (`QuantitativeSbc`).
  - [Finite posterior calculations](lean/src/Foundations/Posterior/README.md) include whole-batch selection, marked-path and paired-run comparisons, rejection envelopes, finite sweeps and the cost of reporting a finite distribution.
- **`Sbi`** (`lean/src/Sbi/`): `Prism` simulation-based inference (`Sbi/Prism/`: support bijections, chart-mixture rational-quadratic flows, permutation-invariant summaries, EM stacking, and prior shift), split-conformal calibration (`Sbi/Calibration.lean`), and `DeFinettiEpistemicPFN` projective predictive laws and integer certificates (`Sbi/Pfn/`).
- **`NumenomicsPPL`** (`lean/src/NumenomicsPPL/`): Denotational measure semantics and certified `SoundRewrite` compiler passes (`IR`, `SoundRewrite`, `FpRewrite`, `PassCerts`), exact HMM forward/FFBS discrete marginalization and LOO deletion (`HmmMarginal`), conjugate univariate, multivariate, non-centered, and masked multi-observation Gaussian block elimination (`LogQuad`, `LogQuadMv`, `LogQuadNonCentered`, `LogQuadMultiObsMasked`), dense RBF GP marginalization, gradients and Matheron reconstruction (`DenseGp`), sequential elimination (`ResidualComposition`), hierarchical non-centering and grouped sufficient statistics (`NonCenter`), numerically stable bijectors and kernels (`BijectorStability`, `DependentBijector`, `OrderedSoftplus`, `NumericalKernels`), and leapfrog/SOA reversibility (`SoaReversibility`).

[`comparator/`](comparator/README.md) holds the `lake comparator` specifications (444 theorems across 22 Cascade and Referee v2 modules), separate statement-only `ComparatorChallenges.*` modules under `lean/challenges/`, and [`comparator/verify.py`](comparator/verify.py), which also checks every theorem statement and referenced definition against an immutable base-ref export pinned in [`comparator/baseline.json`](comparator/baseline.json). You can also [replay every audited proof](comparator/README.md#replay-every-audited-proof) in the Lean kernel or across all bundled independent checkers (`--paranoid`). See [`TRUSTED.md`](TRUSTED.md) for the explicit Trusted Computing Base (TCB).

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

[CI](.github/workflows/verify.yml) and [Verify PPL](.github/workflows/verify-ppl.yml) reject `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `opaque`, `implemented_by`, `extern`, and `maxHeartbeats` in Lean code under `lean/src/` and `overlap/`.

## Separate hypergraph reduction

The [finite-alphabet projection and rounding proofs](overlap/README.md) use Lean 4.24.0 to match the external theorem they import. Their source and pinned audit record live in `overlap/`. Regular CI checks the recorded source hashes and replay inventory offline. The separate reproduction commands rebuild the conditional reduction or the complete upstream proof and all 115 local declarations.

## Archived research methods

[`methods/`](methods/README.md) keeps 15 dropped research candidates from the papers repository, with their written proofs and Python checkers. CI does not build or check them.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
