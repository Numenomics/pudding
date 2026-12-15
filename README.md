# Pudding

*The proof is in the pudding.* Mechanized Lean 4 Mathlib mathematical proofs for [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics), [`Numenomics/apin`](https://github.com/Numenomics/apin), and the [Numenomics research papers](https://papers.numenomics.com).

> Deductive MIR verification (`cargo-anneal`) and dynamic memory/concurrency checks (Miri) live directly alongside the Rust source in [`numenomics/crates/numenomics-kernels`](https://github.com/Numenomics/numenomics/tree/main/crates/numenomics-kernels).

## Lean 4 libraries (`lean/src/`)

All proofs target Mathlib (`v4.36.0`) and are organized into three domain libraries:

- **`Cascade`** (`lean/src/Cascade/`):
  - `Transforms/` — Multi-driver CGTT bijections and Hessian commutator identities, rotation-equivariant third-derivative Gram driver recovery and Gaussian $\chi^2$ threshold (`ConditionalGaussianRisk`), funnel pullbacks, affine/shear maps, implicit Laplace transport, wall/ordinal charts, Schur hoisting, and Girsanov–Wiener reductions.
  - `Kernels/` — Split-harmonic `ROW-MHMC` antithetic windows, WALNUTS and NUTS orbit composition, MAMS spherical geometry, delayed acceptance, Suwa–Todo lifting, Sticky Zig-Zag and SPDMP generators, `CDO-Kinetic` flows, and Block CSIR.
  - `Bridges/` — `C^2` radial tail-lightening multi-chart DEO bridges, waste-free tempered SMC and Feynman–Kac unbiasedness, `StateGraph` MBAR/GLS cycle holonomy (`CycleGraphHolonomy`), coupled $L$-lag telescoping and censoring limits (`CoupledCensoring`), defensive importance sampling, and Philox substream bijectivity.
  - `Certificates/` — CROWN-OS\* interval enclosures, Stein-SOS dyadic expectation bounds, finite-sample PSIS midpoint bias and self-normalized ratio reversal (`PsisFiniteSample`), Dekker double-float and outward-rounded interval arithmetic, total-variation meeting bounds, and `apin` Referee v2 split-reference risk, variance floor, paired cancellation, and unnormalized IS risk (`RefereeRisk`, `RefereeWeightedRisk`).
  - `Shells/` — Conditional-shell, radial-tail, and guarded-leapfrog rational models and counterexamples.
  - `Specs/` — Frozen proposition specifications and non-vacuity witnesses.
- **`Foundations`** (`lean/src/Foundations/`): Reusable probability, Bayesian inference, decision theory, exponential families, information geometry, concentration, Markov chain ergodicity, Langevin diffusions, variational bounds, sequential Monte Carlo, and RQMC theory.
- **`Sbi`** (`lean/src/Sbi/`): `Prism` simulation-based inference (`Sbi/Prism/`: support bijections, chart-mixture rational-quadratic flows, permutation-invariant summaries, EM stacking, and prior shift), split-conformal calibration (`Sbi/Calibration.lean`), and `DeFinettiEpistemicPFN` projective predictive laws and integer certificates (`Sbi/Pfn/`).

[`comparator/`](comparator/README.md) holds `leanprover/comparator` kernel-replay challenge specifications for key Cascade and Referee v2 modules.

## Build and audit

```bash
cd lean
lake exe cache get
lake build Cascade Foundations Sbi

# Axiom audits (only propext, Classical.choice, and Quot.sound are permitted)
lake env lean src/Cascade/Audit.lean
lake env lean src/Foundations/Audit.lean
lake env lean src/Sbi/Prism/Audit.lean
lake env lean src/Sbi/PfnAudit.lean
```

No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `opaque`, `implemented_by`, or `extern` declarations are allowed anywhere under `lean/src/` (enforced in [`.github/workflows/verify.yml`](.github/workflows/verify.yml)).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
