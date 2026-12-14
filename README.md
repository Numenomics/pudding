# Pudding

*The proof is in the pudding.* Mechanized Lean 4 mathematical proofs and Rust MIR/Miri verification for [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics), [`Numenomics/apin`](https://github.com/Numenomics/apin), and the [Numenomics research papers](https://papers.numenomics.com).

## Structure

### Lean 4 formalizations (`lean/src/`)

All Lean 4 proofs target Mathlib (`v4.36.0`) and are organized into three libraries:

- **`Cascade`** (`lean/src/Cascade/`):
  - `Transforms/` — Multi-driver CGTT bijections and Hessian commutator identities, funnel pullbacks, affine/shear maps, implicit Laplace transport, wall/ordinal charts, Schur hoisting, and Girsanov–Wiener reductions.
  - `Kernels/` — Split-harmonic `ROW-MHMC` antithetic windows, WALNUTS and NUTS orbit composition, MAMS spherical geometry, delayed acceptance, Suwa–Todo lifting, Sticky Zig-Zag and SPDMP generators, `CDO-Kinetic` flows, and Block CSIR.
  - `Bridges/` — `C^2` radial tail-lightening multi-chart DEO bridges, waste-free tempered SMC and Feynman–Kac unbiasedness, `StateGraph` MBAR/GLS cycle holonomy, coupled $L$-lag telescoping, defensive importance sampling, and Philox substream bijectivity.
  - `Certificates/` — CROWN-OS\* interval enclosures, Stein-SOS dyadic expectation bounds, Dekker double-float and outward-rounded interval arithmetic, total-variation meeting bounds, and `apin` Referee v2 split-reference risk unbiasedness.
  - `Shells/` — Conditional-shell, radial-tail, and guarded-leapfrog rational models and counterexamples.
  - `Specs/` — Frozen proposition specifications and non-vacuity witnesses.
- **`Foundations`** (`lean/src/Foundations/`): Reusable probability, Bayesian inference, decision theory, exponential families, information geometry, concentration, Markov chain ergodicity, Langevin diffusions, variational bounds, sequential Monte Carlo, and RQMC theory.
- **`Sbi`** (`lean/src/Sbi/`): `Prism` simulation-based inference (`Sbi/Prism/`: support bijections, chart-mixture rational-quadratic flows, permutation-invariant summaries, EM stacking, and prior shift), split-conformal calibration (`Sbi/Calibration.lean`), and `DeFinettiEpistemicPFN` projective predictive laws and integer certificates (`Sbi/Pfn/`).

[`comparator/`](comparator/README.md) holds `leanprover/comparator` kernel-replay challenge specifications for key Cascade and Referee v2 modules.

### Rust verification (`rust-verify/`)

- **[`rust-verify/anneal/`](rust-verify/anneal/README.md)**: `cargo-anneal` MIR capture and Lean proof replay across eight verification units (21 Rust functions) plus six negative-control mutants.
- **[`rust-verify/miri/`](rust-verify/miri/README.md)**: Miri dynamic Undefined Behavior, Tree/Stacked Borrows, and concurrency harnesses and mutant checks.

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
