# Rust verification (`anneal` + `miri`)

`rust-verify/` checks selected low-level Rust kernels from [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics) using two tools:

- **[`anneal/`](anneal/README.md)**: `cargo-anneal` captures Rust MIR directly into Lean verification conditions across eight positive units (21 functions covering Philox RNG rounds, stage ID packing, Cascade DEO/budget/stop accounting, WALNUTS dyadic micro-stepping and fold hysteresis, SoA flat indexing, lock-free slot-pool bitmasks, and PFN discrete scalar kernels) plus six negative-control mutants that must fail verification.
- **[`miri/`](miri/README.md)**: Miri dynamic UB, Stacked/Tree Borrows, and concurrency probes (`harness/`, `mutants/`, `scripts/`) exercising `numenomics` crates and lock-free slot pools.
