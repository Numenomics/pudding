# Miri verification harnesses

Dynamic Undefined Behavior, aliasing (Stacked Borrows and Tree Borrows), and concurrency checks against [`Numenomics/numenomics`](https://github.com/Numenomics/numenomics):

- `harness/` — Standalone Miri harnesses for SoA scratch slot pools (`miri_vnext_soa.rs`) and SBI integer allocation steps (`miri_sbi_integer_step.rs`, `miri_sbi_scalar.rs`).
- `mutants/` — Six seeded concurrency/memory-ordering patches (`m1`–`m6`) used to confirm Miri detects broken atomic orderings and bitmask bugs.
- `scripts/` — `miri_suite.py` per-test Miri runner, Tree Borrows / deterministic-float sweeps, and `summarize.py` log aggregator.
- `miri_probe.rs` / `miri_run.sh` — Transform and Philox substream UB probes.
