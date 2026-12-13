# Miri UB probe for the Cascade transform

`miri_probe.rs` is a test module. Append it to `crates/numenomics-algo/src/transform.rs` in a
**scratch copy** of numenomics@d493d01, never the production tree. It drives
`build_frozen_transform` and every runtime entry point of `FrozenTransform`, its charts, and the
Philox `Substream`.

```bash
SCRATCH=/path/holding/nm54 ./miri_run.sh base ""
SCRATCH=/path/holding/nm54 ./miri_run.sh avx2 "-C target-feature=+avx2,+fma"
# funnel probe: Miri perturbs exp/ln on purpose, so check UB with deterministic floats
MIRIFLAGS="-Zmiri-disable-isolation -Zmiri-deterministic-floats" \
  cargo +nightly-2026-11-25 miri test -p numenomics-algo --lib transform::miri_ub::miri_funnel_d5 -- --exact
```

See [the Rust notes](../NOTES.md#miri) for results. The script writes `$SCRATCH/miri-<label>-<test>.log`.
