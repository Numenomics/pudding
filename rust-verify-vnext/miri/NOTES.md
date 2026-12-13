# Miri results for Cascade vNext

Miri `0.1.0` with rustc `1.102.0-nightly` (`0d885462f`, 2026-12-07) ran the
[historical snapshots](../NOTES.md#historical-snapshots). Labels beginning with
`head-` refer to `37f1f32`. Overflow, panic and NaN probes assert the historical
failure. See [D-1 through D-5](../NOTES.md) for v0.5.1 status.

## What happened

- The harness found no pool races on the schedules tested. Five concurrent tests
  ran under 64 seeds each for Stacked and Tree Borrows and 32 seeds at 50% preemption.
  Snapshot B added 16 seeds per model. The six mutants all triggered a report or
  assertion failure. Weakening either acquire or release exposed a payload race.
- On both snapshots, Miri and native debug and release builds produced the same
  `DEKKER_DIGEST b9e11fa91ab59642`. The largest sampled relative error was
  `5.47e-15`. Larger finite inputs still expose the unscaled split overflow (D-4).
- Of 96 crate tests at `37f1f32`, 59 passed and 23 timed out. Nine failed float
  tolerance or bit-equality checks. With deterministic floats, eight passed and
  one timed out. Five Stacked Borrows reports traced to the same retagging operation
  in `crossbeam-epoch 0.9.21` (`internal.rs:567`) via Rayon. All five Tree Borrows
  reruns timed out without a report. A timeout covers only the executed prefix.

## Run summary

Rows include reruns, harnesses and deliberately broken variants. They overlap and
should not be added to the 96 crate tests. Wall times sum individual runs in seconds.

| Label | MIRIFLAGS | Tests | PASS | FAIL | UB | TIMEOUT | Sum of wall s |
|---|---|---|---|---|---|---|---|
| `certpdmp` | `-Zmiri-disable-isolation` | 13 | 6 | 1 | 1 | 5 | 2873 |
| `core` | `-Zmiri-disable-isolation` | 18 | 18 | 0 | 0 | 0 | 115 |
| `detfloat-certpdmp` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 36 |
| `detfloat-heavy-planner` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 0 | 0 | 0 | 1 | 600 |
| `detfloat-ir-lib` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 4 | 3 | 0 | 0 | 1 | 436 |
| `detfloat-ir-lib-long` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 1505 |
| `detfloat-ir-semantics` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 175 |
| `detfloat-ir-wiener` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 2 |
| `detfloat-sbi` | `-Zmiri-disable-isolation -Zmiri-deterministic-floats` | 1 | 1 | 0 | 0 | 0 | 7 |
| `gpu-harness-csir` | default | 2 | 2 | 0 | 0 | 0 | 7 |
| `gpu-harness-sb` | default | 13 | 13 | 0 | 0 | 0 | 200 |
| `gpu-harness-strict` | `-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check` | 13 | 13 | 0 | 0 | 0 | 176 |
| `gpu-harness-tb` | `-Zmiri-tree-borrows` | 13 | 13 | 0 | 0 | 0 | 308 |
| `gpu-pool-preempt50-seeds32` | `-Zmiri-preemption-rate=0.5 -Zmiri-many-seeds=0..32` | 5 | 5 | 0 | 0 | 0 | 212 |
| `gpu-pool-sb-seeds64` | `-Zmiri-many-seeds=0..64` | 6 | 6 | 0 | 0 | 0 | 975 |
| `gpu-pool-tb-seeds64` | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..64` | 5 | 5 | 0 | 0 | 0 | 544 |
| `gpu-vnext` | `-Zmiri-disable-isolation` | 5 | 3 | 0 | 1 | 1 | 464 |
| `gpu-vnext-own-pool` | default | 2 | 2 | 0 | 0 | 0 | 24 |
| `head-gpu-harness-sb` | default | 15 | 15 | 0 | 0 | 0 | 183 |
| `head-gpu-harness-tb` | `-Zmiri-tree-borrows` | 15 | 15 | 0 | 0 | 0 | 291 |
| `head-gpu-pool-sb-seeds16` | `-Zmiri-many-seeds=0..16` | 5 | 5 | 0 | 0 | 0 | 113 |
| `head-gpu-pool-tb-seeds16` | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..16` | 5 | 5 | 0 | 0 | 0 | 144 |
| `head-sbi-harness-scalar` | default | 3 | 3 | 0 | 0 | 0 | 119 |
| `head-sbi-integer-step` | default | 3 | 3 | 0 | 0 | 0 | 35 |
| `heavy-certpdmp` | `-Zmiri-disable-isolation` | 1 | 0 | 0 | 0 | 1 | 120 |
| `heavy-gpu` | `-Zmiri-disable-isolation` | 3 | 0 | 0 | 3 | 0 | 28 |
| `heavy-planner` | `-Zmiri-disable-isolation` | 3 | 0 | 1 | 0 | 2 | 265 |
| `heavy-sbi` | `-Zmiri-disable-isolation` | 5 | 0 | 0 | 0 | 5 | 600 |
| `heavy-wiener` | `-Zmiri-disable-isolation` | 1 | 0 | 0 | 0 | 1 | 120 |
| `ir-ddm` | `-Zmiri-disable-isolation` | 5 | 1 | 0 | 0 | 4 | 2032 |
| `ir-lib` | `-Zmiri-disable-isolation` | 19 | 15 | 4 | 0 | 0 | 495 |
| `ir-planner` | `-Zmiri-disable-isolation` | 6 | 5 | 0 | 0 | 1 | 1268 |
| `ir-semantics` | `-Zmiri-disable-isolation` | 4 | 3 | 1 | 0 | 0 | 60 |
| `ir-wiener` | `-Zmiri-disable-isolation` | 8 | 6 | 1 | 0 | 1 | 741 |
| `mutant-m1-both-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 102 |
| `mutant-m2-acquire-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 105 |
| `mutant-m3-release-relaxed` | `-Zmiri-many-seeds=0..8` | 6 | 3 | 0 | 3 | 0 | 119 |
| `mutant-m4-toctou-claim` | `-Zmiri-many-seeds=0..8` | 6 | 4 | 0 | 2 | 0 | 124 |
| `mutant-m5-valid-mask-off-by-one` | `-Zmiri-many-seeds=0..8` | 6 | 2 | 4 | 0 | 0 | 39 |
| `mutant-m6-release-wrong-bit` | `-Zmiri-many-seeds=0..8` | 6 | 4 | 1 | 0 | 1 | 1849 |
| `sbi` | `-Zmiri-disable-isolation` | 5 | 2 | 1 | 0 | 2 | 1157 |
| `sbi-harness-scalar` | default | 3 | 3 | 0 | 0 | 0 | 138 |
| `tb-certpdmp` | `-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats` | 1 | 0 | 0 | 0 | 1 | 1200 |
| `tb-gpu-vnext` | `-Zmiri-disable-isolation -Zmiri-tree-borrows -Zmiri-deterministic-floats` | 4 | 0 | 0 | 0 | 4 | 2400 |

## Regenerating logs

The historical [suite driver](scripts/miri_suite.py) writes individual logs and
`summary.tsv` under `/content/logs/<LABEL>/`. Run
`python3 scripts/summarize.py /content/logs > /content/logs/SUMMARY.md` to recreate
the summary and per-test tables. The scripts assume the original scratch layout.
The initial 64-seed listing repeated some tests up to six times. The table counts
each test once per label.
