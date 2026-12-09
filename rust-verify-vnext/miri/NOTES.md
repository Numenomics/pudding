# Miri track: `cargo +nightly miri test` on Cascade vNext

Date: 2026-12-08. Machine: Colab standard CPU VM (2 vCPU Xeon 2.20 GHz, 13 GB RAM, Ubuntu
24.04.5, kernel 6.6.159+), session `fable_rv`. Nothing was built on the workstation. The VM is
stopped. Raw logs are in `logs/` (VM paths `/content/...` are kept; no workstation path occurs).
`logs/SUMMARY.md` is generated from the raw logs by `scripts/summarize.py` and lists every test
of every run.

## 1. Toolchain and setup

| Item | Value |
|---|---|
| rustc | `rustc 1.102.0-nightly (0d885462f 2026-12-07)`, commit `0d885462f476c44cfe99dc52f7f32d10210c6d97`, LLVM 23.1.7 |
| Miri | `miri 0.1.0 (0d885462f4 2026-12-07)` |
| cargo | `cargo 1.102.0-nightly (17f7fa48a 2026-12-05)` |

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal \
     --default-toolchain nightly --component miri,rust-src        # 19.8 s
cargo miri setup                                                   # 60 s (builds the Miri sysroot)
```

Disk: 677 MB toolchain, 99 MB cargo home, 92 MB Miri sysroot. Log: `logs/00-setup.log`.

## 2. Sources under test

| Snapshot | Content | VM path |
|---|---|---|
| A | `numenomics@fec635d` plus the then-uncommitted `crates/numenomics-gpu/src/vnext_soa.rs` (tarball sha256 `ac7376ce7386f064b98b4f665ade025c5173f1137660fbbc809e7ae9ec1a0655`) | `/content/numenomics` |
| B | `git archive 37f1f32 Cargo.toml Cargo.lock crates bindings` (tarball sha256 `7f73e1ad5abb77cd2a9c4327035c0242ec9e1601f3c375a3e08c777851d22efb`) | `/content/numenomics-head` |

Native baseline (`cargo test`, debug, the five vNext crates): snapshot A 126 tests, all pass,
7 min 24 s (`logs/01-native-test.log`); snapshot B, with the harness files added, all pass,
5 min 20 s (`logs/05-head-native-test.log`).

## 3. What was run

**Harness** (`harness/`, copied into the crates' `tests/` directories on the VM). The
harness links the real crates and uses only their public API, so Miri executes the shipped
code, not an extract. Iteration counts are sized for Miri.

| File | Tests | Target |
|---|---|---|
| `miri_vnext_soa.rs` (→ `numenomics-gpu/tests/`) | 6 `pool_*` | `ScratchSlotPool`: exhaust / release / re-acquire at capacities 1, 3, 63, 64, 65, 128, 130; a capacity-1 hand-off between two threads where the bitmap's `Release`→`Acquire` edge is the only happens-before edge between the two slot writers; 4 threads on 2 slots; a guard moved to another thread; concurrent shared reads; a forgotten guard |
| | 4 `soa_*` | `SoaParticleBuffer`: stride, length and index contract on a grid; overflow rejection; D-5; N-1 |
| | 3 `dekker_*` | `DoubleFloat`: accuracy against `f64`, a bit digest of all results, normalisation, D-4 |
| | 2 `csir_*` | `optimal_csir_candidates`: ordinary and guard inputs, D-3 |
| `miri_sbi_scalar.rs` (→ `numenomics-sbi/tests/`) | 3 | `square_root_allocation_k` (ordinary inputs, D-1) and the conformal `order_rank` grid |
| `miri_sbi_integer_step.rs` (snapshot B only) | 3 | `sqrt_alloc_integer_step`: discrete argmin against brute force on a dyadic grid, guards and ties, D-2 |

**Driver** (`scripts/miri_suite.py`): lists the tests of one cargo target and runs each test
in its own `cargo miri test … -- --exact NAME --nocapture` process with a wall-clock box. One
test per process means a time-out or a failure in one test cannot hide the others. The first
line of every per-test log is the exact command.

**Stages** (`scripts/run_rest.sh`, `scripts/run_detfloat.sh`, `scripts/run_treeborrows.sh`;
the first four harness runs on snapshot A were started by hand with the same driver, and
their commands are the first lines of the logs in `logs/gpu-harness-*` and
`logs/gpu-pool-sb-seeds64`).

## 4. Results

### 4.1 Harness: the vNext `unsafe`, index and float kernels

| Run (label in `logs/`) | Snapshot | `MIRIFLAGS` | Result |
|---|---|---|---|
| `gpu-harness-sb` | A | (default: Stacked Borrows, data-race detector, weak-memory emulation) | **13 / 13 PASS** |
| `gpu-harness-tb` | A | `-Zmiri-tree-borrows` | **13 / 13 PASS** |
| `gpu-harness-strict` | A | `-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check` | **13 / 13 PASS** |
| `gpu-harness-csir` | A | default | **2 / 2 PASS** |
| `gpu-pool-sb-seeds64` | A | `-Zmiri-many-seeds=0..64` | **6 / 6 PASS** (5 concurrent tests and, by accident, the single-thread test; see §6) |
| `gpu-pool-tb-seeds64` | A | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..64` | **5 / 5 PASS** |
| `gpu-pool-preempt50-seeds32` | A | `-Zmiri-preemption-rate=0.5 -Zmiri-many-seeds=0..32` | **5 / 5 PASS** |
| `gpu-vnext-own-pool` | A | default | **2 / 2 PASS**: the crate's own `lock_free_scratch_pool_concurrent_stress_zero_deadlocks` (16 threads × 120 iterations, 13.5 s) and `soa_layout_alignment_and_aos_roundtrip_parity` |
| `sbi-harness-scalar` | A | default | **3 / 3 PASS** |
| `head-gpu-harness-sb` | B | default | **15 / 15 PASS** |
| `head-gpu-harness-tb` | B | `-Zmiri-tree-borrows` | **15 / 15 PASS** |
| `head-gpu-pool-sb-seeds16` | B | `-Zmiri-many-seeds=0..16` | **5 / 5 PASS** |
| `head-gpu-pool-tb-seeds16` | B | `-Zmiri-tree-borrows -Zmiri-many-seeds=0..16` | **5 / 5 PASS** |
| `head-sbi-harness-scalar` | B | default | **3 / 3 PASS** |
| `head-sbi-integer-step` | B | default | **3 / 3 PASS** |

**Clean pass.** Miri reports no undefined behaviour, no Stacked Borrows or Tree Borrows
violation, no data race, no misaligned or out-of-bounds access and no leak in
`ScratchSlotPool`, `SoaParticleBuffer`, `DoubleFloat`, `optimal_csir_candidates`,
`square_root_allocation_k`, `sqrt_alloc_integer_step` or the conformal calibrator. Each seeded
run explores one thread schedule and one weak-memory outcome per seed, so the five concurrent
pool tests were run on 64 + 64 + 32 schedules on snapshot A and 16 + 16 on snapshot B.

Tests whose names contain `overflow`, `panics` or `nan` assert the *defective* behaviour of
§5, so a PASS there confirms the defect.

`DoubleFloat` is bit-reproducible: the digest of all results, `DEKKER_DIGEST b9e11fa91ab59642`,
is the same under Miri, native debug and native release on both snapshots. Worst relative
error against `f64` on the sample: `from_f64` 1.66e-15, add/sub 4.38e-15, mul 5.47e-15, div
5.47e-15. The documented `≤ 1e-14` holds on the sample.

### 4.2 Mutants: does the detector have teeth?

Six one-line bugs were seeded into `ScratchSlotPool` (`mutants/*.patch`, applied to snapshot
A), and the six `pool_*` tests were run on each with `-Zmiri-many-seeds=0..8`.

| Mutant | Change | Caught by | How |
|---|---|---|---|
| m1 | claim `fetch_or` **and** release `fetch_and` → `Relaxed` | 3 of 6 tests | `Undefined Behavior: Data race detected between (1) retag write … and (2) retag read of type [u64; 4]` on the slot payload |
| m2 | only the claim `fetch_or(mask, Acquire)` → `Relaxed` | 3 of 6 | same data race |
| m3 | only the release `fetch_and(!mask, Release)` → `Relaxed` | 3 of 6 | same data race |
| m4 | claim as `load` + `store` instead of `fetch_or` (check-then-act) | 2 of 6 | data race: two threads own one slot |
| m5 | valid-bit mask `(1 << (valid_bits + 1)) - 1` | 4 of 6 | panics: `index out of bounds: the len is 1 but the index is 1` at `vnext_soa.rs:610`, and harness assertions (`exhausted pool must return None`) |
| m6 | release clears bit `(slot_idx + 1) % 64` | 2 of 6 | harness assertion `released slot is free again`; the capacity-1 hand-off test never ends (TIMEOUT, 1800 s) |

**6 of 6 mutants are caught.** Three facts follow.

* m2 and m3 show that both orderings are necessary. With `Acquire` or `Release` weakened to
  `Relaxed`, Miri's vector clocks no longer order the previous owner's write before the next
  owner's access, and it reports the race. The shipped orderings are the weakest correct ones.
* m5 shows that the safe slice index `self.slots[idx]` in `Deref` is what stands between a
  bitmap arithmetic bug and an out-of-bounds read. Keep it; do not replace it with
  `get_unchecked`.
* m6 shows a liveness bug that Miri can only see as a time-out. A test with a deadline is
  needed for that class.

### 4.3 Crate test suites on `37f1f32`

Each test of the five vNext crates' suites was run under default Miri with
`-Zmiri-disable-isolation` (the tests read fixtures and the clock). Miri is 100 to 1000 times
slower than native, so each test got a wall-clock box: 420 s for tests that take under 1.5 s
natively, 120 s for the 13 that take 1.5 to 64 s natively. **A TIMEOUT means that Miri found
nothing in the executed prefix; it is not a pass.**

| Label | Target | Tests | PASS | TIMEOUT | FAIL | UB |
|---|---|---|---|---|---|---|
| `ir-lib` | `numenomics-ir` unit tests (`interval`, `scalar`, `special`, …) | 19 | 15 | 0 | 4 | 0 |
| `ir-semantics` | `numenomics-ir --test semantics` | 4 | 3 | 0 | 1 | 0 |
| `ir-wiener` + `heavy-wiener` | `numenomics-ir --test wiener` | 9 | 6 | 2 | 1 | 0 |
| `ir-planner` + `heavy-planner` | `numenomics-ir --test planner` (ordinal, walls, HMM) | 9 | 5 | 3 | 1 | 0 |
| `ir-ddm` | `numenomics-ir --test ddm_mir` | 5 | 1 | 4 | 0 | 0 |
| `certpdmp` + `heavy-certpdmp` | `numenomics-cert-pdmp --test cert_pdmp_tests` | 14 | 6 | 6 | 1 | 1 |
| `sbi` + `heavy-sbi` | `numenomics-sbi --test sbi_proofs` | 10 | 2 | 7 | 1 | 0 |
| `gpu-vnext` + `heavy-gpu` | `numenomics-gpu --test vnext_soa_tests` | 8 | 3 | 1 | 0 | 4 |
| `core` | `numenomics-core --test core_tests` | 18 | 18 | 0 | 0 | 0 |
| **Total** | | **96** | **59** | **23** | **9** | **5** |

`numenomics-gpu --test gpu_tests` (19 tests, v0.2 wgpu code) was not run under Miri.

**The 5 UB rows are one site in a dependency, not in our code.**

```
error: Undefined Behavior: trying to retag from <…> for SharedReadWrite permission at alloc…[0x8],
       but that tag does not exist in the borrow stack for this location
   --> crossbeam-epoch-0.9.21/src/internal.rs:567:9
    |  &*local_ptr
    = help: … the Stacked Borrows rules it violated are still experimental
       0: <crossbeam_epoch::internal::Local as …::IsElement<…>>::element_of
      11: crossbeam_deque::deque::Stealer::<rayon_core::job::JobRef>::steal
      12: rayon_core::registry::WorkerThread::take_local_job
```

It is the intrusive-list `container_of` cast in `crossbeam-epoch` (a reference to the first
field is widened to the whole `Local`), reached from every `rayon` parallel iterator in
`spdmp.rs` and `vnext_soa.rs` on the first work-steal. Stacked Borrows rejects that pattern;
Tree Borrows accepts it. The five tests are
`spdmp_windowed_parallel_bit_identical_to_sequential`,
`batched_block_csir_recovers_exact_moments_and_unbiased_z_across_100_blocks`,
`persistent_chees_hmc_recovers_20d_rosenbrock_exact_moments`,
`persistent_chees_hmc_recovers_ill_conditioned_gaussian_fp64_and_mixed_f32` and
`waste_free_tempered_smc_recovers_exact_log_z_and_bimodal_weights`.
Re-run under Tree Borrows (`scripts/run_treeborrows.sh`, labels `tb-*`):

| Test | Stacked Borrows (default) | Tree Borrows |
|---|---|---|
| `batched_block_csir_recovers_exact_moments_and_unbiased_z_across_100_blocks` | UB report after 3.8 s | no report in 600 s (TIMEOUT) |
| `persistent_chees_hmc_recovers_20d_rosenbrock_exact_moments` | UB report after 14.4 s | no report in 600 s (TIMEOUT) |
| `persistent_chees_hmc_recovers_ill_conditioned_gaussian_fp64_and_mixed_f32` | UB report after 10.9 s | no report in 600 s (TIMEOUT) |
| `waste_free_tempered_smc_recovers_exact_log_z_and_bimodal_weights` | UB report after 3.2 s | no report in 600 s (TIMEOUT) |
| `spdmp_windowed_parallel_bit_identical_to_sequential` | UB report after 310.9 s | no report in 1200 s (TIMEOUT) |

Under Tree Borrows none of the five reports anything. The four GPU-kernel tests ran 40 to
190 times longer than the point where Stacked Borrows stopped, with rayon workers stealing
and the data-race detector on, so the `crossbeam-epoch` site is accepted there. None of the
five finished: they are heavy sampler tests, and this is prefix evidence only. No data race
was reported in our rayon closures in the executed part.

Dependency versions (`Cargo.lock` at `37f1f32`): `crossbeam-epoch 0.9.21`, `rayon 1.12.0`,
`rayon-core 1.13.0`.

Consequence for CI: any Miri job that reaches `rayon` must use `-Zmiri-tree-borrows`, or
Stacked Borrows stops at this site before our parallel code runs.

**The 9 FAIL rows are float assertions, not memory errors.** Default Miri adds a random error
of a few ULPs to every float operation whose precision Rust does not guarantee (`powi`, `exp`,
`ln`, `sin`, …), and may return a different result for the same call:

```
$ miri t.rs                               x.powi(-2) - 1.0/(x*x) = 2.2e-16,  x.exp() - x.exp() = 8.9e-16
$ miri -Zmiri-deterministic-floats t.rs   0e0                                0e0
```

Each failing test was re-run with `-Zmiri-deterministic-floats` (`scripts/run_detfloat.sh`,
labels `detfloat-*`; the last two runs are in `run_treeborrows.sh`). 8 of the 9 pass; the
ninth ran past its failure point and did not finish:

| Test | Assertion that fails under default Miri | With `-Zmiri-deterministic-floats` |
|---|---|---|
| `interval::tests::elementary_ops_contain_pointwise_results` | `p.powi(-2).contains(x.powi(-2))` (`interval.rs:662`) | PASS (1505 s; the first re-run hit the 420 s box, the second had 1800 s) |
| `scalar::tests::jet_chain_rules_match_finite_differences` | `(j.v - ff(x0)).abs() < 1e-14` | PASS |
| `special::tests::erf_matches_reference_values` | `erf(0.5)=0.5204998778130469 vs 0.5204998778130465` (tolerance 4e-16) | PASS |
| `special::tests::lgamma_and_polygamma_reference_values` | `lgamma(1.0).abs() < 4e-15` | PASS |
| `interval_enclosure_contains_point_values_on_composite_graph` | `point boxes stay tight: Interval { lo: -inf, hi: inf }` | PASS (175 s) |
| `zero_drift_entry_point_is_consistent` | `err 3.553e-15, tol 1.0e-15` | PASS |
| `test_f1_sqrt_alloc_integer_step_and_incumbent_caching` | cached and uncached Block-CSIR states differ in the last bits (`assert_eq!` on `f64`) | PASS |
| `rhee_glynn_ratio_unbiased_and_resumable` | `sum_est.to_bits()` of a split run ≠ the single run | PASS |
| `birthdays_back_sampling_recovers_exact_conditional_with_anticorrelation` | `(full[0] - theta[0]).abs() == 0.0` | no failure in 600 s, then TIMEOUT (default Miri failed after 25 s). Not settled |

What these rows say about the code (notes, not defects):

* The interval type is rigorous for `+ − × ÷`, `sqrt` and `powi` (outward rounding of exact
  operations). The failing assertion compares against `f64::powi`, which is the inexact side.
  For `exp`, `ln`, `sin`, `cos`, `erf`, `lgamma` the enclosure is the host libm value widened
  by `TRANSCENDENTAL_ULPS = 8` or `SPECIAL_ULPS = 64`. That is an assumption about libm, and it
  held under Miri's perturbation.
* On the composite graph a point box widened to `(-inf, inf)` under perturbation. The
  enclosure stayed sound (it fell back to `ENTIRE`), so only the tightness assertion failed.
* The bit-identity claims (cached-incumbent Block CSIR, resumable Rhee–Glynn, and by the same
  argument the windowed SPDMP scheduler) hold on one machine with one libm. They are not
  guaranteed across platforms or libm versions, because they pass through `exp`/`ln`/`powi`.

## 5. Findings in the Rust code

No undefined behaviour. Five functional defects and five notes; the top-level
[`../NOTES.md`](../NOTES.md) §3 has the table (D-1 … D-5, N-1 … N-5). Miri evidence:

| | Harness test | Miri / native debug | Native release |
|---|---|---|---|
| D-1 `square_root_allocation_k` | `sqrt_alloc_overflows_for_large_finite_inputs` | `PANICKED: attempt to add with overflow` for `(1e20, 1e20)`, `(0, 1e39)`, `(1e300, 1e-200)`, `(f64::MAX, 2.2e-268)` | snapshot A: `RETURNED 0`. Snapshot B (now a wrapper around the integer step): `RETURNED 1` |
| D-2 `sqrt_alloc_integer_step` | `integer_step_overflows_for_large_finite_inputs` | `PANICKED: attempt to add with overflow` for `(1e20, 1e20, true)`, `(0, 1e39, true)`, `(0, 1e39, false)`, `(1e300, 1e-200, true)` | `RETURNED 1` (the doc promises `K ≥ 2`) |
| D-3 `optimal_csir_candidates` | `csir_candidates_overflow_for_huge_cost_ratio` | `PANICKED: attempt to add with overflow` for `(0, inf, 1, 1)`, `(0, 1e300, 1, 1e-300)`, `(1e20, 1e20, 1, 1)` | `RETURNED 2` |
| D-4 `DoubleFloat` range | `dekker_split_overflow_gives_nan_for_large_finite_operands` | `DoubleFloat(1e36) * 1 = { hi: NaN, lo: NaN }`; `from_f64(1e39) = { hi: inf, lo: -inf } -> NaN`; `from_f64(inf) = { hi: inf, lo: NaN } -> NaN` | same |
| D-5 `SoaParticleBuffer::new` | `soa_new_panics_instead_of_err_when_byte_len_overflows` | `new(1<<31, 1<<30, 32) panicked with: "capacity overflow"` (`alloc/src/raw_vec/mod.rs`) | same |
| N-1 `get`/`set` bounds | `soa_get_out_of_range_particle_is_caught_by_debug_assert` | `assertion failed: coord < self.dim && particle < self.n_particles` (`vnext_soa.rs:251`) | no check |

Outside the listed inputs `sqrt_alloc_integer_step` is right: it equals the brute-force
discrete argmin on all 184 grid points of `integer_step_is_the_discrete_argmin`.

Logs: `logs/04-native-harness-{debug,release}.log` (snapshot A),
`logs/06-head-native-harness-release.log` (snapshot B), and the per-test logs.

## 6. Honesty notes

* **Miri checks executions, not programs.** "PASS" covers the inputs, schedules and
  weak-memory outcomes that ran. The mutant table is the measure of how much that is worth
  for the pool.
* **23 of 96 crate tests did not finish** in their box. Their results are "no finding in the
  prefix". The numerical suites are too heavy for Miri as written.
* **Driver bug 1 (cost: about 80 min of VM time, no wrong result).** With
  `-Zmiri-many-seeds`, `cargo miri test -- --list` prints the test list once per seed, and
  the first version of the driver ran every test once per printed line. I stopped
  `gpu-pool-sb-seeds64` after each concurrent test had run six times and the single-thread
  test five times (64 seeds each, all PASS). Its `summary.tsv` keeps the duplicate rows;
  `logs/SUMMARY.md` shows the run counts. Fixed by de-duplicating the list.
* **Driver bug 2.** Seeded runs interleave worker output (`test result: okok. 1 passed`), so
  the PASS check missed two passing mutant rows and wrote `FAIL` with exit code 0 (m2
  `pool_shared_guard_concurrent_reads`, m3 `pool_single_thread_exhaust_release_reacquire`).
  Fixed in the driver; `summarize.py` recomputes every status from the log and flags the two
  rows.
* **Killing the first chained run** started a queued follow-up script at the same time as the
  consolidated one. I killed it and deleted its partial log directories; no result in `logs/`
  comes from it.
* **Source drift.** The crate suites were run on committed `37f1f32` only. The working tree
  had later uncommitted edits to `planner/ordinal.rs`, `walls.rs`, `cert_core.rs`,
  `enclosure.rs`, `spdmp.rs` and the WGSL part of `vnext_soa.rs`. Those are not covered.
* `interval.rs`, `wiener.rs`, `planner/ordinal.rs`, `enclosure.rs`, `cert_core.rs`, `spdmp.rs`,
  `cap.rs` and `calibration.rs` contain no `unsafe`. For them Miri can only find panics,
  overflow and UB in dependencies. It found the dependency issue above and nothing else.

## 7. Reproduce

```sh
# on a Linux VM with the two tarballs unpacked as in §2 and this directory at /content/kit
export RUSTUP_HOME=/content/rustup CARGO_HOME=/content/cargo PATH=/content/cargo/bin:$PATH
cd /content/numenomics-head
cp /content/kit/harness/miri_vnext_soa.rs crates/numenomics-gpu/tests/
cp /content/kit/harness/miri_sbi_*.rs     crates/numenomics-sbi/tests/
python3 /content/kit/scripts/miri_suite.py head-gpu-harness-tb 900 2 "-Zmiri-tree-borrows" \
        -- -p numenomics-gpu --test miri_vnext_soa
# everything after the first harness passes:
bash /content/kit/scripts/run_rest.sh; bash /content/kit/scripts/run_detfloat.sh; bash /content/kit/scripts/run_treeborrows.sh
python3 /content/kit/scripts/summarize.py /content/logs > /content/logs/SUMMARY.md
```

Suggested CI job (roughly 10 to 15 minutes on 2 vCPU, with a 120 s box per mutant test): the harness under default Miri and under
`-Zmiri-tree-borrows`, the five concurrent pool tests with `-Zmiri-many-seeds=0..16` under
both, and the six mutants as a canary that must fail.

## 8. Files

```
harness/   miri_vnext_soa.rs, miri_sbi_scalar.rs, miri_sbi_integer_step.rs
mutants/   m1 … m6 (patches against crates/numenomics-gpu/src/vnext_soa.rs, snapshot A)
scripts/   miri_suite.py (driver), run_rest.sh, run_detfloat.sh, run_treeborrows.sh, summarize.py
logs/      SUMMARY.md, NN-*.log / *.out (stage logs), <label>/<test>.log, <label>/summary.tsv
```
