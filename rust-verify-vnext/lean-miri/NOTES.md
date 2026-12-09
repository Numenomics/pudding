# lean-miri track: Lean port of Miri on Cascade vNext Rust code

Date: 2026-12-08. Tool: [proofs-rs/lean-miri](https://github.com/proofs-rs/lean-miri) at
`ce41ca1a4d7bed6f13141efbeb62e9799789dd96` (shallow clone, `logs/clone.log`,
`logs/lean-miri-commit.txt`). Machine: Colab VM, 2 vCPU, 12 GB RAM, Ubuntu 24.04.4, x86_64
(a T4 runtime was used only because the CPU quota was full; the GPU was not used). Nothing was
built on the workstation. All raw logs are in `logs/` (VM paths `/content/...` are kept as is;
no workstation home path occurs).

Rust sources: `Numenomics/numenomics@fec635d` plus the then-uncommitted
`crates/numenomics-gpu/src/vnext_soa.rs`. See "Source drift" at the end: the numenomics
checkout moved to `37f1f32` during this session.

## 1. Pins

| | |
|---|---|
| lean-miri | `ce41ca1a4d7bed6f13141efbeb62e9799789dd96` |
| Lean | `leanprover/lean4:v4.35.0` (from `lean-toolchain`) |
| rustc (exporter + native comparison) | `rustc 1.102.0-nightly (8eb778d04 2026-11-12)`, commit `8eb778d04094d3af4b26580cab327e0413eb1e02`, LLVM 23.1.5, rustup toolchain `miri-exporter-8eb778d04094` |
| Reference Miri | `93c45edea8b148a6b6f05ec9384449a04217143f` (`upstream/.pins/miri.commit`), built by `tools/setup-miri-reference.sh` |
| Export schema | 16 |

## 2. Build: commands, wall times, disk

`scripts/build.sh` (stages `clone`, `lean`, `rust`), each started with
`nohup bash job.sh <stage> bash build.sh <stage>` (`scripts/job.sh` writes a lock and status
file). The `lean` and `rust` stages ran at the same time for their first ~12 minutes, so the
Lean wall time includes CPU contention. `CARGO_BUILD_JOBS=2`, `LEAN_NUM_THREADS=2`.

| Step | Command | Wall | Log |
|---|---|---|---|
| clone | `git clone --depth 1 https://github.com/proofs-rs/lean-miri.git` | 3.0 s | `clone.log` |
| Lean toolchain | `bash tools/setup-lean.sh` (elan + Lean 4.35.0 into `.elan`) | 59.7 s | `lean.log` |
| Lean library + runner | `lake build Miri.Frontend.ImportMIR Miri.Verification.BodyVCGen native_runner` | **2256.5 s** (1343 jobs, includes C compilation of the whole library for `native_runner`) | `lean.log` |
| VC import support | `lake build Miri.Frontend.ImportBodyVC Miri.OperationalSafety` | 9.1 s (683 jobs, mostly already built) | `lean2.log` |
| rustup | `rustup-init.sh -y --no-modify-path --default-toolchain none` (into `.cargo`, `.rustup`) | 0.5 s | `rust.log` |
| Pinned rustc | `bash tools/setup-rustc-toolchain.sh` (`cargo install rustup-toolchain-install-master` with stable, then the CI build of rustc `8eb778d0` with `rustc-dev`, `rust-src`) | 587.2 s | `rust.log` |
| Exporter | `bash tools/build-exporter.sh` | 121.1 s | `rust.log` |
| Reference Miri + MIR-enabled sysroot | `bash tools/setup-miri-reference.sh` | first attempt failed in 1.7 s (below); after `rustup default stable`: **725.6 s** | `miriref.attempt1.log`, `miriref.log` (`scripts/miriref.sh`) |

The first `setup-miri-reference.sh` attempt failed, verbatim:

```
error: rustup could not choose a version of cargo to run, because one wasn't specified explicitly, and no default is configured.
help: run 'rustup default stable' to download the latest stable release of Rust and set it as your default toolchain.
✖ [1/1] Building «lean-miri»/sourceAudit (45ms)
```

`rustup-init --default-toolchain none` leaves no default; the source-audit step runs a plain
`cargo`. The `rust` stage itself ended with status 1 only because of a `du` on a path that the
exporter build does not create (`scratch/lake/exporter*`); the exporter binary was built
(`exporter/target/release/lean-miri-mir-exporter`, 3.3 MB).

Total build wall time, if run one after another: about 3800 s (≈ 63 min). Elapsed here: about
45 min, because Lean and Rust ran in parallel.

Disk footprint (`du -sh`): `.elan` 3.0 G, `.lake/build` 1.1 G, `.rustup` 3.0 G, `.cargo` 647 M,
`exporter/target` 28 M, `scratch/lake/miri-target` 2.3 G, `scratch/lake/miri-vendor` 380 M,
`scratch/lake/miri-sysroot` 92 M, `scratch/lake/crate-archives` 46 M. Total ≈ 10.6 GB.

## 3. Pipeline used

All in `scripts/probe.sh` (run on the VM from `/content/lean-miri`). Shared rustc flags for
every native build, reference-Miri run and export:
`-Cpanic=abort -Cdebug-assertions=no -Coverflow-checks=yes -Zmir-opt-level=0 -Zub-checks=no --edition=2024`.

* **native**: pinned `rustc` → binary → stdout.
* **miri** (reference): `scratch/lake/miri-target/debug/miri --sysroot $MIRI_SYSROOT -Zmiri-tree-borrows -Zmiri-seed=0 … --cfg miri_entry <src>`.
* **export**: `lean-miri-mir-exporter --output X.json --root miri_start -- <src> --crate-type=bin … --cfg miri_entry`
  with the pinned toolchain's `bin`/`lib` first on `PATH`/`LD_LIBRARY_PATH` (as the lakefile's
  `sysrootEnv` does).
* **run**: `.lake/build/bin/native_runner X.json --ui-source <src> --ui-flags '["-Zmiri-tree-borrows"]' --control-fd 3 --control-run-id <32 hex>`
  (`LEAN_NUM_THREADS=1`, `LEAN_MIRI_PREPARED_ALLOC_ID_WORLD=1`). The `run:` line and the
  terminal record are in `logs/<id>.control.jsonl.gz`; guest stdout is `logs/<id>.stdout`.
  The runner profile in UI mode is Tree Borrows on, data-race detector on, seeded choice policy
  `seeded-generated-0` (SplitMix64, seed 0), float nondeterminism on, `num_cpus` 1.
* **compare**: `cmp` of the three stdout files.
* **vcgen** (single root): export the root from a `--crate-type=lib` build, then
  `tools/body-vc safety mir/<id>.json --root <def-path> --no-build --no-check --output VC_<id>.lean`.
* **vccheck**: `lean -j1 VC_<id>.lean` (elaborates `import_body_vc_mir`, every specialized
  transfer, and `#print axioms safetySpec`).
* **certify**: export the harness with **two** roots (`miri_start` and the target), run it with
  `--check-body-vc-root <index of the target in body_roots>`. Each time the interpreter enters
  the target body at `bb0[0]`, the runner replays the generated body VC from that concrete state
  (`MiriTests.Verification.WholeBodyReplay.certify`, step budget 4096) and prints
  `body_vc: outcome=…; normal=…; stopped=…; impossible=false; no_ub=…`.

Harness pitfalls found and fixed (each cost one rerun; the failed attempts are kept under
`logs/attempt1`, `logs/attempt2`, `logs/attempt3`):

1. The exporter refuses any rustc but the pin:
   `lean-miri-mir-exporter: refusing compiler revision 20ddd01716a87c0fcf06ae4752d85a4abc15bcdf; expected pinned rustc 8eb778d04094d3af4b26580cab327e0413eb1e02`.
   It takes `rustc` from `PATH`; the pinned toolchain's `bin` has to come first.
2. The bare `miri` binary ignores `MIRI_SYSROOT`:
   `error: the current sysroot was built without -Zalways-encode-mir, or libcore seems missing.`
   Pass `--sysroot "$MIRI_SYSROOT"`.
3. The runner's control id must be `32 lowercase hexadecimal digits`.
4. **Guest stdout.** `native_runner` hard-codes `muteOutput := true` (`tools/NativeRunner.lean`
   lines 226 and 522), so file descriptors 1 and 2 are `Description.nullOutput`. A libc
   `write(1, …)` succeeds inside the interpreter (the harness's `assert!(count == len)` held)
   but the bytes are discarded: the first full round of runs (`logs/attempt2/*.run.log`) all
   ended with `finalized_exit code=0` and an empty stdout. Only Miri's own host-output shim
   reaches the host. `inputs/report.rs` therefore uses `miri_write_to_stdout` under
   `cfg(miri_entry)` (lean-miri and reference Miri) and libc `write` in the native build. The
   result words are the same bytes on all three paths.
5. `body_roots` in an export are ordered by def-path, not by `--root` order: `miri_start`
   precedes `stride`, but `index`, `bitmap_index`, `Philox4x32::*` and `DoubleFloat::*` precede
   `miri_start`. With a fixed index 1, the runner certified the whole `miri_start` program from
   entry and printed `body_vc: no certificate` once (budget). `certify` now looks the index up in
   the JSON.

## 4. Inputs

`inputs/*.rs` (plus `inputs/report.rs`, the shared output harness). The target bodies are
copied verbatim and were checked line by line against the sources at session start:

* `philox.rs`: `PHILOX_*` constants and `Philox4x32::{round, bump_key, block}` from
  `numenomics-core/src/rng.rs` lines 13–20 and 53–97. Identical, doc comments included. Harness:
  the three Random123 Philox-4x32-10 known-answer vectors from
  `tests/core_tests.rs::philox4x32_10_salmon_2011_reference_vectors`.
* `soa_roundtrip.rs`: `SoaParticleBuffer` struct, `new`, `from_aos`, `to_aos`, `index` from
  `vnext_soa.rs` lines 58–162 and 240–245. Omitted: `with_default_align`,
  `from_batched_device_buffer`. `GpuError` is a local enum with the four variants used, with
  the field types of `device.rs` and no `thiserror` attributes.
* `soa_arithmetic.rs`: the `stride` / `total_len` expressions of `new` and the `index`
  expression as free functions (`Option` instead of `GpuError`; receiver field as a parameter).
  These are transplanted expressions, not whole functions.
* `bitmap.rs`: the index arithmetic of `try_acquire` / `release_slot` / `new`, transplanted
  (not verbatim as a whole). In `bitmap_index` the original `break` out of the CAS loop is
  `return None`, and the atomic load/`fetch_or` are replaced by the `current` parameter.
* `pool.rs`: `ScratchPoolStats`, `ScratchSlotPool<T>` (with `unsafe impl Sync/Send`), `new`,
  `capacity`, `stats`, `try_acquire`, `acquire_or_overflow`, `release_slot`, `SlotOwnership`,
  `ScratchSlotGuard` with `Debug`, `is_pooled`, `slot_index`, `Deref`, `DerefMut`, `Drop`.
  Lines 395–640, identical except that the `Serialize, Deserialize` derives on
  `ScratchPoolStats` are dropped. Monomorphic wrappers `checkout`, `read_guard`, `write_guard`
  and `release` exist only to give the exporter non-generic roots.
* `double_float.rs`: `DoubleFloat` with `ZERO`, `from_f64`, `from_f32`, `to_f64`,
  `quick_two_sum`, `two_sum`, `split_f32`, `two_prod`, and the `Add` and `Mul` impls
  (lines 640–785). `Serialize, Deserialize` derives dropped; `Neg`, `Sub`, `Div` omitted.
  `float_add` / `float_mul` are root wrappers for the trait methods.
* `order_rank.rs`: the two statements of `calibration.rs` lines 518–519.
* `square_root.rs`: `square_root_allocation_k` from `cap.rs` lines 1512–1522 at `fec635d`,
  whole function.
* `ub_control.rs`: null-pointer read (negative control). `pool.rs --cfg alias_ub` is a second
  negative control: a forged second guard for an occupied slot, so two live `&mut u64` reach the
  same `UnsafeCell`, and the two are written in interleaved order.

`cfg(threaded)`, `cfg(extreme)` and `cfg(alias_ub)` select alternative `main`s. `cfg(miri_entry)`
adds `#![no_main]` + `miri_start` for the interpreted builds.

## 5. Results

### 5.1 Whole programs: execution and bit-exact agreement (concrete inputs only)

The guest stdout is one 16-hex-digit word per result. "Bit-exact" means `cmp` of the three
stdout files: native, reference Miri, lean-miri. Every harness also `assert!`s its expected values.

| Probe | Export (JSON) | lean-miri `run:` | lean-miri wall | ref. Miri | native = lean | Miri = lean |
|---|---|---|---|---|---|---|
| `philox` (3 KAT vectors, 12 words) | 49.3 MB, 1.5 s | `finalized_exit code=0` | 17.6 s | exit 0, 0.41 s | yes | yes |
| `soa_arithmetic` (stride/len/index, 15 words) | 49.3 MB | `finalized_exit code=0` | 19.6 s | 0.62 s | yes | yes |
| `soa_roundtrip` (`from_aos` + `to_aos` with `Vec<f64>`, `format!`, `String`; 6 f64 bit patterns incl. `-0.0`) | 49.9 MB | `finalized_exit code=0` | 14.8 s | 0.56 s | yes | yes |
| `bitmap` (index arithmetic, 9 words) | 49.3 MB | `finalized_exit code=0` | 14.0 s | 0.30 s | yes | yes |
| `pool` (65 slots: acquire all, exhaust, overflow slot, release, re-acquire, stats) | 51.7 MB | `finalized_exit code=0` | 114.5 s | 2.07 s | yes | yes |
| `pool_threaded` (2 threads, 1 slot, `Arc`, `yield_now`, 10 increments) | 67.8 MB | `finalized_exit code=0` (one seeded schedule: 366 scheduler choices among 12 070 choice-tape entries) | 38.1 s | 0.81 s | yes | yes |
| `double_float` (two_sum, quick_two_sum, split_f32, two_prod, Add, Mul on 5 pairs incl. subnormal and `-0.0`; 60 f32 bit patterns) | 49.4 MB | `finalized_exit code=0` | 103.3 s | 1.98 s | yes | yes |
| `double_float_extreme` (`two_prod(f32::MAX, 0.5)`) | 48.9 MB | `finalized_exit code=0` | 6.4 s | 0.10 s | yes (`hi = 0x7effffff`, `lo` NaN) | yes |
| `order_rank` (4 cases → 3, 11, 88, 1) | 49.2 MB | `finalized_exit code=0` | 9.6 s | 0.16 s | yes | yes |
| `square_root` (6 cases incl. NaN, ∞, ratio 0 → 3, 4, 2, 2, 2, 2) | 49.3 MB | `finalized_exit code=0` | 11.2 s | 0.22 s | yes | yes |
| `square_root_extreme` (`square_root_allocation_k(f64::MAX, 1.0)`) | 48.8 MB | `failed Miri.Interpreter.StepError.machineStop "the program aborted execution"` | 11.1 s | `error: abnormal termination: the program aborted execution` | native: `panicked … attempt to add with overflow`, SIGABRT 134; no stdout on any path | equal (empty) |
| `ub_control` (null read) | 48.7 MB | **`undefined_behavior`** `"DanglingIntPointer: Miri.Memory.AccessError.danglingIntegerPointer 0 1 (Miri.Memory.CheckInAllocMsg.memoryAccess)"`, frame `ub_control.rs:16` | 4.0 s | `Undefined Behavior: memory access failed: attempting to access 1 byte, but got null pointer` at `ub_control.rs:16:14` | (not run natively) | equal (empty) |
| `pool_alias_ub` (forged second guard) | 51.0 MB | **`undefined_behavior`** `"Tree Borrows read access: … TransitionError 39 (… ChildAccessForbidden (Miri.TreeBorrows.Permission.Disabled))"`, frame `pool.rs:360` (`*b += 1`) | 12.0 s | `Undefined Behavior: read access through <1046> at alloc173[0x0] is forbidden` at `pool.rs:360:5` | native prints `3`: the defect is invisible natively | equal (empty) |

Export time is 1.4–2.7 s per program. Each JSON is ~49 MB because the export includes the
standard-library startup and panic graph. Interpretation is about 25–100× slower than reference
Miri here. Both interpreters agree on every outcome, including the two UB sites and the abort.

Float note: the UI profile enables Miri's float nondeterminism, which in Miri perturbs only
non-IEEE-exact operations (transcendentals). Every float operation here (`+ - *`, casts,
`sqrt`, `ceil`, `max`) is exactly rounded, and all 60 + 2 + 6 + 6 + 4 result words agree bit for
bit across the three paths.

### 5.2 Single-root exports, VC generation, Lean checks

`mir/<id>.json` (lib build, one `--root`), `lean/VC_<id>.lean` from `tools/body-vc safety`.
"Transfers" is the number of `def transfer_*` (one per MIR location of every body in the
callee closure). "Bodies" counts the MIR bodies the VC covers.

| Root | Export | VC gen (`body-vc --no-check`) | Transfers / bodies | Lean check of `VC_<id>.lean` |
|---|---|---|---|---|
| `Philox4x32::round` | 7.8 MB, 0.8 s | 29.3 s | 5163 / 504 | **not finished**: killed after 2415 s wall at 10.1 GB RSS, to avoid an OOM kill of the other jobs (`philox_round.vccheck.log`, status 143). An earlier run with a 420 s limit also timed out (`attempt2/philox_round.vc.timeout420.log`). |
| `Philox4x32::bump_key` | 7.8 MB | 28.6 s | 5125 / 504 | not attempted (same size class) |
| `Philox4x32::block` | 7.9 MB | 28.7 s | 5196 / 507 | not attempted |
| `index` (SoA) | 0.3 MB | 3.2 s | 77 / 13 | **typechecks**, 72.7 s |
| `stride` (SoA) | 0.4 MB | 3.8 s | 132 / 19 | not run |
| `SoaParticleBuffer::from_aos` | 10.8 MB | 39.0 s | 6727 / 732 | not attempted |
| `bitmap_index` | 0.4 MB | 4.5 s | 223 / 23 | not run |
| `checkout` (pool) | 8.4 MB | 30.3 s | 5334 / 525 | not attempted |
| `write_guard` (pool, `DerefMut`, `&mut *cell.get()`) | 8.0 MB | 28.9 s | 5145 / 505 | not attempted |
| `release` (pool, `Drop`, `fetch_and`) | 8.5 MB | 30.2 s | 5321 / 544 | not attempted |
| `DoubleFloat::two_prod` | 0.1 MB | 3.1 s | 109 / 2 | **typechecks**, 107.0 s |
| `float_add` (`Add::add`) | 0.1 MB | 3.7 s | 82 / 4 | not run |
| `order_rank` | 0.3 MB | 3.1 s | 89 / 14 | not run |
| `square_root_allocation_k` | 0.5 MB | 3.7 s | 186 / 32 | not run |
| `load` (UB control) | 0.06 MB | 4.2 s | 2 / 1 | **typechecks**, 7.4 s |

The 5000+ transfers for the Philox and pool roots come from the bounds-check `Assert`s
(`ctr[0]`, `self.bitmap[word_idx]`, …): their failure edge calls
`core::panicking::panic_bounds_check`, and the VC includes the whole `core::fmt` closure behind
it. Arithmetic-only roots whose only panics are `panic_const_*` (no formatting), such as
`index`, `two_prod` and `order_rank`, stay at 2–32 bodies.

Separately, `import_mir` of the `Philox4x32::round` export (`lean/Import_philox_round.lean`)
elaborates in 173.1 s, `#check`s `program.document`, `BodyVCGen.ProgramNoUB` and
`BodyVCGen.prepareRoot`, and `#eval BodyVCGen.loadProgram program 0` prints
`"BodyVCGen.loadProgram accepted the selected root"` (`logs/philox_round.import.log`).

The only theorem checked in these files is the generated `GeneratedBodySafety.safetySpec`.
`#print axioms` (in `VC_soa_index`, `VC_float_two_prod`, `VC_ub_load`):

```
'GeneratedBodySafety.safetySpec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no extra `axiom`, no `native_decide`. `safetySpec` is **not a UB-freedom proof**.
It is a characterization, for all configurations, limits, choice policies and entry states:
`requiredAt config limits allowed entry ↔ entryMatchesLoaded ∧ ∀ failed error, Finishes … (.error error) → reportsUB error = false`.
In words: the generated VC holds exactly when every permitted finite error is non-UB. The
VC itself (`requiredAt` / `requiredFromRoot`) was **not proved** for any root. Proving it means
discharging every transfer under a caller-domain invariant (frame layout, initialized
arguments, allocator and borrow state). The project's only completed instance is
`examples/empty_function`, which needs 268 proof modules for a function with an empty body.
That was out of reach in this budget, and I did not attempt it.

### 5.3 Per-call VC certificates during execution (concrete states only)

`certify`: for every entry of the target body during the whole-program run, the runner replays
the generated whole-body VC from the actual prepared state and reports the verdict. Each line
is a checked, deterministic replay of **one concrete call** under the run's single seeded
schedule. It is executed in Lean's runtime, not kernel-checked, and says nothing about other
arguments or schedules.

| Target | Calls in harness | `body_vc` lines | Verdicts | Run wall |
|---|---|---|---|---|
| `Philox4x32::round` | 30 | 60 | all `normal=true; stopped=false; impossible=false; no_ub=true` | 53.4 s |
| `Philox4x32::bump_key` | 27 | 54 | all `no_ub=true` | 52.8 s |
| `Philox4x32::block` | 3 | 6 | all `no_ub=true` | 34.3 s |
| `index` | 5 | 10 | all `no_ub=true` | 51.3 s |
| `stride` | 6 | 12 | all `no_ub=true` | 58.7 s |
| `bitmap_index` | 5 | 10 | all `no_ub=true` | 39.2 s |
| `checkout` (`try_acquire`: `fetch_add`, `fetch_or`, `fetch_max`) | 67 | 134 | all `no_ub=true` | 431.6 s |
| `read_guard` (`Deref`, `&*cell.get()`) | 68 | 136 | all `no_ub=true` | 228.0 s |
| `write_guard` (`DerefMut`, `&mut *cell.get()`) | 66 | 132 | all `no_ub=true` | 342.1 s |
| `release` (`Drop` → `release_slot`, `fetch_sub`, `fetch_and`) | 3 | 6 | all `no_ub=true` | 217.4 s |
| `write_guard`, `--cfg threaded` (2 threads) | 10 | 20 | all `no_ub=true` | 74.9 s |
| `write_guard`, `--cfg alias_ub` | 2 | 2 | `no_ub=true` (each `deref_mut` alone is fine); the run then ends in `undefined_behavior` at `pool.rs:360` | 13.3 s |
| `DoubleFloat::two_prod` | 10 (5 direct + 5 via `Mul`) | 20 | all `no_ub=true` | 313.8 s |
| `two_prod`, `--cfg extreme` | 1 | 2 | `no_ub=true` (NaN is not UB) | 20.1 s |
| `order_rank` | 4 | 8 | all `no_ub=true` | 24.8 s |
| `square_root_allocation_k` | 6 | 12 | all `no_ub=true` | 33.5 s |
| `square_root_allocation_k`, `--cfg extreme` | 1 | 1 | `body_vc: no certificate` (the overflow panic runs into `panic_fmt`/abort past the 4096-step replay budget) | 37.5 s |
| `load` (UB control) | 1 | 1 | `outcome=Except.error (… undefinedBehavior "DanglingIntPointer: …"); normal=false; …; no_ub=false` | 11.0 s |

In completed runs the runner prints exactly two `body_vc` lines per call (checked against the
static call counts of all 16 completed certificate runs). In a run that stops on UB there is one line per call.

### 5.4 Summary per target (requested table)

"Exec" = whole-program interpreter outcome; "bit-exact" vs native; "VC" = whole-body safety VC
generated; "UB-free proved" = a kernel-checked theorem for all inputs. Time is the lean-miri
whole-program run.

| Target | Exported? | Interpreter outcome | Bit-exact vs native (and Miri)? | VC generated? | UB-freedom proved (scope) | Time |
|---|---|---|---|---|---|---|
| 1 Philox `round`/`bump_key`/`block` | yes | `finalized_exit code=0` | yes, 3 KAT vectors | yes (5.1–5.2 k transfers); Lean check not finished in 40 min | **no**. Executed: per-call certificates `no_ub=true` for 30 + 27 + 3 concrete calls | 17.6 s |
| 2 SoA stride/index arithmetic | yes | `finalized_exit code=0` | yes | yes (`index` 77, `stride` 132); `VC_soa_index` typechecks | **no**. Certificates for 5 + 6 concrete calls | 19.6 s |
| 2 SoA `new` + `from_aos` + `to_aos` (`Vec<f64>`) | yes | `finalized_exit code=0` | yes | yes (`from_aos` 6727) | **no** | 14.8 s |
| 3 Bitmap index arithmetic | yes | `finalized_exit code=0` | yes | yes (223) | **no**. Certificates for 5 calls | 14.0 s |
| 3 `ScratchSlotPool`, single thread | yes | `finalized_exit code=0` (Tree Borrows, atomics, `UnsafeCell`, `Box<[_]>`) | yes | yes (checkout 5334, write_guard 5145, release 5321) | **no**. Certificates for 67 checkout, 68 read_guard, 66 write_guard, 3 release calls, Tree Borrows on | 114.5 s |
| 3 `ScratchSlotPool`, 2 threads | yes | `finalized_exit code=0`, one seeded schedule, race detector on | yes | (same VCs) | **no**. 10 write_guard certificates on that schedule only | 38.1 s |
| 4 `DoubleFloat` two_sum/quick_two_sum/split/two_prod/Add/Mul | yes | `finalized_exit code=0` | yes, 60 f32 bit patterns | yes (`two_prod` 109, `float_add` 82); `VC_float_two_prod` typechecks | **no**. 10 + 1 `two_prod` certificates | 103.3 s |
| 4 `order_rank` | yes | `finalized_exit code=0` | yes | yes (89) | **no**. 4 certificates | 9.6 s |
| 4 `square_root_allocation_k` | yes | `finalized_exit code=0`; extreme input: `failed … machineStop "the program aborted execution"` (overflow panic) | yes; extreme: all three abort | yes (186) | **no**. 6 certificates; extreme: `no certificate` | 11.2 s |
| 5 UB controls (null read; aliased pool slot) | yes | `undefined_behavior` (both) | sites identical to Miri | `load`: 2 transfers, typechecks | the certificate reports `no_ub=false` | 4.0 s / 12.0 s |

Nothing in this track is "proved for all inputs". What was established, and on what:

* **For all inputs (kernel-checked):** only the generic `safetySpec` equivalence of each checked
  VC file, and the fact that the generated VC statements are well-typed Lean terms about the
  imported MIR. Neither excludes UB.
* **On concrete inputs (executed):** interpreter outcome, bit-exact output, and per-call VC
  certificates, all under one seeded schedule and choice tape. This is the same level of
  assurance as `cargo miri test`, with a Lean-defined semantics and with the VC replay as an
  extra cross-check between the step semantics and the generated VC.

### 5.5 `unsupported` / errors encountered

* The interpreter never returned `unsupported`, `failed` (other than the real abort) or
  `pending` on these inputs. Atomics (`fetch_add/or/and/sub/max`, `load`, Relaxed/Acquire/Release),
  `UnsafeCell`, `Box<[T]>`, `Vec`, `String`/`format!`, closures, `Option`/`Result`/`?`,
  `div_ceil`, `trailing_zeros`, `f32`/`f64` arithmetic, `sqrt`, `ceil`, float→int saturating
  casts, `std::thread::spawn`/`join`, `Arc`, `yield_now` and `miri_write_to_stdout` all
  executed.
* `native_runner` gives no guest stdout/stderr except through Miri's host-output shims
  (`muteOutput := true`, §3 item 4). This is a property of the stock runner, not an
  `unsupported` outcome, but it matters: a plain `println!` harness shows nothing.
* Without UI mode (`--ui-source/--ui-flags`) a `#![no_main]`/`miri_start` export is rejected:
  `uncaught exception: compiler did not select an rustc_main entry`.
* `body_vc: no certificate` for the panicking `square_root_allocation_k(f64::MAX, 1.0)` call
  (replay budget 4096 steps, fixed in `tools/NativeRunner.lean:476`).
* VC files over 10 MB could not be typechecked within 40 min / 12 GB.

### 5.6 What STATUS.md says is missing, compared with what I hit

* STATUS: *"Exclude UB on every permitted finite prefix … Resolution requires a kernel-checked
  theorem specifying the target, initial conditions, external contracts and permitted choices."*
  Confirmed. The tool generates such a VC for any exported root in seconds, but no proof
  tactic or automation discharges it. The only discharged instance in the repo is
  `empty_function`, under explicit caller-domain assumptions. No UB-freedom theorem for any of
  our functions was obtained.
* STATUS lists threads, synchronization, atomics, weak memory and data races in the acceptance
  scope. They worked for the 2-thread pool on one seeded schedule. STATUS itself says other
  interleavings are outside the proof scope ("other scheduler interleavings … are outside
  scope"); I did not vary the seed.
* STATUS: *"Unknown positions outside known span starts remain Unsupported"*, coroutine and UDP
  gaps. None of these were hit.
* STATUS: *"Historical successes do not establish successful execution in the current
  checkout."* At `ce41ca1a` every probe executed, and the reference Miri at the matching pin
  agreed on every outcome.

## 6. Comparison

* **`cargo miri`** (dynamic, one execution at a time). Here lean-miri behaves as a slower Miri:
  same outcomes, same UB sites (null read; Tree Borrows `Disabled` child access), same bytes,
  at about 25–100× the run time (4–115 s vs 0.04–2.1 s) plus a 49 MB export per program, a ~10.6 GB
  toolchain and about an hour of builds on 2 vCPUs. Its added value: the semantics is a Lean
  definition, so a run is the evaluation of a Lean term, and the per-call VC certificate checks
  the generated whole-body VC against the step semantics on real states. Neither turns a run
  into a proof, and neither covers inputs or schedules that were not executed. For catching UB
  in our crates, plain `cargo miri test` (with `-Zmiri-tree-borrows` and several
  `-Zmiri-seed`s for the pool) gives the same verdicts at a fraction of the cost.
* **Aeneas** (`pudding/rust-verify/NOTES.md` §5). Aeneas translates the safe subset into
  functional Lean and gave, in seconds, kernel-checked theorems for all inputs (`round`/`block`
  bijective, no panic or overflow, `#print axioms` = the three standard axioms). It cannot take
  `f64` (no `F64`), nested-loop `return`/`break`, `unsafe`, `UnsafeCell`, raw pointers or
  atomics, so the whole `ScratchSlotPool` and the float code are out of its reach. lean-miri
  takes all of that (unsafe, atomics, threads, Tree Borrows, IEEE floats, panics), but in this
  checkout it only *executes* such code. Its proof side yields statements with no practical
  route to a closed proof for real functions. The two are complementary: use Aeneas (or
  Verus) for functional correctness of the safe integer core (Philox, index arithmetic), and
  Miri / lean-miri runs for UB checking of the `unsafe` pool. A machine-checked UB-freedom
  statement for `ScratchSlotPool` under Tree Borrows is not available from either tool today.

## 7. Defects found in the Rust code

1. **`square_root_allocation_k` overflows on large finite inputs** (`numenomics-sbi/src/cap.rs`
   at `fec635d`, lines 1514–1522; the add is line 1521). `square_root_allocation_k(f64::MAX, 1.0)`:
   `inner = 2·(1+chi2)·c_ratio = +∞` (finite inputs pass the `is_finite` guard, the product
   overflows), `inner.sqrt().ceil().max(1.0) as usize` saturates to `usize::MAX`, and
   `1 + k_extra` overflows. With overflow checks, native, Miri and lean-miri all abort with
   `attempt to add with overflow` (`logs/square_root_extreme.*`). In a release build it wraps to
   **0**, which breaks the documented "Always returns at least `2`". The trigger is any input
   with `sqrt(2(1+chi2_hat)·c_ratio) ≥ 2^64`, i.e. `(1+chi2_hat)·c_ratio ≳ 1.7e38`, including
   `square_root_allocation_k(0.0, f64::MAX)`. The function was rewritten in `37f1f32` as
   `sqrt_alloc_integer_step` (cap.rs lines 1562–1581), and the same pattern remains:
   `ab.sqrt().floor().max(1.0) as usize` saturates and `(m + 1)` / `1 + m` overflow. In release
   that returns `1`. This last point is by reading the code; it was not executed here. (Lead
   note: the Miri track executed it and confirmed both the debug panic and the release `1`,
   see `../miri/NOTES.md` §5, D-2.) Fix: clamp
   before the cast (e.g. `.min(MAX_K as f64)`), or use `saturating_add`.
2. **`DoubleFloat::two_prod` / `Mul` give NaN for |hi| > f32::MAX / 4097 ≈ 8.3e34**
   (`vnext_soa.rs` `split_f32` line 713: `let c = SPLIT * a;`). Executed:
   `two_prod(f32::MAX, 0.5)` returns `hi = 0x7effffff` (finite) and `lo = NaN` on all three paths
   (`logs/double_float_extreme.*`). `split_f32` computes `c = 4097·a = +∞`, so
   `a_hi = ∞ − ∞ = NaN`. By IEEE NaN propagation (not executed separately),
   `Mul::mul` then returns `{NaN, NaN}` for, e.g., `DoubleFloat::from_f32(f32::MAX) * DoubleFloat::from_f32(0.5)`,
   whose exact value is representable. This is the known range limit of Veltkamp splitting. The
   doc comment ("exact error-free product of two `f32` values") does not state it, and the
   WGSL mirror presumably shares it. Relevant only if Hamiltonian energies can reach ~1e35.
3. No UB was found in `ScratchSlotPool`. Under Tree Borrows, with the race detector on, the
   single-thread scenario and one 2-thread schedule ran clean, and every pool entry certificate
   (204 single-thread calls, 10 threaded calls) reported `no_ub=true`. This is evidence for those executions only.

## 8. Files

* `inputs/`: Rust sources (§4); `inputs/report.rs`: output harness.
* `scripts/build.sh`, `scripts/job.sh`: build stages. `scripts/miriref.sh`: Miri reference
  setup with the `rustup default stable` fix. `scripts/probe.sh`: all probe stages (`native`,
  `whole`, `compare`, `single`, `vcgen`, `vccheck`, `certify`, `certify2`, `certone`).
  `scripts/certjobs.sh`: the two parallel certificate chains as run. `scripts/pkg.sh`:
  packaging of artifacts.
  On the VM, the certificate runs used a copy of `probe.sh` named `probe2.sh`, so the running
  script was not edited mid-run. The previous agent's `scripts/bakeoff.tar` (a tar of
  `inputs/` + `probe.sh`) was removed as a duplicate.
* `mir/`: single-root exports ≤ 2 MB as JSON; 7–11 MB single-root exports gzip'ed. The 49–68 MB
  whole-program exports are not kept. `mir/SHA256SUMS` and `mir/SIZES` list all 46 exports.
  Regenerate any of them with `scripts/probe.sh` (`whole <id>`, `vcgen`, `certone <id> <src> <root>`).
* `lean/`: `Import_philox_round.lean` (the `import_mir` script checked above) and the generated
  `VC_<id>.lean` files under 2 MB. To recheck one, copy `mir/<id>.json` next to it as
  `VC_<id>.mir.json` (the generated file imports it by that relative name) and run
  `LEAN_PATH=<lean-miri>/.lake/build/lib/lean lean -j1 VC_<id>.lean` from that directory. The
  10–14 MB VC files are listed in `lean/SHA256SUMS` / `lean/SIZES` only.
* `logs/`: every build, export, run, compare, VC generation, VC check and certificate log
  (`<id>.<step>.log`, each with the exact command, wall/user/sys time and exit status).
  `<id>.control.jsonl.gz` holds the runner's control stream (profile, choice tape, `run:` line,
  terminal record). `attempt1/`: runs before the exporter/`--sysroot` fix. `attempt2/`: the libc
  `write` round with muted stdout, plus the killed `philox_bump` import and the 420 s `body-vc`
  timeout. `attempt3/`: the certificate runs with the wrong root index.

## 9. Source drift

During this session the numenomics checkout advanced from `fec635d` to `37f1f32`
(2026-12-08 18:57 +0100), and `vnext_soa.rs` was committed and modified further. As of the
end of the session:

* `rng.rs` `Philox4x32::{round, bump_key, block}` and `vnext_soa.rs` `ScratchSlotPool` /
  `ScratchSlotGuard` are byte-identical to `inputs/`.
* `vnext_soa.rs` `SoaParticleBuffer::new` and `DoubleFloat::two_prod` differ only by rustfmt line
  breaks (token-identical).
* `calibration.rs` lines 518–519 are unchanged.
* `cap.rs::square_root_allocation_k` was replaced (see §7.1). `inputs/square_root.rs` is the
  `fec635d` version.

Colab session `fable_rv_leanmiri` was stopped at the end of this work
(`colab stop -s fable_rv_leanmiri`).
