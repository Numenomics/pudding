# Cascade vNext: Rust code verification bake-off (`miri` / `anneal` / `lean-miri`)

Date: 2026-12-08. Branch `feat/cascade-vnext-lean`. This directory holds the code-level track
for Cascade vNext. It does not touch `lean/Cascade/*`, `rust-verify/*`, `SPEC_MAPPING.md` or
`REPORT.md` (those belong to the v0.2 work).

Three tools were applied to the real vNext Rust code in `Numenomics/numenomics`
(branch `feat/cascade-vnext`):

| Track | Tool | Kind | Details |
|---|---|---|---|
| `miri/` | `rust-lang/miri` (`cargo +nightly miri test`) | dynamic UB detector, one execution at a time | [`miri/NOTES.md`](miri/NOTES.md) |
| `anneal/` | `google/anneal` `0.2.0-alpha.16` | Lean-kernel-checked theorems on the captured MIR of one function | [`anneal/NOTES.md`](anneal/NOTES.md) |
| `lean-miri/` | `proofs-rs/lean-miri` `ce41ca1a` | Lean 4 port of Miri: executes exported MIR, generates safety VCs | [`lean-miri/NOTES.md`](lean-miri/NOTES.md) |

All builds and runs were done on Google Colab VMs (2 vCPU, 12 GB), one VM per track. Nothing
was built on the workstation. All three VMs are stopped.

## 1. What was verified, and against which source

| Snapshot | Content | Used by |
|---|---|---|
| A | `numenomics@fec635d` plus the `crates/numenomics-gpu/src/vnext_soa.rs` that was uncommitted at that time (sha256 `ae627b20…`; tarball sha256 `ac7376ce…`) | all three tracks |
| B | `git archive 37f1f32` (committed `feat/cascade-vnext` head on 2026-12-08) | Miri: harness again, plus the crate test suites |

The numenomics branch moved from `fec635d` to `5dbf238` to `37f1f32` during this work. The
pool, the SoA buffer and `DoubleFloat` differ between A and B only by formatting, and
`square_root_allocation_k` became `sqrt_alloc_integer_step` in `37f1f32`. The working tree had
further uncommitted edits on 2026-12-08 (WGSL kernels, planner, cert-pdmp). They do not touch
`ScratchSlotPool`, `SoaParticleBuffer`, `DoubleFloat`, `optimal_csir_candidates`, `cap.rs` or
`calibration.rs`. They are not covered by the crate-suite results.

Targets: `numenomics-gpu/src/vnext_soa.rs` (`ScratchSlotPool`, `SoaParticleBuffer`,
`DoubleFloat`, `optimal_csir_candidates`), `numenomics-sbi/src/{cap.rs, calibration.rs}`
(`square_root_allocation_k` / `sqrt_alloc_integer_step`, the conformal order rank), and
through the crate suites `numenomics-ir/src/{interval.rs, wiener.rs, planner/ordinal.rs}` and
`numenomics-cert-pdmp/src/{enclosure.rs, cert_core.rs, spdmp.rs}`.

## 2. Exact results

### 2.1 Miri (`rustc 1.102.0-nightly (0d885462f 2026-12-07)`, `miri 0.1.0 (0d885462f4)`)

| Scope | Configurations | Result |
|---|---|---|
| Harness on the real crates, snapshot A (13 + 2 + 3 tests: pool, SoA, `DoubleFloat`, allocation laws, conformal rank) | Stacked Borrows; Tree Borrows; strict provenance + symbolic alignment | **13/13, 13/13, 13/13, 2/2, 3/3 PASS** |
| The 5 concurrent pool tests, snapshot A | 64 seeds (Stacked Borrows), 64 seeds (Tree Borrows), 32 seeds at 50 % preemption | **all PASS**, no data race |
| The crate's own 16-thread pool stress test | default | **PASS** (13.5 s) |
| Harness on committed `37f1f32` (15 + 3 + 3 tests) | Stacked Borrows; Tree Borrows; 16 seeds under each | **15/15, 15/15, 5/5, 5/5, 3/3, 3/3 PASS** |
| 6 seeded pool bugs (mutants) | 8 seeds each | **6/6 caught** (4 as data-race UB, 2 as panics / time-out) |
| The five crates' own suites on `37f1f32`, 96 tests, boxed at 420 s / 120 s per test | default Miri | 59 PASS, 23 TIMEOUT (prefix only), 9 FAIL, 5 UB |
| — the 9 FAIL | re-run with `-Zmiri-deterministic-floats` | **8 of 9 PASS**; the ninth ran 600 s without failing and did not finish. All nine are float-tolerance or bit-identity assertions that break under Miri's deliberate ULP noise on `powi`/`exp`/`ln`. No memory error |
| — the 5 UB | re-run with `-Zmiri-tree-borrows` | All five are one Stacked Borrows report **inside `crossbeam-epoch 0.9.21`** (`internal.rs:567`), reached through `rayon`. Under Tree Borrows: no report in 600 s / 1200 s (none finished). Not in our code |

**No undefined behaviour, no aliasing violation and no data race was found in Numenomics
code**, under Stacked Borrows, Tree Borrows, strict provenance with symbolic alignment, a
50 % preemption rate, and 64 schedule/weak-memory seeds. The only UB reports are in a
dependency (`crossbeam-epoch`, under Stacked Borrows only). The detector has teeth here: each of
six seeded pool bugs is caught (`miri/NOTES.md` §4.2), four of them as
`Undefined Behavior: Data race detected`. In particular, weakening **either** the `Acquire` on
the claim `fetch_or` **or** the `Release` on the release `fetch_and` to `Relaxed` is reported
as a data race on the slot payload. Both orderings are needed, and both are right.

### 2.2 anneal (`cargo-anneal 0.2.0-alpha.16`, Lean 4.35.0, pinned rustc 1.98 nightly)

| Kernel (extracted verbatim) | Result |
|---|---|
| `flat_index` (`SoaParticleBuffer::index`, `coord * stride + particle`) | **proved** for all inputs: no UB, returns exactly `c*s+q` when it fits; in bounds and injective under the SoA invariants. 66.9 s, axioms `[Quot.sound, propext]` |
| `claim_mask` (`1_u64 << bit`) | **proved**: no UB, `= 2^bit` for all `bit < 64`. 62.7 s |
| `release_mask` (`!(1_u64 << bit)`) | **proved**: no UB, `= u64::MAX − 2^bit`. 66.6 s |
| `release_word` (`slot_idx / 64`), `release_bit` (`slot_idx % 64`) | **not proved**: captured, but there is no div/rem automation |
| `n_words` (`div_ceil`), `total_len` (`checked_mul`), Philox `round` / `bump_key` / `block` | not attempted (Profile v2, experimental) |
| `try_acquire` body | refused (`core::cmp::Ord::min`) |
| `padded_stride` | refused (closure) |
| `order_rank`, `square_root_allocation_k`, `two_sum`, `allow_f32_forces`, `&[f64]` loop | refused (`unsupported type: f64` / `f32`) |
| 4 mutants (2 in the code, 2 in the spec) | all 4 fail to verify |

3 of 12 kernels proved. All three receipts are `tainted_selected_unit_verified`: Colab has no
bwrap or Landlock, so the Lean elaborator ran unsandboxed. The kernel check is not weakened by
that taint.

### 2.3 lean-miri (`ce41ca1a`, Lean 4.35.0, rustc `8eb778d04094`, reference Miri `93c45edea8b1`)

| Item | Result |
|---|---|
| Build | 63 min serial on 2 vCPU (Lean library 2256 s), 10.6 GB |
| 10 probe programs (Philox, SoA arithmetic and `from_aos`/`to_aos`, bitmap arithmetic, the real pool on 1 and 2 threads, `DoubleFloat`, `order_rank`, `square_root_allocation_k`) | all exported; all ran to `finalized_exit code=0`; stdout **bit-exact** against native and against reference Miri |
| Negative controls (null read; a forged second guard on one pool slot) | both reported as `undefined_behavior` at the same site as reference Miri. The forged guard is invisible natively (prints `3`) |
| `square_root_allocation_k(f64::MAX, 1.0)` | aborts on all three paths (`attempt to add with overflow`) |
| Whole-body safety VCs | generated for every root (77 to 6727 transfers) |
| **UB-freedom theorems proved** | **none.** Only the generic `safetySpec` equivalence typechecks, for the three small VC files. The Philox and pool VCs (10–14 MB) did not typecheck in 40 min / 10 GB |
| Per-call VC certificates | all `no_ub=true` on the executed states. Executed, not kernel-checked |
| Speed | 25–100× slower than reference Miri (4–115 s against 0.04–2.1 s), plus a 49 MB export per program |

## 3. Real defects found in the Rust code

None of these is undefined behaviour. All were confirmed by execution.

| # | Where | Defect | Found by | Confirmed by |
|---|---|---|---|---|
| D-1 | `numenomics-sbi/src/cap.rs`, `square_root_allocation_k` (`fec635d`, lines 1514–1522) | For finite inputs with `2(1+χ²)·c_ratio ≥ 2^128` (`(0, 1e39)`, `(1e20, 1e20)`, `(f64::MAX, 1.0)`), `sqrt().ceil() as usize` saturates and `1 + k_extra` overflows. Debug: panic `attempt to add with overflow`. Release: returns **0**. The doc says "Always returns at least 2". | reading the kernel anneal refused | anneal VM (native), lean-miri VM (native, Miri, lean-miri), Miri harness (debug panic, release `RETURNED 0`) |
| D-2 | `cap.rs`, `sqrt_alloc_integer_step` (`37f1f32`, lines 1562–1581) | The rewrite keeps the pattern: `floor() as usize` saturates, `m + 1` and `1 + m` overflow. Debug and Miri: panic `attempt to add with overflow`. Release: returns **1**. `square_root_allocation_k` is now a wrapper around it, so it also returns 1. | inspection | Miri harness `miri_sbi_integer_step.rs` |
| D-3 | `vnext_soa.rs`, `optimal_csir_candidates` | Same pattern: `1 + (radicand.sqrt().ceil() as usize)`. Debug and Miri: panic. Release: wraps to 0 and `.max(2)` turns it into **2**, the smallest batch for the largest cost ratio. `c_phi` and `c_block` are not checked for finiteness (`c_phi = inf` reaches the cast). | Miri harness | Miri, native debug, native release |
| D-4 | `vnext_soa.rs`, `DoubleFloat` (`split_f32`, `SPLIT = 4097.0`) | Veltkamp splitting overflows for `|x| > f32::MAX / 4097 ≈ 8.3e34`: `from_f64(1e36) * from_f64(1.0)` is `{NaN, NaN}`. `from_f64(1e39)` is `{inf, -inf}` and reads back as NaN; `from_f64(inf)` is `{inf, NaN}`. The doc ("exact error-free product") states no range. The WGSL mirror has the same split. | Miri harness and lean-miri probe, independently | Miri, native debug and release, lean-miri |
| D-5 | `vnext_soa.rs`, `SoaParticleBuffer::new` | `new(1<<31, 1<<30, 32)`: `dim * stride` fits `usize`, so the checked arithmetic passes, but the byte length exceeds `isize::MAX` and `vec![0.0; total_len]` panics with `capacity overflow`. The documented error is `LaunchDimensionOverflow`. | Miri harness | Miri, native |
| N-1 | `SoaParticleBuffer::get/set` | Bounds are only `debug_assert!`. In release `get(0, n_particles..stride)` reads padding and `get(0, stride)` reads `(1, 0)`. No UB (the slice index is checked), but a silent wrong value. | Miri harness | Miri (debug assert fires) |
| N-2 | `ScratchSlotPool` docs | The doc says "wait-free"; the code is lock-free only (the retry loop is unbounded under contention). `try_acquire` can return `None` while a slot is free for an instant. Both are benign. | review | — |
| N-3 | `calibration.rs` | The `order_rank == 0` branch cannot be reached (`ceil` of a positive value). Dead code. Already spec finding F-10. | harness grid | Miri |
| N-4 | `spdmp.rs`, `vnext_soa.rs` (every `rayon` call) | `crossbeam-epoch 0.9.21` fails Stacked Borrows at `internal.rs:567` (intrusive-list cast) on the first work-steal. Tree Borrows accepts it. A dependency issue; it only matters for which Miri mode CI uses. | Miri crate suites | Tree Borrows re-run |
| N-5 | bit-identity claims (cached-incumbent Block CSIR, resumable Rhee–Glynn; the same holds for the windowed-SPDMP claim of spec finding F-9) | They pass through `exp`/`ln`/`powi`, whose precision Rust does not fix. They rely on the same libm call returning the same bits every time. That is true on one machine with one libm and is not portable across platforms. Under Miri's float noise the `assert_eq!` on bits fails. | Miri crate suites | `-Zmiri-deterministic-floats` re-run |

Suggested fix for D-1 to D-3, one line each: clamp before the cast
(`.min(MAX_CANDIDATES as f64) as usize`) or use `saturating_add`. For D-4, state the range in
the doc and guard `|hi| < 8e34`, or scale before splitting. For D-5, also check
`total_len.checked_mul(size_of::<f64>())` against `isize::MAX`.

**No defect was found in `ScratchSlotPool`.**

## 4. Side by side on vNext idioms

The last four columns are the earlier bake-off (`../rust-verify/NOTES.md`). Those tools were
**not** re-run on vNext code; the cells restate what the earlier pilot showed on v0.2 code.

| Idiom in vNext code | Miri | anneal α16 | lean-miri | Verus | Aeneas → Lean | Hax | Kani |
|---|---|---|---|---|---|---|---|
| IEEE-754 `f64`/`f32` (`DoubleFloat`, allocation laws, intervals) | **runs**, bit-exact (digest equal to native debug and release). Only non-exact intrinsics (`powi`, transcendentals) are perturbed on purpose | **refused** (`unsupported type: f64`) | **runs**, bit-exact on 60+ patterns | `f64` not modelled | no `F64` | no `f64` models | not tried |
| `AtomicU64` + `UnsafeCell` + threads (`ScratchSlotPool`) | **runs**; race detector, weak-memory emulation, 64 seeds, 2 aliasing models | **out of scope** (pointer-free profiles) | **runs**, one seeded schedule | not tried (needs a rewrite to Verus' ghost-token atomics) | no `unsafe`, no atomics | no | no concurrency |
| Slices / `Vec` (`SoaParticleBuffer`, `from_aos`) | **runs** | Profile v2, experimental; not attempted | **runs** | yes (light rewrite) | yes, flat loops only | prelude lacks `Vec` | bounded |
| Integer index arithmetic (`index`, bit masks, `div_ceil`) | concrete grid only | **proved for all inputs** (3 kernels); `/` and `%` not | executed; VCs generated, not discharged | proved, about 1 s | proved, 4–6 s | `rng` part only | yes for small, times out on 32-bit multiply |
| "No UB" contract | per execution, whole program, all of `unsafe` Rust | for all inputs, one pointer-free function | per execution; the for-all statement exists but has no proof route | for all inputs, safe subset | for all inputs, safe subset | — | bounded |
| Proof effort | none (tests) | 85–105 proof lines per one-line kernel | none (no proofs possible) | 148–187 lines per file | 154–218 lines per file | 84 | 118 |
| Turnaround | 3–165 s per test; ×100 to ×1000 slower than native | 6–7 s fast check, 60–67 s with receipt | 4–115 s per program | 1–2 s | 4–6 s | 1.4 s | 0.3 s or timeout |
| Setup | 20 s + 60 s, 0.9 GB | 5.5 min, 3.6 GB, two container workarounds | 63 min, 10.6 GB | 3 s | 100 s | 1 s to 12 min | 15 s |
| Bugs it found in vNext code | D-3, D-4, D-5, N-1, N-4, N-5; confirmed D-1, D-2 | D-1 (by refusing the kernel, which made a human read it) | D-4; confirmed D-1 | — | — | — | — |

## 5. Verdict

**Miri earns a permanent place. anneal and lean-miri do not, today.**

* **Miri: adopt now, in CI.** It is the only tool of the seven that takes `ScratchSlotPool` as
  written (`unsafe`, `UnsafeCell`, atomics, threads), and the only one that takes the float
  code without a rewrite. It costs 80 s to install and no proof lines. It found three of the
  five defects and confirmed the other two. Its limit is known and must be stated with every
  result: it checks the executions it runs. The mutant suite turns that limit into something
  measurable: a CI job that runs the harness under Stacked Borrows, Tree Borrows and
  `-Zmiri-many-seeds`, and applies the six mutants as a canary, gives a regression gate that
  fails when either ordering is weakened. Use Tree Borrows for anything that reaches `rayon`
  (N-4). Whole crate suites are too slow under Miri
  (23 of 96 tests did not finish in a 420 s box); CI needs Miri-sized tests, as in `miri/harness/`.
* **anneal: keep the pilot, re-evaluate later.** What it proves is the strongest statement in
  this track: a kernel-checked theorem about the MIR the real compiler produced, for all
  inputs, with a hashed receipt. But α16 covers almost nothing vNext is made of: no floats, no
  closures, no `Ord::min`, no pointers, and no `/` or `%` automation. 3 of 12 kernels went
  through, each a one-line function, at about 100 proof lines per line of Rust. Verus proved
  the same class of fact (index and bit arithmetic) in a second with a fraction of the text
  in the earlier pilot. Re-test when Profile v2 is stable and floats or div/rem land.
* **lean-miri: no place yet.** Today it is a 25–100× slower Miri with a Lean-defined semantics.
  It agreed with reference Miri on every outcome, including both UB sites, which is real
  evidence for the port. But the feature that would justify it, a kernel-checked UB-freedom
  theorem, has no working proof route: the VCs for the pool are 10–14 MB and did not typecheck,
  and nothing discharges even the small ones. Re-test when the project ships VC automation.
* **Unchanged from the earlier pilot:** Verus for day-to-day proofs on safe integer code, and
  Aeneas → Lean when the proof must live next to the Lean specification. Neither can take the
  pool or the floats.

What this leaves open: nobody has a machine-checked, all-inputs, all-schedules UB-freedom
statement for `ScratchSlotPool`. The evidence is Miri on 64 seeds × 5 concurrent tests × 2
aliasing models, six caught mutants, and lean-miri agreeing on one schedule. The pool is 200
lines with one `unsafe` idiom; if a proof is wanted, the realistic route is a Verus model with
ghost permissions or a hand proof in Lean against a small-step model, not any of these three
tools.

## 6. Process notes

* Delegation: the anneal track and the lean-miri track were run by sub-agents (Opus 5.5,
  medium effort). I reviewed both outputs, compressed the large receipts and MIR exports, and
  did the Miri track myself. A first lean-miri delegate on `codex:gpt-6.2-sol` was stopped by
  its provider's content filter after it had started the builds. I did not retry on that
  provider; the Opus delegate continued from the partial state.
* Colab: one isolated session config per track (`/tmp/fable_rv_colab.json` and two delegate
  configs). `--high-mem` was refused, so all VMs were standard (the lean-miri VM was a T4
  runtime only because the CPU quota was full; the GPU was not used).
* One driver bug cost about 80 minutes of VM time and no correctness: with
  `-Zmiri-many-seeds`, `cargo miri test -- --list` prints the list once per seed, so the first
  64-seed run repeated each test up to six times before I stopped it. See `miri/NOTES.md` §6.

## 7. Layout

```
rust-verify-vnext/
  NOTES.md            this file
  miri/               NOTES.md, harness/ (3 test files), mutants/ (6 patches), scripts/, logs/
  anneal/             NOTES.md, crate/ (inputs, Spec.lean, Proof.lean, receipts), logs/, scripts/
  lean-miri/          NOTES.md, inputs/, mir/, lean/, logs/, scripts/
```
