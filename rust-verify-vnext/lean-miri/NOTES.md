# lean-miri execution and proof scope

The [snapshot A](../NOTES.md#historical-snapshots) probes compare exported MIR with
native execution and reference Miri. Ten programs completed with identical output.
An eleventh aborted on the D-1 allocation overflow in all three environments.
The archived `inputs/square_root.rs` predates the fix in v0.5.1. The extreme
double-float probe also reproduced D-4, which remains open.

| Component | Version |
|---|---|
| lean-miri | `ce41ca1a4d7bed6f13141efbeb62e9799789dd96` |
| Lean | `leanprover/lean4:v4.35.0` (from `lean-toolchain`) |
| rustc (exporter + native comparison) | `rustc 1.102.0-nightly (8eb778d04 2026-11-12)`, commit `8eb778d04094d3af4b26580cab327e0413eb1e02`, LLVM 23.1.5, rustup toolchain `miri-exporter-8eb778d04094` |
| Reference Miri | `93c45edea8b148a6b6f05ec9384449a04217143f` (`upstream/.pins/miri.commit`), built by `tools/setup-miri-reference.sh` |
| Export schema | 16 |

## Results by target

The ten successful probes matched native and reference Miri output bit for bit.
The interpreter also checked verification conditions (VCs) on individual calls.

| Probe | Concrete checks |
|---|---|
| Philox | Three known-answer vectors, 30 rounds, 27 key increments and three blocks |
| SoA | Five index and six stride calls, plus a vector layout round trip |
| Bitmap | Five index calls |
| Single-threaded pool | 67 checkouts, 68 reads, 66 writes and three releases under Tree Borrows |
| Two-threaded pool | Ten writes on one seeded schedule with race detection |
| DoubleFloat | 60 f32 patterns and 11 product checks including an extreme input |
| Conformal rank | Four calls |
| Allocation | Six ordinary calls and a separate abort on the extreme input |

## What the checks mean

The null read and forged second pool guard triggered undefined behavior at the same
sites in both interpreters. The native forged-guard program printed `3`. Individual
guard accesses could return `no_ub=true` before the combined execution failed.
The extreme allocation panic exceeded the replay budget and produced no certificate.

The small index, product and null-read files typechecked the generic `safetySpec`
equivalence. The larger Philox and pool conditions did not finish checking.
No whole-body UB-freedom theorem follows from these concrete calls.

## Rechecking an export

The [MIR inventory](mir/SHA256SUMS) lists 46 exports, including large whole programs
omitted from the tree. [The probe script](scripts/probe.sh) regenerates exports and
writes execution logs under `/content/logs`. For a retained `VC_<id>.lean`, place
the corresponding JSON alongside it as `VC_<id>.mir.json` and run
`LEAN_PATH=<lean-miri>/.lake/build/lib/lean lean -j1 VC_<id>.lean` with the pinned
toolchain. The [Lean inventory](lean/SHA256SUMS) also lists omitted large files.
