# Cascade vNext Rust verification

## Status in numenomics v0.5.1 (`3b115b7`)

These statuses come from source review. The experiments below ran on earlier snapshots.

| ID | Historical failure | v0.5.1 |
|---|---|---|
| D-1 | `square_root_allocation_k(f64::MAX, 1.0)` overflowed after a saturating cast and returned 0 in release. | Fixed. The wrapper delegates to the guarded integer step. |
| D-2 | At `37f1f32`, `sqrt_alloc_integer_step` still overflowed on increment and could return 1. | Fixed. Nonfinite products return `usize::MAX` and increments saturate. |
| D-3 | `optimal_csir_candidates` could wrap the largest cost ratio to a batch of 2. | Fixed. It checks finite costs, handles infinite radicands and saturates the addition. |
| D-4 | `DoubleFloat::from_f64(1e36) * DoubleFloat::from_f64(1.0)` produced two NaNs. | **Open.** Rust and WGSL still split with unscaled `4097.0 * a`. This overflows above roughly `8.3e34` in magnitude. Scale before splitting or enforce a range bound. |
| D-5 | `SoaParticleBuffer::new(1<<31, 1<<30, 32)` could panic even though the element count fit. | Fixed. The constructor checks byte length against `isize::MAX` and returns `LaunchDimensionOverflow`. |

## Historical snapshots

| Snapshot | Content | Used by |
|---|---|---|
| A | `numenomics@fec635d` plus the `crates/numenomics-gpu/src/vnext_soa.rs` that was uncommitted at that time (sha256 `ae627b20…`; tarball sha256 `ac7376ce…`) | all three tracks |
| B | `git archive 37f1f32` (committed `feat/cascade-vnext` head on 2026-12-08) | Miri: harness again, plus the crate test suites |

Snapshot B reformatted the pool, SoA buffer and double-float code and replaced the SBI
allocation formula with the integer step. The earlier probes deliberately check some
failure cases, so passing those tests can confirm a defect.

## What each tool established

- [Miri](miri/NOTES.md) exercised the live crates and detected all six seeded pool
  mutations. The crate suites had 59 passes, 23 timeouts, nine assertion failures and
  five Stacked Borrows reports in a dependency.
- [Anneal](anneal/NOTES.md) proved three integer kernels on captured MIR. The receipts
  cover individual functions under the recorded compiler settings.
- [lean-miri](lean-miri/NOTES.md) agreed with reference Miri on concrete executions
  and two negative controls. The generated verification conditions remain unproved.

No result here establishes safety of `ScratchSlotPool` for all schedules. The historical
review also found release-mode access to SoA padding through unchecked logical indices
(N-1), an unbounded retry loop inconsistent with a wait-free claim (N-2), an unreachable
zero conformal rank (N-3), a dependency retagging report (N-4) and sensitivity of replay
assertions to the math library (N-5). See the [vNext findings](../VNEXT_REPORT.md)
for the mathematical assumptions behind the allocation and scheduler checks.
