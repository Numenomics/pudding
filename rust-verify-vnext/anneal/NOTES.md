# Anneal proofs for Cascade vNext

The [live suite](../../rust-verify/anneal/README.md) uses
`cargo-anneal 0.2.0-alpha.18` and bundled Lean 4.35.0. It rechecks the three
integer kernels proved with alpha.16 from
[snapshot A](../NOTES.md#historical-snapshots). Each proof concerns one captured
MIR body with `-Coverflow-checks=no`. Wrapping arithmetic is defined on all inputs.
The functional equalities have narrower domains.

| Kernel | Result |
|---|---|
| `flat_index` | Returns `coord * stride + particle` when representable. The SoA invariants imply bounds and injectivity. Debug overflow can panic. |
| `claim_mask` | Returns `2^bit` for `bit < 64`. |
| `release_mask` | Returns `u64::MAX − 2^bit` for `bit < 64`. |

The [SOTA unit](../../rust-verify/anneal/sota/Spec.lean) exercises Profile v2
`div_ceil` in the DEO count and `Ord::min` after saturating subtraction in the
fallback allowance. It also covers the downstream reserve and stop transition.
The [Philox proof](../../rust-verify/anneal/philox/Proof.lean) handles indexed
reads and both wrapping multiplications. The historical division, remainder
and checked multiplication probes remain outside CI. Alpha.18 rejects
`sqrt_alloc_integer_step` at the first `f64::is_finite` call, before
`saturating_add`. The overflow in [D-1](../NOTES.md) is fixed in v0.5.1.

The [four mutants](crate/mutants/) changed the flat index, its expected value, the
claim mask or the release precondition. All four failed on alpha.16.
The [CI script](../../rust-verify/anneal/verify.sh) requires each to fail
at proof checking on alpha.18. For example,
the machine masks a shift by 64 to zero, so `release_mask(64) = u64::MAX − 1`.

## Receipt scope

[Receipt hashes](RECEIPT_SHA256SUMS) identify the archived alpha.16 evidence. Each
`crate/*/proof/*/evidence/receipt.json.gz` binds source, request, capture, compiler
settings, model and specification hashes to the kernel replay and scope census.
The status `tainted_selected_unit_verified` records unsandboxed elaboration.
The result assumes faithful compiler capture, the experimental pointer-free MIR
semantics, the Lean kernel and foundations, and an intact verification environment.
Review the specifications alongside the captures. The receipts give no correspondence
to deployed binaries or coverage of other functions in the same crate.

The source comparison through `e21a163` found no change to the verified operations.
Later [Phase 3 work](../../VNEXT_SPEC_MAPPING.md#phase-3) on floating-point arrays,
transforms and samplers lies outside these receipts.
