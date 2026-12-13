# Anneal proofs for Cascade vNext

`cargo-anneal 0.2.0-alpha.16` and Lean 4.35.0 verified three of twelve kernel groups
from [snapshot A](../NOTES.md#historical-snapshots). Each proof concerns one captured
MIR body with `-Coverflow-checks=no`. Wrapping arithmetic is defined on all inputs.
The functional equalities have narrower domains.

| Kernel | Result |
|---|---|
| `flat_index` | Returns `coord * stride + particle` when representable. The SoA invariants imply bounds and injectivity. Debug overflow can panic. |
| `claim_mask` | Returns `2^bit` for `bit < 64`. |
| `release_mask` | Returns `u64::MAX − 2^bit` for `bit < 64`. |

The other captures left division and remainder without automation. The experimental
Profile v2 cases (`div_ceil`, `checked_mul` and Philox) have no proof here. The tool
rejected `Ord::min`, closures and floating-point inputs, including the allocation
function implicated in [D-1](../NOTES.md). That overflow is fixed in v0.5.1.

The [four mutants](crate/mutants/) changed the flat index, its expected value, the
claim mask or the release precondition. All four failed verification. For example,
the machine masks a shift by 64 to zero, so `release_mask(64) = u64::MAX − 1`.

## Receipt scope

[Receipt hashes](RECEIPT_SHA256SUMS) identify the archived evidence. Each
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
