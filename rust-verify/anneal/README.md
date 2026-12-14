# Anneal MIR verification

The [`Anneal` CI job](../../.github/workflows/verify.yml) runs `cargo-anneal 0.2.0-alpha.18` over eight verification units (21 captured Rust functions) and requires six seeded mutants to fail proof auditing.

| Unit | Contract |
| :--- | :--- |
| [`stage`](stage/Spec.lean) | 32-bit `(stage, local_id)` packing and injectivity for tags $< 2^{12}$ and IDs $< 2^{20}$ |
| [`sota`](sota/Spec.lean) | Cascade DEO parity edge counts, discovery reserve, Stage-0 fallback allowance, and monotonic stop latch |
| [`walnuts`](walnuts/Spec.lean) | WALNUTS halving cap ($\min(m, 10)$), dyadic shift ($2^k \in [1, 1024]$), and planar fold hysteresis |
| [`philox`](philox/Spec.lean) | Exact four output words of one `Philox-4x32` round for every counter and key |
| [`pfn`](pfn/Spec.lean) | `numenomics-sbi/src/pfn_kernels.rs` discrete scalar kernels (visibility mask, dyadic CDF tickets, conformal rank, integer TV) |
| [`crates/soa_index`](crates/soa_index/proof/flat_index/Spec.lean) | SoA particle buffer flat index bounds and injectivity |
| [`crates/slot_pool`](crates/slot_pool/proof/claim_mask/Spec.lean) | `claim_mask` and `release_mask` bitmask invariants |

## Run on Linux x86-64

 Requires `bubblewrap` and `zstd` (run on a Linux host or GitHub Actions, never inside containers without unprivileged user namespaces):

```bash
bash rust-verify/anneal/install.sh
bash rust-verify/anneal/verify.sh
```
