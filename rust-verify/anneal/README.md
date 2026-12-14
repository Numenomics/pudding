# Anneal on captured Rust MIR

The [verification workflow](../../.github/workflows/verify.yml) runs eight selected
units covering 21 Rust functions. Each request captures the listed source files
again. The contracts describe those extracts on x86-64 with overflow checks off.
They do not cover the surrounding sampler or a deployed binary.

| Unit | Contract |
|---|---|
| [stage](stage/Spec.lean) | Exact 32-bit packing for every input and injectivity for tags below 2¹² and local IDs below 2²⁰. |
| [sota](sota/Spec.lean) | Exact DEO edge counts, downstream reserve, Stage 0 fallback allowance and stop latch, including the laws below. |
| [walnuts](walnuts/Spec.lean) | Exact WALNUTS halving cap (`min(m, 10)`), dyadic micro-step shift (`1_u32 << k ∈ [1, 1024]` after capping), and planar fold hysteresis transitions (`fold_inside_step`, `fold_peaks_step`), including deadband stability. |
| [philox](philox/Spec.lean) | Exact four output words of one Philox4x32 round for every counter and key. |
| [pfn](pfn/Spec.lean) | Byte-identical `numenomics-sbi/src/pfn_kernels.rs` PFN discrete kernels: context cross-attention mask, dyadic CDF prefix/anchor/delta/ticket partition, split-conformal rank and division-free integer TV acceptance. |
| [flat_index, claim_mask, release_mask](../../rust-verify-vnext/anneal/NOTES.md) | SoA indexing and slot masks under their respective bounds. |

## Reproduce the CI checks

Run from the repository root on Linux x86-64 with Rust, Cargo, curl, Python 3 and
a supported Anneal sandbox.

```bash
bash rust-verify-vnext/anneal/scripts/install.sh
bash rust-verify/anneal/verify.sh
```

The [installer](../../rust-verify-vnext/anneal/scripts/install.sh) pins
`cargo-anneal@0.2.0-alpha.18` ([release](https://github.com/google/anneal/releases/tag/anneal-v0.2.0-alpha.18))
and checks the SHA-256 of the [matching toolchain archive](https://github.com/google/anneal/releases/tag/anneal-toolchain-f0489d845663-6f5c841a7b2cddad)
before `cargo anneal setup --local-archive`. The bundle supplies the capture
compiler and Lean 4.35.0. The repository's separate Lean audit uses Lean 4.36.0.

[verify.sh](verify.sh) runs full verification, including kernel replay. Each
[mutant](../../rust-verify-vnext/anneal/crate/mutants/) must exit nonzero and
produce a failed proof receipt. A missing tool or a capture error fails CI.
For one unit, run `cargo anneal verify --request rust-verify/anneal/sota/request.json`.

## SOTA contracts

[lib.rs](sota/lib.rs) keeps the body of `deo_edge_tries` from
`numenomics-vnext/src/sota/plan.rs`. The accounting extracts take the values
of `ctx.chains()` and `ctx.warm_left()` as inputs. The stop transition from
`numenomics-algo/src/nuts.rs` takes the callback result as a Boolean and returns
the next latch state. The [proof](sota/Proof.lean) covers every valid entry and
preserves caller memory.

* For `n` completed rounds, an edge whose parity matches the starting parity
  gets `⌈n/2⌉` attempts. Every other edge gets `⌊n/2⌋`. The model satisfies
  `model a p e + model b ((p + a) % 2) e = model (a + b) p e` over the
  naturals. Comparing to a single machine call requires a representable sum.
* Reserve is `(300 + 32 * chains) mod 2⁶⁴`. The proof also gives the unwrapped
  formula when the mathematical result fits.
* Fallback is `min(32, warm_left.saturating_sub(reserve))` before the
  caller's 32-evaluation gate. It is at most 32. If the reserve fits, adding it
  to the allowance stays within the remaining budget. Otherwise allowance is zero.
* The new latch equals `latched || polled`. A later negative observation cannot
  clear it. Callback effects and the sampler's polling schedule are outside scope.
* In [walnuts/lib.rs](walnuts/lib.rs) (verbatim from `numenomics@0956d8e`), `walnuts_cap_halvings`
  bounds the halving level by 10 so `walnuts_dyadic_steps` (`1_u32 << k`) equals `2^k ∈ [1, 1024]`
  without shift wrap. `fold_inside_step` and `fold_peaks_step` preserve `inside = true` and the
  running peak count whenever `below_low` is false, and increment `peaks` modulo `2⁶⁴` (exact
  `peaks + 1` when `peaks + 1 < 2⁶⁴`) on a fresh entry `(!below_low && !inside && above_high)`.

## Profile v2 observations on alpha.18

Colab captured all four SOTA bodies and the nine-block Philox round, and bundled
Lean checked the proofs with shared `Steps.lean` lemmas against the driver's
generated `Captured.lean`. Because Colab lacks unprivileged `bubblewrap`
containment for final kernel replay, full alpha.18 receipts and negative-mutant
verdicts run in the GitHub Actions `Anneal` job (`rust-verify/anneal/verify.sh`).

The proof steps through `numDivCeil`, `numSaturatingSub` and `cmpMin`
using the core-call semantics. The [Philox proof](philox/Proof.lean) uses
the same [step lemmas](Steps.lean) for local writes, casts and binary operations.
For the round copied from `numenomics@d493d01`, symbolic execution stopped in
`bb1` on the indexed copy of `ctr[0]`. The lower-level WP proof handles the
array reads, both `wrapping_mul` sysroot calls, shifts, casts, XORs and array
construction. Both 32-by-32 products fit in 64 bits.

The capture driver rejected `numenomics-sbi/src/cap.rs::sqrt_alloc_integer_step`
at the first terminator with the following diagnostic.

```text
bb0 terminator: unsupported core/alloc call `core::f64::<impl f64>::is_finite`
```

It never reached `saturating_add`. This function has no MIR proof
and is excluded from the positive suite.
