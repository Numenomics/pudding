# Rust verification for the pilot, Milestones 2–5 and the SOTA plan

The [pilot ledger](../REPORT.md) records the source revisions. The [extracted crate](extracted/)
keeps integer RNG and stage code from `d493d01` and adds a frozen-plan validator and SOTA models.
Its 24 tests include three Random123 vectors, 10,000 round trips and the stage boundary alias.
The [Kani crate](kani/) has 11 ordinary tests. Both crates run with `cargo test --locked`.

## Verus

[CI](../.github/workflows/verify.yml) runs Verus `0.2026.12.06.d8ac11a` with Rust 1.100.1
on three files covering 87 obligations.

| Source | Count | Contract |
|---|---:|---|
| [Philox](verus/philox_verus.rs) | 44 | Both inverse directions for a round and a ten-round block, plus stage packing for tags below 4096 and local IDs below 2²⁰ |
| [Plan](verus/plan_verus.rs) | 10 | Success implies a permutation, unique children, parent precedence, valid location parents and roots before children. Floating-point checks lie outside this integer model. |
| [IndexedEventHeap](verus/indexed_event_heap_verus.rs) | 33 | Four-way heap order, capacity, unique coordinates and an exact inverse position map through insertion, removal and pop |

The heap models `cascade_pdmp.rs:382–551` with an order-preserving `u64` key for
`f64::total_cmp`. A parent has index `(i − 1) >> 2`. The proof covers comparison,
construction, both sifts, `upsert`, `remove`, `is_pending_hit_zero_at` and `pop`.
The position map bounds the number of entries. `lemma_heap_root_is_min` shows that
a successful pop returns the old global minimum. Only an empty heap returns `None`.

## Kani

Kani 0.68.0 with CBMC 6.11.0 completed eight of the original 13 harnesses, including one expected
counterexample. Five RNG inverse checks timed out without a verdict. Run `cargo kani`
in [kani](kani/) for model checking. CI runs `cargo test --locked` in both crates.

| Harness | Result | Wall time |
|---|---|---|
| `stage_chain_id_injective_in_range` | `VERIFICATION:- SUCCESSFUL` | 0.85 s |
| `stage_chain_id_not_injective_unbounded` (`should_panic`: finds the aliasing counterexample) | `VERIFICATION:- SUCCESSFUL (encountered one or more panics as expected)` | 0.28 s |
| `bump_key_injective` | `VERIFICATION:- SUCCESSFUL` | 0.35 s |
| `multiplier_inverse_lanes` (`lo32(M·x)·M⁻¹ == x`, one symbolic `u32`, CaDiCaL) | timeout, no verdict | 1200 s |
| `multiplier_inverse_m0_kissat` (M0 only, Kissat) | timeout, no verdict | 900 s |
| `round_inv_after_round` | timeout, no verdict | 900 s |
| `round_after_round_inv` | timeout, no verdict | 900 s |
| `block_inv_after_block` (unwind 11) | timeout, no verdict | 1500 s |

The five [certificate harnesses](kani/src/cert_kani.rs) cover hardened interval and dyadic
operations at `6ce0f6f`.

- Addition and subtraction each check all 2²⁵⁶ endpoint patterns for NaN propagation and
  independent one-ULP outward rounding, including infinite opposite endpoints.
- Multiplication checks the input NaN guard exhaustively and exercises six corner-NaN
  and four finite or subnormal cases. `combine_corners` checks all 2²⁵⁶ corner patterns.
- Squaring checks the input NaN guard over 2¹²⁸ patterns and seven regression cases.
  `combine_sq` checks non-NaN endpoints and nonnegative symbolic squares. Removing
  `next_down` from the non-straddling lower endpoint broke the harness.
- `dyadic_trunc_3limb_bounds` checks all 2¹²⁸ four-limb integers. Reverse-Horner
  reconstruction in f64 and `ldexp` scaling remain outside the proof.

## SOTA plan models

The changes against `numenomics` base `46702a0` (`7a435b0` and `0956d8e`) have eight additional
[harnesses](kani/src/sota_kani.rs). All eight passed under Kani 0.68.0 with
`cargo kani --harness sota_ --jobs 1` in [kani](kani/). This brings the
inventory to 21 harnesses, with 16 completed and five historical timeouts.

| Harness | Inputs and checked property |
|---|---|
| `sota_deo_split` | All byte-sized chunk lengths, starting parities and edges. Carried parity and attempts compose, and complementary edge counts sum to the round count. |
| `sota_latched_stop` | Zero through four retune steps and production draws each, with a single stop at any byte-sized poll index. Count only complete operations and stop consulting the callback after the latch. |
| `sota_discovery_reserve` | All `u64` warmup budgets and integer shares, `u32` chain counts and Boolean gate inputs. Skip ineligible discovery and preserve the available downstream reserve. |
| `sota_fixed_stride` | All eight-bit paths and strides one through four. The two retained indices are always `s` and `2s`. |
| `sota_thinning_bias` | All 16 IID fair paths. Under budget seven the endpoint succeeds 10 times and the fixed second draw eight times. |
| `sota_composite` | Eight dyadic inputs and geometry choices, covering a diagonal or sheared inner factor, an oblique outer factor and two different CGTT scales. Check exact round trips and determinant products. |
| `sota_walnuts_and_fold_deadband` | All `u8` halving caps and four-step upper-threshold bitmasks. Capped dyadic steps are powers of two in `1..=1024`, and the deadband never increments peak count while `below_low` stays false. |
| `sota_rejects_rollback` | All byte-sized stop poll positions up to eight and symbolic per-step rejection counts across three production transitions. Interrupted transitions roll back `n_walnuts_reversibility_rejects` to committed draws only. |

The [scheduling model](extracted/src/sota.rs) also tests attempt-weighted pooling,
automatic bridge fallback and prefix retention across every split of 80 transitions.
The [geometry model](extracted/src/geometry.rs) uses one driver with conditional
mean `a²` and scale `1 + a²`. Ordinary tests compare the determinant and score to
central differences at 324 points across four geometries, check both inverse
directions and verify the provenance and constant shift of the two log targets.
The models exercise selected contracts of the [upstream plan](../VNEXT_SPEC_MAPPING.md#sota-plan-after-46702a0).
They leave the discovery fit, arbitrary floating-point inputs and the full sampler
outside the bounded proofs.

## Lean and extracted code

The [Lean mirror](../lean/Cascade/Rng.lean) proves Philox bijectivity with modular
inverses `0x991A7CDB` and `0x6D7CAE67`. It also establishes the stage ranges,
fixed-key counter separation and the substream layout and period.

Aeneas proved round and block bijectivity and stage injectivity on extracted code.
The flat integer validator proves permutation and parent precedence. Nested returns
and missing f64 support blocked the original validator. Hax's legacy Lean backend
proved the round result but lacked the vector operations needed for the plan.

## Anneal

The [alpha.18 suite](anneal/README.md) checks stage packing and a full
Philox4x32 round on captured MIR. The round proof steps through both wrapping
multiplications and proves the products fit in 64 bits. Its contract gives the
four output lanes for every input. The inverse and ten-round results above
come from separate proofs.

The [SOTA unit](anneal/sota/Spec.lean) and [WALNUTS unit](anneal/walnuts/Spec.lean) connect eight
captured bodies (`7a435b0` and `0956d8e`) to exact models for every valid input. They prove DEO
chunk additivity, the reserve formula modulo 2⁶⁴, bounds on the saturating fallback allowance,
persistence of a latched stop, dyadic halving bounds `2^min(m, 10) ≤ 1024`, and planar fold
hysteresis deadband stability. CI also checks the [three vNext units](../rust-verify-vnext/anneal/NOTES.md). Allocation still encounters
an unsupported `f64::is_finite` call at capture.

The [PFN unit](anneal/pfn/Spec.lean) adds eight discrete scalar kernels for
context visibility, dyadic endpoints and tickets, conformal rank and integer
total variation. That brings the live suite to 21 functions in eight units.
CI checks the [extract](anneal/pfn/lib.rs) against its pinned SHA-256 before
installing Anneal. The [specification map](../VNEXT_SPEC_MAPPING.md#epistemic-pfn)
gives each input domain and its connection to the Lean results.

The [historical alpha.16 snapshot](../rust-verify-vnext/anneal/NOTES.md) had four
mutants for indexing and slot masks. The [live script](anneal/verify.sh) requires
six proof failures. `m5_pfn_owns_ticket_rust` includes the upper endpoint of a
half-open ticket interval. `m6_pfn_tv_accept_rust` replaces the factor 2 with 3
in the TV threshold, admitting excessive residuals.

## Miri

The [transform probes](miri/README.md) exercised Philox, dense whitening (d = 6),
a funnel (d = 5) and DPLR whitening (d = 140). Miri found no undefined behavior
on completed paths. The AVX2 DPLR run stopped at inline assembly in
`private-gemm-x86`. Only the portable fallback completed. The funnel needed
deterministic floats for bit equality (F-12). Rerunning `miri_run.sh` writes
`$SCRATCH/miri-<label>-<test>.log`.
