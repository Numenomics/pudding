# Rust verification for the pilot and Milestones 2–5

The [pilot ledger](../REPORT.md) records the source revisions. The [extracted crate](extracted/)
keeps integer RNG and stage code from `d493d01` and adds a frozen-plan validator. Its
15 tests include three Random123 vectors, 10,000 round trips and the stage boundary alias.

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

Kani 0.68.0 with CBMC 6.11.0 completed eight of 13 harnesses, including one expected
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

## Lean and extracted code

The [Lean mirror](../lean/Cascade/Rng.lean) proves Philox bijectivity with modular
inverses `0x991A7CDB` and `0x6D7CAE67`. It also establishes the stage ranges,
fixed-key counter separation and the substream layout and period.

Aeneas proved round and block bijectivity and stage injectivity on extracted code.
The flat integer validator proves permutation and parent precedence. Nested returns
and missing f64 support blocked the original validator. Hax's legacy Lean backend
proved the round result but lacked the vector operations needed for the plan.
[Anneal](anneal/README.md) verified stage packing on captured MIR. The Philox
capture still needs a proof for wrapping multiplication.

## Miri

The [transform probes](miri/README.md) exercised Philox, dense whitening (d = 6),
a funnel (d = 5) and DPLR whitening (d = 140). Miri found no undefined behavior
on completed paths. The AVX2 DPLR run stopped at inline assembly in
`private-gemm-x86`. Only the portable fallback completed. The funnel needed
deterministic floats for bit equality (F-12). Rerunning `miri_run.sh` writes
`$SCRATCH/miri-<label>-<test>.log`.
