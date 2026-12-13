# Cascade v5.4 pilot and Milestones 2–5

## Verification scope

The [specification map](SPEC_MAPPING.md) ties the Lean statements to these historical versions of
`numenomics`. The real-arithmetic proofs assume the specified densities and exact operations.
They leave rounding, overflow and the correspondence with a deployed binary to separate checks.

| Stage | Engine revision | Specification freeze | Frozen targets | Coverage |
|---|---|---|---:|---|
| Pilot | `d493d01` (PR #6) | `fa9323d` | 43 | Frozen pullback, defensive importance sampling, Philox and substreams |
| 2 | v0.2.0 `29cee04` | `020eb12`, amended below | 26 | Leapfrog, tempered SMC, Suwa–Todo pools and delayed acceptance |
| 3 | `29cee04` | `c024685` | 27 | MAMS, multinomial NUTS and WALNUTS |
| 4 | `29cee04` | `598f85a` | 23 | Sticky Zig-Zag, CROWN-OS* and Stein-SOS |
| 5 | `29cee04` plus PR #8 `6ce0f6f` | `d154858` | 9 | Orbit composition, coupled sticky dynamics and certificate rounding |

Lean and Mathlib v4.36.0 (`fc4f59e` for Mathlib) cover 128 frozen targets, five additional
bridge theorems and 24 witnesses. The [Cascade audit](lean/Cascade/Audit.lean) also includes
[107 later results](SOTA_FOUNDATIONS.md), bringing its count to 264. The original pilot
reproduction used Pudding `0a686a8`.

## Pilot findings

These findings describe `d493d01`. Engine commit `abf98cb` fixed F-1, F-2 and F-6.

| ID | Finding at the pilot revision | Evidence or consequence |
|---|---|---|
| F-1 | `FunnelTransform::from_parts` skipped validation. Inversion needs a permutation, parents before children and location parents outside the child set. Duplicate children resolve by last write in both lookups. | The determinant product needs unique children. Neither R-before-C nor `a ≠ p(i)` enters the proof. See `FunnelBasic`, `FunnelDeriv` and the Verus validator. |
| F-2 | DPLR used a Gram-corrected determinant but assumed orthonormal Ritz vectors in the inverse and both solves. Loss of orthogonality can bias Route A weights for large charts (`d > 128`). | `dplr_rust_inverse_needs_orthonormal` exhibits the failure. `dplr_woodbury` proves the general inverse. |
| F-3 | The design lists 13 stage tags. Rust includes a fourteenth, `STAGE_BASIN = 14`. | `stage_tags_distinct` |
| F-4 | The elliptical χ² bound requires local square integrability on a ball of radius `R > 0`. At `R = 0`, `p(z) = ‖z‖^{-(d+ν)}` meets the tail bound but `∫p²/q_0` diverges at zero. | `chi2_finite_elliptical` |
| F-5 | The product χ² bound uses the chart's whitened axes. In an informal 2D example rotated 45°, the integrand in an axis tube scales as `abs(z₁)^(1−2ν)` and diverges for `½ < ν ≤ 1`. | `chi2_finite_product` and the single standard chart case `chi2_finite_product_std` |
| F-6 | Packing truncates local IDs to 20 bits and stage tags to 12. The two pilot probe ranges starting at `k + 1` and `d + k + 1` can overlap after masking for `d > 2^19`. | `stage_chain_id_boundary` and a Kani counterexample. In-range stages remain separate. |
| F-7 | The unguarded lane counter wraps after `2^34` words. | `substream_period` |
| F-8 | Counter collision freedom holds within one key. Phase separation assumes distinct derived keys, since `derive_phase_key` keeps 64 of 128 bits. | `counter_collision_free` gives no guarantee across all root seeds. |
| F-9 | The pullback needs measurable `ℓ_u` and a nonzero Jacobian everywhere. A C² bijection can have zero derivative on a fat Cantor set. The tower argument requires joint a.e. measurability in plan and draws. | `pullback_measure`, `zhat_unbiased_tower`. Cascade has positive scales, invertible S and unit QTM determinant. |
| F-10 | Identical marginals suffice for unbiasedness. Positive mixture weights suffice without the `0.05/K` floor. | `T_nc` is smooth without plan validity and `substream_word_stream` holds for all n. |
| F-11 | The reverse sweep leaves `adj[i]` intact after writing `g_u[i]`. | `tnc_vjp` justifies this because the sweep never reads it again. |
| F-12 | Philox is bit-exact. Local and parallel outputs also depend on `exp` and `ln`, whose last bits can vary. Miri exposed a difference between `forward_into` and `forward` on identical input. | The deterministic-float rerun passed. Portable replay needs a pinned math implementation. |

## Milestone 2 findings

| ID | Finding | Scope | Resolution |
|---|---|---|---|
| M2-F1 | `feynman_kac_step_unbiased` in `020eb12` omitted `∀ x, G x ≠ ⊤`. On `α = Unit, G ≡ ⊤`, `ℝ≥0∞` arithmetic gives `⊤ * ⊤⁻¹ = 0 ≠ ⊤` (machine-checked counterexample). | spec precision | Amended at `6853a98` (real `ENNReal.ofReal` SMC potentials are always finite). |
| M2-F2 | `hmc_mh_invariant` and `smc_multichart_aux_hmc_invariant` in `020eb12` omitted `∀ z, ρ z ≠ ⊤`. When `ρ = ⊤` on a set exchanged with a finite-density set, `a / ⊤ = 0` breaks detailed balance (machine-checked counterexample). | spec precision | Amended at `f787d35` (real `ENNReal.ofReal` densities are always finite). |
| M2-F3 | `smc_reweight_and_select_ancestors` (`cascade.rs:2442–2455`) aborts with `OracleError::DomainError` if all `n_ancestors ≥ 8` resample to 1 distinct ancestor. Dropping aborted runs from replicate averages conditions on survival and can bias the estimate relative to the Feynman–Kac identity `𝔼[Ẑ_T] = Z`. Extinction with `Ẑ = 0` is a different convention. | informational | Keep the unfiltered population for the Feynman–Kac identity. |
| M2-F4 | `discover_funnel_transform_highd` could attach a `hub_suspect` as a location parent even when that coordinate was already selected as a scale child. | medium (Rust) | Fixed in `numenomics` commit `abf98cb` (`!selected.iter().any(\|e\| e.child == hub)` guard). |

## Milestone 3 implementation details

At `29cee04`, the proofs depend on four details of the Rust algorithms.

1. `build_tree` enables cross-boundary U-turn checks at depth 2 and `nuts_transition` at depth 1. Both thresholds mean at least four merged states (`nuts.rs:4981,5122`).
2. The merged energy diameter must pass before biased progressive selection. The merged U-turn test follows selection, so eligibility is symmetric between the halves (`nuts.rs:5088–5166`).
3. WALNUTS tests each coarser level `j < k` from `(q′, −p′)` with forward step `+h / 2^j`. The reverse trajectory selects the same level even at `k_max` (`nuts.rs:4735–4805`).
4. The MAMS rapidity formula for `δ > 1` avoids overflow and agrees algebraically with the small-δ branch for both `u′` and `log_jac` (`mams.rs:567–690`).

## Milestones 4 and 5

Verus checked 33 obligations for the four-way `IndexedEventHeap`. The [Rust notes](rust-verify/NOTES.md)
describe the ordering model and the five Kani certificate harnesses, including which operations
were checked exhaustively.

Milestone 5 connects a partial WALNUTS step to NUTS selection, proves generator invariance
for a coupled spike-and-slab potential and bounds interval, dyadic, BSP and `RefDistTracker`
operations. Five results supplement the nine frozen statements. The [orbit proofs](lean/Cascade/WalnutsNutsBridge.lean)
include `rustOrderWalnutsNuts_arbitrary_depth`, `rustOrderWalnutsNuts_selects_on_merged_turn`,
`lowRankMetric_kinetic_even` and `walnutsNutsTargetMarginalInvariant`.
[Certificate rounding](lean/Cascade/CertFloatingPoint.lean) adds `arbitraryBspCutRefinesInductive`.
