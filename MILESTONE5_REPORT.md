# Cascade v5.4 Milestone 5: Composition & Rounding Bridges, Bit-Level IEEE-754 Kani Harnesses, & CI Enforcement

**Result.** All **9** frozen Milestone 5 Lean 4 target statements plus **5** additional bridge theorems (`rustOrderWalnutsNuts_arbitrary_depth`, `rustOrderWalnutsNuts_selects_on_merged_turn`, `lowRankMetric_kinetic_even`, `walnutsNutsTargetMarginalInvariant`, `arbitraryBspCutRefinesInductive`) are proved with **zero** spec amendments, **zero** `sorry`, **zero** custom axioms, and **zero** native code—bringing the repository total to **133 proved Lean 4 theorems + 24 anti-vacuity witnesses = 157 audited Lean declarations**, every single one depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. In parallel:

- **Bit-level IEEE-754 Kani harnesses** (`rust-verify/kani/src/cert_kani.rs`, 691 LOC) verify exact independent 1-ULP outward rounding (`next_down`/`next_up`) and explicit `NaN` propagation directly on `Interval::{add, sub}`, factored `combine_corners` (exhaustive `2^256` corner-`NaN` & endpoint proof) + `Interval::mul` (input-`NaN` & corner-`NaN`/finite regressions), factored `combine_sq` (non-`NaN` endpoints & non-negative symbolic squares) + `Interval::sq` (input-`NaN` & finite/subnormal/infinite regressions), and 4-limb `Dyadic` integer decomposition across all `2^128` bit patterns (`5/5` new harnesses + `3/3` existing harnesses `VERIFICATION:- SUCCESSFUL`).
- **Continuous verification CI** (`.github/workflows/verify.yml`, 326 LOC) enforces all three Verus modules (`87 verified, 0 errors`, token-boundary/literal-aware zero `assume`/`admit`/`external_body` scan), the full Lean 4 build + recursive string/char-literal-aware forbidden-token scan + 157-declaration multiline standard-axiom audit, and `cargo test --locked` across `rust-verify/extracted` and `rust-verify/kani` on every push and pull request.

All five frozen specification files (`Spec.lean`, `Milestone2Spec.lean`, `Milestone3Spec.lean`, `Milestone4Spec.lean`, and `Milestone5Spec.lean`) are untouched since their freeze commits (`git diff d154858` empty on all five).

- **Source pin:** `Numenomics/numenomics` (`v0.2.0` `29cee04` + hardening PR #8 `6ce0f6f`)
- **Lean toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`)
- **Verus toolchain:** Verus `0.2026.12.06.d8ac11a`, Rust `1.100.1`
- **Kani toolchain:** Kani `0.68.0` / CBMC `6.11.0`
- **Spec freeze:** `d154858` (zero amendments)

---

## 1. Verified Theorem Inventory (14 Milestone 5 Lean 4 Theorems)

### Slice 1 — WALNUTS-Inside-NUTS Partial Reversible Orbit Composition (`lean/Cascade/WalnutsNutsBridge.lean`, 1,806 LOC)

Closes the Milestone 3 composition gap between WALNUTS's partial macro-step (`Option (Vec d × Vec d)`, returning `none` on backward coarser-level rejection) and NUTS's dyadic multinomial orbit invariance (`NutsOrbit.lean`), including both the exact Rust selection/stopping order and momentum-refresh target-marginal `π`-invariance:

| Theorem | Statement | Rust Correspondence (`nuts.rs`) |
|---|---|---|
| `walnutsPartialInvolutionBijection` | Partial reversible macro-step `Φ_partial` satisfies exact involutive domain/range bijection `Φ_partial (R z') = some (R z)` whenever `Φ_partial z = some z'` and `volume`-preservation on its domain | `walnuts_leapfrog_step` (`:4632–4815`) |
| `partialOrbitStochastic` | Partial-orbit multinomial NUTS kernel (diverging/terminating any doubling that hits a WALNUTS `none` step) defines a valid stochastic transition kernel with row sum `1` and zero mass on `none` | `build_tree`, `nuts_transition` (`:4821–5175`) |
| `partialNutsOrbitInvariant` | Exact phase-space Boltzmann invariance `∫ E_partial(z) exp(-H(z)) dz = ∫ f(z) exp(-H(z)) dz` for any `PartialRevStep μ₀` | `build_tree` divergence handling (`:4844–4967`) |
| `walnutsNutsCombinedInvariant` | Phase-space Boltzmann invariance of `partialNutsOrbitExpect` driven by `walnutsFwd` / `walnutsBwd` on `volume.withDensity (exp (-H ·))` | `nuts_transition` + `walnuts_leapfrog_step` |
| `rustOrderWalnutsNuts_arbitrary_depth` | Arbitrary-depth (`∀ D : ℕ`) symmetric correspondence with Rust's selection/stopping order (`nuts.rs:5088–5140`): when `bridgeOk := diamOk` (pre-selection energy-diameter) and `turnOk` lives in `valid (d + 1)`, depth `D + 1` still selects across the merge in both directions (L→R and R→L) with exact biased-progressive probabilities even when `¬ turnOk D totL totR`, while for EITHER left-half or right-half embedding into depth `D + 2`, both cross-half directions have probability `0` and both halves preserve their depth `D + 1` kernels verbatim | `nuts_transition` (`:5088–5140`) |
| `rustOrderWalnutsNuts_selects_on_merged_turn` | Depth-1 equal-weight specialization of `rustOrderWalnutsNuts_arbitrary_depth`: selects the valid singleton with probability `1` while marking `¬ valid 1` | `nuts_transition` (`:5088–5140`) |
| `lowRankMetric_kinetic_even` | Proves `M.kineticEnergy (-p) = M.kineticEnergy p` for any `LowRankMetric d k` | `LowRankDiagMetric::kinetic_energy` (`:1984–2077`) |
| `walnutsNutsTargetMarginalInvariant` | Composes `walnutsNutsCombinedInvariant` with independent momentum refresh `p ~ μp ∝ exp(-K(p))` for any separable Hamiltonian `H(q, p) = U(q) + K(p)` with even `K` (including `LowRankMetric.kineticEnergy`), proving true target-marginal `π`-invariance on `μθ = volume.withDensity (exp (-U ·))` | `nuts_transition` + momentum refresh |

### Slice 2 — Coupled $d$-Dimensional Sticky Zig-Zag Disintegration (`lean/Cascade/StickyZigZagCoupled.lean`, 712 LOC)

Closes the Milestone 4 multi-dimensional coupling gap by proving full $d$-D generator invariance directly against the coupled spike-and-slab product measure `μ_d = exp(-U(x)) · ∏_{i=0}^{d-1} (dx_i + κ_i⁻¹ δ_0(dx_i))` with non-separable coupled potential `U : (Fin d → ℝ) → ℝ` on smooth, compactly supported test functions:

| Theorem | Statement | Rust Correspondence (`cascade_pdmp.rs`) |
|---|---|---|
| `coupledStickyZigZagGeneratorInvariant` | `∫_{x} ∑_i (L_i f)(x) dμ_d(x) = 0` for arbitrary coupled `U : (Fin d → ℝ) → ℝ` via `measurePreserving_piFinSuccAbove` Fubini disintegration onto each coordinate `i` conditioned on `x_{-i}` | `schedule_coord`, `run_sticky_zigzag` (`:11–20, 798–804, 1080–1091`) |

### Slice 3 — Outward-Rounded Intervals, Wide-Mantissa Dyadics, Executable BSP, & `RefDistTracker` (`lean/Cascade/CertFloatingPoint.lean`, 311 LOC)

| Theorem | Statement & Scope | Rust Correspondence (`cert.rs`, `cascade_pdmp.rs`) |
|---|---|---|
| `outwardRoundedIntervalSound` | Any outward-rounded pair `(rd, ru)` with `rd(r) ≤ r ≤ ru(r)` preserves exact real interval enclosure across `add`, `sub`, `mul`, `sq`, `exp`, `ln` | `Interval::{add, sub, mul, sq, exp, ln}` (`cert.rs:45–189`) |
| `dyadicWideMantissaTruncSound` | Arbitrary-width integer base-`2^32` top-`k` limb truncation inequality `topVal · (2^32)^drop ≤ evalLimbs32 limbs ≤ (topVal + dropped) · (2^32)^drop` (note: production reverse-Horner `f64` assembly, directed `next_down`/`next_up` steps, and `ldexp` scaling are outside this integer-truncation theorem) | `Dyadic::abs_to_f64_{lower, upper}` (`cert.rs`) |
| `greedyBspRefinesInductive` | Executable guillotine-first BSP checker `bspVerifyExec` (depth-fuel recursion) returning `true` implies `BspCovers` | `verify_exact_box_coverage` (`cert.rs:818–911`) |
| `arbitraryBspCutRefinesInductive` | Generalizes BSP soundness to `bspVerifyThreaded`: ANY legal internal cut chooser (`bLo j < s < bHi j`, covering Rust's per-axis sorting/deduplication, guillotine preference, and median-face fallback) with a single sequentially threaded node budget (`rem : ℕ`, mirroring Rust's `remaining: &mut usize`) returning `some rem'` implies `BspCovers` (and full box coverage via `CrownCert.bspBoxCoverageSound`) | `verify_exact_box_coverage` (`cert.rs:818–911`) |
| `refDistTrackerErrorBoundSound` | Conditional real-arithmetic forward-error propagation: *given* valid per-accumulator bounds `|sA2 - ∑ a_k²| ≤ errA2`, `|sAB - ∑ a_k b_k| ≤ errAB`, `|sB2 - ∑ b_k²| ≤ errB2`, and quadratic evaluation error `|raw - (sA2 + dt (2 sAB + dt sB2))| ≤ quadRound`, proves `∑ (a_k + dt b_k)² ≤ max 0 raw + (errA2 + 2 |dt| errAB + dt² errB2 + quadRound)` (note: this is a conditional real-arithmetic implication; binary64 subnormal underflow—e.g. `x = 2^-538` where both `x² = 2^-1076` and relative error allowances underflow to `0.0`—lies outside the real-arithmetic hypotheses and requires an additive subnormal floor for an unconditional binary64 bound) | `RefDistTracker::query_upper` (`cascade_pdmp.rs:635–686`) |

### Certificate Anti-Vacuity Witnesses (`lean/Cascade/Milestone5Sanity.lean`, 128 LOC)

Three concrete witnesses inhabit the Slice 3 certificate statements:
- `outward_round_witness`: concrete `OutwardRound` (`rd x = x - 1, ru x = x + 1`) on `addOut`.
- `dyadic_trunc_witness`: concrete 4-limb base-`2^32` list `[1, 0, 0, 5]` satisfying `dyadicWideMantissaTruncSound`'s limb precondition.
- `greedy_bsp_exec_witness`: concrete **2-cell 2D split** (`[0, 1] × [0, 1]` and `[1, 2] × [0, 1]` covering `[0, 2] × [0, 1]` with `budget = 2`), exercising the recursive guillotine-cut split branch of `bspVerifyExec`.

---

## 2. Bit-Level IEEE-754 Kani Verification (`rust-verify/kani/src/cert_kani.rs`, 691 LOC)

Verifies the hardened `Interval` arithmetic and 4-limb `dyadic_trunc_3limb` integer decomposition under Kani `0.68.0` / CBMC `6.11.0` (note: Kani harnesses are invoked directly via `cargo kani`; the CI `kani-unit` job runs the locked crate unit tests):
- **Exhaustive `2^256` bit-level proofs directly on public methods:** `Interval::add` and `Interval::sub` (explicit `NaN` propagation + exact independent `.next_down()`/`.next_up()` endpoints even when the opposite endpoint is `±∞`).
- **Factored bit-level proof for `Interval::mul` / `Interval::combine_corners`:** exhaustive `2^256` input-`NaN` guard, 6 corner-`NaN` (`0.0 * ±∞`) regression cases, and 4 finite/subnormal regression cases directly on `Interval::mul`, paired with an exhaustive `2^256` bit-level corner-`NaN` and independent endpoint proof on `Interval::combine_corners` (called directly by `mul`).
- **Factored bit-level proof for `Interval::sq` / `Interval::combine_sq`:** exhaustive `2^128` input-`NaN` guard and 7 finite/subnormal/infinite regression cases directly on `Interval::sq`, paired with a symbolic bit-level independent endpoint proof on `Interval::combine_sq` (called directly by `sq`) over all non-`NaN` input endpoints `(a.lo, a.hi)` and all non-negative symbolic squares `sq_lo >= 0.0 && sq_hi >= 0.0` (note: `sq` has no corner-`NaN` path because `x * x` is non-negative and non-`NaN` for every non-`NaN` IEEE-754 `f64`).
- **Exhaustive `2^128` 4-limb integer proof:** `dyadic_trunc_3limb_bounds` (covering the 4-limb base-`2^32` integer decomposition; reverse-Horner `f64` assembly and `ldexp` scaling are outside this harness).

| Harness | Checks | Verdict | Verification Time |
|---|---:|---|---:|
| `cert_kani::harnesses::interval_add_sound_and_nan` | 0 of 14 failed | `VERIFICATION:- SUCCESSFUL` | `57.25s` |
| `cert_kani::harnesses::interval_sub_sound_and_nan` | 0 of 14 failed | `VERIFICATION:- SUCCESSFUL` | `70.21s` |
| `cert_kani::harnesses::interval_mul_sound_and_nan` | 0 of 25 failed | `VERIFICATION:- SUCCESSFUL` | `12.58s` |
| `cert_kani::harnesses::interval_sq_sound_and_nan` | 0 of 21 failed (2 unreachable) | `VERIFICATION:- SUCCESSFUL` | `3.46s` |
| `cert_kani::harnesses::dyadic_trunc_3limb_bounds` | 0 of 32 failed | `VERIFICATION:- SUCCESSFUL` | `0.14s` |
| `harnesses::stage_chain_id_injective_in_range` | 0 of 4 failed | `VERIFICATION:- SUCCESSFUL` | `0.05s` |
| `harnesses::stage_chain_id_not_injective_unbounded` (`should_panic`) | 1 of 2 failed (expected panic) | `VERIFICATION:- SUCCESSFUL` | `0.03s` |
| `harnesses::bump_key_injective` | 0 of 19 failed | `VERIFICATION:- SUCCESSFUL` | `0.08s` |

Mutation check verified: removing `.next_down()` from the non-straddling lower bound in `Interval::combine_sq` causes `interval_sq_sound_and_nan` to fail immediately (`VERIFICATION:- FAILED`, `res.lo.to_bits() == expected_lo.to_bits()`).

Rust unit tests: `rust-verify/kani` (`5 passed, 0 failed`), `rust-verify/extracted` (`15 passed, 0 failed`).

---

## 3. Clean Independent Google Colab Reproduction

Executed on a fresh ephemeral 8-core high-memory Google Colab VM (`run-f236f3`, `Linux-6.6.159+-x86_64-with-glibc2.39`) from a source-only tarball (zero `.lake` artifacts, zero local state) for the initial 152 frozen-target declarations (`setup=85.9s build=98.7s total=190.4s`), and independently reproduced across all **157** audited declarations on GitHub Actions `ubuntu-latest` via `.github/workflows/verify.yml`.

All 157 verbatim `#print axioms` declarations are recorded in `lean/AUDIT_OUTPUT.txt`. All 3 Verus modules pass locally with zero errors (`philox_verus.rs`: 44 verified; `plan_verus.rs`: 10 verified; `indexed_event_heap_verus.rs`: 33 verified; zero `assume`/`admit`/`external_body`).

---

## 4. Complete Project Summary (Pilot + Milestones 2–5)

| Milestone | Scope | New Lean LOC | Lean Thms (+ Sanity) | Spec Amendments | Verus / Kani Verified |
|---|---|---:|---:|---:|---|
| **Pilot** | Phase 1 `T_nc ∘ T_aff ∘ T_qtm`, Route A IS, Philox RNG | 4,216 | 43 (+6) | 1 | 54 Verus (`philox`, `plan`), 3 Kani |
| **Milestone 2** | Leapfrog HMC, Tempered SMC, Suwa–Todo, Delayed Acceptance | 3,548 | 26 (+5) | 2 | — |
| **Milestone 3** | MAMS on $S^{d-1}$, Low-Rank Metric, WALNUTS, Multinomial NUTS | 5,357 | 27 (+5) | 0 | — |
| **Milestone 4** | Sticky Zig-Zag PDMP, CROWN-OS*, Stein-SOS, Verus 4-ary Heap | 2,629 | 23 (+5) | 0 | 33 Verus (`indexed_event_heap`) |
| **Milestone 5** | WALNUTS-NUTS Bridge & Marginal Invariance, Coupled StickyZZ, Rounding/BSP/RefDist, Kani IEEE-754, CI | 3,315 | 14 (+3) | 0 | 5 Kani IEEE-754/Dyadic + CI workflow |
| **Total** | **Full Numenomics Cascade + Certifiers + Bridges** | **19,215** | **133 (+24 = 157)** | **3** | **87 Verus + 8 Kani (0 errors)** |
