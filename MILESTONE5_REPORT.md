# Cascade v5.4 Milestone 5: Composition & Rounding Bridges, Bit-Level IEEE-754 Kani Harnesses, & CI Enforcement

**Result.** All **9** frozen Milestone 5 Lean 4 bridge theorems are proved with **zero** spec amendments, **zero** `sorry`, **zero** custom axioms, and **zero** native code—bringing the repository total to **128 proved Lean 4 theorems + 24 anti-vacuity witnesses = 152 audited Lean declarations**, every single one depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. In parallel:

- **Bit-level IEEE-754 Kani harnesses** (`rust-verify/kani/src/cert_kani.rs`, 688 LOC) verify `Interval::{add, sub, mul, sq}` outward rounding, explicit `NaN` propagation, and 4-limb `Dyadic` top-3-limb truncation across all bit patterns (`5/5` new harnesses + `3/3` existing harnesses `VERIFICATION:- SUCCESSFUL`).
- **Continuous verification CI** (`.github/workflows/verify.yml`, 223 LOC) enforces all three Verus modules (`87 verified, 0 errors`, zero `assume`/`admit`/`external_body`), the full Lean 4 build + forbidden-token + 152-declaration standard-axiom audit, and `cargo test --locked` across `rust-verify/extracted` and `rust-verify/kani` on every push and pull request.

All five frozen specification files (`Spec.lean`, `Milestone2Spec.lean`, `Milestone3Spec.lean`, `Milestone4Spec.lean`, and `Milestone5Spec.lean`) are untouched since their freeze commits (`git diff d154858` empty on all five).

- **Source pin:** `Numenomics/numenomics` (`v0.2.0` `29cee04` + hardening PR #8 `6ce0f6f`)
- **Lean toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`)
- **Verus toolchain:** Verus `0.2026.12.06.d8ac11a`, Rust `1.100.1`
- **Kani toolchain:** Kani `0.68.0` / CBMC `6.11.0`
- **Spec freeze:** `d154858` (zero amendments)

---

## 1. Verified Theorem Inventory (9 Milestone 5 Lean 4 Bridge Theorems)

### Slice 1 — WALNUTS-Inside-NUTS Partial Reversible Orbit Composition (`lean/Cascade/WalnutsNutsBridge.lean`, 1,461 LOC)

Closes the Milestone 3 composition gap between WALNUTS's partial macro-step (`Option (Vec d × Vec d)`, returning `none` on backward coarser-level rejection) and NUTS's dyadic multinomial orbit invariance (`NutsOrbit.lean`):

| Theorem | Statement | Rust Correspondence (`nuts.rs`) |
|---|---|---|
| `walnutsPartialInvolutionBijection` | Partial reversible macro-step `Φ_partial` satisfies exact involutive domain/range bijection `Φ_partial (R z') = some (R z)` whenever `Φ_partial z = some z'` and `volume`-preservation on its domain | `walnuts_leapfrog_step` (`:4632–4815`) |
| `partialOrbitStochastic` | Partial-orbit multinomial NUTS kernel (diverging/terminating any doubling that hits a WALNUTS `none` step) defines a valid sub-probability/stochastic transition kernel with total mass `1` | `build_tree`, `nuts_transition` (`:4821–5175`) |
| `partialNutsOrbitInvariant` | Exact Boltzmann invariance `∫ E_partial(z) exp(-H(z)) dz = ∫ f(z) exp(-H(z)) dz` for partial reversible integrators with `none` abort branches | `build_tree` divergence handling (`:4844–4967`) |
| `walnutsNutsCombinedInvariant` | End-to-end target `π`-invariance of NUTS driven by `walnutsStep` with `LowRankMetric` momentum refresh | `nuts_transition` + `walnuts_leapfrog_step` |

### Slice 2 — Coupled $d$-Dimensional Sticky Zig-Zag Disintegration (`lean/Cascade/StickyZigZagCoupled.lean`, 712 LOC)

Closes the Milestone 4 multi-dimensional coupling gap by proving full $d$-D generator invariance directly against the coupled spike-and-slab product measure `μ_d = exp(-U(x)) · ∏_{i=0}^{d-1} (dx_i + κ_i⁻¹ δ_0(dx_i))` with non-separable coupled potential `U : (Fin d → ℝ) → ℝ`:

| Theorem | Statement | Rust Correspondence (`cascade_pdmp.rs`) |
|---|---|---|
| `coupledStickyZigZagGeneratorInvariant` | `∫_{x} ∑_i (L_i f)(x) dμ_d(x) = 0` for arbitrary coupled `U : (Fin d → ℝ) → ℝ` via `measurePreserving_piFinSuccAbove` Fubini disintegration onto each coordinate `i` conditioned on `x_{-i}` | `schedule_coord`, `run_sticky_zigzag` (`:11–20, 798–804, 1080–1091`) |

### Slice 3 — Outward-Rounded Intervals, Wide-Mantissa Dyadics, Executable Greedy BSP, & `RefDistTracker` Error Envelope (`lean/Cascade/CertFloatingPoint.lean`, 208 LOC)

Bridges the real-valued Milestone 4 models to finite-precision floating-point rounding and executable algorithms:

| Theorem | Statement | Rust Correspondence (`cert.rs`, `cascade_pdmp.rs`) |
|---|---|---|
| `outwardRoundedIntervalSound` | Any outward-rounded floating-point rounding pair `(rd_down, rd_up)` with `rd_down(r) ≤ r ≤ rd_up(r)` preserves exact interval enclosure across `add`, `sub`, `mul`, `sq` | `Interval::{add, sub, mul, sq}` (`cert.rs:85–160`) |
| `dyadicWideMantissaTruncSound` | Top-3-limb (`96`-bit) truncation of an arbitrary-width base-`2^32` mantissa satisfies `top_lo · 2^{32 k} ≤ m ≤ (top_lo + has_dropped_nz) · 2^{32 k}` and preserves lower/upper real bounds after exponent scaling | `Dyadic::abs_to_f64_{lower, upper}` (`cert.rs`) |
| `greedyBspRefinesInductive` | Executable greedy BSP verifier `bspVerifyExec` returning `true` implies the inductive coverage predicate `BspCovers` (and therefore full box coverage via `bspBoxCoverageSound`) | `verify_exact_box_coverage` (`cert.rs:818–899`) |
| `refDistTrackerErrorBoundSound` | Higham forward-error envelope for `RefDistTracker` finite-precision summation bounds the accumulated drift `|Q_hat - Q_exact| ≤ γ_d · S_abs` | `RefDistTracker` (`cascade_pdmp.rs:611–722`) |

### Anti-Vacuity Witnesses (`lean/Cascade/Milestone5Sanity.lean`, 46 LOC)

`outward_round_witness`, `dyadic_trunc_witness`, and `greedy_bsp_exec_witness` confirm all Milestone 5 preconditions are inhabited by concrete non-trivial instances.

---

## 2. Bit-Level IEEE-754 Kani Verification (`rust-verify/kani/src/cert_kani.rs`, 688 LOC)

Verifies the hardened `Interval::{add, sub, mul, sq}` (including explicit `NaN` propagation across inputs and intermediate corners) and 4-limb `dyadic_trunc_3limb` directly at the IEEE-754 bit level under Kani `0.68.0` / CBMC `6.11.0`:

| Harness | Checks | Verdict | Verification Time |
|---|---:|---|---:|
| `cert_kani::harnesses::interval_add_sound_and_nan` | 0 of 12 failed | `VERIFICATION:- SUCCESSFUL` | `54.29s` |
| `cert_kani::harnesses::interval_sub_sound_and_nan` | 0 of 12 failed | `VERIFICATION:- SUCCESSFUL` | `54.45s` |
| `cert_kani::harnesses::interval_mul_sound_and_nan` | 0 of 23 failed | `VERIFICATION:- SUCCESSFUL` | `14.32s` |
| `cert_kani::harnesses::interval_sq_sound_and_nan` | 0 of 19 failed | `VERIFICATION:- SUCCESSFUL` | `2.94s` |
| `cert_kani::harnesses::dyadic_trunc_3limb_bounds` | 0 of 32 failed | `VERIFICATION:- SUCCESSFUL` | `0.13s` |
| `harnesses::stage_chain_id_injective_in_range` | 0 of 4 failed | `VERIFICATION:- SUCCESSFUL` | `0.05s` |
| `harnesses::stage_chain_id_not_injective_unbounded` (`should_panic`) | 1 of 2 failed (expected panic) | `VERIFICATION:- SUCCESSFUL` | `0.03s` |
| `harnesses::bump_key_injective` | 0 of 19 failed | `VERIFICATION:- SUCCESSFUL` | `0.08s` |

Rust unit tests: `rust-verify/kani` (`5 passed, 0 failed`), `rust-verify/extracted` (`15 passed, 0 failed`).

---

## 3. Clean Independent Google Colab Reproduction

Executed on a fresh ephemeral 8-core high-memory Google Colab VM (`run-f236f3`, `Linux-6.6.159+-x86_64-with-glibc2.39`) from a source-only tarball (zero `.lake` artifacts, zero local state):

```text
Host: Linux-6.6.159+-x86_64-with-glibc2.39, CPUs: 8
Cache ready in 85.9s
Build ready in 98.7s
COLAB_M5_SUMMARY: setup=85.9s build=98.7s total=190.4s audited=152 bad_axioms=0 forbidden_hits=0
COLAB_M5_PASS
```

All 152 verbatim `#print axioms` declarations are recorded in `lean/AUDIT_OUTPUT.txt`. All 3 Verus modules pass locally with zero errors (`philox_verus.rs`: 44 verified; `plan_verus.rs`: 10 verified; `indexed_event_heap_verus.rs`: 33 verified; zero `assume`/`admit`/`external_body`).

---

## 4. Complete Project Summary (Pilot + Milestones 2–5)

| Milestone | Scope | New Lean LOC | Lean Thms (+ Sanity) | Spec Amendments | Verus / Kani Verified |
|---|---|---:|---:|---:|---|
| **Pilot** | Phase 1 `T_nc ∘ T_aff ∘ T_qtm`, Route A IS, Philox RNG | 4,216 | 43 (+6) | 1 | 54 Verus (`philox`, `plan`), 3 Kani |
| **Milestone 2** | Leapfrog HMC, Tempered SMC, Suwa–Todo, Delayed Acceptance | 3,548 | 26 (+5) | 2 | — |
| **Milestone 3** | MAMS on $S^{d-1}$, Low-Rank Metric, WALNUTS, Multinomial NUTS | 5,357 | 27 (+5) | 0 | — |
| **Milestone 4** | Sticky Zig-Zag PDMP, CROWN-OS*, Stein-SOS, Verus 4-ary Heap | 2,629 | 23 (+5) | 0 | 33 Verus (`indexed_event_heap`) |
| **Milestone 5** | WALNUTS-NUTS Bridge, Coupled StickyZZ, Rounding/BSP/RefDist, Kani IEEE-754, CI | 2,799 | 9 (+3) | 0 | 5 Kani IEEE-754/Dyadic + CI workflow |
| **Total** | **Full Numenomics Cascade + Certifiers + Bridges** | **18,699** | **128 (+24 = 152)** | **3** | **87 Verus + 8 Kani (0 errors)** |
