# Cascade v5.4 Milestone 4: Preconditioned Sticky Zig-Zag PDMP, Certified Verifiers (`cert.rs`), & Verus `IndexedEventHeap`

**Result.** All **23** frozen Milestone 4 Lean 4 target statements are proved with **zero** spec amendments, **zero** `sorry`, **zero** custom axioms, and **zero** native code—bringing the repository total to **119 proved Lean 4 theorems + 21 anti-vacuity witnesses = 140 audited Lean declarations**, every single one depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. In parallel, the 4-ary `IndexedEventHeap` from `cascade_pdmp.rs:382–551` is formally verified in Verus (`33 verified, 0 errors`, zero `assume`/`admit`/`external_body`), bringing the Rust/Verus total to **87 verified proof obligations** across `philox_verus.rs`, `plan_verus.rs`, and `indexed_event_heap_verus.rs`.

All four frozen specification files (`Spec.lean`, `Milestone2Spec.lean`, `Milestone3Spec.lean`, and `Milestone4Spec.lean`) are untouched since their freeze commits (`git diff 598f85a` empty on all four).

- **Source pin:** `Numenomics/numenomics@29cee04` (`v0.2.0` / `main`)
- **Lean toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`)
- **Verus toolchain:** Verus `0.2026.12.06.d8ac11a`, Rust `1.100.1`
- **Spec freeze:** `598f85a` (zero amendments)

---

## 1. Verified Theorem Inventory (23 Milestone 4 Lean 4 Theorems + 33 Verus Obligations)

### Slice 1 — Preconditioned Fully-Local Sticky Zig-Zag PDMP (`lean/Cascade/StickyZigZag.lean`, 665 LOC)

| Theorem | Statement | Rust Correspondence (`cascade_pdmp.rs`) |
|---|---|---|
| `linearRateBoundIntegral` | Exact 5-branch closed-form inversion of `∫_0^τ max(0, a + b s) ds = E` and exact `none ↔ ∀ τ ≥ 0, ∫ ≤ E` characterization | `LinearRateBound::sample_time` (`:96–139`) |
| `poissonThinningSound` | Exact Poisson thinning cancellation (`λ̄ · (λ / λ̄) = λ`) and unbiased subsampling sign-difference cancellation (`𝔼[(s ĝ)_+] - 𝔼[(-s ĝ)_+] = s 𝔼[ĝ]`) | `eval_partial_deriv_lazy`, `run_sticky_zigzag` (`:288–306, 1062–1079`) |
| `stickyZigZag1DGeneratorInvariant` | Exact 1D Preconditioned Sticky Zig-Zag generator invariance `∫ L f dμ = 0` against `exp(-U(x))(dx + κ⁻¹ δ_0(dx))` with `r_unstick = s κ` for all `s > 0, κ > 0` | `schedule_coord`, `run_sticky_zigzag` (`:17–20, 798–804, 1080–1091`) |
| `stickyFluxBalanceUnique` | Uniqueness of `r_unstick = s κ`: any rate `r` preserving the 1D spike-and-slab measure for smooth test functions satisfies `r = s κ` | `cascade_pdmp.rs:17–20` |
| `stickyZigZagMultiDimGenerator` | Arbitrary-dimension `d` Preconditioned Sticky Zig-Zag generator invariance `∑_i w_i ∫ L_i f dμ_i = 0` | `cascade_pdmp.rs:11–20` |
| `piecewiseLinearMomentIntegrals` | Exact first and second continuous-time piecewise-linear moment integrals `((x_0 + x_1)/2) Δt` and `(x_0² + x_0 x_1 + x_1²)(Δt / 3)` | `LazyStats::advance_coord` (`:595–601`) |
| `lazyEagerBisimulation` | Lazy single jump over `[t_0, t_n]` produces the exact same `(x_final, active_dt, mean_int, sq_int)` as eager stepping over any non-decreasing timestamp chain | `LazyCoordState::pos`, `LazyStats::advance_coord` (`:159–161, 575–606`) |
| `refDistTrackerExact` | Exact quadratic identity `∑ a_k² + 2 Δt ∑ a_k b_k + Δt² ∑ b_k² = ∑ ((x_k(t) - x_ref_k) / s_k)²` and exact single-coordinate update preservation | `RefDistTracker` (`:611–722`) |

### Slice 2 — CROWN-OS* Certified Evidence Verifier (`lean/Cascade/CrownCert.lean`, 685 LOC)

| Theorem | Statement | Rust Correspondence (`cert.rs`) |
|---|---|---|
| `intervalArithSound` | Soundness of interval `add`, `sub`, `mul`, `sq` | `Interval::{add, sub, mul, sq}` (`:85–130`) |
| `affineBoxMaxSound` | Exact corner upper bound `c + ∑ a_j (if a_j ≥ 0 then hi_j else lo_j)` on `∏ [lo_j, hi_j]` | `crown_cell_mass_bounds` (`:952–955`) |
| `quadraticMinusAffineMaxSound` | Exact concave maximization of `(b - a) x - ½ q x²` on `[lo, hi]` | `QuadraticLogTarget::log_target_minus_affine_upper` (`:663–728`) |
| `millsRatioTailBound` | 1D Gaussian Mills ratio `∫_{Ioi r} exp(-½ q t²) dt ≤ exp(-½ q r²) / (q r)` | `QuadraticLogTarget::exterior_tail_upper_bound` (`:550–661`) |
| `gaussianExteriorTailBound` | Exact `d`-dimensional Gaussian exterior tail upper bound on `ℝ^d \ B` via union bound + Fubini + Mills ratio | `QuadraticLogTarget::exterior_tail_upper_bound` (`:549–661`) |
| `bspBoxCoverageSound` | Recursive axis-aligned BSP coverage implies every point of `B` lies in some partition cell | `verify_exact_box_coverage` (`:818–899`) |
| `crownCellIntegralBounds` | Per-cell integral enclosure `exp(log_lo) vol(C) ≤ ∫_C exp(ℓ) ≤ exp(linMax) vol(C)` | `crown_cell_mass_bounds` (`:903–993`) |
| `crownOsVerifierSound` | End-to-end `CrownOsVerifier` soundness: pairwise interior-disjoint BSP cells + cell bounds + tail bound enclose true normalizing constant `Z = ∫_{ℝ^d} exp(ℓ)` | `CrownOsVerifier::verify_result` (`:1014–1175`) |

### Slice 3 — Stein-SOS Certified Expectation Verifier (`lean/Cascade/SteinSosCert.lean`, 673 LOC)

| Theorem | Statement | Rust Correspondence (`cert.rs`) |
|---|---|---|
| `sosGramNonneg` | Gram reconstruction `s(x) = ∑_{i, j} (∑_k L_{ik} L_{jk}) x^{i+j} = ∑_k (∑_i L_{ik} x^i)² ≥ 0` on `ℝ` | `reconstruct_sos_poly_exact` (`:1605–1644`) |
| `steinPotentialNormalizable` | Every `ValidSteinOp p1 p0` (`p_1 > 0`, odd `deg p_0 ≥ 1`, leading `< 0`) yields strictly positive integrable `p(x) = exp(p_1⁻¹ ∫ p_0)`, finite polynomial moments, and vanishing boundary products `g(x) p(x) → 0` at `±∞` | `validate_normalizable_stein_operator` (`:1690–1720`) |
| `steinIdentityZero` | Exact polynomial Stein identity `∫ (p_1 g'(x) + p_0(x) g(x)) p(x) dx = 0` for every `g : ℝ[X]` | `SteinSosVerifier` (`:1685–1690`) |
| `steinSosLowerSound` | Lower-bound Stein-SOS inequality `c_lo - ∑_{k ≥ 1} R_k M_k ≤ 𝔼[h(X)]` | `SteinSosVerifier::verify_result` (`:1785–1800`) |
| `steinSosUpperSound` | Upper-bound Stein-SOS inequality `𝔼[h(X)] ≤ c_hi + ∑_{k ≥ 1} R_k M_k` | `SteinSosVerifier::verify_result` (`:1802–1817`) |
| `steinSosVerifierEndToEnd` | End-to-end `SteinSosVerifier` soundness certifying `claimed_lo ≤ 𝔼_p[h(X)] ≤ claimed_hi` | `SteinSosVerifier::verify_result` (`:1741–1843`) |
| `dyadicExactRepr` | Exact real-valued homomorphism for `DyadicRat` `add`, `sub`, `mul` (zero rounding error) | `Dyadic::{add_exact, sub_exact, mul_exact}` (`:1202–1441`) |

### Anti-Vacuity Witnesses (`lean/Cascade/Milestone4Sanity.lean`, 72 LOC)
`linear_rate_crossing_witness`, `bsp_two_cell_valid`, `gaussian_stein_op_valid`, `dyadic_witness_exact`, and `gram_sos_witness` confirm all Milestone 4 preconditions are inhabited by concrete non-trivial instances.

### Slice 4 — Verus Verification of 4-ary `IndexedEventHeap` (`rust-verify/verus/indexed_event_heap_verus.rs`, 1,469 LOC)

Directly verifies the 4-ary indexed min-heap (`cascade_pdmp.rs:382–551`) using Verus `0.2026.12.06.d8ac11a` (modeling `f64::total_cmp` via its exact order-preserving `u64` bit bijection `time_key: u64`):

- **Invariants (`well_formed`):** `pos.len() ≤ MAX_DIM < NOT_IN_HEAP`, `entries.len() ≤ pos.len()`, exact index-map bijection (`pos[c] == i ↔ entries[i].coord == c`, zero stale entries, pairwise distinct coordinates), and 4-ary min-heap ordering (`parent_idx(i) = (i - 1) / 4 = (i - 1) >> 2`).
- **Verified methods:** `heap_entry_less`, `new`, `sift_up`, `sift_down`, `upsert` (with pigeonhole capacity proof), `remove`, `is_pending_hit_zero_at`, and `pop` (returns `None` iff empty; `Some(top)` proved to be the global minimum of the old heap via `lemma_heap_root_is_min`).
- **Result:** `33 verified, 0 errors` in `2.98s`, zero `assume`/`admit`/`external_body`, plus `verus --compile` runtime test passes (`indexed_event_heap_verus runtime checks: OK`).

---

## 2. Clean Independent Google Colab Reproduction

Executed on a fresh ephemeral 8-core high-memory Google Colab VM (`run-0551c9`, `Linux-6.6.159+-x86_64-with-glibc2.39`) from a source-only tarball (zero `.lake` artifacts, zero local state):

```text
Host: Linux-6.6.159+-x86_64-with-glibc2.39, CPUs: 8
Cache ready in 82.3s
Build ready in 151.5s
COLAB_M4_SUMMARY: setup=82.3s build=151.5s total=240.4s audited=140 bad_axioms=0 forbidden_hits=0 verus_forb=0
COLAB_M4_PASS
```

All 140 verbatim `#print axioms` lines are recorded in `lean/AUDIT_OUTPUT.txt`. All 3 Verus modules pass locally with zero errors (`philox_verus.rs`: 44 verified; `plan_verus.rs`: 10 verified; `indexed_event_heap_verus.rs`: 33 verified).

---

## 3. Complete Project Summary (Pilot + Milestones 2–4)

| Milestone | Scope | New Lean LOC | Lean Thms (+ Sanity) | Spec Amendments | Proof Wall Time | Verus Verified |
|---|---|---:|---:|---:|---:|---:|
| **Pilot** | Phase 1 `T_nc ∘ T_aff ∘ T_qtm`, Route A IS, Philox RNG | 4,216 | 43 (+6) | 1 | ~12 min | 54 (`philox` + `plan`) |
| **Milestone 2** | Leapfrog HMC, Tempered SMC, Suwa–Todo, Delayed Acceptance | 3,548 | 26 (+5) | 2 | ~15 min | — |
| **Milestone 3** | MAMS on $S^{d-1}$, Low-Rank Metric, WALNUTS, Multinomial NUTS | 5,357 | 27 (+5) | 0 | ~18 min | — |
| **Milestone 4** | Sticky Zig-Zag PDMP, CROWN-OS*, Stein-SOS, Verus 4-ary Heap | 2,629 | 23 (+5) | 0 | ~9 min | 33 (`indexed_event_heap`) |
| **Total** | **Full Numenomics Cascade + Certifiers** | **15,900** | **119 (+21 = 140)** | **3** | **~54 min** | **87 (0 errors)** |
