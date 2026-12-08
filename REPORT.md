# Cascade v5.4 formal verification pilot: report

**Result.** All 43 frozen target statements are proved, with no `sorry`, no custom axiom
and no native code: 34 for Track 1 and 9 for Track 2. Every theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`. `Spec.lean` is byte-identical to the freeze
commit `fa9323d`; no statement was weakened. On the Rust side, Verus verified every Track 2
property asked of it. Aeneas verified the Philox round, the block and `stage_chain_id` on Lean
extracted mechanically from the Rust code. Kani timed out on the 32-bit multiply.

Source pin: `Numenomics/numenomics@d493d01` (PR #6, branch `feat/cascade-v5.4-highd-pdmp`).
Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`).
Directory map: the brief's `formal/lean/` is `lean/` here, and `formal/rust-verify/` is
`rust-verify/`.

## 1. Method

1. **Spec first.** `lean/Cascade/Spec.lean` holds the data structures, a line-for-line
   mirror of the Rust functions, and every target statement as a `def … : Prop`. A `Prop` needs
   no `sorry` in the frozen file. Every proof module must prove `theorem X : Cascade.Spec.X`, so
   Lean's type checker rejects any weakened statement. The spec compiled against Mathlib and was
   committed (`fa9323d`) before any proof existed. `SPEC_MAPPING.md` is the line-by-line table
   against `transform.rs`, `cascade.rs`, `rng.rs`, `math.rs` and `CASCADE_DESIGN.md`.
2. **Parallel proof.** Eight workers ran at once: seven Track 1 slices (scalars and inverse,
   Jacobian and VJP, affine, shear, pullback and unbiasedness, normalisation, χ² and ESS) and one
   for Track 2. A slice that depended on another proved a conditional theorem, for example
   `tnc_det_of (h : Spec.logSigma_hasDerivAt)`. `Transform.lean` and `DefensiveIS.lean`
   instantiate those conditions with the proved results.
3. **Audit and checks.** The following guard the result:
   * `Audit.lean` prints the axioms of every exported theorem.
   * A grep sweep finds no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
     `opaque`, `implemented_by` or `extern`, and no heartbeat overrides.
   * `git diff fa9323d -- lean/Cascade/Spec.lean` is empty.
   * `Sanity.lean` has concrete witnesses that the main preconditions hold for non-trivial
     plans, so no theorem is vacuous: a funnel with a scale child, a location parent and `B > 0`;
     a rank-2 shear with a non-zero coefficient; a non-identity `S`; a `K = 2` mixture valid in
     every `d`.
   * An independent from-scratch build from a fresh GitHub clone on a separate machine (§6).

## 2. Verified theorem inventory

Every row is `theorem X : Cascade.Spec.X`. All statements hold for an arbitrary dimension `d`.

### Track 1: transform (`lean/Cascade/Transform.lean`)

| Theorem | Statement | Correspondence |
|---|---|---|
| `logAddExp_eq` | `max a b + log(1+e^{-\|a-b\|}) = log(eᵃ+eᵇ)` | `math.rs:22` `log_add_exp` |
| `sigmoid_eq` | two-branch `sigmoid x = 1/(1+e^{-x}) ∈ (0,1)` | `transform.rs:108` `sigmoid` |
| `logSigma_closed_form` | `log σ_i(θ_k) = ½ log((Ae^{-2αc}+B)/(Ae^{-2αθ_k}+B))`, both `B = 0` and `B > 0` branches | `FunnelChild::log_sigma_and_deriv`; doc §1.3 1B |
| `logSigma_hasDerivAt` | `d/dθ_k log σ_i = α sigmoid(log A − log B − 2αθ_k)`; `= α` if `B = 0`; `\|·\| ≤ \|α\|` | same; doc §0.1 "exact bounded derivative" |
| `tnc_left_inverse`, `tnc_right_inverse` | `inverse ∘ apply = id`, `apply ∘ inverse = id` for every valid DAG | `FunnelTransform::{forward, inverse}` |
| `tnc_contDiff` | `T_nc` and `T_nc⁻¹` are `C²` | doc §1.1 "frozen C² bijection" |
| `tnc_jacobian_triangular` | `D T_nc` is lower-triangular in topological order, diagonal `σ_i` or `1` | doc §1.3 "DT_nc is lower-triangular" |
| `tnc_det` | `det D T_nc(u) = ∏_i σ_i(θ_{p(i)}) > 0` | same |
| `tnc_logDet` | Rust's accumulated `log_det` equals `log\|det D T_nc\|` | `forward` return value |
| `tnc_vjp` | the reverse-topological sweep computes `∇_u[ℓ(T_nc u) + log\|det D T_nc u\|]`, i.e. `D T_ncᵀ g + ∇ log\|det\|` | `vjp_with_jacobian(_cached_into)`; doc §1.1 |
| `dense_whitening` | `S = UΛ^{-1/2}Uᵀ` is symmetric positive definite, stored `s_inv` is the exact inverse, stored `log_det = log\|det S\|` | `build_dense_whitening` |
| `dplr_forward_eq`, `dplr_inverseRust_eq` | the `O(kd)` Rust loops compute `shift + S w` and `SInvRust (u − shift)` | `forward_into` / `inverse`, `Dplr` arm |
| `dplr_det_lemma` | matrix determinant lemma: `det S · βᵏ = (∏D_i) β^d det M_k`; stored Gram-corrected `log_det = log\|det S\|` for any `V` | `transform.rs:4277–4300` |
| `dplr_woodbury` | `det S ≠ 0 ⟺ det M_k ≠ 0`; then `β⁻¹(I − V M_k⁻¹ Δ Vᵀ) D^{1/2}` is the exact inverse | doc §0.4 |
| `dplr_orthonormal` | if `VᵀV = I`: Rust `inverse` is exact, `det M_k > 0`, `log\|det S\| = Σ log D_i − ½(d−k) log b − ½Σ log λ_j` | doc §0.4, §1.3 |
| `dplr_rust_inverse_needs_orthonormal` | witness that the Rust `inverse` is **not** `S⁻¹` for non-orthonormal `V` | Finding F-2 |
| `tqtm_origin` | `T_qtm(0) = 0`, `D T_qtm(0) = I` | doc §0.3 |
| `tqtm_inverse` | global bijection with the explicit forward-substitution inverse | `QuadraticShear::{forward, inverse}` |
| `tqtm_volume_preserving` | `C²` both ways, `det D T_qtm(z) = 1` for every `z` | doc §0.3 "`log\|det DT_qtm\| ≡ 0`" |
| `tqtm_square_form` | for square orthogonal `Q`, Rust `z + Qδ(Qᵀz)` equals the doc's `Q S(Qᵀz)` | doc §0.3 vs. `forward_into` |
| `frozen_diffeo` | `T = T_nc ∘ T_aff ∘ T_qtm` is a `C²` bijection and `logDetRust z = log\|det DT(z)\|` | `FrozenTransform::forward_into` |
| `pullback_generic` | any differentiable bijection of `ℝ^d` pushes `f(Tz)\|det DT\|dz` to `f(θ)dθ` | Mathlib change of variables |
| `pullback_measure` | `T` pushes `exp(ℓ̃_z) dz` to `exp(ℓ_u) dθ`; normalised by `Z`, the pulled-back law pushes to `π_θ` exactly | doc §1.1 |
| `evidence_invariant` | `∫ exp(ℓ̃_z) dz = ∫ exp(ℓ_u) dθ = Z` for every valid frozen `T` | doc §1.5 |

### Track 1: Route A (`lean/Cascade/DefensiveIS.lean`)

| Theorem | Statement | Correspondence |
|---|---|---|
| `components_normalized` | `N(0,I_d)`, multivariate `t_ν(0, s²I)` for all `ν, s > 0`, and product Cauchy each integrate to 1 | `DefensiveMixture::new` constants (`lgamma`, `HALF_LN_2PI`, `ln(πs)`) |
| `q0_density` | `q_0` is continuous, strictly positive, and integrates to 1 | `log_density_with_scratch`; doc §0.1, §1.3 |
| `zhat_unbiased_conditional` | for `M ≥ 1` i.i.d. draws from `q_0`: `𝔼[Ẑ] = ∫γ` | `run_tier0_particle_into`, `assemble_weighted_outcome` |
| `zhat_unbiased_tower` | Phases 1–2 freeze `(T, q_0, M_prod)` from `ω₁`; Phase 3 draws from an independent `ω₂`. Then `𝔼[Ẑ \| plan] = Z` for every plan and `𝔼[Ẑ] = Z` | doc §1.4–1.5 |
| `ess_floor_gaussian` | `K = 1`, `p_z = N(0,I_d)`, matched chart: `∫ p_z²/q_0 ≤ 2`, so `ESS/M ≥ 0.50` for every `d` | doc §0.1 "bounded below by 0.50 for all d" |
| `chi2_finite_elliptical` | `p_z ≤ C‖z‖^{-(d+ν)}` outside a ball of radius `R > 0`, `p_z ∈ L²` on the ball, `ν > ½` ⟹ `∫ p_z²/q_0 < ∞` | doc §0.1 (a) |
| `chi2_finite_product` | `p_z ≤ C ∏_j (1+ε_j²)^{-(1+ν_j)/2}` in a chart's whitened frame, every `ν_j > ½` ⟹ `∫ p_z²/q_0 < ∞` | doc §0.1 (b) |
| `chi2_finite_product_std` | the same in the `K = 1` standardized frame with `ε = z`: the brief's literal statement | doc §0.1 (b) |

### Track 2: bit-exact RNG (`lean/Cascade/Rng.lean`; `BitVec 32` mirror of `rng.rs`)

| Theorem | Statement |
|---|---|
| `philox_round_bijective` | for every 64-bit key, `round · key` is a bijection of `(u32)⁴`; explicit inverse uses `M0⁻¹ = 0x991A7CDB`, `M1⁻¹ = 0x6D7CAE67` |
| `philox_block_bijective` | the 10-round `Philox4x32::block` is a bijection for every key |
| `stage_tags_distinct` | the 14 `STAGE_*` tags are distinct and lie in `1..14` |
| `stage_chain_id_injective` | injective on `stage_tag < 2^12`, `local_id < 2^20` (covers all 14 stages) |
| `stage_separation` | distinct stages never share a `chain_id`, for **any** `local_id` |
| `stage_chain_id_boundary` | `local_id ≥ 2^20` aliases through the mask; `stage_chain_id(4096, 0) = stage_chain_id(0, 0)` |
| `counter_collision_free` | under one key, distinct `(stage, local_id, step_idx, lane)` give distinct Philox blocks |
| `substream_word_stream` | word `n` of a fresh `Substream` is word `n % 4` of `block([n/4, step_lo, step_hi, chain_id], key)`, whatever the batching or thread schedule |
| `substream_period` | the stream has period exactly `2^34` words (silent lane wrap) |

## 3. Axiom audit (verbatim `lake build` output of `Audit.lean`)

From-scratch build (`rm -rf lean/.lake/build && lake build`; Mathlib from cache). This output
is also in `lean/AUDIT_OUTPUT.txt`.

```
info: Cascade/Audit.lean:15:0: 'Cascade.Transform.logAddExp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:16:0: 'Cascade.Transform.sigmoid_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:17:0: 'Cascade.Transform.logSigma_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:18:0: 'Cascade.Transform.logSigma_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:19:0: 'Cascade.Transform.tnc_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:20:0: 'Cascade.Transform.tnc_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:21:0: 'Cascade.Transform.tnc_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:22:0: 'Cascade.Transform.tnc_jacobian_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:23:0: 'Cascade.Transform.tnc_det' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:24:0: 'Cascade.Transform.tnc_logDet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:25:0: 'Cascade.Transform.tnc_vjp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:26:0: 'Cascade.Transform.dense_whitening' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:27:0: 'Cascade.Transform.dplr_forward_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:28:0: 'Cascade.Transform.dplr_inverseRust_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:29:0: 'Cascade.Transform.dplr_det_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:30:0: 'Cascade.Transform.dplr_woodbury' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:31:0: 'Cascade.Transform.dplr_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:32:0: 'Cascade.Transform.dplr_rust_inverse_needs_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:33:0: 'Cascade.Transform.tqtm_origin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:34:0: 'Cascade.Transform.tqtm_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:35:0: 'Cascade.Transform.tqtm_volume_preserving' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:36:0: 'Cascade.Transform.tqtm_square_form' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:37:0: 'Cascade.Transform.frozen_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:38:0: 'Cascade.Transform.pullback_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:39:0: 'Cascade.Transform.pullback_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:40:0: 'Cascade.Transform.evidence_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:41:0: 'Cascade.DefensiveIS.components_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:42:0: 'Cascade.DefensiveIS.q0_density' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:43:0: 'Cascade.DefensiveIS.zhat_unbiased_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:44:0: 'Cascade.DefensiveIS.zhat_unbiased_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:45:0: 'Cascade.DefensiveIS.ess_floor_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:46:0: 'Cascade.DefensiveIS.chi2_finite_elliptical' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:47:0: 'Cascade.DefensiveIS.chi2_finite_product' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:48:0: 'Cascade.DefensiveIS.chi2_finite_product_std' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:49:0: 'Cascade.RngProofs.philox_round_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:50:0: 'Cascade.RngProofs.philox_block_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:51:0: 'Cascade.RngProofs.stage_tags_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:52:0: 'Cascade.RngProofs.stage_chain_id_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:53:0: 'Cascade.RngProofs.stage_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:54:0: 'Cascade.RngProofs.stage_chain_id_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:55:0: 'Cascade.RngProofs.counter_collision_free' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:56:0: 'Cascade.RngProofs.substream_word_stream' depends on axioms: [propext, Quot.sound]
info: Cascade/Audit.lean:57:0: 'Cascade.RngProofs.substream_period' depends on axioms: [propext, Quot.sound]
info: Cascade/Audit.lean:60:0: 'Cascade.Sanity.funnel_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:61:0: 'Cascade.Sanity.funnel_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:62:0: 'Cascade.Sanity.shear_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:63:0: 'Cascade.Sanity.frozen_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:64:0: 'Cascade.Sanity.dplr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cascade/Audit.lean:65:0: 'Cascade.Sanity.charts_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18280 jobs).
real	0m40.345s
```

`substream_word_stream` and `substream_period` do not even use `Classical.choice`. The last six
lines audit the anti-vacuity witnesses in `Sanity.lean`.

## 4. Spec findings and edge cases

None of these required changing `Spec.lean`. Each was either built into the frozen statement
from the start (F-4, F-5) or concerns the Rust code or the doc.

| # | Finding | Severity | Evidence |
|---|---|---|---|
| F-1 | `FunnelTransform::from_parts` checks none of the plan invariants: `order` a permutation, parents before children, unique children, location parents in `R \ {p(i)}`, R before C. `inverse`, `log_det` and the VJP are correct only under these invariants. The proofs show exactly which ones matter: the inverse needs only permutation + parent-before-child + "location parents are not children"; the determinant product needs unique children; R-before-C and `a ≠ p(i)` are never used. Duplicate children are harmless because `inverse` and `child_slot` both resolve them by "last wins". | medium | `FunnelBasic.lean`, `FunnelDeriv.lean`; `validate_frozen_plan` in `rust-verify/extracted/src/plan.rs` closes the gap, and Verus proves `Ok ⇒` invariants |
| F-2 | **DPLR inverse/log-det mismatch.** The stored `log_det` uses the Gram-corrected `k × k` matrix, which is exact for any `V`. But `inverse`, `solve_linear` and `solve_linear_transpose` use the orthonormal-only formula `√b I + V(Λ^{1/2} − √b I)Vᵀ`. Once the Ritz vectors lose orthogonality in floating point, `forward ∘ inverse ≠ id`, and a DPLR chart in `q_0` samples with `S` but evaluates its density with an inexact `S⁻¹`. Raw IS weights then carry an `O(‖VᵀV − I‖)` error, and `Ẑ` is no longer exactly unbiased. Fix: apply `SInvWoodbury` (one solve with the already-factored `M_k`), or re-orthonormalise `V` before storing it. | **high** for Route A with `d > 128` charts | `dplr_rust_inverse_needs_orthonormal` (proved witness), `dplr_woodbury` (proved correct general inverse) |
| F-3 | Doc drift: `CASCADE_DESIGN.md` §0.6 and §1.2 list **13** stage tags; v5.4 code has **14** (`STAGE_BASIN = 14`). | low | `transform.rs:65`, `stage_tags_distinct` |
| F-4 | χ² (a) needs a ball of radius **`R > 0`** and `p_z ∈ L²` on it. With `R = 0`, `p(z) = ‖z‖^{-(d+ν)}` satisfies the tail bound but `∫p²/q_0 = ∞` (non-integrable at 0). The doc's "outside a ball" implies `R > 0`, so this is stated in the spec, not changed. | low (precision) | `chi2_finite_elliptical` hypotheses |
| F-5 | χ² (b) holds in the **chart's whitened frame** (the doc's "pre-rotation frame"), not in arbitrary `z` axes. Informal calculation, not formalised: with a 45°-rotated chart in `d = 2`, along a `z₁`-axis tube `p²/q_0 ~ \|z₁\|^{1−2ν}`, which diverges for `½ < ν ≤ 1`. For `K = 1` (`ε = z`) the brief's statement holds verbatim (`chi2_finite_product_std`). | medium (doc wording) | `chi2_finite_product` |
| F-6 | `stage_chain_id` performs no range checks. `local_id ≥ 2^20` silently aliases `local_id mod 2^20` in the same stage, and `stage_tag ≥ 2^12` loses its high bits. Concrete instance: the high-d funnel pass uses `local_id = d + k + 1` (`transform.rs:2472`) and the first pass `k + 1` (`:2163`), same seed, `PhaseDomain::Pilot`, step 0. Once `d > 2^19` the two probe streams alias. Stage *separation* survives any `local_id` (`stage_separation`). Fix: `debug_assert!(local_id < 1 << 20)`, or reserve disjoint `local_id` ranges. | low (only at `d > 524 288`) | `stage_chain_id_boundary`; Kani counterexample |
| F-7 | `Substream` wraps `subdraw_lane` silently, so a substream has period exactly `2^34` words, with no guard. | low | `substream_period` |
| F-8 | Collision freedom is provable only within one key. Across `PhaseDomain`s, separation relies on `derive_phase_key` (64 of 128 output bits) producing distinct keys, which holds with overwhelming probability but not provably for all `root_seed`. The doc's "zero 128-to-64-bit truncation loss" refers to the `chain_id` lane, which is correct. | informational | `counter_collision_free` scope |
| F-9 | Regularity conditions missing from the doc, now explicit hypotheses: `ℓ_u` measurable (pullback); `Ẑ` jointly a.e.-measurable in (plan, draws) for the tower property (Tonelli). The pullback also needs `det DT(z) ≠ 0` pointwise: a `C²` bijection can have a Jacobian that vanishes on a fat Cantor set. Cascade's `T` satisfies this (`σ_i > 0`, `det S ≠ 0`, `det DT_qtm = 1`), so this is no Rust bug. | informational | `pullback_measure`, `zhat_unbiased_tower` hypotheses |
| F-10 | The proofs need fewer hypotheses than stated: unbiasedness needs identical marginals, not independence; `π_k ≥ 0.05/K` is not needed (`π_k > 0` suffices); `T_nc` is smooth without validity; `substream_word_stream` holds for every `n`. | informational | proofs |
| F-11 | `vjp_with_jacobian` never zeroes `adj[i]` after writing `g_u[i]`. This is sound because the reverse sweep never reads it again, and the VJP proof covers it. | none (confirmed sound) | `tnc_vjp` |
| F-12 | **Bit-exact reproducibility of float results rests on libm, not on Rust.** `cascade.rs:6449` and `CASCADE_DESIGN.md:58` promise bit-identical outputs between `run_cascade_local` and `run_cascade_parallel` (1 vs N threads). The Philox stream is integer-exact, but transform and density values go through `f64::exp`/`ln`. The standard library documents their precision as non-deterministic: it may vary by platform, Rust version, and even between calls in one execution. Under Miri, which models this, `forward_into(z)` and `forward(z)` on the same `z` differed in the last bits. On one machine with the system libm the promise holds in practice. The language does not guarantee it, and it can break across platforms or toolchains. Fix if exact replay matters: route the reproducibility path through a pinned software libm (e.g. the `libm` crate). | low (doc claim) | `rust-verify/logs/miri/miri-*-miri_funnel_d5.log` |

Modelling boundary: Track 1 uses exact real arithmetic. The overflow-proof *formulas*
(`log_add_exp`, two-branch `sigmoid`, the `B = 0` branch) are proved equal to their textbook
forms. Rounding, `NaN` and `OutsideSupport` paths for non-finite values are out of scope.

## 5. Track 2 tooling bake-off

Full details, verbatim errors and commands are in `rust-verify/NOTES.md` (logs in
`rust-verify/logs/`).

| | Lean mirror | Aeneas → Lean | Hax → Lean | Verus | Kani | Anneal → Lean |
|---|---|---|---|---|---|---|
| Install | — | 10 s + 91 s toolchain | 1 s standalone; ≈ 12 min with opam | 3 s | 15 s | 49 s `cargo install` + 50 s / 822 MB toolchain download, 10 s setup (no Nix) |
| `round` bijective | ✔ | ✔ on extracted code | ✔ (`legacy-lean`, `mvcgen`) | ✔ | timeout (900–1500 s) | captured verbatim (Profile v2); not proved in the time box |
| `block` bijective | ✔ | ✔ | not attempted | ✔ | timeout | not attempted |
| `stage_chain_id` injective | ✔ | ✔ | — | ✔ | ✔ | ✔ verbatim code, official receipt |
| collisions, substream stream/period | ✔ | — | — | — | — | — |
| validator `Ok ⇒` invariants | — | ✔ on a flat-loop rewrite only | extraction does not typecheck | ✔ (light rewrite; 8/8 mutants caught) | — | — (floats, `Vec`, `&[T]` outside Profile v1) |
| Proof LOC | 188 | 218 + 154 | 84 | 187 + 148 | 118 | 21 spec + 165 proof |
| Check time | 5.6 s | 4–6 s | 1.4 s | 1.0–1.6 s | < 1 s / timeout | 58 s (`cargo anneal verify`, incl. 44 s kernel-replay audit) |

**Verdict.** Use **Verus** for day-to-day CI on integer and control-heavy Rust code: proofs sit
next to the code, check in about a second, and `by (bit_vector)` makes the Philox algebra nearly
free. Use **Aeneas** to link Rust to the Lean results. It extracts Lean from the compiled MIR
with no hand mirror and shares Lean `v4.36.0`/Mathlib with `lean/`. Its limits: no `F64`, and
no `return`/`break` out of nested loops. **Hax** 0.5.0's `into lean` *is* Charon + Aeneas with
older pins. Its `legacy-lean` engine lacks the `Vec`/iterator/`f64` models the validator needs,
so it adds nothing today. **Kani** cannot bit-blast the inverse of a 32×32 multiply, but finds
the `stage_chain_id` aliasing counterexample instantly.

**Anneal** (`google/anneal` `0.2.0-alpha.16`, added after the first report; 30-minute time box,
≈ 20 minutes used). Anneal captures the compiled MIR itself and checks a Lean proof against it
and against its own MIR semantics. Unlike Aeneas, it proves the absence of undefined behaviour as
well as the stated spec. Result on the verbatim `stage_chain_id`: `[SCOPED] VERIFIED`, theorem
`Proof.verify : Expected.claim (UnitTheorem)`, axioms `[Classical.choice, Quot.sound, propext]`,
4 429 kernel declarations replayed (`rust-verify/logs/anneal-stage-verify.log`). The spec states
both exact functional equality with a `BitVec 32` model for **all** `u32` inputs and injectivity
on `stage_tag < 2^12`, `local_id < 2^20`. Its reflective symbolic executor (`symRun`) and
bit-level checker (`SymScalar.bitsAre`) each closed by `rfl` in under a second. Most of the 165
proof lines bridge Anneal's 128-bit value encoding to `BitVec 32`. Limits found:

* **Narrow supported subset.** Profile v1 refuses floats, arrays, structs and references. The
  Philox `round` (`[u32; 4]` arrays) needs the experimental Profile v2. Its capture has 6
  bounds-checked `index` reads and 2 `sysrootCall`s for `wrapping_mul`, which the v2 symbolic
  executor does not step through, so each call needs a hand-proved call summary. Not done in the
  time box.
* **Strict import policy.** Proof modules must be `prelude` files with pinned, individually
  named imports; `import Init` is refused.
* **An audit defect cost ≈ 8 minutes.** A non-module proof that imports
  `Anneal.MirSymExec.SymTree` fails the audit with `sysroot-named constant List.foldr.eq_def in
  proof_full differs from clean sysroot definition`, because that prebuilt module carries its
  own realised copy of `List.foldr.eq_def`. The workaround is the single-frame
  `symRun_entry_behavior` from `Anneal.MirSymExec`. Worth reporting upstream.
* **Separate Lean.** It pins Lean `4.35.0` and its own library, not Mathlib, so its proofs cannot
  import `lean/Cascade` and none of the Mathlib analysis carries over.

Verdict: Anneal is the most promising tool for *code-level* proofs of the integer kernels,
because one receipt covers no-UB plus a Lean spec against the real compiled MIR. It also needs
no hand mirror and no rewrite. Today its coverage is too narrow for anything with floats or
collections, so it complements Verus and Aeneas rather than replacing them. Re-evaluate when
Profile v2 handles sysroot arithmetic calls.

### 5.1 Undefined-behaviour checking with Miri

Safe Rust is free of undefined behaviour only if every `unsafe` block it reaches is sound.
`transform.rs` is safe code but calls `faer` (`self_adjoint_eigen`, `matmul`; SIMD and raw
pointers) and, in the default build, `rayon`. The probe `rust-verify/miri/miri_probe.rs`
was appended to a **scratch copy** of `transform.rs`, never the production tree. It drives
`build_frozen_transform` plus every runtime entry point (`forward_into`, `vjp_into`, `forward`,
`inverse`, `forward_detailed`, `vjp_with_jacobian`, chart `solve_linear`/`apply_linear`/
`solve_linear_transpose`) and the Philox `Substream`. Each run executed the code paths named in
its `MIRI_PATHS` line. Miri `nightly-2026-11-25`, `-Zmiri-disable-isolation`:

| Probe | Paths reached | Baseline x86-64 | `+avx2,+fma` |
|---|---|---|---|
| Philox `Substream` (all draw methods) | RNG | ✔ no UB (42 s) | ✔ no UB (41 s) |
| AR(1) Gaussian, `d = 6` | dense SPD whitening (faer eigen + matmul) | ✔ no UB (39 s) | ✔ no UB (40 s) |
| Neal funnel, `d = 5` | `T_nc` funnel + dense whitening | ✔ no UB (`-Zmiri-deterministic-floats`, 20 s) | ✔ no UB (same, 19 s) |
| AR(1) Gaussian, `d = 140` | Lanczos DPLR whitening | ✔ no UB (435 s) | **unsupported**: inline assembly in `private-gemm-x86` (faer's x86 GEMM kernel), reached from `faer::linalg::matmul::triangular` |

No undefined behaviour was found on any path Miri could execute. Two caveats:

* **The production SIMD path is outside Miri's reach.** With AVX2 enabled, as on real hardware,
  faer dispatches to `private-gemm-x86`, which uses inline assembly that Miri cannot interpret.
  The baseline run only checks faer's portable fallback. The soundness of that assembly
  remains part of the trusted base.
* **A clean run is evidence, not proof.** It covers these concrete inputs only, under Miri's
  Tree/Stacked Borrows model, which is not an official Rust specification.

The funnel probe's first run failed an assertion, not a UB check (see F-12):
`forward_into` and `forward` returned values differing in the last bits. Miri deliberately
perturbs `exp`/`ln` results, and the probe passed with `-Zmiri-deterministic-floats`.

The extracted crate (`rust-verify/extracted/`) passes 15 `cargo test` cases, including the three
Random123 Philox-4x32-10 known-answer vectors. Its `validate_frozen_plan` (~125 LOC) is the
missing F-1 check.

## 6. Independent reproduction

A fresh Colab VM (8 cores, high memory) cloned `github.com/Numenomics/pudding` at `0a686a8`
and rebuilt everything from scratch with no local state. The Lake projects fetched every
dependency from its git pin; nothing was copied from the development machine.

| Step | Result | Time |
|---|---|---|
| `lean/`: `lake exe cache get` + full `lake build` (18 280 jobs, incl. `Audit`) | ✔ — all 49 audit lines identical to §3 | 105 s + 56 s |
| `rust-verify/extracted`: `cargo test` (fresh rustup) | ✔ 15 passed | 15 s |
| `rust-verify/aeneas`: `lake update` + cache + `lake build` (3 620 jobs) + `RoundProof`, `PlanFlatProof` | ✔ | 130 s |
| `rust-verify/hax/proofs/legacy-lean`: `lake update` + `lake build` (95 jobs) | ✔ | 117 s |
| Verus `0.2026.12.06.d8ac11a` release: `philox_verus.rs`, `plan_verus.rs` | ✔ `44 verified, 0 errors`; `10 verified, 0 errors` | 2.4 s, 1.9 s |

The first Verus attempt failed with `error: toolchain '1.100.1-x86_64-unknown-linux-gnu' is not
installed`: the scripted `rustup toolchain install` had run silently with the wrong version
string. Verus pins Rust 1.100.1; after `rustup toolchain install 1.100.1-x86_64-unknown-linux-gnu`
both files verified. Total wall time: ≈ 7 min plus the Verus rerun.

## 7. Empirical effort calibration

### Size

| Component | Non-comment LOC | Total lines |
|---|---|---|
| `Spec.lean` (both tracks) | 468 | 857 |
| Track 1 proofs: `FunnelBasic` 309, `FunnelDeriv` 508, `Affine` 235, `Shear` 283, `Pullback` 114, `Unbiased` 113, `Normalization` 255, `Chi2` 387 | 2 204 | 2 831 |
| Track 1 assembly (`Transform`, `DefensiveIS`) | 57 | 97 |
| Track 2 Lean mirror proofs (`Rng`) | 188 | 263 |
| `Audit` + `Sanity` | 113 | 162 |
| **Lean total (`lean/`)** | **3 036** | **4 216** |
| Rust extracted crate: code + tests (`rng`, `stage`, `plan`) | 283 + 236 | — |
| Verus (exec + spec/proof) | 198 + 335 | — |
| Aeneas proofs / generated Lean | 372 / 741 | — |
| Hax proof / generated Lean | 84 / 347 | — |
| Kani harnesses | 118 | — |

### Time and compute

| Phase | Wall time | Worker time |
|---|---|---|
| Reading sources and writing the spec, mapping and freeze | ≈ 35 min | — |
| Track 1 proofs (7 parallel workers) | ≈ 12 min wall after the freeze | 51 worker-min (4.4–11.7 min per slice), ≈ 0.80 M tokens |
| Track 2 (Lean mirror + 5 tool installs + bake-off) | ≈ 39 min | 39 worker-min, ≈ 0.36 M tokens |
| Assembly, audit, anti-vacuity, clean builds, report | ≈ 30 min | — |
| **Total** | **≈ 1 h 50 min** | **≈ 1.5 worker-hours, ≈ 1.2 M worker tokens** |

Lean check times: full from-scratch build of all 16 modules is 40–60 s on 24 cores. On Colab,
a fresh 8-core VM takes 97 s for setup (elan, toolchain, Mathlib cache) plus 43 s to build.

### Hardest bottlenecks

1. **The `T_nc` VJP invariant** (`FunnelDeriv`, the longest slice at 11.7 min and 508 LOC).
   The reverse sweep has to be matched to transposed step Jacobians. The key is a "combined"
   adjoint that reads `g_u` on processed coordinates and `adj` elsewhere. With that, Rust's lazy
   `dls` accumulation and its non-zeroed `adj[i]` fall out automatically.
2. **The multivariate Student-t normalising constant.** Polar coordinates were avoided through
   the Gamma scale-mixture identity plus Tonelli. Mathlib has no `lintegral` form of the product
   theorem on `Measure.pi`, so a bridge lemma from the Bochner versions was needed.
3. **`rpow` algebra in the χ² tail bounds** (`Chi2`, 387 LOC). Mathlib's norm on `Fin d → ℝ`
   is the sup norm, so every Euclidean bound has to be converted.
4. **Track 2 tooling.** Kani cannot handle the modular inverse. Aeneas needs control-flow
   rewrites for the validator. Hax's full toolchain takes 12 minutes of opam builds and
   produced a `setup.sh` PATH bug.
5. **What made the pilot cheap:** Mathlib already had change of variables for diffeomorphisms,
   Sylvester's determinant identity, Woodbury, the Japanese-bracket integrability lemmas, the
   Gamma integral and Gaussian integrals. **None of the next milestones has comparable Mathlib
   coverage.** That, not proof length, drives the estimates below.

### Updated estimates for the next milestones

Unit: **1 AI-sub-month = 160 worker-hours** (one sub-agent, full-time month). This pilot
measured ≈ 1.5 worker-hours ≈ **0.01 AI-sub-months** for 43 theorems, so the pilot scope cost
far less than a typical up-front estimate. The ranges below include spec writing, missing
infrastructure, failed attempts and review. Each scales with how much theory Mathlib lacks.

| Milestone | Main obligations | Missing infrastructure | Estimate |
|---|---|---|---|
| `TemperedSmc` + `SuwaTodo` + `DA` | unbiasedness of `log Ẑ`'s exponent (`Π_t mean G_t`) under systematic resampling; `π_β`-invariance of the HMC/MALA mutation; Suwa–Todo balance (finite state); delayed-acceptance detailed balance | Feynman–Kac / martingale product argument; leapfrog symplecticity and reversibility (reuses this pilot's pullback machinery) | 15–40 h → **0.1–0.25** |
| `NUTS + WALNUTS` | invariance of multinomial NUTS (orbit selection, symmetric U-turn termination); WALNUTS within-orbit step-size adaptation reversibility | measure-preserving involutions on orbit spaces; combinatorics of doubling trees | 60–150 h → **0.4–0.9** |
| `MAMS` on `S^{d-1}` | ESH/isokinetic dynamics volume change; MH correction with energy error; involution on `ℝ^d × S^{d-1}` | surface measure on the sphere exists (`Measure.toSphere`), but flows on manifolds do not | 30–80 h → **0.2–0.5** |
| `StickyZigZag` PDMP | generator identity `∫ L f dπ = 0` with sticky atoms (Lebesgue + Dirac mixture); exact event-time inversion; ideally "core ⇒ invariance" | **no PDMP, Feller-semigroup or Markov-generator theory in Mathlib.** Recommend proving the generator identity and event sampling (≈ 40 h) and stating "core ⇒ invariance" as an explicit hypothesis | 80–250 h → **0.5–1.5** |
| `numenomics-core::cert` (`CrownOsVerifier`, `SteinSosVerifier`) | soundness of CROWN linear relaxations under outward rounding; SOS/PSD certificate checking | IEEE-754 semantics: no mature Lean 4 float library (`FloatLib`/`lean-ieee754` were not fetched here). A rational-arithmetic checker with a rounding model is ≈ ⅓ of the cost | 60–200 h → **0.4–1.25** |

**Overall:** ≈ 1.6–4.4 AI-sub-months sequentially. With 5–8 parallel workers per milestone, as
in this pilot, the wall time is roughly 1–3 weeks. Recommendations:

1. Keep the spec-as-`Prop` freeze with conditional slices.
2. Run worker builds on Colab sessions to keep local machines free (measured: a fresh 8-core
   VM builds everything in ≈ 2.5 min).
3. Fix F-2 before any Route A claim for `d > 128` charts.
