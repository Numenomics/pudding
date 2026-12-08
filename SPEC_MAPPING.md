# Spec mapping: `lean/Cascade/Spec.lean` ↔ Rust ↔ `CASCADE_DESIGN.md`

Source pin: `Numenomics/numenomics@d493d01` (branch `feat/cascade-v5.4-highd-pdmp`, PR #6).
Line numbers refer to that commit. `T.rs` = `crates/numenomics-algo/src/transform.rs`,
`C.rs` = `crates/numenomics-algo/src/cascade.rs`, `rng.rs` = `crates/numenomics-core/src/rng.rs`,
`D` = `docs/CASCADE_DESIGN.md`.

Modelling conventions:

* Track 1 models `f64` by exact `ℝ`. Rounding, `NaN` and overflow are out of scope. The
  overflow-proof *formulas* are modelled exactly and proved equal to their textbook forms.
* `&[f64]` of length `d` is `Vec d = Fin d → ℝ`; Lebesgue measure is `volume`.
* Index-based Rust loops are modelled as `List.foldl` over the same index list, in the
  same order, with the same in-place updates (`Function.update`).
* Track 2 models `u32`/`u64` exactly by `BitVec 32`/`BitVec 64`. Rust `wrapping_*`,
  `<<`, `|`, `&`, `^` and `as u32` truncation map to the `BitVec` operations of the same name.

## Scalars

| Lean | Rust / doc | Check |
|---|---|---|
| `logAddExp a b = max a b + log(1 + exp(-\|a-b\|))` | `math.rs:22` `log_add_exp`: `m + (-(a-b).abs()).exp().ln_1p()` | The `-∞` early returns are unreachable on finite inputs; `ln_1p(x) = log(1+x)` |
| `sigmoid` (two branches) | `T.rs:108` `sigmoid` | Branch for branch |

## `T_nc` (`FunnelTransform`)

| Lean | Rust / doc | Check |
|---|---|---|
| `FunnelChild` fields | `T.rs:186` `FunnelChild` | `fit_r2` dropped (diagnostic only). `log_b: Option<f64>` kept as `Option ℝ` |
| `FunnelChild.logSigma` | `T.rs:211` `log_sigma_and_deriv(..).0` | `None → α(θ_k - c)`; `Some lb → 0.5*(lae(logA-2αc, lb) - lae(logA-2αθ_k, lb))` |
| `FunnelChild.dLogSigma` | `T.rs:211` `log_sigma_and_deriv(..).1` | `None → α`; `Some lb → α·sigmoid(logA - lb - 2αθ_k)` |
| `FunnelChild.precisionModel` | D §1.3 1B.3 `P_ii(θ_k) ≈ A_i e^{-2α_iθ_k} + B_i` | `A = exp logA`, `B = 0` or `exp lb` |
| `FunnelChild.muHat` | `T.rs` `forward`: `mu_hat = loc_offset; mu_hat += w*(θ[a]-a_star)` | Same left fold |
| `FunnelTransform.childSlot` | `T.rs` `from_parts`: `child_slot[ch.child_idx] = Some(slot)` | Last writer wins → `getLast?` of the filter |
| `fwdStep` / `forward` / `apply` / `logDet` | `T.rs` `FunnelTransform::forward` | `θ := u; for i in order {…; θ[i] = μ̂ + σ·u[i]; log_det += log_sig}`. The identity early return equals the empty-children fold |
| `inverse` | `T.rs` `FunnelTransform::inverse` | One pass over `children`, reading the *input* `θ`, writing `u[child]` |
| `vjpStep` / `vjp` | `T.rs` `vjp_with_jacobian` (and `vjp_with_jacobian_cached_into`) | `adj = g; for i in order.rev() { g_u[i] = adj_i σ; adj[p] += adj_i(dls·σ·u_i) + dls; adj[a] += adj_i w }`, else `g_u[i] = adj[i]` |
| `FunnelTransform.Valid` | D §1.3 1B.4 (acyclic, ≤ 1 scale parent per child, topological sort), 1B "Partition … Order all of R strictly before C", `a ∈ R \ {p(i)}` | Not checked by `from_parts` (Finding F-1) |

## `T_aff` (`AffineWhitening`)

| Lean | Rust / doc | Check |
|---|---|---|
| `affApply shift S w = shift + S w` | `AffineWhitening::forward_into` | All four operator arms are `shift + S w` for the matching `S` |
| `denseS`, `denseSInv`, `denseLogDet` | `T.rs` `build_dense_whitening` (≈ l.3900–3935): `S = U diag(λ^{-1/2}) Uᵀ`, `S⁻¹ = U diag(λ^{1/2}) Uᵀ`, `log_det -= 0.5 ln λ` | `λ = max(λ_raw, λ_safe) > 0` is the hypothesis `0 < lam k` |
| `Dplr`, `Dplr.S` | `AffineOperator::Dplr`; D §0.4, §1.3: `S = D^{-1/2}[b^{-1/2}I + V(Λ^{-1/2} - b^{-1/2}I)Vᵀ]` | `V i j = ritz_vecs[j*d+i]` |
| `Dplr.forwardRust` | `forward_into` `Dplr` arm | `c_j = Δ_j⟨v_j,w⟩; u = β w + Σ c_j v_j; u_i = shift_i + D_i u_i` |
| `Dplr.inverseRust`, `SInvRust` | `inverse` `Dplr` arm | `y = (u-shift)/D; c_j = (√λ_j - √b)⟨v_j,y⟩; w = √b y + Σ c_j v_j` |
| `Dplr.gram` | `T.rs:4277–4287` `m_k[(i,j)] = delta_i*gram_ij + [i=j] b_inv_sqrt` | Same matrix |
| `Dplr.logDetStored` | `T.rs:4300` `log_det_d_inv_sqrt + (d-k)·ln(b_inv_sqrt) + Σ ln\|U_ii\|` | `Σ ln\|U_ii\|` of the LU factor is `ln\|det M_k\|`; the builder falls back to diagonal if any `U_ii = 0` (hypothesis `det M_k ≠ 0`) |
| `Dplr.SInvWoodbury` | none in Rust | General-`V` inverse that the Gram-corrected `log_det` implicitly assumes (Finding F-2) |

## `T_qtm` (`QuadraticShear`)

| Lean | Rust / doc | Check |
|---|---|---|
| `QuadraticShear.Q : d × r` | `basis[col][pos]` on `free_indices[pos]` | Zero rows off `U_free`. Orthonormal basis ⇔ `QᵀQ = I` |
| `delta` | `forward_into`: `delta[c] += q_cp * v[p] * v[p]` | Same fold over `coeffs` |
| `apply z = z + Q δ(Qᵀz)` | `forward_into` | Exact |
| `solveV`, `inverse` | `QuadraticShear::inverse` | `v = y; for c in 0..r { v[c] = y[c] - Σ_{cc=c} q v[p]² }; z = w + Q(v - y)` |
| `tqtm_square_form` | D §0.3/§1.3: `T_qtm(z) = Q S(Qᵀz)` | Equal to the Rust form when `Q` is square-orthogonal |

## Composite and density

| Lean | Rust / doc | Check |
|---|---|---|
| `FrozenTransform.apply` | `FrozenTransform::forward_into`: shear → affine → funnel | Identity fast paths are pointwise equal |
| `logDetRust` | `forward_into` return `log_det_nc + affine.log_det()` | `T_qtm` contributes 0 |
| `pulledDensity` | D §1.1 `ℓ̃_z = ℓ_u(T z) + log\|det DT(z)\|`; `FlattenedEvaluator::log_density` | `exp` of it. Non-finite → `OutsideSupport` is outside the real model |

## Route A (`DefensiveMixture`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Chart`, `Chart.eps` | `LocalChart{center, scale, weight}`; `compute_chart_whitened_coords` = `solve_linear(z - center)` | `ε = L⁻¹(z-μ)` (Rust uses its stored inverse; see F-2 for DPLR) |
| `gaussStd` | `log_norm_gauss_plus_w = -d·HALF_LN_2PI + ln w0`, term `-0.5 q` | `(2π)^{-d/2} e^{-q/2}` |
| `studentT d ν s` | `make_t`: `lgamma((ν+d)/2) - lgamma(ν/2) - ½d ln(νπ) - d ln s`, term `-(ν+d)/2 · ln_1p(q/(ν s²))` | Exact |
| `cauchyProd d s` | `log_w4_minus_d_cauchy = ln w4 - d ln(π s)`, term `-Σ ln_1p(0.25 e²)` (`s = 2`) | `0.25 e² = (e/2)²` |
| `comp5` | `MIX_WEIGHTS = [0.50,0.25,0.15,0.05,0.05]`, `make_t(1,7,1.15)`, `make_t(2,3,1.5)`, `make_t(3,1,2)`, product Cauchy `s = 2` | Matches D §0.1 / §1.3 formula |
| `q0` | `log_density_with_scratch`: log-sum-exp over charts × 5 terms with `ln π_k - log\|det L_k\|` | `π_k.max(1e-300)` is the identity when `π_k > 0` |
| `MixtureValid` | D §1.3: `π_k ≥ 0.05/K`, `Σπ_k = 1` | We assume only `π_k > 0` (weaker) |
| `isWeight`, `zHat` | `run_tier0_particle_into`: `lw = lp - log_q`, `-∞` outside support; `assemble_weighted_outcome_with_notes`: `log Ẑ = lse(log w) - ln M` | `Ẑ = exp(log Ẑ)` |
| `Plan`, `zhat_unbiased_tower` | D §1.4–1.5: `M_prod` fixed from `STAGE_GATE_PILOT` before any production draw; fresh `STAGE_TIER0_PROD` draws | Phase 1–2 randomness `ω₁` ⟂ Phase 3 `ω₂` (product measure) |
| `stdChart`, `ess_floor_gaussian` | D §0.1: "On exact N(0,I_d) with matched chart scale, population ESS/M ≥ 0.50" | `K = 1`, `(μ̃,L̃) = (0,I)` |
| `chi2_finite_elliptical` | D §0.1 (a) | `R > 0` added (Finding F-4) |
| `chi2_finite_product(_std)` | D §0.1 (b) "in the pre-rotation frame" | Tails stated in the chart's whitened frame (Finding F-5) |

## Track 2 (`rng.rs`, `stage_chain_id`)

| Lean (`Cascade.Rng`) | Rust | Check |
|---|---|---|
| `PHILOX_*` | `rng.rs` constants | Same hex |
| `round` | `Philox4x32::round` | `(M as u64).wrapping_mul(c as u64)` → `setWidth 64` product (cannot overflow 64 bits); `as u32` → `setWidth 32`; `>> 32` → `>>> 32` |
| `bumpKey` | `bump_key` | `wrapping_add` → `+` |
| `blockLoop`, `block` | `block`: `while r < 10 { ctr = round; if r < 9 { key = bump } }` | Same loop |
| `derivePhaseKey` | `derive_phase_key` | Exact |
| `stageChainId` | `T.rs:71` `(stage_tag << 20) \| (local_id & 0x000F_FFFF)` | Exact |
| `STAGE_*`, `allStages` | `T.rs:39–65` (14 tags, `STAGE_BASIN = 14` new in v5.4) | D §0.6/§1.2 still say 13 tags (Finding F-3) |
| `ctrOf` | `refill`: `[subdraw_lane, step_lo, step_hi, chain_id]` | Exact |
| `Substream`, `fromPhaseKey`, `refill`, `nextU32` | same names | `spare_normal` omitted (does not affect `next_u32`) |

---

## Milestone 2 (`lean/Cascade/Milestone2Spec.lean` ↔ `cascade.rs` @ `29cee04` / `v0.2.0`)

### Slice 1: `∇ log q_0`, Leapfrog, & Single- and Multi-Chart SMC HMC

| Lean | Rust (`cascade.rs`) | Check |
|---|---|---|
| `gradLogQ0` | `DefensiveMixture::log_density_and_grad_with_scratch` (`:739–896`) | Exact 5-component responsibility weights `r_0..r_4`, `α_k`, Cauchy `-2 r_4 ε_j / (4 + ε_j²)`, pushed through `L_k⁻¹ᵀ` (`solve_linear_transpose_into`) |
| `chartRespRaw`, `chartResp` | `chart_log_responsibilities_from_q` (`:924–937`) | Student-`t_3` chart responsibilities `∝ π_k \|det L_k\|⁻¹ (1 + q_k / 3)^{-(d+3)/2}` |
| `kickMap`, `driftMap`, `leapfrogStep`, `leapfrog` | `smc_hmc_step` single-chart leapfrog (`:1754–1819`) | Half-kick / `n` drifts / full or half kicks with diagonal momentum scale `s` |
| `temperedDensity` | `smc_hmc_step` (`:1735`) `(1 - β) log q_0 + β lp_target` | Exact `q_0(z)^{1-β} γ(z)^β` |
| `hmcKernelExpect`, `mhAlpha` | `smc_hmc_step` MH accept/reject (`:1827–1839`) | `min(1, exp((lp_1 - ke_1) - (lp_0 - ke_0)))` with `p ~ N(0, I_d)` |
| `chartWhitenedLeapfrog`, `multichartAuxHmcExpect` | `smc_hmc_step` multi-chart auxiliary-chart HMC (`:1580–1715`) | Gibbs draw `k ~ r(·\|z)` + whitened leapfrog in `w = L_k⁻¹(z - μ_k)` + MH targeting `ρ(z) r_k(z)` |

### Slice 2: Systematic & Chart-Sorted Resampling, Waste-Free SMC, & Feynman–Kac `Ẑ`

| Lean | Rust (`cascade.rs`) | Check |
|---|---|---|
| `prefixSum`, `sysSlotContains`, `sysOffspringCount` | `systematic_resample_n_indices` (`:1844–1879`) | Grid `u_k = u_0 + k / n_out`, `u_0 ~ Unif[0, 1/n_out)` over CDF intervals `[C_i, C_{i+1})` |
| `sortedOffspringCount` | `chart_sorted_resample_indices_from_positions` (`:1885–1926`) | Deterministic permutation `σ` before systematic resampling, unpermuted via `σ.symm` |
| `wasteFreeOp` | `mutate_smc_prod_triplet_with_key` (`:2603–2659`) | Retains all `P` states `[X_0, X_1, ..., X_{P-1}]` (`P = 3` in Rust) |
| `smcIncrWeight` | `smc_reweight_and_select_ancestors` (`:2386`) | `exp((β_t - β_{t-1})(ℓ̃ - log q_0)) = (γ / q_0)^{β_t - β_{t-1}}` |
| `PoolUnbiased`, `feynman_kac_step_unbiased`, `tempered_smc_zhat_unbiased` | `run_tempered_smc_prod_local` (`:2681–2754`) | Exact `𝔼[Ẑ_T] = ∫ γ` across any frozen monotone ladder `0 = β_0 ≤ ... ≤ β_T = 1` (assuming no early-abort collapse discard) |

### Slice 3: Suwa–Todo (2010) Geometric Allocation & Route F Pool-MCMC

| Lean | Rust (`cascade.rs`) | Check |
|---|---|---|
| `wrapUnit`, `stInterval`, `stFlow` | `suwa_todo_select_from_with_tie_break` (`:3440–3473`) | Canonical descending weights `w_0 ≥ ... ≥ w_{p-1}`, `x ~ Unif[S_i, S_{i+1})`, shift `(x + w_0) mod 1` |
| `stClosedForm` | Suwa–Todo (2010) Eq. (7) | Closed-form wrapped interval intersection on `[0, 1)` |
| `poolMcmcExpect` | `run_suwa_todo_pool_chain_with_progress` (`:3574–3621`) | `P` candidates (`z_0` + `P - 1` i.i.d. `q_0` draws); permutation-equivariant canonical order via lexicographic position tie-break (`:3606–3614`) |

### Slice 4: Delayed-Acceptance Harmonic-Oscillator pCN & Speculative Parallel DA

| Lean | Rust (`cascade.rs`) | Check |
|---|---|---|
| `hoRot` | `run_delayed_acceptance_chain` (`:2839–2843, 2879–2883`) | `z' = c + (z - c) cos t + p sin t`, `p' = -(z - c) sin t + p cos t` |
| `daLogQTilde`, `daAcceptProb` | `log_q_tilde`, `log_alpha` (`:2814–2821, 2888–2890`) | `log q̃(z) = -½ ‖z - c‖²`, `min(1, exp((ℓ(z') - ℓ(z)) - (log q̃(z') - log q̃(z))))` |
| `daFixedAngleExpect`, `daRandomAngleExpect` | Production loop (`:2876–2896`) | Frozen `final_angle`, random `t` independent of `(z, p)` |
| `daSeqRun`, `daCommitBatch`, `daSpecRun` | `run_delayed_acceptance_chain_speculative` (`:3041–3123`) | Reject-branch mini-batch `[0..min(b, rem))` from fixed `cur`, committed until first accept |
| `daSeqRunErr`, `daCommitBatchErr`, `daSpecRunErr` | Error propagation (`:3097–3122`) | Propagates first error strictly in commit order; ignores errors after an earlier accept |

## Milestone 3 (`lean/Cascade/Milestone3Spec.lean`, `mams.rs` & `nuts.rs`)

### Section 1: MAMS Spherical Geometry & Partial Geodesic Refresh (`crates/numenomics-algo/src/mams.rs`)

| Lean item (`Cascade/Milestone3Spec.lean`) | Rust source (`mams.rs`) | Formula / behavior |
|---|---|---|
| `radProj`, `sphereUnif` | `draw_unit_sphere` (`:235–256`) | Pushforward of `N(0, I_d)` under `v ↦ v / ‖v‖₂` (`Unif(S^{d-1})`) |
| `mamsKickDelta`, `mamsUnitForce`, `mamsKickDenom` | `isokinetic_kick_from_stats` (`:459, 526–536`) | `δ = ε ‖f‖ / (d - 1)`, `e = f / ‖f‖`, `D = cosh δ + ⟨e, u⟩ sinh δ` |
| `mamsKick`, `mamsKickLogJac` | `isokinetic_kick_from_stats` (`:527–566, 690`) | Small-`δ` spherical kick `u'` and exact surface log-Jacobian `-(d - 1) log D` |
| `mamsKickRapidity` | `isokinetic_kick_from_stats` (`:567–690`) | Overflow-free hyperbolic rapidity branch (`δ > 1.0`): `η' = ½ log(a/b) + δ` |
| `mamsPartialRefresh` | `partial_spherical_refresh_signed` (`:266–375`) | `c · u + s · ξ_⊥ / ‖ξ_⊥‖` with `c² + s² = 1`, `ξ ~ N(0, I_d)` |

### Section 2: MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance (`crates/numenomics-algo/src/mams.rs`)

| Lean item (`Cascade/Milestone3Spec.lean`) | Rust source (`mams.rs`) | Formula / behavior |
|---|---|---|
| `velFlip`, `mamsDrift`, `mamsKickPhase` | `eval_and_kick_prepared` (`:719–758`) | Velocity sign flip `R(x, u) = (x, -u)`, drift `x + h u`, kick + step `log_jac` |
| `mamsMn2MacroStep`, `mamsMn2Traj` | `integrate_isokinetic_trajectory` (`:794–862`) | `m` palindromic MN2 steps `D(2λε) - K(ε) - D(2(1-2λ)ε) - K(ε) - D(2λε)` |
| `mamsMhExpect` | `mams_transition` MH step (`:1375–1420`) | Keep `u'` on accept (`min(1, ρ(x') e^{log_jac} / ρ(x))`), flip `u ↦ -u` on reject |
| `mamsRefreshOp`, `mamsTransitionExpect` | `mams_transition`, `jitter_even_steps` (`:1150–1530`) | State-independent step-count jitter + MN2 MH + partial spherical refresh |

### Section 3: Low-Rank + Block SPD Metric, Omelyan MN2, & WALNUTS (`crates/numenomics-algo/src/nuts.rs`)

| Lean item (`Cascade/Milestone3Spec.lean`) | Rust source (`nuts.rs`) | Formula / behavior |
|---|---|---|
| `LowRankMetric`, `LowRankMetric.Valid` | `LowRankDiagMetric::from_blocks_and_low_rank` (`:1060–1140`) | `D_ii > 0`, invertible `L_blk`, orthonormal `{u_m}`, `λ_m > 0` |
| `LowRankMetric.whitenMat`, `invMassMat` | `apply_whiten_forward` (`:1462–1498`), `apply_inv_mass` (`:1252–1360`) | `S = D^{1/2} L_blk (I + ∑(√λ_m - 1) u_m u_mᵀ)`, `M⁻¹ = S Sᵀ` |
| `LowRankMetric.kineticEnergy` | `kinetic_energy` (`:1984–2077`) | `½ (‖w‖² + ∑ (λ_m - 1) ⟨u_m, w⟩²)` with `w = L_blkᵀ D^{1/2} p` |
| `matKick`, `matDrift`, `omelyanMn2Step` | `omelyan_mn2_step_in_place` (`:4292–4445`) | 5-stage symmetric symplectic step `K(λh) - D(h/2) - K((1-2λ)h) - D(h/2) - K(λh)` |
| `walnutsMicroTraj`, `walnutsSelectLevel`, `walnutsStep` | `walnuts_leapfrog_step` (`:4632–4815`) | Dyadic halvings `k = 0..k_max`, backward coarser-level check `j < k` from `(q', -p')` |
| `walnutsMhExpect` | `walnuts_step_probe` + MH (`:4593–4625`) | Canonical Boltzmann MH with WALNUTS accepted/rejected macro-step |

### Section 4: Multinomial NUTS Orbit Invariance (`crates/numenomics-algo/src/nuts.rs`)

| Lean item (`Cascade/Milestone3Spec.lean`) | Rust source (`nuts.rs`) | Formula / behavior |
|---|---|---|
| `noUTurnRho` | `no_u_turn_rho` (`:3678–3893`) | `⟨ρ, M⁻¹ p_-⟩ ≥ 0 ∧ ⟨ρ, M⁻¹ p_+⟩ ≥ 0` |
| `mergedNoUTurn`, `SubTreeMom.reverse` | `check_merged_no_u_turn` (`:3899–3932`) | Merged + optional cross-boundary U-turn check (`check_cross` for depth `≥ 1`/`2`) |
| `orbitEnergyGuard` | `build_tree`, `nuts_transition` (`:4844–4847, 4963–4967, 5088–5096`) | Energy diameter `max H - min H ≤ Δ` & adjacent edge `\|H_{i+1} - H_i\| ≤ Δ` |
| `buildTreeProb` | `build_tree` (`:4821–4960`) | Recursive dyadic multinomial merge with `W_R / (W_L + W_R)` |
| `nutsDoublingKernel`, `nutsOrbitExpect`, `nutsMarginalExpect` | `nuts_transition` (`:5019–5175`) | Uniform direction coins + biased progressive `min(1, W_new / W_old)` + momentum refresh |

## Milestone 4 (`lean/Cascade/Milestone4Spec.lean`, `cascade_pdmp.rs` & `cert.rs`)

### Section 1: Preconditioned Sticky Zig-Zag PDMP (`crates/numenomics-algo/src/cascade_pdmp.rs`)

| Lean item (`Cascade/Milestone4Spec.lean`) | Rust source (`cascade_pdmp.rs`) | Formula / behavior |
|---|---|---|
| `linearRateSampleTime` | `LinearRateBound::sample_time` (`:96–139`) | 5-branch closed-form inversion of `∫_0^τ max(0, a + b s) ds = E` |
| `stickyZigZag1DGenIntegral` | `schedule_coord`, `run_sticky_zigzag` (`:17–20, 798–804, 1080–1091`) | Preconditioned slab drift + reflection + sticky flux at `x = 0` (`r_unstick = s κ`) |
| `lazyAdvanceStep`, `eagerAdvanceList` | `LazyStats::advance_coord` (`:575–606`), `LazyCoordState::pos` (`:159–161`) | Piecewise-linear continuous-time active time, mean & second-moment integrals |
| `refDistQuad` | `RefDistTracker` (`:611–722`) | Exact quadratic `∑ a_k² + 2 Δt ∑ a_k b_k + Δt² ∑ b_k²` and single-coordinate update |
| Verus `IndexedEventHeap` | `IndexedEventHeap` (`:382–551`) | 4-ary indexed min-heap in `rust-verify/verus/indexed_event_heap_verus.rs` |

### Section 2: CROWN-OS* Certified Evidence Verifier (`crates/numenomics-core/src/cert.rs:29–1191`)

| Lean item (`Cascade/Milestone4Spec.lean`) | Rust source (`cert.rs`) | Formula / behavior |
|---|---|---|
| `RealInterval.{add, sub, mul, sq}` | `Interval::{add, sub, mul, sq}` (`:85–130`) | Sound interval arithmetic (outward-rounded in IEEE-754) |
| `boxSet`, `boxVol`, `boxesOverlapStrictly` | `boxes_overlap_strictly`, `crown_cell_mass_bounds` (`:799–811, 921–956`) | Axis-aligned boxes, volumes, and interior disjointness |
| `BspCovers` | `verify_exact_box_coverage` (`:818–899`) | Recursive axis-aligned BSP coverage check |
| `millsRatioTailBound`, `gaussianExteriorTailBound` | `QuadraticLogTarget::exterior_tail_upper_bound` (`:549–661`) | Coordinate-wise Mills ratio + union bound on `ℝ^d \ B` |
| `quadraticMinusAffineMaxSound` | `QuadraticLogTarget::log_target_minus_affine_upper` (`:663–728`) | Exact concave quadratic maximum on `[lo, hi]` |
| `crownCellIntegralBounds`, `crownOsVerifierSound` | `CrownOsVerifier::verify_result` (`:903–1175`) | Per-cell & global evidence `Z` enclosure `[claimed_lo, claimed_hi]` |

### Section 3: Stein-SOS Certified Expectation Verifier (`crates/numenomics-core/src/cert.rs:1197–1844`)

| Lean item (`Cascade/Milestone4Spec.lean`) | Rust source (`cert.rs`) | Formula / behavior |
|---|---|---|
| `DyadicRat.{toReal, add, sub, mul}` | `Dyadic::{add_exact, sub_exact, mul_exact}` (`:1202–1441`) | Exact arbitrary-precision dyadic rational arithmetic |
| `gramSosPoly` | `reconstruct_sos_poly_exact` (`:1605–1644`) | `s(x) = m(x)ᵀ (L Lᵀ) m(x) = ∑_k (∑_i L_{ik} x^i)² ≥ 0` |
| `steinOp`, `polyAntideriv`, `ValidSteinOp`, `steinDensity` | `validate_normalizable_stein_operator` (`:1685–1720`) | `(A g)(x) = p_1 g'(x) + p_0(x) g(x)`, `p_1 > 0`, odd `deg p_0 ≥ 1`, leading `< 0` |
| `steinIdentityZero`, `steinSosVerifierEndToEnd` | `SteinSosVerifier::verify_result` (`:1741–1843`) | Exact `∫ (A g) p = 0` and certified `[verified_lo, verified_hi]` expectation enclosure |

## Milestone 5 (`lean/Cascade/Milestone5Spec.lean`, composition & rounding bridges, `cert_kani.rs`)

| Lean / Kani item | Rust source | Formula / behavior |
|---|---|---|
| `PartialRevStep`, `walnutsPartialInvolutionBijection`, `partialNutsOrbitInvariant`, `walnutsNutsCombinedInvariant`, `rustOrderWalnutsNuts_arbitrary_depth`, `rustOrderWalnutsNuts_selects_on_merged_turn`, `lowRankMetric_kinetic_even`, `walnutsNutsTargetMarginalInvariant` | `nuts.rs` (`walnuts_leapfrog_step` + `build_tree` + `nuts_transition`) | Partial macro-step (`Option`) involution, symmetric arbitrary-depth Rust pre-selection energy-diameter (`bridgeOk`) vs post-selection U-turn (`valid (d+1)`) order (covering both half embeddings, both crossing directions, and both within-half preservations at depth `D + 2`), and momentum-refresh target-marginal `π`-invariance |
| `coupledStickyZigZagGeneratorInvariant` | `cascade_pdmp.rs` (`schedule_coord`, `run_sticky_zigzag`) | Full coupled `d`-D Sticky Zig-Zag generator invariance against `exp(-U(x)) ∏ (dx_i + κ_i⁻¹ δ_0)` on smooth compactly supported test functions via Fubini disintegration |
| `outwardRoundedIntervalSound` | `cert.rs` (`Interval::{add, sub, mul, sq, exp, ln}`) | Soundness of outward-rounded interval operations for any `(rd, ru)` pair with `rd(r) ≤ r ≤ ru(r)` |
| `dyadicWideMantissaTruncSound` | `cert.rs` (`Dyadic::abs_to_f64_{lower, upper}`) | Arbitrary-width base-`2^32` integer limb-truncation bounds `topVal · (2^32)^drop ≤ m ≤ (topVal + dropped) · (2^32)^drop` (reverse-Horner `f64` assembly, directed steps, and `ldexp` scaling outside scope) |
| `bspVerifyExec`, `greedyBspRefinesInductive`, `bspVerifyThreaded`, `arbitraryBspCutRefinesInductive` | `cert.rs` (`verify_exact_box_coverage`) | Executable guillotine-first BSP (`bspVerifyExec`) and general arbitrary-legal-cut threaded-budget BSP (`bspVerifyThreaded`) returning success imply inductive `BspCovers` |
| `refDistTrackerErrorBoundSound` | `cascade_pdmp.rs` (`RefDistTracker::query_upper`) | Conditional real-arithmetic forward-error propagation (given valid per-accumulator and quadratic-eval error bounds; binary64 subnormal underflow outside real-arithmetic hypotheses) |
| `cert_kani::harnesses::*` | `cert.rs` (`Interval`, `Dyadic`) | Bit-level Kani/CBMC proofs: exhaustive `2^256` endpoint & `NaN` proofs on `Interval::{add, sub}`; input-`NaN` + corner-`NaN`/finite regressions on `Interval::mul` paired with exhaustive `2^256` corner-`NaN`/endpoint proof on `combine_corners`; input-`NaN` + finite/subnormal/inf regressions on `Interval::sq` paired with symbolic endpoint proof on `combine_sq` over non-`NaN` endpoints and non-negative squares `sq_lo, sq_hi >= 0.0`; and `2^128` 4-limb integer decomposition |
