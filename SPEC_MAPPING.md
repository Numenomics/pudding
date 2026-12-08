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
