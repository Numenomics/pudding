# Cascade v5.4 Milestone 3: MAMS on $S^{d-1}$ & Multinomial NUTS + WALNUTS

**Result.** All **27** frozen Milestone 3 target statements are proved with **zero** spec amendments, **zero** `sorry`, **zero** custom axioms, and **zero** native code—bringing the repository total to **96 proved theorems + 16 anti-vacuity witnesses = 112 audited declarations**, every single one depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. All three frozen spec files (`Spec.lean`, `Milestone2Spec.lean`, and `Milestone3Spec.lean`) are untouched since their freeze commits (`git diff c024685 -- lean/Cascade/Spec.lean lean/Cascade/Milestone2Spec.lean lean/Cascade/Milestone3Spec.lean` is empty).

- **Source pin:** `Numenomics/numenomics@29cee04` (`v0.2.0` / `main`)
- **Toolchain:** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e`)
- **Spec freeze:** `c024685` (zero amendments)

---

## 1. Verified Theorem Inventory (27 Milestone 3 Theorems)

All statements hold for arbitrary finite dimension `d` (`d ≥ 2` for `S^{d-1}` in MAMS) and arbitrary trajectory lengths / tree depths `D : ℕ`.

### Slice 1 — MAMS Spherical Geometry & Partial Geodesic Refresh (`lean/Cascade/MamsGeometry.lean`, 1,920 LOC)

| Theorem | Statement | Rust Correspondence (`mams.rs`) |
|---|---|---|
| `mamsKickNormOne` | Exact spherical isokinetic kick `B_ε(u)` preserves `‖u‖₂ = 1` for all `d ≥ 2`, `f`, `ε` | `isokinetic_kick_from_stats` (`:531–565`) |
| `mamsKickBranchEquiv` | Small-`δ` (`δ ≤ 1.0`) and overflow-free hyperbolic rapidity (`δ > 1.0`) branches compute the exact same `(u', log_jac)` whenever `f ≠ 0`, `‖u‖ = 1`, `\|⟨e, u⟩\| < 1` | `isokinetic_kick_from_stats` (`:527–690`) |
| `mamsKickReversible` | `(- ·) ∘ B_ε` is an involution on `S^{d-1}`, `B_{-ε} = B_ε⁻¹`, and `D(u) · D(-B_ε(u)) = 1` | `isokinetic_kick_from_stats` (`:531–690`) |
| `mamsKickSphericalJacobian` | Exact spherical surface change-of-variables on `Unif(S^{d-1})`: `∫ g(B_ε(u)) exp(logJac(u)) dσ = ∫ g(u) dσ` via cone lift `|det DL| = D(u)` & polar coordinates | `isokinetic_kick_from_stats` (`:690`) |
| `mamsOrthogonalInvariant` | `Unif(S^{d-1})` is preserved by every orthogonal matrix `Q ∈ O(d)` (in particular `u ↦ -u`) | `draw_unit_sphere` (`:235–290`) |
| `mamsRefreshNormOne` | `partial_spherical_refresh_signed` maps unit vectors and non-collinear `ξ` back onto `S^{d-1}` | `partial_spherical_refresh_signed` (`:266–375`) |
| `mamsPartialRefreshInvariant` | `partial_spherical_refresh_signed` leaves `Unif(S^{d-1})` strictly invariant for all `d ≥ 2` and `c² + s² = 1` (via smooth involution `Ψ` on `ℝ^d × ℝ^d` with `\|det DΨ\| = 1`) | `partial_spherical_refresh_signed` (`:266–375`) |

### Slice 2 — MAMS Omelyan MN2 Trajectory & Skew-Detailed Balance (`lean/Cascade/MamsInvariance.lean`, 891 LOC)

| Theorem | Statement | Rust Correspondence (`mams.rs`) |
|---|---|---|
| `mamsMn2NormOne` | `m`-step palindromic Omelyan MN2 isokinetic trajectory preserves `S^{d-1}` | `integrate_isokinetic_trajectory` (`:794–862`) |
| `mamsMn2Reversible` | `m`-step MN2 trajectory is strictly time-reversible under `velFlip` with exact opposite `log_jac` | `integrate_isokinetic_trajectory` (`:794–862`) |
| `mamsMn2PushforwardJacobian` | `m`-step MN2 trajectory pushes `volume.prod (sphereUnif d)` forward with exact Jacobian density `exp(logJac_m)` | `integrate_isokinetic_trajectory` (`:794–862`) |
| `mamsMhSkewDetailedBalance` | MAMS MH kernel (keep `u'` on accept, flip `u ↦ -u` on reject) satisfies skew-detailed balance and leaves `ρ(x) dx ⊗ Unif(S^{d-1})(du)` invariant | `mams_transition` (`:1375–1420`) |
| `mamsTransitionInvariant` | Full `mams_transition` (state-independent step-count jitter + MN2 MH + partial spherical refresh) leaves `ρ(x) dx ⊗ Unif(S^{d-1})(du)` invariant | `mams_transition`, `jitter_even_steps` (`:1150–1530`) |
| `mamsWhiteningChangeOfVars` | Pushing an invariant `x`-space operator forward along `θ = S *ᵥ x` (`det S ≠ 0`) leaves `ρ(θ) dθ` invariant | `apply_whiten_forward`, `whiten_force_with_stats` (`:740–785`) |

### Slice 3 — Low-Rank + Block SPD Metric, Omelyan MN2, & WALNUTS (`lean/Cascade/Walnuts.lean`, 969 LOC)

| Theorem | Statement | Rust Correspondence (`nuts.rs`) |
|---|---|---|
| `lowRankMetricSpd` | Valid `LowRankDiagMetric` has symmetric, strictly positive-definite `M⁻¹` matching `kinetic_energy(p) = ½ pᵀ M⁻¹ p` | `apply_inv_mass`, `kinetic_energy` (`:1252–1360, 1984–2077`) |
| `lowRankMetricLogDet` | Exact whitening factorization `S Sᵀ = M⁻¹` and `log det(M⁻¹) = ∑ log D_ii + 2 log \|det L_blk\| + ∑ log λ_m` | `log_det_inv_mass`, `apply_whiten_forward` (`:1239–1244, 1462–1498`) |
| `omelyanMn2Reversible` | `omelyan_mn2_step_in_place` is strictly time-reversible under `momFlip` and inverted by `h ↦ -h` | `omelyan_mn2_step_in_place` (`:4292–4445`) |
| `omelyanMn2VolumePreserving` | `omelyan_mn2_step_in_place` preserves Lebesgue measure on `ℝ^d × ℝ^d` for any measurable `g` and matrix `M⁻¹` | `omelyan_mn2_step_in_place` (`:4292–4445`) |
| `walnutsForwardBackwardInvolution` | WALNUTS backward coarser-level check (`j < k` from `(q', -p')`) makes every accepted step an exact involution at the identical dyadic halving level `k` | `walnuts_leapfrog_step` (`:4632–4815`) |
| `walnutsVolumePreserving` | Extending `momFlip ∘ walnutsStep` by `id` on rejected states yields a Lebesgue-measure-preserving involution on `ℝ^d × ℝ^d` | `walnuts_leapfrog_step` (`:4632–4815`) |
| `walnutsMhInvariant` | WALNUTS-proposal MH leaves the canonical Boltzmann measure `exp(-H(q, p)) dq dp` strictly invariant | `walnuts_step_probe` / `walnuts_leapfrog_step` (`:4593–4815`) |

### Slice 4 — Multinomial NUTS Orbit Invariance (`lean/Cascade/NutsOrbit.lean`, 791 LOC)

| Theorem | Statement | Rust Correspondence (`nuts.rs`) |
|---|---|---|
| `noUTurnRhoReversalSym` | `no_u_turn_rho` is strictly invariant under orbit reversal `(ρ, p_-, p_+) ↦ (-ρ, -p_+, -p_-)` | `no_u_turn_rho` (`:3678–3893`) |
| `mergedNoUTurnReversalSym` | `check_merged_no_u_turn` (with and without cross-boundary checks) is strictly invariant under reversing & swapping `(L, R) ↦ (rev R, rev L)` | `check_merged_no_u_turn` (`:3899–3932`) |
| `orbitDiameterReversalSym` | Energy-diameter (`max H - min H ≤ Δ`) and adjacent edge-difference (`\|H_{i+1} - H_i\| ≤ Δ`) divergence guards are strictly reversal-invariant | `build_tree`, `nuts_transition` (`:4844–5096`) |
| `buildTreeMultinomialExact` | Recursive dyadic `build_tree` merging (`W_R / (W_L + W_R)`) produces the exact Boltzmann categorical law `w_i / ∑_j w_j` on every valid depth-`d` tree | `build_tree` (`:4821–4960`) |
| `biasedProgressiveBoltzmannInvariant` | Biased progressive dyadic doubling (`min(1, W_new / W_old)`) is stochastic and leaves Boltzmann weights `w` strictly invariant for every depth `D : ℕ` | `nuts_transition` (`:5064–5167`) |
| `nutsOrbitKernelInvariant` | Lifting `nutsDoublingKernel` along any measure-preserving invertible integrator `(Φ, ΦInv)` leaves `exp(-H) dμ₀` strictly invariant | `nuts_transition` (`:5064–5167`) |
| `nutsTransitionMarginalInvariant` | Refreshing momentum `p ~ μ_p` followed by any `(μ_θ ⊗ μ_p)`-invariant orbit kernel leaves the target marginal `μ_θ` strictly invariant | `nuts_transition` (`:5019–5175`) |

### Anti-Vacuity Witnesses (`lean/Cascade/Milestone3Sanity.lean`, 90 LOC)
`mams_witness_valid`, `low_rank_metric_valid`, `harmH_even`, `walnuts_witness_accepted`, and `nuts_weights_pos` confirm that all Milestone 3 preconditions are inhabited by concrete non-trivial instances.

---

## 2. Code Audit Findings

Zero specification amendments and zero mathematical bugs were discovered in `mams.rs` or `nuts.rs`. Notably, formalizing `nuts.rs` independently verified four subtle invariants that are common bug sites in NUTS/MAMS implementations:

1. **Cross-boundary U-turn parity:** `build_tree` enables `check_cross` at `depth >= 2` (`nuts.rs:4981`) while `nuts_transition` enables it at `depth >= 1` (`nuts.rs:5122`)—both correspond to exact merged subtree size `≥ 4` (each half `≥ 2`), matching Stan PR #2800.
2. **Biased progressive acceptance vs. merged U-turn ordering:** `nuts_transition` enforces the symmetric merged energy-diameter bound `merged_max_h - merged_min_h ≤ max_delta_h` *before* biased progressive acceptance (`nuts.rs:5088–5111`) and checks merged U-turn *after* acceptance (`nuts.rs:5113–5166`), making cross-half transition eligibility `valid(L) ∧ valid(R) ∧ bridgeOk(L, R)` strictly symmetric between halves.
3. **WALNUTS backward coarser-level check:** Checking `j ∈ 0..k-1` from `(q', -p')` with forward step `+h / 2^j` (`nuts.rs:4735–4805`) guarantees exact involution at the identical dyadic halving level `k`, even when `k = k_max`.
4. **MAMS rapidity branch equivalence:** The overflow-free `δ > 1.0` hyperbolic-rapidity branch in `isokinetic_kick_from_stats` (`mams.rs:567–690`) agrees identically with the small-`δ` branch on both `u'` and `log_jac`.

---

## 3. Clean Independent Google Colab Reproduction

Executed on a fresh ephemeral 8-core high-memory Google Colab VM (`run-6a49da`, `Linux-6.6.159+-x86_64-with-glibc2.39`) from a source-only tarball of `lean/` (zero `.lake` artifacts, zero local state):

```text
Host: Linux-6.6.159+-x86_64-with-glibc2.39, CPUs: 8
COLAB_M3_SUMMARY: setup=96.8s build=87.3s total=190.8s audited=112 bad_axioms=0 forbidden_hits=0
COLAB_M3_PASS
```

All 112 verbatim `#print axioms` lines are recorded in `lean/AUDIT_OUTPUT.txt`.

---

## 4. Empirical Effort Calibration (Updated)

| Metric | Pilot (43 thms) | Milestone 2 (26 thms) | Milestone 3 (27 thms) |
|---|---|---|---|
| New Lean 4 LOC | 4,216 | 3,548 | **5,357** (total repo: **13,173**) |
| Parallel Lean workers | 7 (+1 Track 2) | 4 | **4** |
| Proof wall time after spec freeze | ~12 min | ~15 min | **~18 min** (7–18 min per slice) |
| Total wall time (incl. spec + Colab) | ~1 h 50 min | ~32 min | **~30 min** (incl. 3.2 min Colab repro) |
| Spec amendments required | 1 | 2 | **0** |
| Effective AI-sub-months | ~0.01 | ~0.01–0.015 | **~0.015** |
