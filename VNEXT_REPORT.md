# Cascade vNext formal verification: report (Phase 1 and Phase 2)

Part I (§1–§8) is the Phase 1 report, unchanged. Part II (§9–§16) is the Phase 2 report.

# Part I. Phase 1

**Result.** All 85 frozen target statements of `lean/CascadeVNext/Phase1Spec.lean` are proved,
with no `sorry`, no `admit`, no custom axiom, no `native_decide` and no `bv_decide`. Every
theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. `lake build
CascadeVNext` finishes with zero warnings. `Phase1Spec.lean` is byte-identical to the freeze
commit `8bad104`; no statement was weakened.

Beyond the 85 targets the library holds one extra theorem (the sticky release balance in the
engine's own convention, F-2) and six anti-vacuity witnesses.

The work found ten spec findings (§4). Two are real gaps between the Rust code and the law it
claims to implement: the Block CSIR square-root allocation law minimises a cost the code does
not pay (F-1), and the CAP proposal accepts a defensive weight of zero, which removes the
weight bound (F-4).

Source pin: `Numenomics/numenomics@fec635d` (branch `feat/cascade-vnext`; crates
`numenomics-ir`, `numenomics-cert-pdmp`, `numenomics-sbi`).
Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`.
Isolation: everything lives in the second Lake library `lean/CascadeVNext/`. `lean/Cascade/*`,
`SPEC_MAPPING.md` and `REPORT.md` (the v0.2 formalisation) are untouched.

## 1. Method

1. **Spec first.** `Phase1Spec.lean` holds the data structures, a line-for-line mirror of the
   Rust functions, and every target statement as a `def … : Prop` in `CascadeVNext.Spec`. Each
   proof module proves `theorem X : Spec.X`, so Lean's type checker rejects a weakened
   statement. The spec compiled against Mathlib before any proof existed and is committed on
   its own (`8bad104`). `VNEXT_SPEC_MAPPING.md` is the item-by-item table against the Rust
   sources and `docs/CASCADE_VNEXT_DESIGN.md`.
2. **Parallel proof.** Seven proof files were written at once on separate Colab VMs: three by
   the lead (`GirsanovWiener`, `OrdinalAndWalls`, `Spdmp`) and four by delegates
   (`SchurHoisting`, `CertTv`, `CertAllocation`, `SbiCalibration`). `CertifiedCore.lean`
   re-exports `CertTv` and `CertAllocation` under the portfolio name.
3. **Audit and checks.**
   * `Phase1Audit.lean` prints the axioms of every exported theorem; the verbatim output is
     `lean/VNEXT_PHASE1_AUDIT.txt` and §3.
   * A grep of `lean/CascadeVNext/` for `sorry`, `admit`, `axiom`, `native_decide`,
     `bv_decide`, `set_option` and `maxHeartbeats` finds only the words "axiom" and "sorry"
     in the doc comment of `Phase1Audit.lean`.
   * `Sanity.lean` exhibits a concrete inhabitant of each structural hypothesis.
   * No build ran on the workstation. Every `lake build` ran on a Colab VM.

Modelling scope: `f64` is exact `ℝ`. Rounding is modelled only in the interval section,
through an abstract outward-rounding pair. Quadrature, the Navarro–Fuss series, neural
networks and random number generation are outside Phase 1; §4 says where that boundary
matters.

## 2. Verified theorem inventory

All dimensions, counts, graphs and index types are universally quantified.

### 2.1 `GirsanovWiener.lean` (8)

| Theorem | Statement |
|---|---|
| `normalLpdf_eq_log_gaussianPDF` | The Rust normal log-density is `log gaussianPDFReal` for `σ > 0` |
| `drift_quadratic_exact` | `wiener_lpdf_boundary = α + βv - γv²/2` with the `drift_quadratic` coefficients, both boundaries, any series `logG` |
| `cache_sufficient` | `WienerSeriesCache::new(..).log_lik(v)` is the sum of the per-trial log-densities: the drift enters only through `(log_c, b, t_sum)` |
| `girsanov_square_completion` | `Q > 0` and `jointLog u = log_marginal + ln N(u \| h/Q, 1/Q)`: the joint is an exact Gaussian in `u₁` |
| `girsanov_marginal` | `∫ exp(jointLog u) du = exp(log_marginal)` |
| `girsanov_marginal_gaussian_form` | The same with a Gaussian regression link |
| `girsanov_restoration_density` | `exp(jointLog u) / exp(log_marginal)` is the density of `N(h/Q, 1/Q)` |
| `girsanov_restore_map` | `restore` pushes `N(0,1)` forward to `N(h/Q, 1/Q)` |

### 2.2 `SchurHoisting.lean` (13)

| Theorem | Statement |
|---|---|
| `hoist_stats` | `hoist` computes `AᵀA`, `Aᵀy`, `Aᵀ1`, `yᵀy`, `1ᵀy` |
| `hoisted_eq_per_row` | The hoisted path and the per-row path assemble the same quadratic form |
| `per_row_eq_loglik` | The per-row form is the `N`-observation log-likelihood, both noise kinds |
| `hoisted_eq_full_likelihood` | Hoisted statistics reproduce `Σ_r ln N(y_r \| o + Σ_j a_rj θ_j, σ)` |
| `gaussian_marginal` | `marginal_log_density` is the log of `∫ exp(c + bᵀw - wᵀPw/2) dw`, any dimension |
| `gaussian_conditional_mean` | Two triangular solves give `P⁻¹b` |
| `gaussian_conditional_density` | Joint over marginal is the density of `N(P⁻¹b, P⁻¹)` |
| `gaussian_conditional_normalized` | That density integrates to one |
| `woodbury_inverse`, `woodbury_quadform`, `woodbury_det` | Woodbury identity, the eliminated quadratic form, the matrix determinant lemma |
| `gp_f_collapse` | Mean-GP `f`-collapse leaves the quadratic form of `N(0, N + K)` |
| `hoisted_schur_eq_dense_marginal` | Capstone: the Schur marginal from `(ΦᵀΦ, Φᵀy, yᵀy)` equals `ln N(y \| 0, σ²I + ΦQ⁻¹Φᵀ)` |

### 2.3 `OrdinalAndWalls.lean` (19)

| Theorem | Statement |
|---|---|
| `wall_chart_bijection` | `h ↦ m·sigmoid(h)` is a bijection `ℝ → (0, m)` |
| `wall_chart_deriv` | Its derivative is `m·sigmoid(h)·sigmoid(-h) > 0` |
| `wall_chart_support` | Every chart value is strictly below every response time: the wall is gone |
| `wall_chart_subst` | `exp(c0 + c1·z(h)) = m·sigmoid(h)` |
| `wall_chart_log_jacobian` | `dz/dh = sigmoid(-h)/c1` and `ln\|dz/dh\|` is the planner's `jac` |
| `wall_chart_pullback` | `∫_{(0,m)} f = ∫_ℝ m·sigmoid(h)·sigmoid(-h)·f(m·sigmoid(h)) dh` |
| `prefix_nonneg`, `prefix_mono`, `prefix_pos` | `H_j ≥ 0`, monotone, and `> 0` right of `lo` |
| `prefix_hasDerivAt` | `H_{j+1}' = w_j H_j` |
| `prefix_backward_normalized` | Each backward conditional is a normalised density |
| `prefix_telescoping` | The backward conditionals multiply to the ordered joint over `H_m(hi)` |
| `prefix_uniform` | Flat weights give the simplex volume `(t - lo)^j / j!` |
| `interval_add_sound` … `interval_exp_sound` (6) | `add`, `sub`, `neg`, `mul`, `sq`, `exp` enclose the exact result under any outward rounding |

### 2.4 `CertifiedCore.lean` (18; proofs in `CertTv.lean` and `CertAllocation.lean`)

| Theorem | Statement |
|---|---|
| `cell_mass_enclosure` | `lo ≤ r ≤ hi` on a cell gives `Q e^{lo} ≤ ∫_cell e^r ≤ Q e^{hi}` |
| `tv_test_functions` | Astra's `T1` certificate: `\|E_p φ - E_{g/∫g} φ\| ≤ U/(M+U)` for every `φ ∈ [0,1]` |
| `tv_all_events` | The same for every event |
| `tv_cells` | The same in the per-cell form of `run_certified_core`: `M = Σa_k`, `U = u_ext + Σ(b_k - a_k)` |
| `tv_restoration` | The certificate survives extension by any Markov kernel (exact conditional restoration) |
| `tv_bound_range` | The reported `tv_bound` is `U/(M+U) ∈ [0,1)` and monotone in `U` |
| `theoremA_lower`, `theoremA_attained` | Under budget `Σ n_k c_k ≤ B`: `Σσ_k²/n_k ≥ (Σσ_k√c_k)²/B`, attained at `n_k ∝ σ_k/√c_k` |
| `theoremA_cell_local_lower`, `theoremA_cell_local_attained` | The same over every per-cell method choice; attained by `argmin_m σ_{m,k}√c_{m,k}` |
| `theoremB_popoviciu` | A weight in `[a, b]` has variance `≤ (b-a)²/4` |
| `theoremB_unbiased` | `E Ẑ = Σ_k Z_k` |
| `theoremB_stratified` | `Var Ẑ ≤ Σ_k (b_k - a_k)²/(4n_k)` for independent bounded weights |
| `theoremB_proportional` | Width-proportional allocation gives `sd Ẑ ≤ Δ/(2√N)` |
| `theoremB_hoeffding` | `P(\|Ẑ - EẐ\| ≥ t) ≤ 2exp(-2t²/V)`, `V = Σ(b_k - a_k)²/n_k` |
| `work_ratio_h` | `C(h)` has the unique minimiser `h*`, where enclosure work : sampling work `= 2p : d_c` |
| `work_ratio_clamp` | `min(h*, R)` minimises `C` over `(0, R]` |
| `work_ratio_N` | The same law in the cell count |

### 2.5 `Spdmp.lean` (10 + 1)

| Theorem | Statement |
|---|---|
| `barrier_rate_is_energy_slope` | `n(-v)/(x + sv)` is the slope of `-n ln x` along the ray |
| `barrier_time_solves` | `t = (x/\|v\|)(1 - e^{-E/n})` lies before the pole, solves `Λ(t) = E`, and lands on `x e^{-E/n}` |
| `barrier_time_unique` | `Λ(t) = -n ln(1 + tv/x)`, and the event time is the only solution |
| `barrier_never_hits` | The coordinate stays strictly positive up to and including the event |
| `ising_face_flux_balance`, `ising_release_rate` | Inflow `s_i f_{S∪{i}}` equals release outflow `κ_i f_S` for the Ising mask weight, any graph |
| `ising_face_flux_balance_engine` (extra) | The same in the engine's convention, release at `s_i·κ_i` (F-2) |
| `ising_slab_partial` | `partial_deriv_lazy` is `∂_i` of the documented slab energy |
| `ising_ray_rate_affine` | `v_i ∂_i U(x + sv) = a + bs` with the `(a, b)` of `event_bound_and_horizon_lazy` |
| `lookahead_bound`, `lookahead_unit_speed` | A path with speed `≤ c` moves at most `cΔ` in a window of length `Δ` |

### 2.6 `SbiCalibration.lean` (17)

| Theorem | Statement |
|---|---|
| `conformal_sorted_rank` | `x ≤ sorted[k-1]` iff fewer than `k` scores lie strictly below `x` |
| `conformal_contains_iff` | `contains` holds iff fewer than `order_rank` calibration scores lie strictly below |
| `conformal_rank_bounds` | `1 ≤ order_rank ≤ n + 1` for `α ∈ (0,1)` |
| `conformal_count` | At least `k` of `n + 1` reals have rank below `k` |
| `conformal_coverage` | Exchangeable scores: `P(s_new ≤ threshold) ≥ 1 - α`, no continuity assumption |
| `cap_log_prob_block` | `log_prob_block` is the log of the defensive mixture density |
| `cap_weight_bounded`, `cap_weight_bounded_likelihood` | `f ≤ C·q_def` gives `w ≤ C/λ`; with `q_def` the prior, `w ≤ L_max/λ` |
| `cap_weight_unbiased`, `cap_evidence_unbiased` | `E_q[w] = Z`; the fresh-draw evidence estimator is unbiased |
| `cap_second_moment` | `E_q[w²] ≤ (C/λ)·Z` |
| `sqrt_alloc_simplify` | `(1+ρ₁)/(1-ρ₁) = 1 + 2(1+χ²)/(K-1)` |
| `sqrt_alloc_exact` | The cost `(C+K)·IAT` is minimised exactly at `K = 1 + √(2(1+χ²)(C+1))` |
| `sqrt_alloc_fresh` | The fresh-only cost `(C+K-1)·IAT` is minimised at `K = 1 + √(2(1+χ²)C)` |
| `sqrt_alloc_rust_suboptimal` | Under the full cost the Rust law is strictly worse than the optimum |
| `sqrt_alloc_rust_k` | `square_root_allocation_k` returns at least `2`, at least the fresh-cost optimum, and less than one above it |
| `sqrt_alloc_integer_step` | Going from `m` to `m + 1` fresh candidates does not help iff `ab ≤ m(m+1)` |

### 2.7 `Sanity.lean` (6 witnesses)

`wiener_valid`, `cholesky_witness` (a non-diagonal `2 × 2` factor), `outwardRounding` (a
rounding pair that moves both endpoints), `exchangeable_witness`, `capstone_hypotheses`,
`tv_hypotheses`. `exchangeable_witness` uses constant scores under a Dirac measure. It shows the
hypothesis is satisfiable; it is a degenerate example.

## 3. Axiom audit (verbatim `lake build` output of `Phase1Audit.lean`)

```text
info: CascadeVNext/Phase1Audit.lean:22:0: 'CascadeVNext.GirsanovWiener.normalLpdf_eq_log_gaussianPDF' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:23:0: 'CascadeVNext.GirsanovWiener.drift_quadratic_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:24:0: 'CascadeVNext.GirsanovWiener.cache_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:25:0: 'CascadeVNext.GirsanovWiener.girsanov_square_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:26:0: 'CascadeVNext.GirsanovWiener.girsanov_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:27:0: 'CascadeVNext.GirsanovWiener.girsanov_marginal_gaussian_form' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:28:0: 'CascadeVNext.GirsanovWiener.girsanov_restoration_density' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:29:0: 'CascadeVNext.GirsanovWiener.girsanov_restore_map' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:33:0: 'CascadeVNext.SchurHoisting.hoist_stats' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:34:0: 'CascadeVNext.SchurHoisting.hoisted_eq_per_row' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:35:0: 'CascadeVNext.SchurHoisting.per_row_eq_loglik' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:36:0: 'CascadeVNext.SchurHoisting.hoisted_eq_full_likelihood' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:37:0: 'CascadeVNext.SchurHoisting.gaussian_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:38:0: 'CascadeVNext.SchurHoisting.gaussian_conditional_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:39:0: 'CascadeVNext.SchurHoisting.gaussian_conditional_density' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:40:0: 'CascadeVNext.SchurHoisting.gaussian_conditional_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:41:0: 'CascadeVNext.SchurHoisting.woodbury_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:42:0: 'CascadeVNext.SchurHoisting.woodbury_quadform' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:43:0: 'CascadeVNext.SchurHoisting.woodbury_det' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:44:0: 'CascadeVNext.SchurHoisting.gp_f_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:45:0: 'CascadeVNext.SchurHoisting.hoisted_schur_eq_dense_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:49:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:50:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:51:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_support' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:52:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:53:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_log_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:54:0: 'CascadeVNext.OrdinalAndWalls.wall_chart_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:55:0: 'CascadeVNext.OrdinalAndWalls.prefix_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:56:0: 'CascadeVNext.OrdinalAndWalls.prefix_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:57:0: 'CascadeVNext.OrdinalAndWalls.prefix_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:58:0: 'CascadeVNext.OrdinalAndWalls.prefix_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:59:0: 'CascadeVNext.OrdinalAndWalls.prefix_backward_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:60:0: 'CascadeVNext.OrdinalAndWalls.prefix_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:61:0: 'CascadeVNext.OrdinalAndWalls.prefix_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:62:0: 'CascadeVNext.OrdinalAndWalls.interval_add_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:63:0: 'CascadeVNext.OrdinalAndWalls.interval_sub_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:64:0: 'CascadeVNext.OrdinalAndWalls.interval_neg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:65:0: 'CascadeVNext.OrdinalAndWalls.interval_mul_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:66:0: 'CascadeVNext.OrdinalAndWalls.interval_sq_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:67:0: 'CascadeVNext.OrdinalAndWalls.interval_exp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:71:0: 'CascadeVNext.CertifiedCore.cell_mass_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:72:0: 'CascadeVNext.CertifiedCore.tv_test_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:73:0: 'CascadeVNext.CertifiedCore.tv_all_events' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:74:0: 'CascadeVNext.CertifiedCore.tv_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:75:0: 'CascadeVNext.CertifiedCore.tv_restoration' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:76:0: 'CascadeVNext.CertifiedCore.tv_bound_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:77:0: 'CascadeVNext.CertifiedCore.theoremA_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:78:0: 'CascadeVNext.CertifiedCore.theoremA_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:79:0: 'CascadeVNext.CertifiedCore.theoremA_cell_local_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:80:0: 'CascadeVNext.CertifiedCore.theoremA_cell_local_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:81:0: 'CascadeVNext.CertifiedCore.theoremB_popoviciu' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:82:0: 'CascadeVNext.CertifiedCore.theoremB_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:83:0: 'CascadeVNext.CertifiedCore.theoremB_stratified' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:84:0: 'CascadeVNext.CertifiedCore.theoremB_proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:85:0: 'CascadeVNext.CertifiedCore.theoremB_hoeffding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:86:0: 'CascadeVNext.CertifiedCore.work_ratio_h' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:87:0: 'CascadeVNext.CertifiedCore.work_ratio_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:88:0: 'CascadeVNext.CertifiedCore.work_ratio_N' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:92:0: 'CascadeVNext.Spdmp.barrier_rate_is_energy_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:93:0: 'CascadeVNext.Spdmp.barrier_time_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:94:0: 'CascadeVNext.Spdmp.barrier_time_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:95:0: 'CascadeVNext.Spdmp.barrier_never_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:96:0: 'CascadeVNext.Spdmp.ising_face_flux_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:97:0: 'CascadeVNext.Spdmp.ising_release_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:98:0: 'CascadeVNext.Spdmp.ising_face_flux_balance_engine' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:99:0: 'CascadeVNext.Spdmp.ising_slab_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:100:0: 'CascadeVNext.Spdmp.ising_ray_rate_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:101:0: 'CascadeVNext.Spdmp.lookahead_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:102:0: 'CascadeVNext.Spdmp.lookahead_unit_speed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:106:0: 'CascadeVNext.SbiCalibration.conformal_sorted_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:107:0: 'CascadeVNext.SbiCalibration.conformal_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:108:0: 'CascadeVNext.SbiCalibration.conformal_rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:109:0: 'CascadeVNext.SbiCalibration.conformal_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:110:0: 'CascadeVNext.SbiCalibration.conformal_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:111:0: 'CascadeVNext.SbiCalibration.cap_log_prob_block' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:112:0: 'CascadeVNext.SbiCalibration.cap_weight_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:113:0: 'CascadeVNext.SbiCalibration.cap_weight_bounded_likelihood' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:114:0: 'CascadeVNext.SbiCalibration.cap_weight_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:115:0: 'CascadeVNext.SbiCalibration.cap_evidence_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:116:0: 'CascadeVNext.SbiCalibration.cap_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:117:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_simplify' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:118:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:119:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:120:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_rust_suboptimal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:121:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_rust_k' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:122:0: 'CascadeVNext.SbiCalibration.sqrt_alloc_integer_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:126:0: 'CascadeVNext.Sanity.wiener_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:127:0: 'CascadeVNext.Sanity.cholesky_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:128:0: 'CascadeVNext.Sanity.outwardRounding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:129:0: 'CascadeVNext.Sanity.exchangeable_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:130:0: 'CascadeVNext.Sanity.capstone_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase1Audit.lean:131:0: 'CascadeVNext.Sanity.tv_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18274 jobs).
```

## 4. Spec findings and edge cases

Each finding gives the Rust location at `numenomics@fec635d`. "Proved" means a Lean theorem
states the finding. "Observed" means the finding comes from reading the code and lies outside
the exact-`ℝ` model.

**F-1. The square-root allocation law minimises a cost the code does not pay** (proved;
`cap.rs:1514-1522`, design §4 row 3). With `ρ₁ = (1+χ²)/(K+χ²)` the integrated autocorrelation
factor is `1 + 2(1+χ²)/(K-1)`. `block_csir_step` evaluates the target on all `K` candidates,
the incumbent included (`cap.rs:1585-1597`), so one refresh costs `C + K`. The exact minimiser
of `(C+K)(1 + 2(1+χ²)/(K-1))` is `K* = 1 + √(2(1+χ²)(C+1))` (`sqrt_alloc_exact`). The Rust law
and the design doc use `1 + ⌈√(2(1+χ²)C)⌉`, which is optimal only if the incumbent is free
(`sqrt_alloc_fresh`) and is strictly worse otherwise (`sqrt_alloc_rust_suboptimal`). The loss
is small for large `C` and largest for `C` near zero, where the law returns `K = 2`.
Two fixes are possible: cache the incumbent's target value so the cost really is `C + K - 1`,
or change the law to `C + 1`.
A second point: the ceiling is not always the integer optimum. With `a` the fixed cost and
`b = 2(1+χ²)`, going from `m` to `m + 1` fresh candidates helps exactly when `ab > m(m+1)`
(`sqrt_alloc_integer_step`). For `ab = 1.2` the real optimum is `1.095` fresh candidates, the
ceiling gives `2`, and `1` is cheaper.

**F-2. Two conventions for the sticky release rate** (proved; `spdmp.rs:615-616`,
`spdmp.rs:1314-1325`). `sticky_rate_lazy` returns `κ_i = κ₀e^{h + J·nbrs}` and the engine
releases a frozen coordinate at rate `s_i·κ_i`. The frozen spec states the balance with
`stickyRate` as the release rate itself, which makes the face weight `(κ₀/s)^{|S|}`. The two
agree under `κ₀ ↦ s·κ₀`. `ising_face_flux_balance_engine` states the balance in the engine's
convention: release at `s_i·κ_i` balances the face weight `κ₀^{|S|}e^{h|S| + J·edges(S)}`,
which does not depend on the speed. The spec was left as frozen.
The balance holds for one speed `s` shared by the coordinates entering the face weight. With
per-coordinate speeds the weight is `∏_{i∈S} κ₀` in the engine's convention, so nothing
changes there.

**F-3. Theorem A has no Rust counterpart in Phase 1** (observed). The design (§2.5) promises
cell-local method selection `argmin_m σ_{m,k}√c_{m,k}`. `numenomics-cert-pdmp` has one
sampling method per cell and allocates by width (`cert_core.rs:604-627`), which is Theorem B's
allocation, not Theorem A's `n_k ∝ σ_k/√c_k`. Theorem A is proved as mathematics
(`theoremA_*`); there is no code for it to be checked against.

**F-4. CAP accepts `defensive_lambda = 0`, and the defensive component is not the prior**
(proved bound, observed gap; `cap.rs:1072`, `cap.rs:1207-1210`). `CapBlockProposal::new`
accepts `λ ∈ [0, 1)`, and `log_prob_block` returns the pure neural density when `λ ≤ 0`. The
bound `w ≤ C/λ` (`cap_weight_bounded`) needs `λ > 0`; at `λ = 0` the importance weight is
unbounded and the finite-variance guarantee is gone. The default is `0.05`
(`cap.rs:965`), so only an explicit `0` triggers this. Also, the defensive component is a
Student-t, so the bound is `C/λ` with `f ≤ C·q_def`. The form `L_max/λ`
(`cap_weight_bounded_likelihood`) holds only when the defensive component is the prior.

**F-5. A failed point evaluation counts as weight zero** (observed; `cert_core.rs:651-653`,
`cert_core.rs:366-382`). In `run_theorem_b_stratified`, a draw whose `eval_log_target_point`
returns `None` adds nothing to `cell_sum` but still counts in `n_k`. Theorem B assumes every
weight lies in `[a_k, b_k]`. A zero weight lies outside that range when `a_k > 0`, and the
estimator is then biased low. On a cell with a sound enclosure the residual is finite, so this
can happen only through floating-point overflow or a target that disagrees with its own
enclosure. The code should report it instead of absorbing it.

**F-6. `HALF_LN_2PI` differs between crates** (observed). `numenomics-ir/src/special.rs:10`
has `0.918_938_533_204_672_8`, the nearest double to `ln(2π)/2 = 0.91893853320467274178…`.
`cert_core.rs:24` and `enclosure.rs:25` have `0.918_938_533_204_672_7`, which parses to the
double one ULP below. The two crates disagree by one ULP on every Gaussian normaliser.

**F-7. The cell-mass enclosure is not outward rounded end to end** (observed;
`enclosure.rs:813-994`, `cert_core.rs:523-530`). `cell_mass_enclosure` and `tv_cells` are
proved over `ℝ`, and the interval primitives are proved sound under outward rounding. The
code between them takes shortcuts that the proofs do not cover:

* Rounded constants enter as exact point intervals: `Interval::point(HALF_LN_2PI)`
  (`enclosure.rs:702`, `:736`), `Interval::point(base_shift)` (`:926`), and
  `Interval::point(peak + half_ln_2pi_over_tau)` (`:945-948`), which uses only `ln_lower`
  and a round-to-nearest `peak`.
* The tilt `alpha = lj - qj * cj` (`:902`) is round-to-nearest and is then used as an exact
  slope; so are `mu = alpha / tau` and the standardised limits (`:714-717`).
* `m_lower` and `box_gap` are plain `f64` sums (`cert_core.rs:523-525`); the comment calls
  them exact.

Each effect is a few ULP. The reported `tv_bound` is therefore a rigorous bound only up to
that slack; the proof verifier already allows `1e-11` (`cert_core.rs:960`). A fully rigorous
certificate needs these values carried as intervals and the sums rounded outward.
Related assumption: `exp` soundness rests on the platform `exp` being accurate to
`TRANSCENDENTAL_ULPS = 8` (`interval.rs:23`), which `Rounding` takes as given.

**F-8. `optimal_work_ratio` reports the interior value even when `h*` is clamped** (proved
context; `cert_core.rs:141`, `:151-152`, `:170`). `work_ratio_h` proves the ratio `2p : d_c`
at the interior minimiser. When `raw > root_r` the code clamps to `root_r`, which
`work_ratio_clamp` proves is the right constrained choice, but the realised work ratio is then
not `2p/d_c`. The field still reports `2p/d_c`.

**F-9. The windowed engine does not use the lookahead bound literally** (observed;
`spdmp.rs:994-1041`). `lookahead_bound` is the classical Lubachevsky statement. The code
keeps causality by resolving a 2-hop independent set of local minima of the event times,
which is a different and stronger rule. Its correctness claim, bit-identity with the
sequential engine, is a statement about a scheduler and is not in Phase 1.

**F-10. Minor notes.**

* `order_rank == 0` (`calibration.rs:520`) is unreachable for `α ∈ (0, 1)`
  (`conformal_rank_bounds`).
* `conformal_coverage` needs no tie-breaking and no continuity; ties only raise coverage.
* `hoisted_schur_eq_dense_marginal` is an algebraic identity under `det Q > 0` and
  `det(Q + σ⁻²G) > 0`. It reads as a Gaussian density only when `Q` is positive definite;
  the identity also holds for some indefinite `Q` (for example `Q = -I₂`, `Φ = 2I₂`, `σ = 1`).
* Hoisting needs no hypothesis on `σ`. Under Lean's total division `hoisted_eq_full_likelihood`
  holds even at `σ = 0`; it means something only for `σ > 0`.
* `theoremB_hoeffding` with `V = 0` reads `≤ 2` in Lean (`x/0 = 0`) and is then trivial. The
  Rust code special-cases `hoeffding_variance_proxy ≤ 0` (`cert_core.rs:247`).
* `theoremB_proportional` is the idealised real allocation. The code gives every cell one
  draw, then floors and distributes remainders (`cert_core.rs:604-627`), and computes its bound
  from the actual counts, which is what `theoremB_stratified` covers.
* `cap_weight_unbiased` needs no integrability of `f`; if `f` is not integrable both Bochner
  integrals are zero.
* The wall-chart Jacobian in `walls.rs:235` is for the substituted coordinate `z(h)`, not for
  `ndt(h)`. Both are proved (`wall_chart_log_jacobian`, `wall_chart_deriv`).
* The stratified weights lie in `[mass_lo, mass_hi]` because `log_prop_mass` is built from
  interval midpoints plus the remainder's upper end (`enclosure.rs:978-980`). The proposal is
  therefore normalised only up to interval width, another rounding-level effect of the kind in
  F-7.

## 5. Reproduction

```bash
cd lean
lake exe cache get
lake build CascadeVNext        # 0 errors, 0 warnings; prints the audit of §3
```

The run recorded here used a Colab high-memory VM (8 cores), Lean `v4.36.0`, and the Mathlib
build cache. `lean/VNEXT_PHASE1_AUDIT.txt` is the saved audit output.

## 6. Size and effort

| File | Lines | Spec targets | Author |
|---|---:|---:|---|
| `Phase1Spec.lean` | 1168 | 85 statements | lead |
| `GirsanovWiener.lean` | 198 | 8 | lead |
| `SchurHoisting.lean` | 467 | 13 | delegate (Sol High) |
| `OrdinalAndWalls.lean` | 330 | 19 | lead |
| `CertTv.lean` | 190 | 6 | delegate (Opus Medium) |
| `CertAllocation.lean` | 470 | 12 | delegate (Sol High) |
| `CertifiedCore.lean` | 49 | 18 re-exported | lead |
| `Spdmp.lean` | 328 | 10 + 1 extra | lead |
| `SbiCalibration.lean` | 541 | 17 | delegate (Opus Medium) |
| `Sanity.lean` | 79 | 6 witnesses | lead |
| `Phase1Audit.lean` | 131 | 92 audited declarations | lead |

Total: 3951 lines of Lean, of which 2652 are proofs and witnesses. Writing and freezing the
spec was the longest single step. With the statements fixed, the seven proof files were
written in parallel. Five Colab VMs were used, one per proof agent, and all are stopped.

Hardest parts, in order: split-conformal coverage without a continuity assumption (a
permutation argument on events), the Hoeffding bound for the stratified estimator
(sub-Gaussian MGF of a sum over a sigma type), the multivariate Gaussian integral behind
`gaussian_marginal` (change of variables by the Cholesky factor in every dimension), and the
uniqueness half of the work-ratio law (strict monotonicity of a sum of two real powers).

## 7. Notes for Phase 2

* The branch `feat/cascade-vnext-lean` is committed and not pushed. Phase 2
  (`numenomics-vnext`: `TCE`, `StateGraph`, `CDO-Kinetic`, Block CSIR as a kernel) should add
  `Phase2Spec.lean` and new proof modules to the same library and leave `Phase1Spec.lean`
  frozen.
* F-1 touches Phase 2 directly, because Block CSIR is a `numenomics-vnext` kernel. Decide
  the cost model before the allocation law is reused there.
* Statements that Phase 1 leaves open and Phase 2 could take up: `π`-invariance of
  `block_csir_step`, exactness of the ordinal quadrature in `ordinal::forward`, and the
  bit-identity claim of the windowed SPDMP scheduler (F-9).

## 8. Rust Code Verification (`anneal` / `lean-miri` / `miri`)

A separate track checked the vNext Rust code itself with three tools, on Colab only. All
artifacts are in `rust-verify-vnext/`; the bake-off and verdict are in
`rust-verify-vnext/NOTES.md`. Sources: `numenomics@fec635d` plus the Phase 2
`numenomics-gpu/src/vnext_soa.rs`, and the committed `37f1f32`.

| Tool | What ran | Result |
|---|---|---|
| **Miri** (`rustc 1.102.0-nightly 0d885462f`) | A harness on the real crates (pool, SoA buffer, `DoubleFloat`, allocation laws, conformal rank) under Stacked Borrows, Tree Borrows, strict provenance, and up to 64 schedule seeds | **All pass** on both sources (13/13, 13/13, 13/13 and 15/15, 15/15; every seeded pool run). No UB, aliasing violation or data race in Numenomics code |
| | 6 seeded bugs in `ScratchSlotPool` | **6/6 caught.** Weakening either the `Acquire` or the `Release` on the bitmap to `Relaxed` is reported as a data race, so both orderings are needed and correct |
| | The five crates' own suites at `37f1f32` (96 tests, time-boxed) | 59 pass, 23 time out (prefix only), 9 fail, 5 report UB. The 9 are float-tolerance and bit-identity assertions under Miri's ULP noise (8 pass with deterministic floats). The 5 are one Stacked Borrows report inside `crossbeam-epoch 0.9.21` via `rayon`; Tree Borrows reports nothing |
| **anneal** (`0.2.0-alpha.16`) | 12 scalar kernels extracted verbatim | **3 proved** for all inputs on the captured MIR (no UB plus exact contract): the SoA flat index (in bounds, injective) and the two bitmap masks. 2 not proved (`/`, `%`: no automation), 3 not attempted (experimental profile), 4 refused (`f64`, closure, `Ord::min`). 4/4 mutants fail |
| **lean-miri** (`ce41ca1a`) | 11 probe programs, 2 UB controls | All agree with native and reference Miri, **bit for bit** (10 exit 0; one aborts on the D-1 overflow on all three paths); both UB controls are caught at the same site. **No UB-freedom theorem proved**: the safety VCs are generated but nothing discharges them |

Defects found in the Rust code (none is UB; all confirmed by execution; details and fixes in
`rust-verify-vnext/NOTES.md` §3):

* **D-1 / D-2.** `square_root_allocation_k` and its `37f1f32` rewrite `sqrt_alloc_integer_step`
  overflow for finite inputs with `2(1+χ²)·c_ratio ≥ 2^128`: the `as usize` cast saturates and
  the following `+ 1` overflows. Debug panics; release returns `K = 0` (old) or `K = 1` (new),
  below the documented minimum of 2. This is the function behind F-1.
* **D-3.** `optimal_csir_candidates` has the same pattern; release returns 2 for the largest
  cost ratios.
* **D-4.** `DoubleFloat` multiplication returns NaN for `|x| > 8.3e34` (the Veltkamp split
  overflows `f32`); `from_f64` of values beyond `f32` range gives NaN. The WGSL mirror has the
  same split.
* **D-5.** `SoaParticleBuffer::new(1<<31, 1<<30, 32)` panics with `capacity overflow` instead
  of returning `LaunchDimensionOverflow`.
* Notes: the bit-identity claims (cached Block CSIR, resumable Rhee–Glynn, and the scheduler
  claim of F-9) pass through `exp`/`ln`/`powi`, so they hold per platform and libm, not across
  platforms; `SoaParticleBuffer::get/set` check bounds only in debug builds.

Verdict: Miri earns a permanent place (CI job with Tree Borrows, seeds and the mutant canary).
anneal proves the strongest kind of statement but covers almost none of the vNext idioms today
(no floats, no pointers). lean-miri is a slower Miri with a Lean-defined semantics and no
usable proof route yet. The earlier verdict for proofs on safe integer code (Verus, Aeneas)
stands. A machine-checked UB-freedom proof of `ScratchSlotPool` is still open.

---

# Part II. Phase 2 (`numenomics-vnext`, `numenomics-gpu`, Phase-1 carry-overs)

## 9. Phase 2 result

**Result.** All 107 frozen target statements of `lean/CascadeVNext/Phase2Spec.lean` are
proved, with no `sorry`, no `admit`, no custom axiom, no `native_decide` and no `bv_decide`.
The audit covers 112 declarations: the 107 targets and the five witnesses of `Sanity2.lean`.
110 of them depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The other two
use a subset: `bc_count_lag_one` depends on `[propext, Quot.sound]` and `cdo_budget_prefix` on
`[propext]`. A clean rebuild of the whole library with `lake build CascadeVNext` (Phase 1,
Phase 2 and both audits) finishes with zero errors and zero warnings. `Phase2Spec.lean` is
byte-identical to its freeze commit `dc7b532`; no statement was weakened. The Phase 1 audit
output of the same build is identical to `lean/VNEXT_PHASE1_AUDIT.txt`.

The work found eight spec findings, F-11 to F-18 (§13). Four matter most:

* F-11: the completeness flags of TCE condition an unbiased estimator on an event that
  depends on the same random draws.
* F-12: `DoubleFloat::from_f64` truncates a 53-bit input, so the host double-float energy
  difference is less precise than plain `f64`.
* F-13: `df_add` is not error free and `df_lt` is exact only under a stated error bound.
* F-17: the windowed SPDMP scheduler is correct because of its ordered commit; the selected
  events do not commute. This closes F-9.

Source pin: `Numenomics/numenomics@25a7cae` (branch `feat/cascade-vnext`; crates
`numenomics-vnext`, `numenomics-gpu`, plus `block_csir_step` in `numenomics-sbi` and the
scheduler and Sticky BPS in `numenomics-cert-pdmp`).
Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`, unchanged.
Isolation: only `lean/CascadeVNext/`, `lean/CascadeVNext.lean`, `VNEXT_REPORT.md`,
`VNEXT_SPEC_MAPPING.md` and `lean/VNEXT_PHASE2_AUDIT.txt` changed. `lean/Cascade/*`,
`lean/Cascade.lean`, `rust-verify/*`, `SPEC_MAPPING.md`, `REPORT.md`, `lakefile.toml` and
`Phase1Spec.lean` are untouched.

## 10. Phase 2 method

The method is that of Phase 1 (§1): spec first, proofs against the frozen spec, an axiom
audit of every exported theorem. Three points differ.

1. **One spec file for both crates.** `Phase2Spec.lean` imports the frozen `Phase1Spec.lean`
   and holds 107 target statements as `def … : Prop` in `CascadeVNext.Spec2`. It compiled
   before any proof existed and is committed on its own (`dc7b532`). Each proof is
   `theorem X : Spec2.X` at the root of the `CascadeVNext` namespace.
2. **Measure-theoretic statements use `ℝ≥0∞`.** Weights, unnormalised densities and
   expectations are extended non-negative, so the SMC, CSIR, bridge and Metropolis theorems
   carry no integrability hypothesis and hold for every measurable input.
3. **Negative results are part of the spec.** Seven statements are counterexamples that say
   why a rule in the code is needed: `depth0_pilot_reuse_biased`,
   `completion_conditioning_biased`, `block_csir_state_dependent_k_breaks`,
   `from_f64_truncates`, `verlet_direction_dependent_not_reversible`,
   `sched_two_hop_read_noncommute` and `sticky_gaussian_release_unbalanced`.

Modelling limits. `f64` is exact `ℝ` everywhere except the double-float section, where the
format is radix 2 with precision `p` and unbounded exponent, and rounding is any
round-to-nearest. Random number streams are measures; the substream discipline of
`sampling::stream` is represented by independence hypotheses. Adaptive phases (the pilot SMC
pass, dual averaging in warmup) are not modelled; the theorems concern the frozen production
phase the code reports.

## 11. Phase 2 theorem inventory

All dimensions, particle counts, lane counts, lags, ladder lengths, graphs, precisions and
index types are universally quantified.

### 11.1 `TceEvidence.lean` (13)

| Theorem | Statement |
|---|---|
| `smc_frozen_feynman_kac` | **S1.** For a frozen ladder, `E[Ẑ_T · mean_i f(x_T^i)] = γ_T(f)` for every `N`, every waste-free chain length `P`, every test function |
| `smc_frozen_unbiased` | **S1.** `E[Ẑ_T] = γ_T(1)` |
| `smc_init_iid` | `N` i.i.d. draws from `q0` satisfy the initial-cloud hypothesis |
| `resample_move_of_marginals` | A waste-free layout with an unbiased ancestor scheme is a valid resample–move kernel |
| `systematic_expected_offspring` | `systematic_resample` is unbiased: the expected number of points in a weight interval of length `b - a` is `M(b - a)` |
| `tempered_flow` | Increments `w^{β_t - β_{t-1}}` compose to `q0 · w^{β_T}` |
| `smc_tempered_unbiased` | **S1, `evidence_complete`.** A pass stopped at `β_T` is unbiased for `∫ w^{β_T} dq0`, which is `Z` when `β_T = 1` |
| `island_mean_unbiased`, `island_log_mean` | The island mean is unbiased and `logsumexp(lz) - ln(len)` is its logarithm |
| `depth0_fresh_unbiased` | **S2 / S29.** The fresh production batch, sized from the remaining budget, is unbiased on every pilot event |
| `depth0_pilot_reuse_biased` | **S2.** Reporting the batch that made the depth decision is biased |
| `completion_conditioning_biased` | F-11. Conditioning on a data-dependent completion event can bias an unbiased estimator |
| `smc_valid_ladder_witness` | Anti-vacuity: a valid stage with a non-constant weight |

### 11.2 `CoupledLag.lean` (8)

| Theorem | Statement |
|---|---|
| `bc_count_exact` | **S3.** `bias_correction_weight` counts exactly the lag-`L` estimators that contain the time-`t` difference, for every `L ≥ 1` |
| `bc_count_lag_one` | For `L = 1` the count is `min(t - k, m - k + 1)` |
| `coupled_lag_telescope` | The `L`-lag telescoping identity |
| `coupled_single_sum_eq_time_average` | **S3.** The single weighted sum the code accumulates equals the time average of the `H_l`, pathwise, for arbitrary paths |
| `coupled_weights_telescope` | Applied to marginal means the weights telescope to late-time means |
| `coupled_weights_limit` | With convergent marginal means the weighted sum converges to the stationary mean |
| `coupled_unbiased_bounded_meeting` | **S3.** Unbiased for the stationary mean when the chains have met by a deterministic time |
| `tv_term_count` | `max(0, ⌈(τ - L - t)/L⌉)` is the number of lag steps before meeting |

### 11.3 `StateGraphMbar.lean` (8)

| Theorem | Statement |
|---|---|
| `mbar_weight_shift_invariant` | The weights are invariant under `f ↦ f + c` |
| `mbar_objective_shift_invariant` | So is the dual objective when `Σ N_j` is the pooled sample count |
| `mbar_objective_hasDerivAt` | The gradient is `N_k (1 - Σ_n W_nk)` |
| `mbar_selfconsistent_minimizes` | A self-consistent solution is a global minimiser of the dual objective |
| `mbar_minimizer_selfconsistent` | Every global minimiser is self-consistent |
| `mbar_fixed_point_form` | The estimating equation is `Z_k = Σ_n q_k(x_n) / Σ_j N_j q_j(x_n)/Z_j` |
| `mbar_unsampled_recovery` | The `counts[i] == 0` update solves that state's equation and changes no other weight |
| `mbar_selfconsistent_witness` | Anti-vacuity |

### 11.4 `StateGraphGls.lean` (9)

| Theorem | Statement |
|---|---|
| `gls_laplacian_eq_normal` | `lap · φ - rhs` is minus the weighted normal equation |
| `gls_residual_orthogonal` | The weighted residual is orthogonal to every potential difference supported on the free vertices |
| `gls_pythagoras` | `χ²(φ') = χ²(φ̂) + ‖B(φ' - φ̂)‖²_W` |
| `gls_normal_equations_optimal` | The normal equations give the constrained minimum, for every graph |
| `gls_minimizer_normal` | A constrained minimiser satisfies the normal equations |
| `gls_gauss_markov` | The GLS estimator is unbiased with covariance `(BᵀD⁻¹B)⁻¹`, and every linear unbiased estimator has a larger covariance in the Loewner order |
| `gls_zero_residual_iff` | `r = Δ - B φ̂ = 0` iff `Δ ∈ im B` with the same gauge values |
| `gls_conservative_zero_holonomy` | Conservative ratios sum to zero around every closed walk |
| `gls_triangle_witness` | A triangle with `χ² = 1/3` |

### 11.5 `IltTransport.lean` (15)

| Theorem | Statement |
|---|---|
| `ilt_scale_pos`, `ilt_scale_prior_dominated` | `s_k > 0`; a prior-dominated coordinate has `s_k = τ/τ̄` exactly |
| `ilt_x_affine`, `ilt_eps_x_inverse`, `ilt_joint_bijective` | `x = m(φ) + S(φ) B ε` is affine in `ε`, `eps_of` inverts it, and `(φ, ε) ↦ (φ, x)` is a bijection |
| `ilt_block_jacobian_det`, `ilt_log_det` | The joint Jacobian is block triangular; `ln|det| = Σ ln s_k + ln|det B|` |
| `ilt_pullback_integral` | Change of variables for every integrand |
| `ilt_dln_scale` | `scales_grad` returns `∂ ln s_k / ∂φ_j` |
| `ilt_anchor_valid_witness` | Anti-vacuity |
| `exp_wall_bijection`, `exp_wall_deriv`, `exp_wall_pullback` | `ndt = min_rt - exp(u)` is a bijection onto `(-∞, min_rt)` with log-Jacobian `u` |
| `wall_ilt_composite_bijective`, `wall_ilt_log_jacobian` | Wall chart ∘ ILT is a bijection onto the open box, with additive log-Jacobian |

### 11.6 `BlockCsir.lean` (4)

| Theorem | Statement |
|---|---|
| `block_csir_invariant` | **S14.** With a frozen candidate count the kernel leaves `w · Q` invariant, for every test function |
| `block_csir_state_dependent_k_breaks` | **S14.** A count that depends on the incumbent breaks invariance |
| `block_csir_fresh_evidence_unbiased` | **S19.** The evidence estimate over the fresh slots is unbiased |
| `block_csir_incumbent_bias` | **S19.** Including a stationary incumbent gives `(∫w² + n(∫w)²)/(n+1)` |

### 11.7 `CdoKinetic.lean` (11)

| Theorem | Statement |
|---|---|
| `cdo_sweep_invariant` | **S30.** One sweep of four invariant kernels is invariant |
| `cdo_production_invariant` | **S30.** Any frozen schedule of sweeps is invariant |
| `cdo_budget_prefix` | **S30.** The budgeted loop runs a prefix whose length depends on reserved costs only |
| `lifted_ordinal_acc_range`, `lifted_ordinal_skew_balance` | The lifted acceptance is a probability and satisfies skew detailed balance |
| `lifted_ordinal_global_balance` | Global balance of the lifted kernel for `π × Unif{-1, +1}` |
| `suwa_todo_row_sum`, `suwa_todo_col_sum` | Suwa–Todo flows have the right marginals for every ordering |
| `suwa_todo_global_balance` | `suwa_todo_row` is a stochastic row and the weights are stationary |
| `suwa_todo_rejection_free` | With the heaviest state first, no state except the heaviest can stay |
| `suwa_todo_perm_balance` | Balance in the caller's unsorted indices |

### 11.8 `PoeBridge.lean` (5)

| Theorem | Statement |
|---|---|
| `poe_log_alpha_ratio` | `log_alpha_ratio` is the log of `Π A_k^{ν_k} / (Σ α_k A_k)^S` |
| `poe_quadratic_completion` | `Σ_k w_k Q_k(θ)` is one quadratic form around `m = P_α⁻¹ b_α` plus `c_α` |
| `poe_c_alpha_nonneg` | `c_α ≥ 0` for positive semidefinite experts |
| `poe_bridge_unbiased` | The two-rung bridge weight has expectation `Z` for every rung-0 density and every normalised conditional |
| `poe_bridge_batch_unbiased` | The batch mean of `poe_bridge_is` is unbiased |

### 11.9 `DekkerDoubleFloat.lean` (14)

| Theorem | Statement |
|---|---|
| `rn_error_representable` | The rounding error of an addition is representable |
| `sterbenz` | `y/2 ≤ x ≤ 2y` makes `x - y` representable |
| `quick_two_sum_exact` | `QuickTwoSum` is error free when `|a| ≥ |b|` |
| `two_sum_exact` | `TwoSum` is error free for all inputs |
| `df_add_error_identity` | Under its two contracts `df_add` returns the exact sum plus two low-order rounding errors |
| `df_add_single_exact`, `df_sub_single_exact` | On single floats `df_add` is `two_sum` and both are exact, with no contract |
| `df_normalized_sign` | The lexicographic sign test is exact on a normalised pair |
| `df_lt_exact_sign` | `df_lt` reads the exact sign of the difference it computes |
| `df_lt_single_exact` | `df_lt` on single floats is the exact comparison |
| `df_lt_exact_of_small_error` | `df_lt` is the exact comparison when the two rounding errors are below the true difference |
| `from_f64_exact_iff`, `from_f64_truncates` | `from_f64` is exact iff the residual is representable; it is not for `1 + 2⁻²⁴ + 2⁻⁵²` |
| `exists_isRN` | A round-to-nearest function exists for every precision |

### 11.10 `VerletReversibility.lean` (7)

| Theorem | Statement |
|---|---|
| `verlet_rollout_eq_iterate` | The loop as coded is `L` kick–drift–kick steps |
| `verlet_step_reversible` | `R ∘ Φ ∘ R ∘ Φ = id` for one step and every position-only force |
| `verlet_rollout_reversible` | **S32.** The same for the whole rollout |
| `verlet_volume_preserving` | The rollout preserves phase volume for every measurable position-only force |
| `verlet_direction_dependent_not_reversible` | **S32.** A force that reads the momentum breaks reversibility |
| `mh_involution_invariant` | Metropolis–Hastings with a volume-preserving involution is exact |
| `verlet_mh_exact` | **S32.** The mixed-precision proposal with the exact energy ratio leaves every phase density invariant |

### 11.11 `SpdmpCarryover.lean` (13)

| Theorem | Statement |
|---|---|
| `sched_eval_stable` | A read on `A` is unchanged by a write on a disjoint `B` |
| `sched_round_eq_sequential` | **F-9.** One windowed round (snapshot evaluation, ordered commit) equals the sequential engine |
| `sched_greedy_two_hop_independent` | **F-9.** The greedy loop selects events with pairwise disjoint closed neighbourhoods |
| `sched_commute` | **F-9.** Events with disjoint read and write sets commute |
| `sched_two_hop_iff` | Disjoint closed neighbourhoods are graph distance at least three |
| `sched_two_hop_read_noncommute` | A commit that reads a 2-hop coordinate need not commute (F-17) |
| `sticky_flux_normalizer` | `∫ |v| φ(v) dv = sqrt(2/π)` |
| `sticky_release_density_eq_flux`, `sticky_release_density_normalized` | The release density is the normalised flux `|v| φ(v) / E|v|` |
| `sticky_release_survival`, `sticky_release_sampler` | `sign · sqrt(-2 ln u)` has the two-sided Rayleigh(1) law |
| `sticky_boundary_balance` | **S10.** Release flux equals hitting flux at every velocity and in total |
| `sticky_gaussian_release_unbalanced` | A plain `N(0, 1)` release velocity would not balance |

### 11.12 `Sanity2.lean` (5 witnesses)

`df_contract_witness` (the two `quick_two_sum` contracts hold for `1 + 1`, any precision, any
rounding), `coupled_meeting_witness`, `gauss_markov_hypotheses`, `poe_bridge_hypotheses`,
`greedy_selection_witness` (the greedy loop selects `{0, 3}` on the path `0 - 1 - 2 - 3`).
Five more witnesses are spec targets and are counted above.

## 12. Phase 2 axiom audit

`Phase2Audit.lean` prints the axioms of every Phase 2 theorem and witness. The verbatim
output of the final build follows; it is also saved as `lean/VNEXT_PHASE2_AUDIT.txt`. A grep
of the Phase 2 files for `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`,
`set_option`, `maxHeartbeats`, `unsafe`, `implemented_by` and `extern` finds only the words
"axiom" and "sorry" in the doc comment of `Phase2Audit.lean`. Every target is stated as
`theorem X : Spec2.X` (checked by script for all 107 names).

```text
info: CascadeVNext/Phase2Audit.lean:27:0: 'CascadeVNext.smc_frozen_feynman_kac' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:28:0: 'CascadeVNext.smc_frozen_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:29:0: 'CascadeVNext.smc_init_iid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:30:0: 'CascadeVNext.resample_move_of_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:31:0: 'CascadeVNext.systematic_expected_offspring' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:32:0: 'CascadeVNext.tempered_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:33:0: 'CascadeVNext.smc_tempered_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:34:0: 'CascadeVNext.island_mean_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:35:0: 'CascadeVNext.island_log_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:36:0: 'CascadeVNext.depth0_fresh_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:37:0: 'CascadeVNext.depth0_pilot_reuse_biased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:38:0: 'CascadeVNext.completion_conditioning_biased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:39:0: 'CascadeVNext.smc_valid_ladder_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:43:0: 'CascadeVNext.bc_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:44:0: 'CascadeVNext.bc_count_lag_one' depends on axioms: [propext, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:45:0: 'CascadeVNext.coupled_lag_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:46:0: 'CascadeVNext.coupled_single_sum_eq_time_average' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:47:0: 'CascadeVNext.coupled_weights_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:48:0: 'CascadeVNext.coupled_weights_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:49:0: 'CascadeVNext.coupled_unbiased_bounded_meeting' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:50:0: 'CascadeVNext.tv_term_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:54:0: 'CascadeVNext.mbar_weight_shift_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:55:0: 'CascadeVNext.mbar_objective_shift_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:56:0: 'CascadeVNext.mbar_objective_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:57:0: 'CascadeVNext.mbar_selfconsistent_minimizes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:58:0: 'CascadeVNext.mbar_minimizer_selfconsistent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:59:0: 'CascadeVNext.mbar_fixed_point_form' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:60:0: 'CascadeVNext.mbar_unsampled_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:61:0: 'CascadeVNext.mbar_selfconsistent_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:65:0: 'CascadeVNext.gls_laplacian_eq_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:66:0: 'CascadeVNext.gls_residual_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:67:0: 'CascadeVNext.gls_pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:68:0: 'CascadeVNext.gls_normal_equations_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:69:0: 'CascadeVNext.gls_minimizer_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:70:0: 'CascadeVNext.gls_gauss_markov' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:71:0: 'CascadeVNext.gls_zero_residual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:72:0: 'CascadeVNext.gls_conservative_zero_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:73:0: 'CascadeVNext.gls_triangle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:77:0: 'CascadeVNext.ilt_scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:78:0: 'CascadeVNext.ilt_scale_prior_dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:79:0: 'CascadeVNext.ilt_x_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:80:0: 'CascadeVNext.ilt_eps_x_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:81:0: 'CascadeVNext.ilt_joint_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:82:0: 'CascadeVNext.ilt_block_jacobian_det' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:83:0: 'CascadeVNext.ilt_log_det' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:84:0: 'CascadeVNext.ilt_pullback_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:85:0: 'CascadeVNext.ilt_dln_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:86:0: 'CascadeVNext.ilt_anchor_valid_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:87:0: 'CascadeVNext.exp_wall_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:88:0: 'CascadeVNext.exp_wall_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:89:0: 'CascadeVNext.exp_wall_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:90:0: 'CascadeVNext.wall_ilt_composite_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:91:0: 'CascadeVNext.wall_ilt_log_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:95:0: 'CascadeVNext.block_csir_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:96:0: 'CascadeVNext.block_csir_fresh_evidence_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:97:0: 'CascadeVNext.block_csir_incumbent_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:98:0: 'CascadeVNext.block_csir_state_dependent_k_breaks' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:102:0: 'CascadeVNext.cdo_sweep_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:103:0: 'CascadeVNext.cdo_production_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:104:0: 'CascadeVNext.cdo_budget_prefix' depends on axioms: [propext]
info: CascadeVNext/Phase2Audit.lean:105:0: 'CascadeVNext.lifted_ordinal_acc_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:106:0: 'CascadeVNext.lifted_ordinal_skew_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:107:0: 'CascadeVNext.lifted_ordinal_global_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:108:0: 'CascadeVNext.suwa_todo_row_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:109:0: 'CascadeVNext.suwa_todo_col_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:110:0: 'CascadeVNext.suwa_todo_global_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:111:0: 'CascadeVNext.suwa_todo_rejection_free' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:112:0: 'CascadeVNext.suwa_todo_perm_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:116:0: 'CascadeVNext.poe_log_alpha_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:117:0: 'CascadeVNext.poe_quadratic_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:118:0: 'CascadeVNext.poe_c_alpha_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:119:0: 'CascadeVNext.poe_bridge_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:120:0: 'CascadeVNext.poe_bridge_batch_unbiased' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:124:0: 'CascadeVNext.rn_error_representable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:125:0: 'CascadeVNext.sterbenz' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:126:0: 'CascadeVNext.quick_two_sum_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:127:0: 'CascadeVNext.two_sum_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:128:0: 'CascadeVNext.df_add_error_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:129:0: 'CascadeVNext.df_add_single_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:130:0: 'CascadeVNext.df_sub_single_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:131:0: 'CascadeVNext.df_normalized_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:132:0: 'CascadeVNext.df_lt_exact_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:133:0: 'CascadeVNext.df_lt_single_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:134:0: 'CascadeVNext.df_lt_exact_of_small_error' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:135:0: 'CascadeVNext.from_f64_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:136:0: 'CascadeVNext.from_f64_truncates' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:137:0: 'CascadeVNext.exists_isRN' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:141:0: 'CascadeVNext.verlet_rollout_eq_iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:142:0: 'CascadeVNext.verlet_step_reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:143:0: 'CascadeVNext.verlet_rollout_reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:144:0: 'CascadeVNext.verlet_volume_preserving' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:145:0: 'CascadeVNext.verlet_direction_dependent_not_reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:146:0: 'CascadeVNext.mh_involution_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:147:0: 'CascadeVNext.verlet_mh_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:151:0: 'CascadeVNext.sched_eval_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:152:0: 'CascadeVNext.sched_round_eq_sequential' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:153:0: 'CascadeVNext.sched_greedy_two_hop_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:154:0: 'CascadeVNext.sched_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:155:0: 'CascadeVNext.sched_two_hop_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:156:0: 'CascadeVNext.sched_two_hop_read_noncommute' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:157:0: 'CascadeVNext.sticky_flux_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:158:0: 'CascadeVNext.sticky_release_density_eq_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:159:0: 'CascadeVNext.sticky_release_density_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:160:0: 'CascadeVNext.sticky_release_survival' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:161:0: 'CascadeVNext.sticky_release_sampler' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:162:0: 'CascadeVNext.sticky_boundary_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:163:0: 'CascadeVNext.sticky_gaussian_release_unbalanced' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:167:0: 'CascadeVNext.Sanity2.df_contract_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:168:0: 'CascadeVNext.Sanity2.coupled_meeting_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:169:0: 'CascadeVNext.Sanity2.gauss_markov_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:170:0: 'CascadeVNext.Sanity2.poe_bridge_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CascadeVNext/Phase2Audit.lean:171:0: 'CascadeVNext.Sanity2.greedy_selection_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18302 jobs).
```

## 13. Phase 2 spec findings

Numbering continues from §4. "Proved" means a Lean theorem states the fact. "Observed" means
it was found while reading the Rust for the mapping and is not formalised.

**F-11. `evidence_complete` and `complete()` condition an unbiased estimator on a
data-dependent event** (proved context; `tce.rs:441-455`, `tce.rs:476-483`, `smc.rs:260`,
`coupled.rs:143`, `coupled.rs:318-322`, `coupled.rs:349-351`).
`smc_tempered_unbiased` shows what a frozen pass estimates: `∫ w^{β_T} dq0` for whatever
`β_T` it stops at. The flag `evidence_complete` reports the estimate as `Z` only when every
island reached `β = 1`. That is sound as a label. It is not the same as unbiasedness of the
reported number, because the event "reached `β = 1`" depends on the same randomness:

* a frozen pass stops when `n_values + n_grads >= max_evals` (`smc.rs:260`), and `n_grads`
  counts the distinct ancestors and the leapfrog steps actually taken, both data dependent;
* the second island's `max_evals` is the budget left by the first (`tce.rs:476-479`);
* the Depth-0 branch reports only when some weight is finite (`tce.rs:441-443`), so the
  reported estimate is `Ẑ` given `Ẑ > 0`, larger than `Z` by the factor `1/(1 - p₀ⁿ)`;
* `summarize` averages over the pairs that met before `max_iters` and `complete()` is
  `n_censored == 0` (`coupled.rs:349-351`, `coupled.rs:143`).

`completion_conditioning_biased` is the two-point counterexample, and
`coupled_unbiased_bounded_meeting` needs a deterministic bound on the meeting time. When the
budget is generous all four events have probability near one and the bias is negligible, but
it is not zero and it grows exactly when the budget binds. Recommendation: make completion
state independent the way `S30` already does for CDO production sweeps
(`cdo_budget_prefix`): reserve the worst-case cost of a full frozen pass before starting it,
and decide up front whether it runs. For the coupled estimator, report the censored fraction
as a bias bound rather than dropping the censored pairs silently.

**F-12. `DoubleFloat::from_f64` truncates** (proved; `vnext_soa.rs:680-694`).
`from_f64_exact_iff`: the pair `(fl(x), fl(x - fl(x)))` equals `x` iff `x - fl(x)` is
representable. For an `f64` input that fails as soon as `x` has more than 48 significant
bits: `from_f64_truncates` proves it for `1 + 2⁻²⁴ + 2⁻⁵²` under every round-to-nearest. The
host HMC builds its energies as `from_f64(-lp) + from_f64(kin)` and takes
`(h0 - h1).to_f64()`. That difference is therefore less precise than the plain `f64`
subtraction `h0 - h1` it replaces. The double-float type pays off on the GPU, where `f64` is
missing. Recommendation: on the host, form the energy difference in `f64`.

**F-13. `df_add` is not error free, and its two `quick_two_sum` contracts are unchecked**
(proved; `vnext_soa.rs:755-765`, WGSL `df_add` `:977`, `df_lt` `:995`).
`two_sum_exact` and `quick_two_sum_exact` are the error-free building blocks. The second one
needs `|a| ≥ |b|`, and `df_add` calls it twice without checking. `df_add_error_identity`
states exactly what follows: when both contracts hold, the result is the true sum plus the
two rounding errors of `sum.lo ⊕ tail.hi` and `mid.lo ⊕ tail.lo`. So `df_add` is a
double-float addition with a relative error of a few `2⁻⁴⁸`, not an exact one, and `df_lt`
is exact only when that error is smaller than the difference being tested
(`df_lt_exact_of_small_error`). What is unconditionally exact is the single-float case
(`df_add_single_exact`, `df_lt_single_exact`). The WGSL comment that `df_lt` is an exact
comparison should carry this qualification. The contracts are hypotheses (`Dekker.DfContract`), and holding them is not
enough for an exact comparison. A hand computation for `p = 24` (not formalised): the
unnormalised pair `a = (1, -1)` and `b = (2⁻²⁶, 0)` satisfy both contracts, `df_sub` returns
`(0, 0)`, and `df_lt(a, b)` is false although `val a = 0 < val b`. Whether normalised inputs
always satisfy the contracts is open.

**F-14. The Suwa–Todo balance check can only catch rounding** (proved; `cdo.rs:100-107`).
`suwa_todo_row_sum` and `suwa_todo_col_sum` hold for every ordering of non-negative weights,
with no hypothesis that the heaviest weight is first. In exact arithmetic the numerical
check before the Gibbs fallback therefore never fails. In `f64` it compares against
`1e-9 · total`, so it fires only on catastrophic cancellation. The max-first order matters
for one thing only, rejection-freeness (`suwa_todo_rejection_free`). The fallback is
harmless, since Gibbs is also invariant, but the doc line "global balance verified
numerically" understates what is true: balance is a theorem.

**F-15. The CDO sweep is not palindromic** (observed; `cdo.rs:3-4`, `cdo.rs:408-411`).
The module doc calls `K_x^{1/2} ∘ K_ord ∘ K_cat ∘ K_x^{1/2}` a palindromic composition. It is
not one: the middle is `K_ord` then `K_cat`, and the two half steps integrate for `jit` and
`1 - jit`. A palindrome would make the sweep reversible; this sweep is only invariant, which
is what `cdo_sweep_invariant` proves and all the sampler needs. Nothing in the code relies on
reversibility. The doc should say "invariant composition".

**F-16. Three places where the task statement and the code differ** (observed).

* The wall chart `ndt = min_rt - exp(u)` does not occur in the Rust at `25a7cae`. The code
  uses `ndt = min_rt · sigmoid(h)` (`planner/walls.rs`), which maps onto `(0, min_rt)`. The
  exponential chart maps onto `(-∞, min_rt)` and would admit negative non-decision times.
  Both are proved: `exp_wall_*` as stated, and `wall_ilt_*` for the chart in the code.
* `tce/poe_bridge.rs` does not exist; the bridge is `tce/poe.rs`.
* `bias_correction_weight` takes `(t, k, m, lag)`, not `(k, m, L, t)`.

**F-17. Windowed SPDMP: safety rests on the ordered commit, not on commutativity** (proved;
`spdmp.rs:972-1215`). This closes F-9. The greedy loop selects events with pairwise disjoint
closed neighbourhoods (`sched_greedy_two_hop_independent`, `sched_two_hop_iff`). An
evaluation reads its closed neighbourhood only, so evaluating all selected events on the
pre-round snapshot gives what the sequential engine would compute
(`sched_round_eq_sequential`). Commits are a different matter. A commit reschedules its
neighbours, and rescheduling a neighbour reads that neighbour's neighbours, two hops out.
`sched_commute` needs disjoint read sets, which 2-hop independence does not give, and
`sched_two_hop_read_noncommute` is a counterexample on the path `0 - 1 - 2 - 3`. The engine is
still correct, because it commits in event-time order and rolls back when an outcome is no
longer the heap top. The claim to make is "snapshot evaluation equals sequential evaluation",
not "the selected events commute". A parallel commit would need 3-hop independence.

**F-18. Minor notes.**

* `Anchor::x_of` multiplies by the lower triangle of `chol_cov` only (`linalg::mul_lower`).
  The spec uses the full matrix. They agree when the stored factor is lower triangular, which
  the constructor produces and nothing re-checks.
* `scales_grad` has no guard for `h_diag[k] ≤ 0` (`ilt_csir.rs:309`): with `h > 0` the scale
  is the square root of a non-positive number. `ilt_scale_pos` assumes `h_diag > 0`.
* `ilt_dln_scale` needs every `b_kj ≥ 0`. The Rust documents this and does not validate it.
  With mixed signs `h_k(φ)` can cross zero, where the code switches to `s = 1` and the scale
  is discontinuous.
* MBAR recovery of an unsampled state runs `g[i] -= s.ln()` with no `s > 0` guard after
  convergence (`state_graph.rs:177-181`); the in-loop version has the guard.
  `mbar_unsampled_recovery` assumes `s > 0`. With `s = 0` the state gets `Z = 0`, and if it is
  state 0 the gauge shift turns every `g` into NaN.
* `poe_bridge_unbiased` takes `∫ pc(α | θ) dα = 1` as a hypothesis. That the Dirichlet-ratio
  conditional of `poe.rs` satisfies it is the Feynman parametrisation identity and is not
  proved here.
* `poe_c_alpha_nonneg`: the `.max(0.0)` clamp on `c_alpha` (`poe.rs:105`) is inactive in exact
  arithmetic and absorbs rounding only.
* `hmc_transition` rejects a trajectory when the energy error against the start exceeds
  `MAX_ENERGY_ERROR = 1000` at any intermediate step (`hmc.rs:298`). The test is relative to
  the start energy, so it is not symmetric under time reversal: a trajectory whose energy
  peaks more than 1000 above one endpoint and less than 1000 above the other is rejected in
  one direction only. Exact detailed balance fails for such trajectories. They need an
  energy excursion above 1000, so the effect is confined to divergent trajectories. The early
  exit is not modelled in Lean.
* `gls_pythagoras` and `gls_minimizer_normal` need no sign condition on the variances;
  optimality (`gls_normal_equations_optimal`) needs `var > 0`. `gls_gauss_markov` assumes the
  reduced normal matrix is invertible, while `solve` falls back to a pseudo-inverse.
* `StateGraph::solve` uses the first anchor of a component as the gauge and ignores a second
  one (documented). The theorems take the gauge set as given.
* `bias_correction_weight` maps `lag = 0` to `1`. The theorems cover `L ≥ 1`.
* `tv_upper_bound`: only the per-chain term is formalised, not the mean over chains.
* `systematic_expected_offspring` uses a continuous uniform offset. The Rust draws the offset
  from a 53-bit grid (`numenomics-core/src/rng.rs:185`), so an interval narrower than `2⁻⁵³`
  can get an expected count that differs from `M(b - a)`. The effect is below `f64`
  resolution of the weights.
* The SMC and CDO theorems take invariance of each mutation kernel as a hypothesis (HMC
  moves, `ordinal_step`, `categorical_step`). For the lifted ordinal move and Suwa–Todo the
  balance identities are proved; the kernel-level statement is not.
* The doc comment of `Spec2.smc_tempered_unbiased` says "if and only if it reached `β = 1`".
  The proposition is the one-way statement, which is the correct one: with `w ≡ 1` every
  temperature has the same normaliser. The frozen file was not edited.
* `run_cdo_kinetic_budgeted` checks the budget only when `chain_cap` is `Some`, and adds with
  `u64::saturating_add`. The `ℕ` model of `cdo_budget_prefix` agrees except at saturation.
* `ordinal_step` always accepts from a state with `π(z) = 0`. The target gives such a state
  zero weight.
* The half-step integration time `jit` is random but state independent, so a production run
  is a mixture of the frozen schedules `cdo_production_invariant` covers.

## 14. Phase 2 reproduction

```bash
cd lean
lake exe cache get
lake build CascadeVNext        # 0 errors, 0 warnings; prints the audits of §3 and §12
```

`lean/VNEXT_PHASE2_AUDIT.txt` is the saved Phase 2 audit output. No Lean build ran on the
development machine; all builds ran on Colab VMs, and all of them are stopped.

## 15. Phase 2 size and effort

| File | Lines | Spec targets | Author |
|---|---:|---:|---|
| `Phase2Spec.lean` | 1301 | 107 statements | lead |
| `TceEvidence.lean` | 463 | 13 | delegate (Sol High) |
| `CoupledLag.lean` | 279 | 8 | delegate (Opus Medium) |
| `StateGraphMbar.lean` | 248 | 8 | delegate (Opus Medium) |
| `StateGraphGls.lean` | 240 | 9 | delegate (Sol High), compiled and fixed by lead |
| `IltTransport.lean` | 317 | 15 | delegate (Opus Medium) |
| `BlockCsir.lean` | 245 | 4 | lead |
| `CdoKinetic.lean` | 292 | 11 | delegate (Opus Medium) |
| `PoeBridge.lean` | 142 | 5 | delegate (Opus Medium) |
| `DekkerDoubleFloat.lean` | 637 | 14 | delegate (Sol High), compiled and fixed by lead |
| `VerletReversibility.lean` | 246 | 7 | lead |
| `SpdmpCarryover.lean` | 274 | 13 | delegate (Opus Medium), compiled and fixed by lead |
| `Sanity2.lean` | 118 | 5 witnesses | lead |
| `Phase2Audit.lean` | 171 | 112 audited declarations | lead |

Total: 4973 lines of Lean, of which 3501 are proofs and witnesses. The spec was written,
checked on paper and frozen first. The eleven proof files were then written in parallel, three
by the lead and eight by delegates.

Colab had an outage during the run: for about half an hour every request for a new VM
returned HTTP 503, and the lead VM was reclaimed. Three delegates could not get a VM and
returned drafts that had never been compiled (`StateGraphGls`, `DekkerDoubleFloat`,
`SpdmpCarryover`). The lead compiled them once capacity returned. They needed 13 small fixes
in total: a name clash with Mathlib's `residual`, an ambiguous `zpow_neg_one`, rewrites that
did not see through the `pow2` abbreviation, one deprecated lemma name and three unused simp
arguments. No proof idea had to change. The final build compiled every module, including the
five that delegates had verified on their own VMs. All VMs are stopped.

Hardest parts, in order: `two_sum_exact` for every round-to-nearest with no assumption on tie
breaking (grid lemma, Sterbenz, and a case split on which operand is larger), the SMC
Feynman–Kac identity for a waste-free resample–move kernel in `ℝ≥0∞`, `block_csir_invariant`
by slot symmetry of the product measure, and `gls_gauss_markov` in the Loewner order.

## 16. Notes for Phase 3

* The branch `feat/cascade-vnext-lean` is committed and not pushed.
* Hypotheses that Phase 2 takes as given and a later phase could discharge: the Dirichlet
  normalisation `∫ pc(α | θ) dα = 1` of the PoE conditional; invariance of the HMC half
  steps, `ordinal_step` and `categorical_step` as kernels (Phase 2 proves the flow balance
  identities and the composition); unbiasedness of the coupled estimator for a random meeting
  time with the integrability condition of Jacob, O'Leary and Atchadé; and whether normalised
  double-float inputs always satisfy `DfContract`.
* F-11 and F-12 are code changes, not proof obligations. If the budget rule of F-11 is
  adopted, `cdo_budget_prefix` is the statement to reuse for SMC.
