# Cascade vNext Phase 1 formal verification: report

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
