# Cascade vNext specification map for Phases 1–3

The phase comparisons use `numenomics` v0.5.1 (`3b115b7`) and the earlier
revisions cited in each section. The [SOTA plan](#sota-plan-after-46702a0)
tracks the working changes against `46702a0`.

- [Phase 1](#phase-1) covers §§1–6 at `fec635d`. See [findings F-1 through F-10](VNEXT_REPORT.md#4-spec-findings-and-edge-cases).
- [Phase 2](#part-ii-phase-2-phase2speclean) covers §§7–14 at `25a7cae`. See [findings F-11 through F-18](VNEXT_REPORT.md#13-phase-2-spec-findings).
- [Phase 3](#phase-3) starts at §15 with `e21a163` and tracks subsequent changes. See [open obligations](VNEXT_REPORT.md#16-notes-for-phase-3).
- [Epistemic PFN](#epistemic-pfn) maps 26 Phase 3 theorems and eight captured MIR functions to the predictive model.

# Phase 1

Source pin: `Numenomics/numenomics@fec635d` (branch `feat/cascade-vnext`, Phase 1 crates).
Line numbers refer to that commit. Abbreviations:

| Tag | File |
|---|---|
| `W.rs` | `crates/numenomics-ir/src/wiener.rs` |
| `G.rs` | `crates/numenomics-ir/src/graph.rs` |
| `PG.rs` | `crates/numenomics-ir/src/planner/gaussian.rs` |
| `PW.rs` | `crates/numenomics-ir/src/planner/walls.rs` |
| `PO.rs` | `crates/numenomics-ir/src/planner/ordinal.rs` |
| `I.rs` | `crates/numenomics-ir/src/interval.rs` |
| `E.rs` | `crates/numenomics-cert-pdmp/src/enclosure.rs` |
| `CC.rs` | `crates/numenomics-cert-pdmp/src/cert_core.rs` |
| `S.rs` | `crates/numenomics-cert-pdmp/src/spdmp.rs` |
| `CAL.rs` | `crates/numenomics-sbi/src/calibration.rs` |
| `CAP.rs` | `crates/numenomics-sbi/src/cap.rs` |
| `NN.rs` | `crates/numenomics-sbi/src/nn.rs` |
| `D` | `docs/CASCADE_VNEXT_DESIGN.md` |

Finding numbers (`F-n`) refer to `VNEXT_REPORT.md` §4.

## Modelling conventions

* `f64` is exact `ℝ`. `NaN`, overflow and round-to-nearest error are out of scope. Rounding
  enters only through the abstract pair `Rounding` (`dn x ≤ x ≤ up x`) of the interval
  section, which models `next_down`/`next_up` applied to a round-to-nearest result.
* A Rust loop that accumulates into a zero-initialised cell is a finite sum (`∑`). The one
  fold whose order matters to the statement, `WienerSeriesCache::new`, is a `List.foldl`.
* A flat `Vec<f64>` of length `d` is `Fin d → ℝ`; a flat row-major `d × d` buffer is
  `Matrix (Fin d) (Fin d) ℝ`. Lebesgue measure is `volume`.
* Dimensions, trial counts, cell counts, sample counts, graphs and index sets are arbitrary
  (`∀ n p d`, `∀ {K : Type} [Fintype K]`, `∀ G : SimpleGraph V`). Nothing is checked at a
  fixed size.
* An opaque numerical routine is an opaque function: the Navarro–Fuss series
  `Real::wiener_log_g` is `logG : ℝ → ℝ → ℝ`, and the theorems hold for every `logG`.
* Probability spaces are `∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)`.

## Shared scalars

| Lean | Rust / doc | Check |
|---|---|---|
| `halfLn2Pi = log(2π)/2` | `special.rs:10` `HALF_LN_2PI`; `CC.rs:24`, `E.rs:25` | The two crates use literals one ULP apart (F-6) |
| `normalLpdf x mu sigma = -0.5((x-mu)/sigma)² - ln sigma - halfLn2Pi` | `W.rs:572`, `W.rs:574` (`eval_wiener_log_drift_cached`); expanded in `W.rs:538-548` and `PG.rs:382-385` | Spelled term for term as the Rust code |

## 1. Girsanov drift collapse (`W.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Wiener.Boundary` | `W.rs:35` `Boundary` | Two constructors |
| `Wiener.Trial` | `W.rs:416` `WienerTrial` | `rt`, `boundary` |
| `Wiener.Cache` | `W.rs:426` `WienerSeriesCache` | `log_c`, `b`, `t_sum`; the `series_evaluations` counter is dropped |
| `Cache.logLik c v = logC + v·b - 0.5·v·v·tSum` | `W.rs:462` `log_lik` | Same expression |
| `upperLpdfDecisionTime` | `W.rs:282` `upper_lpdf_decision_time` | `-2 ln a + v a (1-w) - v²(0.5 t) + ln g(t/a², 1-w)` |
| `lpdfBoundary` | `W.rs:320` `wiener_lpdf_boundary` | Lower boundary = upper with `(1-w, -v)`; support guards out of scope |
| `driftQuadratic` | `W.rs:295` `drift_quadratic` | `(alpha, beta, gamma)` per boundary |
| `Cache.new` | `W.rs:440` `WienerSeriesCache::new` | One left fold over the trials at `t = rt - ndt` |
| `GaussianLink`, `DriftPrior`, `DriftCollapse` | `W.rs:469`, `W.rs:482`, `W.rs:491` | Numeric fields only |
| `collapse` | `W.rs:527-557` `collapse_wiener_drift_person` | Statement by statement: `q0`, `h0`, `k00`, the optional link update, `log_marginal` (`W.rs:550`) |
| `DriftCollapse.restore D z = h/q + z/√q` | `W.rs:517` `restore` | Same |
| `linkLog`, `jointLog` | `W.rs:522-525` (doc of `collapse_wiener_drift_person`) | `∏_j f(rt_j \| a, ndt, w, alpha1 + u1) · N(u1 \| 0, tau1²) · [N(y \| m + beta1 u1, sigma)]`, with the product replaced by `Cache.logLik` |
| `Valid` | `W.rs:527` preconditions | `tSum ≥ 0`, `tau1 > 0`, `sigma > 0`; witness `Sanity.wiener_valid` |

Design formula: D §3 "exact Girsanov Wiener drift collapse" (Include row).

## 2. Constant-basis hoisting and Gaussian elimination (`G.rs`, `PG.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Schur.Hoisted` | `G.rs:142` `HoistedStats` | `gram`, `aty`, `at1`, `yty`, `sum_y` |
| `Schur.hoist` | `G.rs:197-229` `LinearGaussianSpec::hoist` | Upper triangle accumulated (`G.rs:211`), then mirrored (`G.rs:217`) |
| `Schur.Quadratic`, `Quadratic.eval` | `PG.rs` `Quadratic { p, b, c }` | The form `c + bᵀw - wᵀPw/2` |
| `Schur.Noise`, `Noise.alpha`, `Noise.gamma` | `PG.rs:381-390` | `SharedSigma → (-ln s - H, s⁻²)`; `PerRowLogVariance → (-lv/2 - H, e^{-lv})` |
| `Schur.theta` | `PG.rs:302-306`, `PG.rs:369-378` | `cols[j] = Some(k)` reads `w_k`; otherwise the tape value `x_j` |
| `Schur.rowR0` | `PG.rs:363-377` | `r0 = y_r - offset - Σ_{W-free j} a_rj x_j` |
| `Schur.perRow` | `PG.rs:361-393` with `add_scalar` (`PG.rs:171`) | One `add_scalar(q, d, coefs, r0, alpha, 0, gamma)` per row, coefficients `-a_rj` |
| `Schur.hoisted` | `PG.rs:308-359` | `tau`, `g_j = (Aᵀy)_j - o(Aᵀ1)_j`, `rest`, `b`, `P`, `c`, in the Rust order. The `gm != 0.0` skips add zero |
| `Schur.IsCholesky L P` | `PG.rs:408` `T::cholesky` succeeded | Lower triangular, positive diagonal, `P = L Lᵀ`; witness `Sanity.cholesky_witness` |
| `Schur.marginalLogDensity c y L` | `PG.rs:399-418` `marginal_log_density` | `c + ½Σy_i² + d·H - ½·chol_log_det`, `chol_log_det = 2Σ ln L_ii` |
| `Schur.condLogDensity L mu w` | `PG.rs:425` `conditional` | Density of `N(mean, (L Lᵀ)⁻¹)` |

Design formula: D §2.4 (analytic elimination, preserved plate factorisation), D §3 Include row
(constant-basis hoisting, Stage-0 exact elimination).

## 3. Wall charts, ordered cutpoints, intervals (`PW.rs`, `PO.rs`, `I.rs`, `E.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Walls.ndt m h = m·sigmoid h` | `PW.rs:8` (module doc), `PW.rs:258` | `m = min_rt` |
| `Walls.zOf m c0 c1 h` | `PW.rs:215` `subst` | `(ln m + ln sigmoid(h) - c0) / c1` |
| `Walls.logJac c1 h` | `PW.rs:235` `jac` | `log_sigmoid(-h) - ln(c1²)·0.5`; the module doc (`PW.rs:9`) writes the same quantity as `ln sigmoid(-h) - ln\|c1\|` |
| `Ordinal.prefixH w lo` | `PO.rs:9` recursion; `PO.rs:177` `forward` | `H_0 = 1`, `H_{j+1}(t) = ∫_lo^t w_j H_j`. Lean indexes weights from 0. The Rust quadrature of the recursion is not modelled |
| `prefix_backward_normalized`, `prefix_telescoping` | `PO.rs:13-14`, `PO.rs:292` `sample_conditional` | Backward draws `s_j ~ w_j H_{j-1}` on `(lo, s_{j+1})` |
| `Interval`, `Interval.Contains` | `I.rs:66` `Interval`, `I.rs:140` `contains` | |
| `Rounding` | `I.rs:31-46` `down`/`up`; `E.rs:30`, `E.rs:38` | `dn x ≤ x ≤ up x`; witness `Sanity.outwardRounding` |
| `Interval.add`, `sub`, `neg` | `I.rs:276`, `I.rs:283`, `I.rs:326`; `E.rs:132-147` | Outward-rounded endpoint sums; negation exact |
| `Interval.mul` | `I.rs:290` with `bound_mul` (`I.rs:60`); `E.rs:165-171` | Min and max of the four endpoint products, rounded outward |
| `Interval.sq` | `I.rs:178` `square`; `E.rs:199-203` | `0` if the interval straddles zero, else `max(dn(min), 0)` |
| `Interval.exp` | `I.rs:355` `exp`; `E.rs:243`, `E.rs:257` | `[max(dn(exp lo), 0), up(exp hi)]` |

Design formula: D §2.2 (interval arithmetic in 1D rays and transport residuals), D §2.6 (ordered
cutpoint prefix integrals), D §3 Include row (wall charts).

## 4. `CertifiedCore` (`E.rs`, `CC.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `cell_mass_enclosure` | `E.rs:813-994` `compute_cell_mass_bounds`; D §2.5 `a_k = Q_k e^{lo_k}`, `b_k = Q_k e^{hi_k}` | The exact-`ℝ` statement. The floating-point evaluation has gaps (F-7) |
| `Cert.tvBound M U` | `CC.rs:531-535` | `if m_lower + u_gap > 0 { u_gap/(m_lower+u_gap) } else { 1 }` |
| `tv_cells` (`M = Σ a_k`, `U = u_ext + Σ(b_k - a_k)`) | `CC.rs:523-530`; `CC.rs:212` `AllEventsTvCertificate`; D §2.5 | `m_lower`, `box_gap`, `u_gap = u_ext + box_gap` |
| `tv_restoration` | D §2.1 ("B's exactness never depends on A's accuracy"), `W.rs:517` `restore`, `PG.rs:425` `conditional` | Exact conditional restoration is a Markov kernel |
| `Cert.costH` | `CC.rs:158-160` `predicted_cost`; D §4 row 2 | `(R/h)^d c_cell + (M_p h^p/(2 p! ε))² c_eval` |
| `Cert.hStar` | `CC.rs:149-150` `raw` | `(d·a / (2p·b))^{1/(d+2p)}`, `a = R^d c_cell`, `b = (M_p/(2 p! ε))² c_eval` |
| `work_ratio_clamp` | `CC.rs:151-152` `raw.min(root_r)` | F-8 |
| `Cert.costN`, `Cert.nStar` | D §4 row 2 in the cell count `N = (R/h)^d` | Same law, reparametrised |
| `Cert.zHat` | `CC.rs:634-656` `run_theorem_b_stratified` | `Σ_k cell_sum_k / n_k` |
| `theoremB_stratified` (`Σ (b_k-a_k)²/(4 n_k)`) | `CC.rs:637`, `CC.rs:658` | `hoeffding_var += g²/n_k`; `sd_upper_bound = 0.5·√hoeffding_var` |
| `theoremB_hoeffding` | `CC.rs:243-250` `hoeffding_tail_prob` | `min(1, 2 exp(-2t²/V))` |
| `theoremB_proportional` | `CC.rs:604-627`; D §2.5 `sd(Ẑ) ≤ Δ/(2√n)` | The idealised `n_k = N g_k/Δ`. The code allocates `1 + ⌊·⌋` plus largest remainders, and reports the bound from the actual counts |
| `theoremA_*` | D §2.5 "cell-local optimal method selection `argmin_m σ_{m,k}√c_{m,k}`" | No Rust counterpart in Phase 1 (F-3) |

## 5. `AutoHorizon-SPDMP` (`S.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Spdmp.barrierTime x v n E` | `S.rs:1444-1462` `analytic_barrier_time`; D §4 row 8 | `(x/(-v))·(-expm1(-E/n))` for `v < 0 < x` |
| `Spdmp.barrierRate x v n s` | `S.rs:1465-1476` `analytic_barrier_rate_lazy` | Rust returns the value at `s = 0`: `n(-v)/x` |
| `Spdmp.activeNbrs G S i` | `S.rs:1318-1323` | Neighbours with `pos ≠ 0 ∨ vel ≠ 0` |
| `Spdmp.stickyRate kappa0 h J G S i` | `S.rs:1314-1325` `sticky_rate_lazy`; `S.rs:1192` | `kappa_0·exp(ising_h + ising_j·active_neighbors)`. The engine releases at `s_i` times this (`S.rs:615-616`); see F-2 |
| `Spdmp.adjPairs`, `maskLogWeight`, `faceDensity` | `S.rs:1192` doc; D §2.6 "Sticky PDMP for spike-and-slab" | The inclusion-mask weight the release clock balances |
| `Spdmp.slabEnergy` | `S.rs:1196` `ImplicitIsingLatticeOracle` doc | `½τΣ(x_i-μ_i)² + ½βΣ_{edges}(x_i-x_j)²` |
| `Spdmp.slabGrad` | `S.rs:1267-1284` `partial_deriv_lazy` | `slab_prec·(x_i-μ_i) + slab_coupling·Σ_{m∈N(i)}(x_i-x_m)` |
| `Spdmp.slabRateA`, `slabRateB` | `S.rs:1286-1312` `event_bound_and_horizon_lazy` | `a`, `b` of `LinearRateBound::new(a, b)` |
| `lookahead_bound` | `S.rs:939-944` `run_windowed_parallel_sticky_zigzag` | The classical bound. The code enforces causality by a different rule (F-9) |

## 6. SBI calibration and CAP (`CAL.rs`, `CAP.rs`, `NN.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Conformal.orderRank n alpha` | `CAL.rs:518-519` | `ceil((n+1)(1-alpha))` |
| `Conformal.threshold scores alpha` | `CAL.rs:515-526` `from_scores` | Sort, then `-∞` / `sorted[rank-1]` / `+∞`. `EReal` carries the infinities. The `rank = 0` branch is dead for `alpha ∈ (0,1)` (F-10) |
| `conformal_contains_iff` | `CAL.rs:626` `contains` | `score <= threshold` |
| `Conformal.Exchangeable` | `CAL.rs:480-482` doc | Permutation-invariant joint law; witness `Sanity.exchangeable_witness` |
| `Cap.logAddExp` | `NN.rs:42` `log_add_exp` | `hi + ln_1p(exp(lo - hi))` on finite inputs |
| `Cap.mixDensity lam qPsi qDef` | `CAP.rs:1200-1218` `log_prob_block` | `log_add_exp(ln(1-λ) + lp_neural, ln λ + lp_def)` |
| `cap_weight_bounded*` | `CAP.rs:1072` (λ validation), `CAP.rs:933` | F-4 |
| `Cap.rho1`, `Cap.csirCost`, `Cap.csirCostFresh` | D §4 row 3 `ρ₁ ≈ (1+χ²)/(K+χ²)`; `CAP.rs:1578-1597` | `block_csir_step` evaluates all `K` candidates, incumbent included |
| `Cap.squareRootAllocationK` | `CAP.rs:1514-1522` `square_root_allocation_k` | `1 + max(⌈√(2(1+max(χ²,0))·c)⌉, 1)`, and `2` when `c ≤ 0`. F-1 |

---

# Part II. Phase 2 (`Phase2Spec.lean`)

Source pin: `Numenomics/numenomics@25a7cae` (branch `feat/cascade-vnext`). Line numbers refer
to that commit. Targets live in `CascadeVNext.Spec2`; each is proved as
`CascadeVNext.<name> : Spec2.<name>`. Finding numbers `F-11` and up refer to
`VNEXT_REPORT.md` §13. Additional abbreviations:

| Tag | File |
|---|---|
| `TCE.rs` | `crates/numenomics-vnext/src/tce.rs` |
| `SMC.rs` | `crates/numenomics-vnext/src/tce/smc.rs` |
| `HMC.rs` | `crates/numenomics-vnext/src/tce/hmc.rs` |
| `CPL.rs` | `crates/numenomics-vnext/src/tce/coupled.rs` |
| `CDO.rs` | `crates/numenomics-vnext/src/tce/cdo.rs` |
| `POE.rs` | `crates/numenomics-vnext/src/tce/poe.rs` |
| `SG.rs` | `crates/numenomics-vnext/src/state_graph.rs` |
| `ILT.rs` | `crates/numenomics-vnext/src/ilt_csir.rs` |
| `SAMP.rs` | `crates/numenomics-vnext/src/sampling.rs` |
| `SOA.rs` | `crates/numenomics-gpu/src/vnext_soa.rs` |
| `CAP.rs`, `S.rs`, `PW.rs` | as in Part I, at the Phase 2 pin |

## Modelling conventions added in Phase 2

* Unnormalised densities and importance weights are `ℝ≥0∞`-valued and expectations are lower
  Lebesgue integrals. No integrability side condition appears in any SMC, CSIR, bridge or
  Metropolis statement.
* One random algorithm step is a Markov `Kernel`. A frozen schedule is a `List`. "Frozen"
  means the list does not depend on the chain state.
* The whole particle system of one SMC pass is a measure on `(cloud, Ẑ)`
  (`Smc.run`), built by `Measure.compProd` from the stage kernels.
* Floating point enters in one place only, the double-float section: `Dekker.Fmt p` is the
  set of radix-2 precision-`p` numbers with unbounded exponent (no overflow, no underflow),
  and `Dekker.IsRN p rn` is any round-to-nearest function with any tie rule. `f32` is
  `p = 24`, `f64` is `p = 53`. Every theorem holds for every `p ≥ 1` and every such `rn`.
* The windowed scheduler is modelled on an abstract state `V → S` with read sets and write
  sets. Events are functions; the event heap is the order of a `List`.

## 7. TCE evidence (`TCE.rs`, `SMC.rs`, `SAMP.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Smc.avg f x` | `SMC.rs:281` `log_inc = logsumexp(dl) - ln n` | Equal-weight cloud mean. `avg G` is `exp(log_inc)` |
| `Smc.Stage` (`G`, `mv`, `κ`) | `SMC.rs:256-351` one loop round | `G = exp(db · aux)`; `mv p` = `p` frozen HMC transitions (`mv 0 = id`, `chain[0] = ancestor`, `SMC.rs:188-203`); `κ` = `systematic_resample` then `mutate` |
| `Smc.ResampleMove` | `SMC.rs:292` + `SMC.rs:173-218` | Conditional unbiasedness of resample–move. `resample_move_of_marginals` derives it from the waste-free layout `N = lanes × steps_per_lane` and an unbiased ancestor scheme; `systematic_expected_offspring` proves `SAMP.rs:96-114` is one |
| `Smc.Stage.Valid` | `SMC.rs:231` with `frozen = Some(params)` | HMC step size and mass frozen per stage, so each `mv p` leaves `γ·G` invariant. The adaptive pilot pass (`frozen = None`) is not covered and is not reported (`TCE.rs:469-470`) |
| `Smc.step`, `Smc.run` | `SMC.rs:282` `log_z += log_inc`, then resample–move | Joint law of `(cloud, Ẑ)` |
| `Smc.flow` | tempering ladder `fp[t].beta` | `γ_t = γ_{t-1} · G_t` |
| `smc_frozen_feynman_kac`, `smc_frozen_unbiased` | **S1**; `TCE.rs:476-483` | `E[Ẑ · mean f] = γ_T(f)` for every `N`, `P`, ladder length |
| `smc_init_iid` | `SMC.rs:100` `initial_cloud` | `N` i.i.d. draws from `q0` |
| `tempered_flow`, `smc_tempered_unbiased` | **S1**; `SMC.rs:362` `reached_beta_one`, `TCE.rs:482` | A pass that stops at `β_T` is unbiased for `∫ w^{β_T} dq0`; that is `Z` exactly when `β_T = 1`. See F-11 for what the flag conditions on |
| `island_mean_unbiased`, `island_log_mean` | `TCE.rs:474`, `TCE.rs:487` | `log_z = logsumexp(lz) - ln(len)` |
| `depth0_fresh_unbiased` | **S2 / S29**; `TCE.rs:429-440` | `prod_n = min(n_particles, remaining)` is a function of the pilot; the batch is fresh (`depth1_is` on production substreams, `SMC.rs:394`). Unbiased on every pilot event |
| `depth0_pilot_reuse_biased` | **S2** rationale | A batch that also decides its own reporting is biased |
| `completion_conditioning_biased` | `TCE.rs:441-455`, `SMC.rs:260` | F-11 |
| `smc_valid_ladder_witness` | — | Anti-vacuity for `Stage.Valid` |

## 8. `L`-lag coupling (`CPL.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Coupled.bcCount t k m L` | `CPL.rs:290-299` `bias_correction_weight(t, k, m, lag)` | `j_max = (t-k)/L`, `j_min = max(1, ⌈(t-m)/L⌉)`, `(j_max+1) ∸ j_min`. Rust argument order is `(t, k, m, lag)`; the Rust `lag.max(1)` is the hypothesis `1 ≤ L` |
| `Coupled.bcWeight` | same | `count / (m - k + 1)` |
| `bc_count_exact` | **S3**; test `brute_count` `CPL.rs:456` | The count is the number of `l ∈ [k, m]` with `l + L ≤ t`, `L ∣ t - l`, for every `L ≥ 1` |
| `Coupled.lagEstimator` | `CPL.rs:301-316` `accumulate` | `H_l`, cut at the meeting time |
| `coupled_single_sum_eq_time_average` | **S3**; test "single-sum == time-average" | Pathwise identity for arbitrary paths |
| `coupled_weights_telescope`, `coupled_weights_limit` | test "weights telescope" | Applied to marginal means the estimator is an average of late-time means |
| `coupled_unbiased_bounded_meeting` | `CPL.rs:143` `complete()`, `CPL.rs:349` `summarize` | Unbiased when the pair has met by a deterministic time. F-11 for the capped case |
| `tv_term_count` | `CPL.rs:162` `tv_upper_bound` | `max(0, ⌈(τ - L - t)/L⌉)` counts the lag steps before meeting |

## 9. `StateGraph` (`SG.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Mbar.denom`, `Mbar.weight` | `SG.rs:77-108` closure `weights` | `W[n][k] = exp(g_k + u_kn) / Σ_j N_j exp(g_j + u_jn)`, with `f = -g = ln Z` |
| `Mbar.SelfConsistent` | `SG.rs:137-150` `grad[k] = N_k col_k - N_k` | Zero gradient on sampled states |
| `Mbar.objective` | `SG.rs:109-120` closure `objective` | `Σ_n logsumexp_j(ln N_j + g_j + u_jn) - Σ N_j g_j` |
| `mbar_objective_hasDerivAt` | `SG.rs:137` | Gradient formula |
| `mbar_selfconsistent_minimizes`, `mbar_minimizer_selfconsistent` | Newton iteration `SG.rs:121-171` | Fixed point ⇔ global minimum of the convex dual |
| `mbar_weight_shift_invariant`, `mbar_objective_shift_invariant` | gauge `SG.rs:182-185`; input check `SG.rs:68` (`Σ counts = N`) | Additive-shift invariance. The objective needs `Σ N_j = N`, which the code validates |
| `mbar_fixed_point_form` | doc of `mbar` | `Z_k = Σ_n q_k(x_n) / Σ_j N_j q_j(x_n)/Z_j` |
| `mbar_unsampled_recovery` | `SG.rs:177-181` | `g[i] -= ln Σ_n W[n][i]` for `counts[i] == 0` |
| `Gls.inc`, `Gls.residual`, `Gls.chi2` | `SG.rs:461-466` | `r - (φ_to - φ_from)`, `Σ r²/var` |
| `Gls.lap`, `Gls.rhs`, `gls_laplacian_eq_normal` | `SG.rs:416-441` | The accumulated system is `BᵀWB φ = BᵀW r` on the free vertices; fixed vertices move to the right-hand side |
| `gls_normal_equations_optimal`, `gls_minimizer_normal`, `gls_pythagoras` | `SG.rs:354` `solve` | Optimality for every graph, cyclic or not |
| `gls_gauss_markov` | `cov` returned by `solve` | BLUE with covariance `(BᵀD⁻¹B)⁻¹` |
| `gls_residual_orthogonal`, `gls_zero_residual_iff`, `gls_conservative_zero_holonomy` | `holonomy_chi2`, `dof = E - (V - C)` `SG.rs:468` | Residual ⟂ gauge-fixed potentials; zero residual ⇔ conservative ratios |
| `gls_triangle_witness` | — | A cycle with `χ² = 1/3` |

## 10. ILT, wall charts, Block CSIR (`ILT.rs`, `CAP.rs`, `SOA.rs`, `PW.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Ilt.Anchor` | `ILT.rs:257-273` | `phi_bar`, `mode`, `jac`, `chol_cov` (lower Cholesky `B` of `H⁻¹`), `h_diag`, `scale_prec` |
| `Anchor.predict` | `ILT.rs:275` | `x̂ + J (φ - φ̄)` |
| `Anchor.hAt`, `Anchor.scale`, `Anchor.dlnScale` | `ILT.rs:291-317` `scales_grad` | `h = max(h_k - Σb, 0) + Σ b e^{-2(φ-φ̄)}`; skip (`s = 1`) when all `b ≤ 0` or `h ≤ 0`; `s = sqrt(h_k/h)`; `dl = b e / h` |
| `Anchor.xOf`, `Anchor.epsOf` | `ILT.rs:324`, `ILT.rs:337` | `x = m(φ) + S(φ) B ε` and its inverse. The Rust reads the lower triangle of `chol_cov` only; the spec uses the full matrix (F-18) |
| `ilt_eps_x_inverse`, `ilt_joint_bijective` | same | Bijectivity for every `φ` |
| `ilt_block_jacobian_det`, `ilt_log_det`, `ilt_pullback_integral` | `ILT.rs:580` `Pullback::eval` adds `Σ ln s_k` | Exact log-Jacobian; the code drops the constant `ln|det B|` |
| `ilt_dln_scale` | `ILT.rs:311-314` | Needs `b ≥ 0` (F-18) |
| `Walls.ndtExp`, `exp_wall_*` | task statement `ndt = min_rt - exp(u)` | Not in the Rust at this pin (F-16). Proved as stated: bijection onto `(-∞, min_rt)` |
| `wall_ilt_composite_bijective`, `wall_ilt_log_jacobian` | `PW.rs` chart `ndt = min_rt·sigmoid(h)` (Phase 1 `Walls.ndt`) ∘ `x_of` | The chart the code uses, composed with the anchor map |
| `Csir.expect` | `CAP.rs:1634-1761` `block_csir_step` | Categorical over all `K` candidates with the incumbent in slot 0; `rb_mean` `CAP.rs:1741-1746` |
| `block_csir_invariant` | **S14**; `ILT.rs:977` (`ks[i]` updated only when `!prod`) | Invariance for every frozen `K` |
| `block_csir_state_dependent_k_breaks` | **S14** rationale | A `K` that depends on the incumbent breaks invariance |
| `block_csir_fresh_evidence_unbiased` | **S19**; `CAP.rs:1699`; `SOA.rs:1276` `ev_start = select(0, 1, is_conditional)`; `SOA.rs:3511-3522` | Evidence over the fresh slots `1..K` |
| `block_csir_incumbent_bias` | **S19** rationale | Including the stationary incumbent adds exactly `Z χ²/K` |

## 11. CDO-Kinetic (`CDO.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `cdo_sweep_invariant` | `CDO.rs:408-411` | Order: `x_half_step(jit)`, `ordinal_step`, `categorical_step`, `x_half_step(1 - jit)`. F-15 |
| `cdo_production_invariant` | **S30**; `CDO.rs:376-390` | `(l1, l2)` from `(final_eps, jit)` only |
| `Cdo.budgetedRun`, `Cdo.sweepsDone`, `cdo_budget_prefix` | **S30**; `CDO.rs:393-399` | `reserved + sweep_worst > cap` stops before the sweep; the stop index depends on costs only |
| `Cdo.liftAcc`, `lifted_ordinal_*` | `CDO.rs:163-194` `ordinal_step` | Accept iff `ln u < l1 - l0`; flip on rejection or at the boundary (`π = 0` outside `[lo, hi]`) |
| `Cdo.pre`, `Cdo.flow` | `CDO.rs:85-99` | `s`, `flow(i, j)` with `S_0 := S_n` |
| `suwa_todo_row_sum`, `suwa_todo_col_sum`, `suwa_todo_global_balance` | `CDO.rs:100-107` numerical check | Exact for every ordering. F-14 |
| `suwa_todo_rejection_free` | `CDO.rs:81-83` max-first order | No self-flow except `max(2 w_max - Σw, 0)` on the heaviest state |
| `suwa_todo_perm_balance` | `CDO.rs:113-116` `p[order[j]]` | Balance in the caller's indices |

## 12. Feynman-PoE-Bridge (`POE.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Poe.logAlphaRatio`, `poe_log_alpha_ratio` | `POE.rs:121-132` | `Σ ν_k ln A_k - S ln Σ α_k A_k`. The task calls the file `tce/poe_bridge.rs`; it is `tce/poe.rs` (F-16) |
| `poe_quadratic_completion`, `poe_c_alpha_nonneg` | `POE.rs:86-118` `conditional`; `POE.rs:105` | `P_α`, `b_α`, `m = P_α⁻¹ b_α`, `c_α = c - m·b_α`; the `.max(0.0)` clamp is inactive in exact arithmetic |
| `poe_bridge_unbiased`, `poe_bridge_batch_unbiased` | `POE.rs:134` `log_weight`, `POE.rs:155` `poe_bridge_is` | Two-rung importance bridge, unbiased for any fitted experts |

## 13. Double-float and velocity-Verlet (`SOA.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Dekker.quickTwoSum` | `SOA.rs:703-710`; WGSL `SOA.rs:952` | `s = a+b; e = b - (s - a)` |
| `Dekker.twoSum` | `SOA.rs:712-741`; WGSL `SOA.rs:958` | `virt = sum - lhs; err = (lhs - (sum - virt)) + (rhs - virt)` |
| `Dekker.dfAdd` (`dfAddC`, `dfAddV`, `dfAddW`) | `SOA.rs:755-765`; WGSL `SOA.rs:977` | `two_sum(hi,hi)`, `two_sum(lo,lo)`, two renormalising `quick_two_sum` |
| `Dekker.dfNeg`, `dfSub`, `dfLt` | `SOA.rs:743`, `SOA.rs:767`; WGSL `SOA.rs:984`, `SOA.rs:995` | `d.x < 0 ∨ (d.x == 0 ∧ d.y < 0)` |
| `Dekker.fromF64`, `Dekker.val` | `SOA.rs:680-701` | `hi = x as f32; lo = (x - hi) as f32`; `to_f64 = hi + lo` |
| `quick_two_sum_exact`, `two_sum_exact` | — | Error-free transformations for every precision and tie rule |
| `df_add_error_identity`, `df_lt_exact_sign`, `df_lt_exact_of_small_error` | `Dekker.DfContract` = the unchecked `|a| ≥ |b|` contracts | F-13 |
| `from_f64_exact_iff`, `from_f64_truncates` | `SOA.rs:680` | F-12 |
| `Verlet.kick`, `drift`, `rollout` | host `SOA.rs:2803-2870`; WGSL `SOA.rs:1035`, `SOA.rs:1122-1129` | Half kick, then `L` × (drift, kick `eps` or `eps/2` on the last) |
| `verlet_rollout_reversible`, `verlet_volume_preserving`, `verlet_mh_exact` | **S32** | Any position-only force rule, `f32` or substituted `f64` |
| `verlet_direction_dependent_not_reversible` | **S32** rationale | A force that reads the momentum breaks reversibility |

## 14. Phase-1 carry-overs (`S.rs`)

| Lean | Rust / doc | Check |
|---|---|---|
| `Sched.select` | `S.rs:1054-1088` | Skip when `blocked[c]`, a neighbour is blocked, or not a local minimum; then block `{c} ∪ N(c)` |
| `sched_greedy_two_hop_independent`, `sched_two_hop_iff` | F-9 | Selected events have disjoint closed neighbourhoods (graph distance ≥ 3) |
| `sched_round_eq_sequential`, `sched_eval_stable` | `S.rs:972-1215` snapshot evaluation, ordered commit | One round equals the sequential engine |
| `sched_commute`, `sched_two_hop_read_noncommute` | commit reschedules neighbours | F-17 |
| `StickyBps.releaseDensity`, `unstickRate` | `S.rs:1826`, `S.rs:1908`, `S.rs:30` | `kappa · SQRT_2_OVER_PI`; `sign · sqrt(-2 ln u)` |
| `sticky_boundary_balance` and the `sticky_*` lemmas | **S10** | Flux-weighted balance with the two-sided Rayleigh(1) release |

# Phase 3

## 15. Phase-3 Proof-Backed Rust Implementations (`numenomics` `e21a163`)

PRs #19, #20 and #21 introduced these seven changes between `ff02611` and `e21a163`. The [Phase 3 audit](lean/CascadeVNext/Phase3Audit.lean) now covers 281 declarations.

| Lean (`CascadeVNext`) | Rust (`numenomics` `e21a163`) | Check |
|---|---|---|
| `stratified_rao_blackwell_pythagoras`, `measure_law_of_total_variance` | `cert-pdmp/src/cert_core.rs` `VarianceSplit`, `TheoremBStratifiedEstimate::empirical_sd`; `tce/hmc.rs` `RbMoments::variance_split`; `dispatcher.rs` (PR `#19`, `ff02611`) | Exact within/between Pythagorean split, `empirical_sd() ≤ sd_upper_bound`, `rao_blackwell_reduction` (within/total) and `stratification_reduction` (between/total) |
| `second_moment_reweight_monotone`, `is_kahn_marshall_optimal` | `tce/proposal.rs` `MixtureProposal::responsibilities`; `tce/pathfinder.rs` `second_moment_reweight`; `tce.rs` `reweighted_pilot` (PR `#20`, `408dc7d`) | Multiplicative update `λ_c⁺ ∝ √(λ_c⁰ E[w² r_c])` keeping defensive weight `α` fixed; split pilot (`seed ^ PILOT_SPLIT_TAG`) preserves F-11 unbiasedness |
| `defensive_ess_floor_general`, `defensive_domination_ess_tv`, `tv_le_half_sqrt_chi2`, `measure_defensive_mixture_kl_bound` | `tce/proposal.rs` `DominationCertificate`, `defensive_kl_upper`; `num.rs` `chi2_hat`, `tv_from_chi2`; `tce/smc.rs` `IsRun::{chi2_hat,tv_hat}`; `tce.rs` `TceOutput` (PR `#20`, `408dc7d`) | Certified population bounds `ESS/M ≥ (1-λ)/C`, `TV ≤ ½√(C/(1-λ)-1)`, `KL ≤ -ln(1-α)` kept separate from empirical `chi2_hat`/`tv_hat` |
| `mis_balance_heuristic_unbiased` | `tce/proposal.rs` `MixtureProposal::balance_weights` (PR `#20`, `408dc7d`) | Veach–Guibas balance weights `w_k(x) = c_k q_k(x) / q_mix(x)` summing to 1 |
| `feynman_poe_dirichlet_norm_two`, `poe_beta_transform_pushforward`, `feynman_poe_dirichlet_norm_three` | `tce/poe.rs` `PoeModel::sample_alpha_given_theta`, `log_alpha_conditional`, `PoeError`; `error.rs` `VNextError::Poe` (PR `#21`, `e21a163`) | Exact log-space Möbius Beta/Dirichlet conditional sampler for `α \| θ`; explicit `PoeError` replaces silent `Err(_) => -inf` |
| `residual_resampling_variance_le_multinomial`, `resampling_unbiased_expectation`, `smc_ess_threshold_max_weight_bound` | `sampling.rs` `residual_resample`; `num.rs` `ess_max_weight_bound`, `ess_max_weight_invariant`, `normalize_log_weights` (PR `#21`, `e21a163`) | Deterministic `⌊m w_i⌋` copies + systematic residual resampling; `max_i w_i ≤ 1/√ESS` debug-asserted in `poe_bridge_is`; max-shifted weight normalization |
| `optimal_bridge_sampling_mse` | `tce/bridge.rs` `bridge_log_evidence`, `bridge_log_evidence_from_batches` (PR `#21`, `e21a163`) | Log-space Meng–Wong iterative optimal bridge `log Z` + Frühwirth-Schnatter SE reusing stored proposal/posterior batches without extra target evaluations |

## 16. Upgrade A: Split-Pilot `FrozenTransform` Lift + Full-Metric Preservation (`CascadeVNext.Phase3Transform`)

Verified on Lean 4.36.0 (`CascadeVNext.Phase3Transform`, all 8 theorems depending only on `{propext, Classical.choice, Quot.sound}`):

| Lean (`CascadeVNext.Transform`) | Rust (`numenomics-vnext`) | Check |
|---|---|---|
| `pushforward_pi_invariance`, `pushforward_evidence_invariant` | `target.rs` `TransformedTarget`, `tce.rs` `run_tce` (`push_forward_batch`) | Exact change-of-variables $\pi$-invariance and normalizing-constant invariance under $\tilde{\ell}(z) = \ell(T(z)) + \log\|\det DT(z)\|$ |
| `unit_jacobian_shear_det_one`, `unit_jacobian_shear_log_det_zero` | `numenomics-algo/src/transform.rs` `QuadraticShear` ($T_{\mathrm{qtm}}$) | Strictly lower-triangular shear $I + N$ has $\det(I + N) = 1$ and $\log\|\det(I + N)\| = 0$ |
| `funnel_triangular_log_jacobian` | `numenomics-algo/src/transform.rs` `FunnelTransform` ($T_{\mathrm{nc}}$) | Triangular Jacobian determinant $\log\|\det D(z)\| = \sum_i \log \sigma_i(z)$ |
| `split_pilot_is_unbiased_given_half_a` | `tce.rs` `fit_candidate_transform`, `reweighted_pilot`, `run_tce` | Split-pilot F-11 unbiasedness of IS evidence conditional on Half-A-frozen $T$ |
| `chi2_dominance_monotone_in_second_moment`, `log_weight_variance_gate_monotone` | `tce.rs` `transform_beats_identity` | Zero-magic-number Half-B gate at confidence $1 - \alpha$ on $\widehat{\mathrm{Var}}_{q_0}(\ln w)$ and ESS / $\hat{k}$ |

## 17. Phase 3 Method Optimization (`Phase3MethodOpt.lean` ↔ `numenomics-vnext` Upgrade B)

| Lean (`CascadeVNext.Phase3MethodOpt`) | Rust (`crates/numenomics-vnext/src/`) | Check |
|---|---|---|
| `affineTeleport`, `affine_teleport_involution` | `tce/proposal.rs` `GaussianProposal::{whiten, unwhiten}`; `tce/stationary.rs` `affine_mode_teleport_step` | Exact involution `T_{j -> i}(T_{i -> j}(x)) = x` for `y = c_j + L_j L_i^{-1} (x - c_i)` |
| `affine_teleport_detailed_balance`, `affine_teleport_matched_acceptance_one` | `tce/stationary.rs` `affine_mode_teleport_step` | Exact Jacobian-weighted MH detailed balance `π(x) q(i\|x) p(j\|i) α_{i→j}(x) = π(y) q(j\|y) p(i\|j) α_{j→i}(y) (|\det L_j| / |\det L_i|)` |
| `per_chart_mixture_reversible`, `per_chart_mixture_invariant`, `kernel_comp_invariant` | `tce/smc.rs` `StageParams::chart_eps`, `eps_of_move`, `mutate`, `smc_pass_with`; `tce/stationary.rs` `global_q0_step` | Convex mixtures and finite compositions of `π`-reversible per-chart kernels (`ε_c`, `M_c`) preserve `π`-invariance; frozen `chart_eps` preserves F-11 unbiasedness |
| `kantorovichDual`, `kantorovichDual_concave` | `tce/pathfinder.rs` `kantorovich_dual_solve`, `eval_kantorovich_dual` | Concavity of `g(ψ) = ∑_i p_i min_k (cost(i, k) - ψ_k) + ∑_k ν_k ψ_k` |
| `laguerreCellMass`, `laguerre_cell_supergradient`, `laguerre_mass_balance_global_optimum` | `tce/pathfinder.rs` `kantorovich_dual_solve`, `semi_discrete_ot_refine`; `tce.rs` `reweighted_pilot` | Exact supergradient `ν - m(ψ)` and global optimality at Laguerre mass balance `m_k(ψ) = ν_k`; gated strictly on Half-A `empirical_second_moment_log_ratio` improvement when `k_hat >= PARETO_K_FINITE_VAR` (`0.5`) |

## 18. Phase 3 Nutpie Geometric-Mean Metric & SBI Defensive Debiasing (`CascadeVNext.Phase3MetricAndSbi`)

Formalized in [`lean/CascadeVNext/Phase3MetricAndSbi.lean`](lean/CascadeVNext/Phase3MetricAndSbi.lean) (11 theorems, zero `sorry`/axioms, verified on Lean 4.36.0 with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean Theorem | Rust Implementation (`numenomics-vnext`) | Invariant / Optimality Claim |
|---|---|---|
| `nutpie_gaussian_exact_recovery` | `tce/metric_adapt.rs` `geometric_mean_diag_inv_mass` | Exact recovery $\sqrt{v / g} = \sigma^2$ on any diagonal Gaussian |
| `nutpie_scale_equivariance` | `tce/metric_adapt.rs` `geometric_mean_diag_inv_mass` | Coordinate scaling $\theta_i \mapsto c \theta_i$ scales $\hat{M}_i^{-1}$ by $c^2$ |
| `nutpie_log_error_le_worst`, `nutpie_log_error_lt_worst_of_ne` | `tce/metric_adapt.rs`, `tce/stationary.rs` | Under trapping/truncation $a \le 1 \le b$, $\frac{1}{2}|\ln(a/b)| \le \max(|\ln a|, |\ln b|)$ (strict if $a b \ne 1$) |
| `nutpie_minimax_unique` | `tce/metric_adapt.rs` `LowRankDiagMetric` | Log geometric mean is the unique minimax log-scale estimator $\arg\min_m \max(\|m-x\|, \|m-y\|)$ |
| `defensive_mixture_density_ratio_bound`, `defensive_mixture_second_moment_integrand_bound` | `tce/sbi_bridge.rs` `DefensiveSbiProposal` | Uniform Hesterberg bound $\pi / q_{\mathrm{def}} \le \lambda^{-1}(\pi / t)$ and finite $\chi^2$ integrand bound |
| `sbi_importance_expectation_unbiased`, `sbi_importance_evidence_unbiased` | `tce/sbi_bridge.rs` `debias_sbi_with_tce` | Exact $\pi$-invariance and F-11 unbiasedness of $\hat{Z}$ under $q_{\mathrm{def}}$ |
| `gibbs_inequality_kl_nonneg`, `gibbs_inequality_strict_of_mismatch` | `tce/sbi_bridge.rs` `SbiDebiasResult` | Gibbs inequality $D_{\mathrm{KL}}(\pi \| q_\phi) \ge 0$ (strict $> 0$ under mismatch), proving strict proper-log-score / KL dominance |

## 19. Hierarchical, Barycentric, ASIS & Involutive Symmetry Proofs (`CascadeVNext.Phase3Hierarchical`)

Verified on Lean 4.36.0 (`CascadeVNext.Phase3Hierarchical`, 13 theorems depending only on `{propext, Classical.choice, Quot.sound}` or empty axioms):

| Lean (`CascadeVNext.Hierarchical`) | Rust (`numenomics-vnext/src/tce/hier.rs`, `tce.rs`) | Check |
|---|---|---|
| `funnel_forward_inverse`, `funnel_inverse_forward` | `FunnelTransform::{forward, inverse}` | Exact global bijection $T(T^{-1}(x)) = x$, $T^{-1}(T(z)) = z$ for 2-level triangular funnel edges |
| `funnel_log_jacobian_sum` | `FunnelTransform::forward` (`log_det`) | Exact log-Jacobian $\sum_j a_j (z_{p(j)} - \bar{x}_{p(j)})$ |
| `funnel_pushforward_pi_invariance`, `funnel_evidence_invariant` | `FunnelTarget`, `tce.rs` `run_tce` | Exact change-of-variables $\pi$-invariance and evidence invariance under `FunnelTransform` |
| `orthogonal_det_sq_one`, `orthogonal_log_abs_det_zero` | `BarycentricOrtho` (Helmert $Q \in O(K)$) | Unit Jacobian $|\det Q| = 1$, $\log\|\det Q\| = 0$ for sum-to-zero cutpoint/random-effect orthogonalization |
| `asis_noncentered_jacobian_pos`, `asis_mh_detailed_balance` | `asis_interweave_step` | Exact Yu & Meng (2011) ASIS Jacobian $\tau^J = \exp(J\log\tau) > 0$ and MH detailed balance |
| `involutive_mh_detailed_balance`, `bnn_sign_flip_involution`, `bnn_neuron_swap_involution` | `involutive_symmetry_mh` | Exact detailed balance for unit-Jacobian involutions ($S^2 = \mathrm{id}$, BNN sign-flip & neuron-swap) |
| `multilevel_normal_schur_identity` | `friends_benchmark` `FewGroupMultilevel::exact_moments` | Exact completing-the-square / Schur-complement marginalization for $J$-group normal models |

## 20. Curved PMR, Unimodal Fast-Path & Tail Coverage (`CascadeVNext.Phase3CurvedPmr`)

Formalized in [`lean/CascadeVNext/Phase3CurvedPmrSpec.lean`](lean/CascadeVNext/Phase3CurvedPmrSpec.lean) and [`lean/CascadeVNext/Phase3CurvedPmr.lean`](lean/CascadeVNext/Phase3CurvedPmr.lean) (6 theorems, zero `sorry`/axioms, verified on Lean 4.36.0 with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean Theorem | Rust Implementation (`numenomics-vnext`) | Invariant / Optimality Claim |
|---|---|---|
| `pmr_gaussian_momentum_preservation` | `tce/hmc.rs` `hmc_pmr_transition_with` | Orthogonal momentum rotation $p' = \cos\phi\,p + \sin\phi\,\xi$ ($\cos^2\phi + \sin^2\phi = 1$) preserves Gaussian momentum variance |
| `pmr_generalized_detailed_balance` | `tce/hmc.rs` `hmc_pmr_transition_with` | Horowitz–Neal (1991) MH with momentum flip `rev` on rejection preserves $\pi$ for any `rev`-reversible bijection $L$ |
| `pmr_ar1_autocorr_time_monotone` | `tce/stationary.rs` `estimate_pmr_cos_phi` | Integrated autocorrelation time $(1+\rho)/(1-\rho)$ is strictly increasing on $[0, 1)$ and $< 1$ on $(-1, 0)$ |
| `unimodal_fast_path_f11_unbiased` | `tce.rs` `run_tce` (`initial_unimodal_certified`) | F-11 stream independence: conditioning on a pilot stopping decision leaves fresh-stream $\hat{Z}$ unconditionally unbiased |
| `pareto_k_finite_variance_threshold` | `tce.rs` `k_gate` (`min(0.5, 1 - 1/log10(S))`) | For $S \ge 100$, $0 < k_{\text{gate}} \le 0.5 < 0.7$, certifying finite importance-weight variance |
| `laplace_box_tail_domination` | `dispatcher.rs` `laplace_box` | Tail-aware box expansion bounds exterior exponential-tail mass by $2 w M \exp(-\lambda r)$ |

## 21. IR Charts & Crossed Plate Families (`CascadeVNext.Phase3IrCharts`)

Formalized in [`lean/CascadeVNext/Phase3IrChartsSpec.lean`](lean/CascadeVNext/Phase3IrChartsSpec.lean) and [`lean/CascadeVNext/Phase3IrCharts.lean`](lean/CascadeVNext/Phase3IrCharts.lean) (5 theorems, zero `sorry`/custom axioms, verified on Lean 4.36.0 via `lake build CascadeVNext.Phase3Audit` and `lake env lean CascadeVNext/Phase3Audit.lean` with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean Theorem | Rust Implementation (`numenomics-ir`) | Invariant / Exactness Claim |
|---|---|---|
| `intercept_collapse_bijection_and_unit_jacobian` | `planner/charts.rs` `apply_intercept_collapse_chart` | Exact bijection $(b_0, c) \leftrightarrow (b_0, c - b_0)$ with unit lower-triangular Jacobian $\det J = 1$, $\log\|\det J\| = 0$ |
| `intercept_collapse_prior_marginalization` | `planner/charts.rs` `apply_intercept_collapse_chart` | Exact prior-only marginalization of $b_0$ once likelihood depends only on $d_k = c_k - b_0$ |
| `ratio_chart_bijection_and_jacobian` | `planner/charts.rs` `apply_ratio_chart` | Exact bijection $(d', \log M) \leftrightarrow (\log d', \log \text{meta-}d')$ with triangular Jacobian $\det J = e^{u_0} > 0$, $\log\|\det J\| = u_0$ |
| `partial_non_center_bijection_and_jacobian` | `planner/charts.rs` `apply_partial_non_center_chart` | Exact bijection for $\lambda^*$ partial non-centering with $\log\|\det J\| = \sum_j (\lambda_j s + \beta_j)$ |
| `crossed_plate_conditional_independence` | `graph/structure.rs` `detect_plate_families` | Exact conditional independence factorization of subject block given item block (and vice versa) in crossed designs |
## 22. Pseudo-Marginal ASIS Hyperparameter Kernel (`CascadeVNext.Phase3PseudoMarginalAsis`)

Formalized in [`lean/CascadeVNext/Phase3PseudoMarginalAsisSpec.lean`](lean/CascadeVNext/Phase3PseudoMarginalAsisSpec.lean) and [`lean/CascadeVNext/Phase3PseudoMarginalAsis.lean`](lean/CascadeVNext/Phase3PseudoMarginalAsis.lean) (5 theorems, zero `sorry`/axioms, verified on Lean 4.36.0 with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean Theorem | Rust Implementation (`numenomics-vnext`) | Invariant / Optimality Claim |
|---|---|---|
| `pm_extended_detailed_balance` | `ilt_csir.rs` `pseudo_marginal_mh_step`, `pm_asis_sweep` | Exact Andrieu–Roberts (2009) extended-space detailed balance for PM MH with any nonnegative unbiased `Z_hat` (`E[Z_hat | phi] = Z(phi)`); the `psi` factors cancel against the proposal, leaving the estimator ratio |
| `pm_extended_kernel_invariance` | `ilt_csir.rs` `pm_asis_sweep` (stored `pm_log_z` on `ChainState`) | The PM kernel leaves the extended target `E(phi,u) = pi(phi) Z_hat/Z psi` invariant; the denominator is the stored accepted estimate, never re-estimated |
| `pm_marginal_pi_invariance` | `ilt_csir.rs` `run_ilt_pm_asis` | Marginal `pi`-invariance of PM MH for any unbiased estimator, and of the phi-marginal after one PM step from stationarity |
| `asis_composition_invariance` | `ilt_csir.rs` `ChainState::advance` (PM sweep ∘ conditional `phi | eps` HMC + CSIR) | Yu–Meng ASIS: finite composition `K_cond ∘ K_marg` of `pi`-invariant kernels is `pi`-invariant |
| `pm_log_z_var_cap_pos_and_mono` | `laws.rs` `pseudo_marginal_log_z_var_cap`, `pseudo_marginal_required_particles` | Pitt–dos Santos–Giordani cap `2 ln(1 + eps)` is positive for `eps > 0` and strictly increasing; `K` is sized from measured `Var(log Z_hat)` to meet it with no magic constants |
## 23. Stan-MIR Categorical/Ordinal/hmetad Lifting, Stable Log-CDF Primitives & Exact Cell Aggregation (`CascadeVNext.Phase3CellAggregation`)

Formalized in [`lean/CascadeVNext/Phase3CellAggregationSpec.lean`](lean/CascadeVNext/Phase3CellAggregationSpec.lean) and [`lean/CascadeVNext/Phase3CellAggregation.lean`](lean/CascadeVNext/Phase3CellAggregation.lean) (6 theorems, verified on Lean 4.36.0, axioms `{propext, Classical.choice, Quot.sound}` only):

| Lean Theorem | Rust Implementation (`numenomics-ir`) | Invariant / Optimality Claim |
|---|---|---|
| `cell_aggregation_identity` | `planner/cell_agg.rs` | Exact identity `∑_{i in cell} log p = n_cell · log p` and the multinomial sum `∑_c n_c · log p_c` across cells (constant-coefficient corrections kept explicit) |
| `cell_aggregation_gradient` | `planner/cell_agg.rs`, `graph/factor.rs` (`AggregatedCell`) | Aggregated gradient is the cell multiplicity times the member gradient, `∇(n·l) = n·∇l` |
| `log_diff_exp_identity` | `special::log_diff_exp`, `graph/expr.rs` `BinOp::LogDiffExp` | For `b < a`: `ln(e^a − e^b) = a + ln(1 − e^{b−a})` (the `ordered_probit`/`hmetad` cell-probability identity) |
| `log_diff_exp_monotone` | `special::log_diff_exp` | Monotone in `a` on `b < a`, and `log_diff_exp a b ≤ a` |
| `normal_cdf_symmetry` | `special::normal_lcdf/normal_lccdf`, `graph/expr.rs` `UnOp::NormalLcdf/NormalLccdf` | Exact tail symmetry `1 − Φ(x) = Φ(−x)` for the standard normal CDF |
| `normal_lccdf_symmetry` | `special::normal_lccdf` | `ln(1 − Φ(x)) = ln Φ(−x)` whenever `Φ(−x) > 0` |
## 24. Hierarchical Wiring & ASIS Composition (`CascadeVNext.Phase3HierWiring`)

Verified on Lean 4.36.0 (`CascadeVNext.Phase3HierWiring`, 7 theorems depending only on `{propext, Classical.choice, Quot.sound}` or empty axioms):

| Lean (`CascadeVNext.Phase3HierWiring`) | Rust (`numenomics-vnext/src/`) | Check |
|---|---|---|
| `two_parent_funnel_bijection` | `tce/hier.rs` `FunnelEdge::loc_parent`, `FunnelTransform::{forward, inverse}` | Exact global bijection $T(T^{-1}(x)) = x$, $T^{-1}(T(z)) = z$ for 2-parent location-scale edges with arbitrary signed `a` |
| `composed_funnel_affine_log_jacobian` | `target.rs` `TransformedTarget::with_funnel` | Exact additive log-Jacobian $\ln\|DF\| + \ln\|DT\|$ for `FunnelTransform ∘ FrozenTransform` |
| `composed_funnel_evidence_invariance` | `target.rs` `TransformedTarget::with_funnel`, `tce.rs` `run_tce` | Exact pushforward $\pi$-invariance and evidence invariance under `FunnelTransform ∘ FrozenTransform` |
| `asis_kernel_composition_invariant` | `tce/stationary.rs` `run_nuts`, `run_chees` (`asis_blocks`) | Exact $\pi$-invariance of ASIS-interwoven HMC/NUTS kernel composition |
| `funnel_mapped_asis_detailed_balance` | `tce/hier.rs` `asis_interweave_step_grad` (`funnel = Some(ft)`) | Exact Jacobian-corrected detailed balance when ASIS proposes in $x$-space and maps back via $T^{-1}$ |
| `helmert_orthogonal_norm_preserving` | `tce/hier.rs` `BarycentricOrtho` | Exact Euclidean norm/variance preservation $\|Qz\|^2 = \|z\|^2$ for orthogonal $Q^T Q = I$ |
| `bonferroni_f_gate_monotone` | `tce/hier.rs` `FunnelTransform::fit_from_draws`, `detect_asis_blocks` | Zero-magic-number $F(1, N-2)$ gate nonnegativity and monotonicity in $R^2$ |
## 25. Rosenbrock 20D Quadratic Shear & HSGP Reverse Adjoint (`CascadeVNext.Phase3RosenbrockHsgp`)

Formalized in [`lean/CascadeVNext/Phase3RosenbrockHsgpSpec.lean`](lean/CascadeVNext/Phase3RosenbrockHsgpSpec.lean) and [`lean/CascadeVNext/Phase3RosenbrockHsgp.lean`](lean/CascadeVNext/Phase3RosenbrockHsgp.lean) (4 theorems, zero `sorry`/custom axioms, verified via `lake build CascadeVNext.Phase3Audit` and `lake env lean CascadeVNext/Phase3Audit.lean` with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean Theorem | Rust Implementation (`numenomics-algo`, `numenomics-ir`, `numenomics-vnext`) | Invariant / Exactness Claim |
|---|---|---|
| `rosenbrock_shear_flattening_exact` | `numenomics-algo/src/transform.rs` `QuadraticShear` | Mode-centered whitened shear $w_o = z_o / s + z_e^2$ ($s^2 = 2b$) flattens the Rosenbrock valley identically to $-\frac{1}{2}(z_e^2 + z_o^2)$ |
| `rosenbrock_multi_pair_rank_bound` | `numenomics-algo/src/transform.rs` `fit_quadratic_shear` (`r_cap = n_free`) | For $K$ coupled Rosenbrock pairs ($d = 2K$), any rank cap $r < 2K$ leaves $2K - r > 0$ unflattened coordinates; full rank $2K$ is necessary |
| `rosenbrock_multi_pair_shear_bijection` | `numenomics-algo/src/transform.rs` `QuadraticShear::{forward, inverse}` | Multi-pair quadratic shear $(z_e, z_o) \mapsto (z_e, z_o + c z_e^2)$ on `Fin K -> R x R` is a global bijection with explicit inverse |
| `hsgp_per_row_log_var_deriv` | `numenomics-ir/src/planner/gaussian.rs` `MarginalAdjoint::try_slot_grads` | Exact derivative $-\frac{1}{2} + \frac{1}{2}\exp(-\mathrm{lv}) q$ of the heteroscedastic per-row log-variance marginal term |
## 26. GP Marginalization, State-Space Matérn & CertifiedCore Exterior Ceilings (`CascadeVNext.Phase3GpCert`)

Formalized in [`lean/CascadeVNext/Phase3GpCertSpec.lean`](lean/CascadeVNext/Phase3GpCertSpec.lean) and [`lean/CascadeVNext/Phase3GpCert.lean`](lean/CascadeVNext/Phase3GpCert.lean) (4 theorems, audited in `CascadeVNext.Phase3Audit` on Lean 4.36.0 with axioms `{propext, Classical.choice, Quot.sound}`):

| Lean (`CascadeVNext.Phase3GpCert`) | Rust (`numenomics-ir`, `numenomics-vnext`) | Invariant / Soundness Claim |
|---|---|---|
| `latent_gaussian_marginal_identity` | `planner/gp_marginal.rs` `GpMarginalModel::{marginal_log_density, marginal_log_density_grad, back_sample}` | Exact latent-Gaussian marginalization $Z(\theta) = \mathcal{N}(y; m(\theta), K(\theta) + \sigma^2 I)$ |
| `matern12_markov_kalman_factorization` | `planner/gp_marginal.rs` `StateSpaceMatern::{kalman_log_density, rts_back_sample}` | Exact 1-D Matérn-1/2 Markov / Kalman precision factorization and stationary covariance $a^2 \alpha^2 + q = \alpha^2$ |
| `geometric_slab_exterior_tail_1d` | `dispatcher.rs` `IrEnclosureTarget::exterior_tail_upper_bound` (`exterior_tail_1d`) | Soundness of 1-D geometric-slab + exponential-tail exterior integral upper bound |
| `quadrant_exponential_tail_2d` | `dispatcher.rs` `IrEnclosureTarget::exterior_tail_upper_bound` (`exterior_tail_2d`) | Soundness of 2-D quadrant exponential-tail majorization $C / (\alpha \beta)$ |

## Frozen rank-one conditional proposal

For standard normal `z`, set `t = mean + scale*z₀` and
`x = u*t + B*(a + b*t + c*t² + exp(-β*t/2) L⁻ᵀ z_tail)`.
Freeze all parameters across the move. Assume orthogonal `[u B]`, positive
scale and lower triangular `L` with positive diagonal. Recover `t = uᵀx`,
`z₀ = (t - mean)/scale` and
`z_tail = exp(β*t/2) Lᵀ(Bᵀx - a - b*t - c*t²)`.

In these coordinates the Jacobian is block lower triangular. Derivatives
of the conditional mean and tail scaling with respect to `z₀` only enter
the lower-left block. The tail block is upper triangular with diagonal
`exp(-β*t/2)/Lᵢᵢ`, and the orthogonal rotation preserves volume.

[RankOne.lean](lean/CascadeVNext/RankOne.lean) assumes this diagonal
calculation and change of variables. Given exact rational log terms,
`volume_eq` and `density_eq` yield `log q = const - ‖z‖²/2 + (d-1)βt/2`.
For finite log scores, `ratio_eq` gives the independent MH correction
`log q(x) - log q(y)`, including `(d-1)β(t(x)-t(y))/2`.
`log_balance` proves equal forward and reverse log flows after clipping.
These identities do not verify floating-point inversion or sampling.

## Epistemic PFN

The [Phase 3 audit](lean/CascadeVNext/Phase3Audit.lean) checks 26 PFN theorems.
The 15 [PriorFittedNetworkSpec](lean/CascadeVNext/PriorFittedNetworkSpec.lean)
statements have [PriorFittedNetwork](lean/CascadeVNext/PriorFittedNetwork.lean)
proofs. [PriorFittedNetworkV2](lean/CascadeVNext/PriorFittedNetworkV2.lean)
contains 11 more statements and proofs. These results concern the mathematical
laws behind `numenomics-sbi::pfn`. Paths below start in
`crates/numenomics-sbi/src/`. The public module `pfn.rs` uses submodules in
`pfn/` and eight integer functions from `pfn_kernels.rs`.

A probability vector here has nonnegative entries summing to one. All indexed
tables are finite unless stated otherwise. The real identities assume exact
arithmetic. The [implementation limits](VNEXT_REPORT.md#epistemic-pfn) matter
when moving between smooth training, released tickets and continuous forecasts.

### PriorFittedNetwork

| Theorem | Rust use | Assumptions and conclusion |
|---|---|---|
| `conditional_log_score` | `model.rs` · `loss_grad` | For a probability vector over contexts, a probability vector of true outcomes at each context and strictly positive predictive probabilities summing to one at each context, expected log loss equals conditional entropy plus expected forward KL. Equality with entropy requires and suffices for agreement at every positive-weight context. This says nothing about optimizer convergence. |
| `set_predict_equivariant` | `attention_keys`, `BankPosterior::project`, `Conditioned::emissions` | Arbitrary fixed maps use a sum of row embeddings, normalized exponential attention over context rows alone (zero for empty context), a summary-only gate and per-query emissions. Row permutations leave gate and emissions unchanged. Any query reindexing commutes with prediction. Simultaneous permutations preserve the joint sum of products even for arbitrary real weights and factors. Ordered preprocessing lies outside this model. |
| `epistemic_projective` | `law.rs` · `JointPrediction::{log_prob,marginal}` | A probability gate mixes products of state/query probability vectors on finite cells. The joint law is normalized and any subset of cell events marginalizes by dropping the other factors. This covers fixed tables, with a single common state per block. |
| `epistemic_covariance_sum` | `JointPrediction::linear_moments` | Given probability weights, real means and contrast weights, nonnegative state variances and off-diagonal cross moments defined by conditional products, cross-query covariance is the covariance of state means. Contrast variance splits into weighted conditional variances and variance of the conditional contrast. No finite variance follows for a Lomax wing of order two. |
| `bar_law` | `Grid`, `Wing`, `Marginal::{log_prob,cdf,quantile}` | At least one interior bar, strictly increasing edges, strictly positive cell probabilities, positive tail scales and integer tail orders ≥ 2 give a unique partition, positive integrable density, exact cell masses, unit integral and continuous strictly increasing CDF. Quantile inversion and the order equivalence hold for `0 < p < 1`. |
| `partition_log_regret` | `Grid::observation`, `JointPrediction::log_prob` | On a finite measurable disjoint cover, take a nonnegative integrable unit density f, positive cell probabilities w and nonnegative integrable unit densities gᵢ supported on their cells, nonzero wherever f is nonzero there. For q = Σwᵢgᵢ require integrable f log f, f log q, f log(f/q) and cellwise f log gᵢ. Cross-entropy and KL separate mass and within-cell terms. A zero-mass cell contributes zero conditional KL. |
| `crps_linear_piece` | `Marginal::crps` | On `a ≤ b` with arbitrary real endpoint values and constant indicator, the integrated squared linear residual equals width times `(v² + vw + w²)/3` for endpoint residuals v,w. Split at the observation first. Zero width is allowed. |
| `crps_lomax_wing` | `Wing::crps` | For mass in [0,1], positive scale, integer order ≥ 2 and distance x ≥ 0, the squared difference of weighted survival and the indicator of `d < x` on d > 0 is integrable with the stated wing formula. This covers one tail. |
| `positive_affine_predictive` | `ResponseScale`, `Marginal` | For fixed real A and B > 0, `A + Bu` has the stated inverse. An integrable f preserves its CDF under pushforward and preserves unit mass if normalized. A supplied quantile order equivalence transports. At f(u) > 0, NLL shifts by log B. Integrable KL and CRPS integrands give invariant KL and CRPS multiplied by B. Fitting the scale is separate. |

For the ticket results write `M = 2^24`. Prefixes, counts and indices are
natural numbers. The balanced transport result allows an arbitrary total M.

| Theorem | Rust use | Assumptions and conclusion |
|---|---|---|
| `dyadic_anchor_simplex` | `anchor` after `quantize` | For `1 ≤ K ≤ M` and nondecreasing raw prefixes from 0 to M, `Aᵢ = i + floor((M−K)Cᵢ/M)` is strictly increasing with the same endpoints. Differences are positive, sum to M and deviate by less than one ticket from `1 + (M−K)ΔCᵢ/M`. The bound starts at the integer prefix. |
| `unique_ticket` | `ticket`, `JointPrediction::draw` | Any strictly increasing anchors with endpoints 0,M give each integer ticket below M exactly one owner in `[Aᵢ,Aᵢ₊₁)` and cell size `Aᵢ₊₁−Aᵢ`. Uniform sampling needs a uniform ticket source. |
| `dyadic_order_rank` | `TrajectoryCalibrator::fit` | For `1 ≤ n < 2^32` and `0 < a < M`, `n+1−floor((n+1)a/M)` equals `Conformal.orderRank` at a/M and lies in [1,n+1]. Coverage needs separate exchangeability assumptions. The caller handles a = 0 separately. |
| `integer_tv_iff` | `verify_finite_events` | Natural count vectors N,Q with positive totals Z,S and natural A,B with B > 0 give `TV(N/Z,Q/S) = D/(2SZ)`, where D sums absolute differences between SNᵢ and QᵢZ. Thus `BD ≤ 2ASZ` iff TV ≤ A/B. The comparison covers only the supplied finite events. |
| `omitted_family_tv` | `verify_finite_events` with `EvidenceBounds` | For probability vectors retained, omitted and released, retained evidence z ≥ L > 0, omitted evidence 0 ≤ u ≤ U and retained-to-released TV ≤ ε ∈ [0,1], the evidence-weighted mixture is normalized. Its TV to retained is ≤ U/(L+U) and to released is ≤ ε + (1−ε)U/(L+U). The caller supplies the evidence bounds. |
| `balanced_coupling_preserves_marginals` | `BalancedCoupling::table`, `transport` | For R > 0, integer masses dᵢ ≥ 1 summing to M, integer transfers 0 ≤ wᵢ ≤ dᵢ−1 and any permutation of states, interval overlap gives positive rows of total M and column totals Rdᵢ. Equal state weights recover the marginal. The score order and transfer choice remain free. |

### PriorFittedNetworkV2

| Theorem | Rust use | Assumptions and conclusion |
|---|---|---|
| `predictive_mixture_moments_and_affine` | `Conditioned::query_scales`, `Grid::moments` | For probability weights, real means and nonnegative variances, total variance is nonnegative and equals the second raw moment minus squared mean. For any offset c and scale s > 0, component means c+sμ and variances s²v give the same transformations of mixture moments. These identities require supplied finite moments. |
| `antithetic_orthonormal_cubature_moments` | `numerics::frame`, `directions`, `Projection::node` | A real k-by-d matrix Q with k > 0 and `QᵀQ = I` gives zero mean and identity second moment under equal weights on the 2k rows `±√k Qᵣ`. Apply in the retained coordinates. The result gives no higher-moment guarantee. |
| `variance_split_discarded_covariance_bound` | `BankPosterior::project`, `Process::project` | For any index set, finite vectors uᵢ = vᵢ + oᵢ with vᵢ orthogonal to every oⱼ, κ ≥ 0, 0 ≤ ρ ≤ 1 and arbitrary real diagonal dᵢ, `Dᵢ = (1−ρ)‖vᵢ‖² + ‖oᵢ‖²` is nonnegative. Restoring κDᵢ on the diagonal preserves each variance expression. Pairwise covariance loss is at most κ√(DᵢDⱼ) in magnitude. Numerical projections must meet the orthogonality premise. |
| `duplicate_latent_independent_emission_gap` | `JointPrediction::draw` versus `continuous_law` | A probability vector mixes state probability measures on one measurable space. Under every state, including zero-weight states, two square-integrable emissions are independent, have equal means and each has positive variance. The variance of their difference is the strictly positive average of the two variances summed per state. This rules out exact noiseless duplicates under these hypotheses. |
| `scale_mixture_second_and_fourth_moments` | `continuous.rs` · `ContinuousComponent`, `EllipticalMixture` | On a probability space, T is measurable, positive almost surely and square-integrable. Each Yᵢ and Yᵢ² is square-integrable. Conditional on T, assume zero means, second moments TCᵢⱼ and mixed fourth moments T²(CᵢᵢCⱼⱼ + 2Cᵢⱼ²) almost surely. Then E[T] > 0, covariance is E[T]Cᵢⱼ and squared-coordinate covariance is Var(T)CᵢᵢCⱼⱼ + 2E[T²]Cᵢⱼ². It is positive at Cᵢⱼ = 0 if both diagonals and Var(T) are positive. The conditional identities are hypotheses. |
| `gaussian_schur_projectivity` | `gp.rs` · `Gp::predict` | For any injection of query indices, finite context, fixed real blocks Kqq, Kqc and KccInv, arbitrary query mean and fixed context residuals, restriction commutes with the Schur mean and covariance formulas. Matrix algebra alone imposes no invertibility or PSD condition and supplies no validation of a solve. |
| `ar1_whitening_and_conditional_covariance` | `nonlinear.rs` · `Ar::objective`, `Node::predict` | On a probability space assume `abs(ρ) < 1`, σ² > 0, square-integrable e₀ and innovations, the pointwise recursion eₜ₊₁ = ρeₜ + ηₜ, Var(e₀) = σ²/(1−ρ²), Var(ηₜ) = σ², pairwise uncorrelated innovations uncorrelated with e₀, and conditional means zero and products σ²δₛₜ given e₀. Scaling the initial value by √(1−ρ²) and differencing gives covariance σ²I. Forecast errors have zero conditional means and the stated conditional and unconditional covariances. Whiteness here concerns moments. |
| `continuous_rank_coupling_preserves_marginals` | Continuous analogue of `BalancedCoupling` | For R > 0 and 0 ≤ λ ≤ 1, each density `1−λ + λR·1_[r/R,(r+1)/R)` is nonnegative and integrates to one on [0,1). The uniform state average is pointwise one even at internal boundaries. This is a rank-space result, separate from the integer transport proof. |
| `protected_mixture_log_regret_bound` | `EllipticalMixture::assemble` | For p₀ > 0, p₁ ≥ 0 and 0 ≤ η ≤ ηmax < 1, q = (1−η)p₀ + ηp₁ is positive and its log loss increases by at most −log(1−ηmax) relative to p₀. The inequality is pointwise where the baseline is positive. |
| `ar1_covariance_spectral_floor` | `Node::predict` · AR dyadic innovation split | For any n ≥ 0, real ρ and σ² ≥ 0, the chronological difference B and causal accumulation L are two-sided inverses. The squared norm bound `‖Bv‖² ≤ (1+abs(ρ))²‖v‖²` gives `uᵀCu = σ²‖Lᵀu‖² ≥ σ²‖u‖²/(1+abs(ρ))²` for C = σ²LLᵀ. The geometric quotient alone requires abs(ρ) ≠ 1. Row zero represents lead one. Fractional times and repeated rows need separate treatment. |
| `polynomial_kernel_psd` | `Candidates::discover`, `gp.rs` · `Kernel::covariance` | For d > 0, λ ≥ 0, any finite number of real d-vectors and any real weights, the quadratic form for `λ(1 + zᵢ·zⱼ/d)²` is nonnegative. This certifies the interaction term. The base kernel, empty-feature fallback and floating-point factorization are separate. |

For a centered scalar Gaussian scale mixture with conditional variance TC and
C > 0, the diagonal fourth moment is 3E[T²]C². Dividing by (E[T]C)² and
subtracting three gives **ExKurt(Y) = 3 Var(T) / E[T]²**. This consequence
requires a finite fourth moment and applies to a single common-scale law.

### PFN captured MIR

The [Anneal request](rust-verify/anneal/pfn/request.json) captures the eight
`u64`-input functions in [lib.rs](rust-verify/anneal/pfn/lib.rs), a copy of
`crates/numenomics-sbi/src/pfn_kernels.rs`. The [workflow](.github/workflows/verify.yml)
pins the local bytes to SHA-256
`777c70e3b8e58755476ac0bab619d2660381623ea0b7be7864bb79a2e9a31e89`.
The [proof](rust-verify/anneal/pfn/Proof.lean) checks returns against the
[models](rust-verify/anneal/pfn/Spec.lean) on every valid MIR entry, including
the failure branches. For the bounds below M = 2²⁴ and Dmax = 2M².

| Kernel and caller in `pfn.rs` | Exact return contract |
|---|---|
| `context_key` · `attention_keys` | True iff 0 < c < n, row < n and key < c. This checks one visibility edge. |
| `prefix_step` · `anchor` | True iff i < k ≤ M, lo ≤ hi ≤ M, lo = 0 when i = 0 and hi = M when i+1 = k. |
| `positive_endpoint` · `anchor` | For 0 < k ≤ M, i ≤ k and c ≤ M, returns i + floor((M−k)c/M). Otherwise returns M+1. |
| `mass_delta` · `anchor` | Returns hi−lo for lo < hi ≤ M and zero otherwise. |
| `owns_ticket` · `ticket` | True iff lo ≤ t < hi ≤ M. Adjacent valid intervals have disjoint ownership. |
| `conformal_rank` · `TrajectoryCalibrator::fit` | Returns n+1−floor((n+1)a/M) for 0 < n < 2³² and 0 < a < M, zero otherwise. |
| `tv_term` · `verify_finite_events` | For 0 < z,s ≤ M, n ≤ z and q ≤ s, returns the absolute difference between sn and qz. Otherwise returns Dmax+1. |
| `tv_accept` · `verify_finite_events` | True iff 0 < z,s ≤ M, 0 < b ≤ 32767, a ≤ b, d ≤ Dmax and bd ≤ 2asz. |

The caller must validate the witness, reduce the counts, sum the residuals
and check any omitted-evidence bound. Those loops, training, numerical
linear algebra, random streams and deployed binaries lie outside the capture.

## SOTA plan after 46702a0

These locations refer to `numenomics` commits `7a435b0` and `0956d8e` (`0956d8e933e5934c400986fa9cced76ab0f34f61`) after base `46702a0`.
Paths are relative to `crates/numenomics-vnext/src/sota/` unless stated otherwise.
The [geometry](lean/Cascade/LatentGeometry.lean), [sampling](lean/Cascade/PlanSampling.lean)
and [randomized WALNUTS](lean/Cascade/RandomizedWalnuts.lean) modules add 39 declarations to the
Cascade audit. Phase 1–3 counts stay unchanged.

The [Anneal SOTA proof](rust-verify/anneal/sota/Proof.lean) and [WALNUTS proof](rust-verify/anneal/walnuts/Proof.lean)
check eight [SOTA extracts](rust-verify/anneal/sota/lib.rs) and [WALNUTS/fold extracts](rust-verify/anneal/walnuts/lib.rs)
against separate MIR specifications ([sota/Spec.lean](rust-verify/anneal/sota/Spec.lean), [walnuts/Spec.lean](rust-verify/anneal/walnuts/Spec.lean)) with
`cargo-anneal 0.2.0-alpha.18`. CI recaptures these bodies on x86-64.
`deo_edge_tries` agrees with the parity count and composes across chunks.
`downstream_discovery_reserve` computes `300 + 32 * chains` modulo 2⁶⁴.
`stage0_fallback_allowance` caps the available amount at 32 before the
caller checks whether Stage 0 fits. It preserves any affordable reserve
and returns zero otherwise. `poll_stop_step` preserves a true latch for
either callback result. `walnuts_cap_halvings` caps the configured halving depth
at 10 and `walnuts_dyadic_steps` shifts `1_u32 << k` (`2^k ∈ [1, 1024]` after capping).
`fold_inside_step` and `fold_peaks_step` implement the 3-nat deadband state machine for
`repeated_planar_folds`. These contracts take context values and threshold comparisons
as inputs. The table also covers the surrounding scheduling and routing logic.

| Rust implementation | Lean result or Rust validation model | Contract and boundary |
|---|---|---|
| `plan.rs:553–703`, `cgtt.rs` forward and inverse latent maps | `LatentGeometry.split`, `cgtt`, `left_inverse`, `right_inverse`, `bijective`, `diagonal_whitening` | Split the stacked driver and noise coordinates, apply the latent triangular map, then reconstruct the orthogonal frame. The absent outer factor is the identity. Both affine matrices must be invertible. |
| `plan.rs:643–818`, `pullback`, `latent_target` | `composite_deriv`, `composite_vjp`, `pullback_density`, `pullback_score` and [geometry.rs](rust-verify/extracted/src/geometry.rs) | The exact view retains base provenance and both constant log determinants. The HMC view reports `Unnormalized`. Both retain the varying log Jacobian and its derivative. |
| `plan.rs:495–542,1341–1410`, `local_hessian_prewhitener` | `hessian_congruence`, `inverse_hessian_whitens` | Congruence holds wherever the gradient is differentiable. Whitening to identity at the anchor assumes an exact inverse factor. |
| `multichart_tail.rs:827–973`, `plan.rs:2300–2306,2378–2459,2642–2708` | `PlanSampling.deo_parity_compose`, `deo_edge_tries_add`, `deo_edge_tries_count`, [EdgePool and bridge_fallback](rust-verify/extracted/src/sota.rs) | Advance production chunk parity by completed rounds (burn-in phase two uses scheduled `phase1 & 1`), pool chunk/phase-two swap rates by per-edge attempts (top-level run diagnostics average per-chain rates equally) and check phase-two evidence before automatic selection. |
| `plan.rs:2526–2541,2590–2708` | `fixed_stride_stationary`, `budget_seven_bounds`, `stopping_time_bias`, `thin_for`, `Prefix` | Freeze the stride in 1–16 before production, carry the count across chunks and retain at most the requested prefix. See the [selection example](VNEXT_REPORT.md#sota-plan-after-46702a0). |
| `crates/numenomics-algo/src/nuts.rs:5882,6064–6202` | [nuts_until, production_rejects_until](rust-verify/extracted/src/sota.rs) | The first positive poll latches across search, retuning and production. Only completed operations commit, and an interrupted production transition rolls back `n_walnuts_reversibility_rejects`. |
| `crates/numenomics-algo/src/nuts.rs:4674–5036` | `RandomizedWalnuts` (`walnutsSoftAccept_*`, `exp_walnutsLogContinue`, `walnutsLevelProb_*`, `intervalRootedProb_*`, `biasedProgressive_labelled_flux_sym`, `deterministic_vs_randomized_hysteresis_witness`), [walnuts MIR unit](rust-verify/anneal/walnuts/Spec.lean) | Check the capped halving shift (`2^min(m, 10) ≤ 1024`), sixth-power level PMF normalization, coarse-only reversal ratios under symmetric selected-level acceptance, outward extension invariance of root-relative path ratios and pairwise merge flux symmetry on a fixed labelled block. Full randomized NUTS kernel invariance, symplectic integration error, U-turn stopping and floating-point rounding remain outside these proofs. |
| `plan.rs:1154–1204` | `RandomizedWalnuts` (`foldScan_deadband_no_split`, `quadratic_slice_superlevel_convex`, `foldScan_three_crossings_witness`), [walnuts MIR unit](rust-verify/anneal/walnuts/Spec.lean) and [bounded harnesses](rust-verify/kani/src/sota_kani.rs) | Check `fold_inside_step` and `fold_peaks_step` given Boolean threshold comparisons, deadband non-splitting when `below_low` stays false, convex superlevel sets along concave quadratic 1-D slices and a three-crossing sequence witness. Line sampling, top-level kernel routing and defensive bridge chart construction (`plan.rs:1786–1869,2538–2545`) remain outside these checks. |
| `plan.rs:1280–1370`, `discover.rs:941` onward | `downstream_discovery_reserve`, `discovery_allowance` and [bounded harnesses](rust-verify/kani/src/sota_kani.rs) | Model the integer share, full-stage gate and shared deadline status as inputs. Expiry skips discovery. The reserve protects downstream tuning and diagnostics. |
