# Spec mapping: `lean/CascadeVNext/Phase1Spec.lean` ↔ Rust ↔ `CASCADE_VNEXT_DESIGN.md`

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
