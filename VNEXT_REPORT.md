# Cascade vNext findings and open obligations

The [specification map](VNEXT_SPEC_MAPPING.md) gives the Rust locations for each phase.
Findings describe the source at the listed revision. For the status of Rust defects D-1
through D-5 in v0.5.1 (`3b115b7`), see the [Rust notes](rust-verify-vnext/NOTES.md).

| Phase | Engine snapshot | Frozen specification | Audited declarations |
|---|---|---|---:|
| 1 | `fec635d` | [Phase1Spec](lean/CascadeVNext/Phase1Spec.lean) at `8bad104` | 92 |
| 2 | `25a7cae` | [Phase2Spec](lean/CascadeVNext/Phase2Spec.lean) at `dc7b532` | 112 |
| 3 | `e21a163` and later changes in the map | [Phase 3 audit](lean/CascadeVNext/Phase3Audit.lean) | 255 |

## 4. Spec findings and edge cases

F-1 through F-10 refer to `fec635d`. The named Lean results establish mathematical claims.
Observations about implementation behavior come from the Rust source.

### F-1. Candidate allocation

With `ρ₁ = (1+χ²)/(K+χ²)`, refreshing all K candidates costs `C + K`. The optimum is
`1 + √(2(1+χ²)(C+1))` (`sqrt_alloc_exact`). The rule in `cap.rs:1514–1522` used C
instead of C+1 even though the incumbent was reevaluated. C applies when its value is
cached (`sqrt_alloc_fresh`). For integer counts, add a fresh candidate exactly when
`ab > m(m+1)`, where a is the fixed cost and `b = 2(1+χ²)`. For `ab = 1.2`, rounding
the real optimum up gives two fresh candidates and one costs less.

### F-2. Sticky release rates

The frozen statement uses `stickyRate` directly, giving face factor `(κ₀/s)^|S|`.
Rust multiplies by speed (`spdmp.rs:615–616,1314–1325`). Substituting `s·κ₀` reconciles
the conventions. `ising_face_flux_balance_engine` proves the speed-independent weight
`κ₀^|S| exp(h|S| + J·edges(S))`.

### F-3. Cell allocation

Theorem A chooses a method per cell by minimizing `σ√c` and allocates in proportion to
`σ/√c`. Phase 1 used one method and Theorem B's width allocation (`cert_core.rs:604–627`).

### F-4. CAP defensive weight

`CapBlockProposal::new` allowed zero despite the default 0.05. At zero the neural proposal
alone can have unbounded weights. `cap_weight_bounded` requires `λ > 0` and `f ≤ C·q_def`
for the Student-t component. The bound `L_max/λ` requires a prior component.

### F-5. Failed evaluations

`run_theorem_b_stratified` counted failed evaluations in the denominator while adding zero
to the sum (`cert_core.rs:651–653`). This biases the estimate downward when the cell has
a positive lower bound. Such failures need to be reported.

### F-6. Gaussian normalization

IR used `0.918_938_533_204_672_8` for `HALF_LN_2PI`. The certificate crates used
`0.918_938_533_204_672_7`, one ULP lower.

### F-7. Cell-mass enclosure

`cell_mass_enclosure` and `tv_cells` use real arithmetic. Rounded constants entered point
intervals, the tilt, mean and limits used nearest rounding, and `m_lower` and `box_gap`
used ordinary sums (`enclosure.rs:813–994`, `cert_core.rs:523–530`). A rigorous TV
certificate needs outward rounding throughout. The verifier's `1e-11` tolerance and
the assumption that platform `exp` is accurate to eight ULP remain separate conditions.

### F-8. Work ratio

`work_ratio_clamp` justifies clamping to `root_r`. The reported `2p/d_c` describes
the interior optimum and can differ from realized work after clamping.

### F-9. Windowed scheduling

The scheduler selects two-hop independent local minima (`spdmp.rs:994–1041`).
The classical `lookahead_bound` alone cannot justify its execution order. See F-17.

### F-10. Boundary cases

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

## 13. Phase 2 spec findings

F-11 through F-18 refer to `25a7cae`.

### F-11. Completion can select favorable estimates

`smc_tempered_unbiased` gives the normalizer at a fixed terminal temperature. Reporting
only islands that reach β = 1 can select on ancestor counts, leapfrog costs and the
budget left by earlier islands. At depth zero, conditioning on a positive estimate
inflates its mean by `1/(1 − p₀ⁿ)`. Dropping pairs that miss `max_iters` similarly
conditions the coupled estimate. See `completion_conditioning_biased` for a two-point
witness. Reserve a full pass before it starts and report the fraction censored.

### F-12. Host energy precision

`from_f64_exact_iff` requires an exactly representable residual. The input
`1 + 2⁻²⁴ + 2⁻⁵²` loses precision under every round-to-nearest conversion
(`from_f64_truncates`). Host HMC can avoid that loss by subtracting energies in f64.

### F-13. Double-float comparison

Both `quick_two_sum` calls require a magnitude ordering. Even under `Dekker.DfContract`,
`df_add_error_identity` retains two rounding errors. `df_lt_exact_of_small_error` requires
their effect to be smaller than the difference. Single-float inputs have exact results.
In an informal 24-bit example, `(1, −1)` and `(2⁻²⁶, 0)` meet both contracts but subtract
to zero, so the comparison misses a strict inequality.

### F-14. Suwa–Todo balance

The row and column sums hold for any ordering of nonnegative weights. Putting the
largest first matters for rejection-free operation. The Gibbs fallback detects numerical
error beyond `1e-9 · total` and also preserves the target.

### F-15. CDO sweep

The ordinal and categorical kernels run in sequence between steps of lengths `jit`
and `1 − jit`. This schedule lacks palindrome symmetry. `cdo_sweep_invariant`
establishes invariance, which suffices for sampling.

### F-16. Mapping corrections

* The wall chart `ndt = min_rt - exp(u)` does not occur in the Rust at `25a7cae`. The code
  uses `ndt = min_rt · sigmoid(h)` (`planner/walls.rs`), which maps onto `(0, min_rt)`. The
  exponential chart maps onto `(-∞, min_rt)` and would admit negative non-decision times.
  Both are proved: `exp_wall_*` as stated, and `wall_ilt_*` for the chart in the code.
* `tce/poe_bridge.rs` does not exist; the bridge is `tce/poe.rs`.
* `bias_correction_weight` takes `(t, k, m, lag)`, not `(k, m, L, t)`.

### F-17. Ordered commits

`sched_round_eq_sequential` justifies snapshot evaluation on disjoint closed neighborhoods.
Rescheduling reads two hops away. On the path `0 - 1 - 2 - 3`, commits can interfere
(`sched_two_hop_read_noncommute`). The engine commits in time order and rolls back stale
heap choices. Parallel commits would need stronger separation, such as three-hop independence.

### F-18. Remaining assumptions and edge cases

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

## 16. Notes for Phase 3

The [Phase 3 mapping](VNEXT_SPEC_MAPPING.md#phase-3) records later special cases,
including split-pilot conditioning and a two-component Dirichlet identity. Applying
these results to a production route still requires checking its hypotheses.

- Establish normalization of the general PoE conditional and invariance of the actual
  HMC, ordinal and categorical kernels, including early exits.
- Extend bounded meeting times to random meeting times under the integrability
  conditions of Jacob, O'Leary and Atchadé. Check completion separately from pilot independence.
- Determine whether normalized double-float inputs always satisfy `DfContract`.
  The unscaled split overflow in D-4 is a separate range problem.

## SOTA plan after 46702a0

The [plan mapping](VNEXT_SPEC_MAPPING.md#sota-plan-after-46702a0) covers 39 new
Cascade results (`7a435b0` and `0956d8e`) and the [Rust checks](rust-verify/NOTES.md#sota-plan-models).

### Exact and sampling pullbacks

Write `ξ = c + Ly`, `θ = c_pre + P T(ξ)` and `J = DT(ξ)`. The public log
density is `log p(θ) + log |det J| + log |det P| + log |det L|`. It preserves
the base normalization status, even when the base is unnormalized. Internal
HMC drops the two affine constants to protect precision in energy differences.
Both views have score `Lᵀ(JᵀPᵀ ∇log p(θ) + ∇ξ log |det J|)`.

The prewhitened gradient has derivative `Pᵀ H P`. If `P Pᵀ` exactly inverts
the local curvature, the transformed curvature at that anchor is the identity.
Finite differences, spectral clipping and numerical factorization in discovery
can change this equality. Orthogonality at an anchor alone gives no global
guarantee about the fitted fibers.

### Endpoint selection under a budget

Let X₀ through X₃ be independent fair bits. Pay `2 + Xᵢ` before advancing to
Xᵢ₊₁. Seven evaluations buy two steps on every path. They buy a third exactly
when at most one of the first three bits is one. Four steps cost at least eight.
Consider returning X₁ and the last affordable draw. Among the 16 equally likely
paths, six end at X₂ = 1 and four end at X₃ = 1. The second returned bit is
therefore one with probability 5/8. A fixed second index X₂ gives 8/16.

Choosing a stride before production and carrying the transition count across
chunks preserves the unconditional marginal at each fixed index under a
stationary law. For a random pilot choice the same argument requires stationarity
conditional on that choice. Filtering draws or runs by budget survival still
needs its own analysis.

### Cancellation and diagnostics

In production chunks, only committed DEO rounds advance parity; in burn-in,
phase two starts from the scheduled phase-one parity `phase1 & 1`. For an odd
number of completed rounds in a chunk, edges matching the chunk's starting
parity receive one more attempt. Within-chain production chunk pooling and
phase-two burn-in pooling therefore weight each edge by its actual attempt
count (while top-level run diagnostics average the resulting per-chain summary
rates equally across chains). In automatic mode, a nonempty second burn-in
phase needs at least one chain to finish it. For burn-in of four or more rounds,
missing edge evidence or a minimum swap or cold move rate below 0.02 also
triggers fallback to NUTS.

The pretrained NUTS loop latches a stop even if the callback fires once.
A stopped search uses the fallback step size, and an interrupted transition
contributes neither an adaptation update, a draw nor a reversibility rejection count.
In randomized WALNUTS (`0956d8e`), sixth-power dyadic acceptance replaces the hard
threshold check so coarse-to-fine curvature hysteresis no longer forces subtree
rejections; root-relative log path ratios (`log_path_minus` / `log_path_plus`)
telescope along outward extensions without rescaling completed subtrees. Raw and prewhitened
discovery share a deadline. With `avail = warm_left.saturating_sub(300 + 32*chains)`,
full discovery caps its share at `avail`. Raw stage zero alone gets at most
`min(32, avail)`. Fewer than 32 available evaluations skip discovery, and the
prewhitened retry requires the full gate. On planar targets (`d = 2`), the 3-crossing
slice detector uses a 3-nat hysteresis deadband (`anchor - 6` to `anchor - 3`) so
noise near a single contour cannot split it into extra peaks. The [validation models](rust-verify/extracted/src/sota.rs)
check the decision arithmetic given poll results and gate inputs. Timing,
concurrency and the upstream evaluator remain outside their scope.
