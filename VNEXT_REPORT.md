# Cascade vNext findings and open obligations

The [specification map](VNEXT_SPEC_MAPPING.md) gives the Rust locations for each phase.
Findings describe the source at the listed revision. For the status of Rust defects D-1
through D-5 in v0.5.1 (`3b115b7`), see the [Rust notes](rust-verify-vnext/NOTES.md).

| Phase | Engine snapshot | Frozen specification | Audited declarations |
|---|---|---|---:|
| 1 | `fec635d` | [Phase1Spec](lean/CascadeVNext/Phase1Spec.lean) at `8bad104` | 92 |
| 2 | `25a7cae` | [Phase2Spec](lean/CascadeVNext/Phase2Spec.lean) at `dc7b532` | 112 |
| 3 | `e21a163` and later changes in the map | [Phase 3 audit](lean/CascadeVNext/Phase3Audit.lean) | 281 |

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

## Epistemic PFN

Of the 281 Phase 3 declarations, 26 concern `numenomics-sbi::pfn`.
[PriorFittedNetworkSpec](lean/CascadeVNext/PriorFittedNetworkSpec.lean) and
[PriorFittedNetwork](lean/CascadeVNext/PriorFittedNetwork.lean) cover 15 results
on scoring, mixtures and tickets. [PriorFittedNetworkV2](lean/CascadeVNext/PriorFittedNetworkV2.lean)
adds 11 on predictive moments, dependence and covariance. The
[specification map](VNEXT_SPEC_MAPPING.md#epistemic-pfn) lists every hypothesis,
Rust caller and captured return contract. The following distinctions matter for
using the results.

### What the released table represents

`model.rs` trains a smooth law in `loss_grad`. For finite context and outcome
distributions, `conditional_log_score` assumes strictly positive normalized
predictions. Only contexts of positive probability affect strict propriety.
`set_predict_equivariant` needs a summed context embedding, context-only
exponential attention (zero for empty context), a summary-only gate and
query-local emissions. It permits arbitrary query reindexing. A chronological
AR fit uses row order, so the set argument applies only to the specified
aggregation and prediction operations.

In `law.rs`, `JointPrediction` shares a state across the block.
`epistemic_projective` gives exact finite event marginals when the gate and
each conditional row are probability vectors and rows combine by conditional
products. `epistemic_covariance_sum` takes the corresponding off-diagonal
products of state means, arbitrary real contrast weights and nonnegative
finite conditional variances. It justifies the two sums in `linear_moments`.
`duplicate_latent_independent_emission_gap` explains a limitation of `draw`.
For a probability mixture, if in every state two emissions are independent,
square-integrable, equal in mean and both have positive variance, the variance
of their difference is positive. Even identical predictor inputs cannot force
the same noiseless latent draw under those assumptions.

For a continuous `Grid`, `bar_law` requires at least one bar, strictly increasing
edges, positive normalized masses, positive Lomax scales and integer orders
at least two. The CDF inverts quantiles on (0,1). Order two still allows
infinite variance. `crps_linear_piece` integrates arbitrary linear endpoint
values against a constant indicator on a nonnegative-width piece.
`crps_lomax_wing` integrates one tail with mass in [0,1], positive scale,
integer order ≥ 2 and nonnegative distance. These are the pieces in
`Marginal::crps`.

`partition_log_regret` separates mass error from within-cell error on a finite
measurable partition. It requires a nonnegative integrable unit target f,
positive normalized weights and nonnegative integrable unit cell densities
gᵢ supported on their cells and positive there wherever f is positive. For
their mixture q, f log f, f log q, f log(f/q) and each cell's f log gᵢ must
be integrable. A ticket-mass certificate alone leaves within-cell error open.
For fixed shift and positive scale, `positive_affine_predictive` transports
integrable densities, unit mass and a supplied quantile order relation.
It gives the log-scale loss correction at positive density, KL invariance
and linear CRPS scaling for integrable respective score integrands.

### Integer evidence and the eight MIR kernels

The [PFN request](rust-verify/anneal/pfn/request.json) captures the eight
`pfn_kernels.rs` functions in [the pinned extract](rust-verify/anneal/pfn/lib.rs).
[Anneal](rust-verify/anneal/pfn/Proof.lean) verifies scalar returns including
invalid-input branches. `context_key` checks a single edge of `attention_keys`.
The other seven functions connect to the following whole-table results with
M = 2²⁴.

- `prefix_step`, `positive_endpoint` and `mass_delta` serve `anchor`.
  `dyadic_anchor_simplex` needs 1 ≤ K ≤ M and monotone integer prefixes
  from zero to M. It guarantees positive differences summing to M with
  sub-ticket error relative to the adjusted integer construction.
  `unique_ticket` needs only strictly increasing anchors with these endpoints.
  It proves the half-open partition used by `owns_ticket` and its cell counts.
- `conformal_rank` serves `TrajectoryCalibrator::fit`.
  `dyadic_order_rank` proves rank agreement for 0 < n < 2³² and 0 < a < M
  at level a/M. It does not establish exchangeability of trajectories.
- `tv_term` and `tv_accept` serve `verify_finite_events`. For natural counts
  with positive totals S,Z and natural tolerance A/B with B > 0,
  `integer_tv_iff` equates the scaled inequality BD ≤ 2ASZ to the TV test.
  The caller must compute D over all bins. `omitted_family_tv` additionally
  needs normalized retained, omitted and released laws, retained evidence
  z ≥ L > 0, omitted evidence 0 ≤ u ≤ U and a retained TV bound ε in [0,1].
  The full bound is ε + (1−ε)U/(L+U). Establishing L and U remains external.

`balanced_coupling_preserves_marginals` covers the mathematics of `transport`
for R > 0, a state permutation, positive integer masses summing to the row
total and transfers between zero and mass minus one. The state average
recovers every cell. `continuous_rank_coupling_preserves_marginals` gives the
continuous counterpart for R > 0 and strength in [0,1] on half-open equal
rank cells under uniform state weights. Neither construction is an additional
captured MIR function.

### Continuous forecasts and dependence

`predictive_mixture_moments_and_affine` supports `Conditioned::query_scales`
for normalized nonnegative weights, real means, finite nonnegative variances
and a common positive affine scale. For signed states in `bank.rs`,
`antithetic_orthonormal_cubature_moments` requires k > 0 and orthonormal columns
with uniform weights on the 2k signed rows scaled by √k. It matches first
and second moments on those coordinates. For a split uᵢ = vᵢ + oᵢ with
every vᵢ orthogonal to every oⱼ, κ ≥ 0, retention ρ in [0,1] and any real
diagonal, `variance_split_discarded_covariance_bound` justifies restoring
discarded variance and bounds pairwise error. It leaves the numerical
orthogonalization in `BankPosterior::project` to the implementation.

For a centered component of `EllipticalMixture`,
`scale_mixture_second_and_fourth_moments` assumes a measurable, almost surely
positive, square-integrable scale T. Each Yᵢ and Yᵢ² is square-integrable.
Given T, means vanish, second moments equal TCᵢⱼ and mixed fourth moments
equal T²(CᵢᵢCⱼⱼ + 2Cᵢⱼ²). Even if Cᵢⱼ = 0, the squares have positive covariance
when both diagonals and Var(T) are positive. For a scalar Gaussian scale
mixture with C > 0 the fourth moment is 3E[T²]C², giving

$$
\mathrm{ExKurt}(Y) = \frac{3\,\mathrm{Var}(T)}{\mathbb{E}[T]^2}.
$$

This calculation requires finite fourth moments. It cannot be applied to an
arbitrary mixture of different locations. For the learned adjustment in
`EllipticalMixture::assemble`, `protected_mixture_log_regret_bound` needs
positive baseline value, nonnegative alternative and 0 ≤ η ≤ ηmax < 1.
With the 0.20 cap, the pointwise increase is at most −log(0.8).

### Chronology and discovery

`ar1_whitening_and_conditional_covariance` models `Ar::objective` and
`Node::predict` with square-integrable initial state and innovations,
the AR recursion, abs(ρ) < 1, σ² > 0 and initial variance σ²/(1−ρ²).
Innovations have variance σ², are pairwise uncorrelated and uncorrelated
with the initial state, and have conditional means zero and conditional
second moments σ²δₛₜ given that state. It proves covariance whitening
and conditional forecast moments.

`ar1_covariance_spectral_floor` needs only real ρ, σ² ≥ 0 and a finite
chronological prefix, possibly empty. Row h represents lead h+1.
For zero-based rows h,k the covariance used by the nonlatent AR branch is

$$
C_{hk}=\sigma^2\sum_{j=0}^{\min(h,k)}\rho^{h-j}\rho^{k-j}
=\sigma^2\rho^{|h-k|}\frac{1-\rho^{2(\min(h,k)+1)}}{1-\rho^2},
\qquad |\rho|\ne 1.
$$

The finite sum remains valid at unit roots. Differencing B undoes
accumulation L in both directions. Pairing Lᵀu
with Bu gives ‖u‖², so Cauchy–Schwarz and the norm bound on B give

$$
u^\top C u = \sigma^2\|L^\top u\|_2^2
\ge \frac{\sigma^2}{(1+|\rho|)^2}\|u\|_2^2.
$$

Thus the dyadic path can reserve δI with δ = σ²/(1+abs(ρ))² and project the
PSD remainder while the continuous path uses the full covariance. Distinct
integer leads give a principal submatrix. Duplicating a lead duplicates a
covariance row, so subtracting δ separately per copy can fail for δ > 0.
`Node::predict` subtracts δ when the two lead values match, including
off-diagonal copies of one lead. Fractional timestamps and numerical
factorization require independent checks.

For `Gp::predict`, `gaussian_schur_projectivity` commutes an injective query
restriction with conditioning for fixed real blocks, mean, finite context
and residuals. Whether the supplied inverse is correct is a separate
question. For `Kernel::Standardized`, `polynomial_kernel_psd` proves the
entrywise square of the constant-plus-normalized Gram matrix is PSD for
any real points and weights, dimension d > 0 and multiplier λ ≥ 0.
This includes the 0 and 0.5 interaction weights in `Candidates::discover`.
It leaves the base kernel and the zero-column fallback outside the proof.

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
