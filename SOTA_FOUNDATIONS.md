# Cascade and referee theorem inventory

Seven modules contribute 127 of the 284 declarations in the [Cascade audit](lean/Cascade/Audit.lean).
The proofs use Lean and Mathlib v4.36.0 with `autoImplicit` and `relaxedAutoImplicit`
disabled. The audit permits `propext`, `Classical.choice` and `Quot.sound`.

## Where the proofs apply

In `numenomics` v0.5.1 (`3b115b7`), CGTT probes the score at finitely many points.
A failed probe can rule out a proposed Gaussian fiber. Passing every probe leaves
the global quadratic dependence on the fiber coordinates unproved.
[MultiDriverCgtt](lean/Cascade/MultiDriverCgtt.lean) assumes that structure for the
score identities and a conditional Gaussian density for the pullback factorization.
The inverse identities allow arbitrary mean and log-precision functions under the
stated frame conditions.

The [plan changes after `46702a0`](VNEXT_SPEC_MAPPING.md#sota-plan-after-46702a0)
wrap the stacked CGTT in two invertible affine maps. The inverse proofs need
no smoothness. The density and score formulas assume the stated derivatives
exist at the evaluation point. Identity curvature requires an exact local inverse
Hessian factor. Finite differences and eigenvalue clipping can change it.

The scheduling results count completed rounds. Fixed indices preserve a stationary
law before any selection on completion. The [budget example](VNEXT_REPORT.md#sota-plan-after-46702a0)
shows why selecting the last affordable draw can change that law.

In `apin/apin_eval/referee_v2.py`, the referee evaluates the functionals on
`ref_eval` and averages two contiguous blocks of length `floor(n/2)`, dropping
the last draw when n is odd. [RefereeRisk](lean/Cascade/RefereeRisk.lean) requires
unbiased, independent reference halves and the stated independence from the run.
Splitting a correlated sequence in two does not establish those assumptions.

## Results by module

| Method | Module | Theorems | Role |
| --- | --- | ---: | --- |
| M1. Multi-driver CGTT | [MultiDriverCgtt](lean/Cascade/MultiDriverCgtt.lean) | 24 | Inverses, precision interpolation, Gaussian pullback, Hessian commutators and score differences |
| M2. Split-harmonic flow | [SplitHarmonicWindow](lean/Cascade/SplitHarmonicWindow.lean) | 29 | Energy conservation, reversibility, antithetic variance bounds and the fixed-origin counterexample |
| M3 and L4. Tail maps and chart jumps | [MultiChartTailBridge](lean/Cascade/MultiChartTailBridge.lean) | 24 | Radial smoothness, mode-jump balance, zero-weight failure and pushforward Stein controls |
| Referee v2 | [RefereeRisk](lean/Cascade/RefereeRisk.lean) | 11 | Split-reference risk, cross-replicate squared bias, variance and shared-reference bias |
| SOTA geometry | [LatentGeometry](lean/Cascade/LatentGeometry.lean) | 13 | Affine composition, diagonal specialization, Jacobian, score and Hessian |
| SOTA scheduling | [PlanSampling](lean/Cascade/PlanSampling.lean) | 6 | DEO parity and attempts, stationary marginals and a stopping-time counterexample |
| Randomized WALNUTS and folds | [RandomizedWalnuts](lean/Cascade/RandomizedWalnuts.lean) | 20 | Sixth-power dyadic level PMF, coarse-only ratios, root-relative path invariance, hysteresis witness and planar fold deadband |
| Total | Seven modules | 127 | The other 157 declarations include anti-vacuity witnesses. |

## Radial smoothness at the shell

### SF-SOTA-1. The two-term Johnson–Geyer map is only $C^1$

For `radialFNaiveC1`, the outer branch
  $$f_{\text{naive}}(r) = r + \frac{e^{b(r - R)} - 1 - b(r - R)}{b^2} \quad (r > R)$$
has first derivative $f'_{\text{naive}}(r) = 1 + \frac{e^{b(r - R)} - 1}{b}$ for $r > R$, whose right-hand derivative at $r = R^+$ is $e^{0} = 1$, whereas the left-hand second derivative at $r = R^-$ is $0$.
The two derivatives disagree at the join, as proved in [`radialFNaiveC1Deriv_not_differentiableAt_R`](lean/Cascade/MultiChartTailBridge.lean#L262).

The corrected map `radialF` subtracts the quadratic Taylor term.
  $$f(r) = \begin{cases} r & r \le R \\ r + \dfrac{e^{b(r - R)} - 1 - b(r - R) - \frac{1}{2}(b(r - R))^2}{b^2} & r > R \end{cases}$$

For $r > R$ the derivatives are
  - $f'(r) = 1 + \frac{e^{b(r-R)} - 1 - b(r-R)}{b}$ for $r > R$ ($f'(R) = 1$, $f'(r) \ge 1$ everywhere),
  - $f''(r) = e^{b(r-R)} - 1$ for $r > R$ ($f''(R) = 0$, continuous across $r = R$).

Lean proves `ContDiff ℝ 2 (radialF R b)` in [`radialF_contDiff_two`](lean/Cascade/MultiChartTailBridge.lean#L230) and strictly monotone in [`radialF_strictMono`](lean/Cascade/MultiChartTailBridge.lean#L245).

In v0.5.1, `multichart_tail.rs` implements the quadratic subtraction
`exp(u) - 1 - u - u²/2` and uses `exp(u) - 1 - u` in the derivative. For
`0 < u < 1e-3` it evaluates both remainders by Taylor series to reduce cancellation.
The smoothness proof concerns the exact formula. It gives no floating-point error bound.

## Theorem inventory

### 1. [`lean/Cascade/MultiDriverCgtt.lean`](lean/Cascade/MultiDriverCgtt.lean) (`Cascade.MultiDriverCgtt`)

| Theorem | Line | Statement Summary |
| --- | ---: | --- |
| `cgtt_left_inverse` | [L51](lean/Cascade/MultiDriverCgtt.lean#L51) | `cgttLatentInv (cgttLatentFwd x) = x` for arbitrary `meanFn, logPrecFn` when `Qᵀ * Q = 1` |
| `cgtt_right_inverse` | [L69](lean/Cascade/MultiDriverCgtt.lean#L69) | `cgttLatentFwd (cgttLatentInv y) = y` for arbitrary `meanFn, logPrecFn` when `Q * Qᵀ = 1` |
| `cgtt_latent_bijective` | [L92](lean/Cascade/MultiDriverCgtt.lean#L92) | `Function.Bijective (cgttLatentFwd meanFn logPrecFn Q)` |
| `frameDecomp_frameRecomp` | [L122](lean/Cascade/MultiDriverCgtt.lean#L122) | `frameDecomp W_a W_b (frameRecomp W_a W_b x) = x` for orthonormal `[W_a, W_b]` |
| `frameRecomp_frameDecomp` | [L135](lean/Cascade/MultiDriverCgtt.lean#L135) | `frameRecomp W_a W_b (frameDecomp W_a W_b θ) = θ` under `W_a W_aᵀ + W_b W_bᵀ = 1` |
| `cgtt_ambient_left_inverse` | [L146](lean/Cascade/MultiDriverCgtt.lean#L146) | Ambient `cgttAmbientInv (cgttAmbientFwd z) = z` |
| `cgtt_ambient_right_inverse` | [L158](lean/Cascade/MultiDriverCgtt.lean#L158) | Ambient `cgttAmbientFwd (cgttAmbientInv θ) = θ` |
| `cgtt_ambient_bijective` | [L170](lean/Cascade/MultiDriverCgtt.lean#L170) | `Function.Bijective (cgttAmbientFwd W_a W_b meanFn logPrecFn Q)` |
| `twoBranchLogPrec_eq_log` | [L188](lean/Cascade/MultiDriverCgtt.lean#L188) | `twoBranchLogPrec = log(exp(ℓ_A) + exp(ℓ_B))` |
| `twoBranchPrec_eq_add` | [L194](lean/Cascade/MultiDriverCgtt.lean#L194) | `exp(twoBranchLogPrec) = exp(ℓ_A) + exp(ℓ_B)` |
| `twoBranchScale_sq_inv` | [L200](lean/Cascade/MultiDriverCgtt.lean#L200) | `(exp(-twoBranchLogPrec / 2))² = (exp(ℓ_A) + exp(ℓ_B))⁻¹` |
| `cgtt_jacobian_prod` | [L210](lean/Cascade/MultiDriverCgtt.lean#L210) | `∏ j, exp(-logPrecFn a j / 2) = exp(-(∑ j, logPrecFn a j) / 2)` |
| `cgtt_jacobian_prod_pos` | [L218](lean/Cascade/MultiDriverCgtt.lean#L218) | `0 < ∏ j, exp(-logPrecFn a j / 2)` (independent of `meanFn`) |
| `prod_stdNormalPdf_eq_gaussStd` | [L228](lean/Cascade/MultiDriverCgtt.lean#L228) | `∏ j, stdNormalPdf (eps j) = gaussStd m eps` |
| `condGaussQuadForm_eq` | [L251](lean/Cascade/MultiDriverCgtt.lean#L251) | Ambient precision quadratic form `⟨b - Q m(a), Q diag(e^{ℓ(a)}) Qᵀ (b - Q m(a))⟩` matches diagonal sum |
| `cgtt_cond_gauss_pullback_factor` | [L283](lean/Cascade/MultiDriverCgtt.lean#L283) | **B1-T2**: `(pA a * condGaussDensity ...) * J = pA a * ∏ j, stdNormalPdf (eps j)` |
| `diagonal_commute` | [L332](lean/Cascade/MultiDriverCgtt.lean#L332) | Any two diagonal matrices over `ℝ` commute |
| `hessian_commutator_transverse_block` | [L343](lean/Cascade/MultiDriverCgtt.lean#L343) | `Qᵀ (Hi Hj - Hj Hi) Q = (Aᵀ Hi Q)ᵀ (Aᵀ Hj Q) - (Aᵀ Hj Q)ᵀ (Aᵀ Hi Q)` |
| `hessian_commutator_transverse_block_of_diagonal` | [L367](lean/Cascade/MultiDriverCgtt.lean#L367) | Diagonal transverse-block specialization of commutator cancellation |
| `hessian_commutator_transverse_kernel` | [L383](lean/Cascade/MultiDriverCgtt.lean#L383) | Explicit 4-condition transverse nullspace `(Hi Hj - Hj Hi) *ᵥ (Q *ᵥ v) = 0` |
| `gaussFiber_second_diff` | [L500](lean/Cascade/MultiDriverCgtt.lean#L500) | `U(a, y + u) + U(a, y - u) - 2 U(a, y) = ⟨u, H_yy(a) u⟩` |
| `hasFDerivAt_gaussFiberPotential_y` | [L521](lean/Cascade/MultiDriverCgtt.lean#L521) | Exact Fréchet derivative `D_y U(a, y)[v] = ⟨b(a) + H_yy(a) y, v⟩` for symmetric `H_yy(a)` |
| `gaussFiberGradY_second_diff_zero` | [L589](lean/Cascade/MultiDriverCgtt.lean#L589) | Pure fiber second difference of `∇_y U` vanishes identically (`= 0`) |
| `gaussFiberGradA_second_diff` | [L600](lean/Cascade/MultiDriverCgtt.lean#L600) | Pure fiber second difference of `∇_a U` equals `k ↦ ⟨u, (∂_{a_k} H_yy(a)) u⟩` (independent of `y`) |

### 2. [`lean/Cascade/SplitHarmonicWindow.lean`](lean/Cascade/SplitHarmonicWindow.lean) (`Cascade.SplitHarmonicWindow`)

| Theorem | Line | Statement Summary |
| --- | ---: | --- |
| `harmonicStep_energy_invariant` | [L54](lean/Cascade/SplitHarmonicWindow.lean#L54) | Exact `½ p'² + ½ ω² q'² = ½ p² + ½ ω² q²` for all `h : ℝ` |
| `harmonicStep_zero` | [L68](lean/Cascade/SplitHarmonicWindow.lean#L68) | `harmonicStep ω 0 qp = qp` |
| `harmonicStep_add` | [L74](lean/Cascade/SplitHarmonicWindow.lean#L74) | Exact group law `harmonicStep ω h₂ (harmonicStep ω h₁ qp) = harmonicStep ω (h₁ + h₂) qp` |
| `harmonicStep_inv` | [L88](lean/Cascade/SplitHarmonicWindow.lean#L88) | Exact inverse `harmonicStep ω (-h) (harmonicStep ω h qp) = qp` |
| `harmonicStep_momFlip_conj` | [L93](lean/Cascade/SplitHarmonicWindow.lean#L93) | `R ∘ H_ω(h) ∘ R = H_ω(-h)` |
| `harmonicStep_time_reversible` | [L100](lean/Cascade/SplitHarmonicWindow.lean#L100) | `(R ∘ H_ω(h))² = id` |
| `harmonicMat_det` | [L110](lean/Cascade/SplitHarmonicWindow.lean#L110) | `(harmonicMat ω h).det = 1` |
| `harmonicStep_eq_lin` | [L124](lean/Cascade/SplitHarmonicWindow.lean#L124) | `harmonicStep ω h = harmonicStepLin ω h` |
| `harmonicStep_hasFDerivAt` | [L128](lean/Cascade/SplitHarmonicWindow.lean#L128) | `HasFDerivAt (harmonicStep ω h) (harmonicStepLin ω h) qp` |
| `harmonicStepLin_det` | [L145](lean/Cascade/SplitHarmonicWindow.lean#L145) | `(harmonicStepLin ω h).det = 1` |
| `resKick1D_momFlip_conj` | [L164](lean/Cascade/SplitHarmonicWindow.lean#L164) | `R ∘ kick(h) ∘ R = kick(-h)` |
| `resKick1D_inv` | [L170](lean/Cascade/SplitHarmonicWindow.lean#L170) | `kick(-h) ∘ kick(h) = id` |
| `resKick1D_reversible` | [L175](lean/Cascade/SplitHarmonicWindow.lean#L175) | `(R ∘ kick(h))² = id` |
| `splitHarmonicStep_momFlip_conj` | [L179](lean/Cascade/SplitHarmonicWindow.lean#L179) | `R ∘ Φ_split(h) ∘ R = Φ_split(-h)` |
| `splitHarmonicStep_inv` | [L195](lean/Cascade/SplitHarmonicWindow.lean#L195) | `Φ_split(-h) ∘ Φ_split(h) = id` |
| `splitHarmonicStep_reversible` | [L203](lean/Cascade/SplitHarmonicWindow.lean#L203) | `(R ∘ Φ_split(h))² = id` for arbitrary residual force `g` |
| `splitHarmonicStep_iterate_reversible` | [L208](lean/Cascade/SplitHarmonicWindow.lean#L208) | `(R ∘ Φ_split(h)^[n])² = id` for arbitrary trajectory length `n` |
| `harmonicStepVec_energy_invariant` | [L244](lean/Cascade/SplitHarmonicWindow.lean#L244) | `d`-dimensional multi-mode harmonic energy conservation |
| `splitHarmonicStepVec_reversible` | [L251](lean/Cascade/SplitHarmonicWindow.lean#L251) | `d`-dimensional split-harmonic reversibility with `Cascade.momFlip` and `Cascade.kickMap` |
| `inner_abs_le_one` | [L310](lean/Cascade/SplitHarmonicWindow.lean#L310) | Cauchy–Schwarz bound `abs(∑ m, u i m * u j m) ≤ 1` |
| `antitheticKernel_nonneg` | [L325](lean/Cascade/SplitHarmonicWindow.lean#L325) | `0 ≤ P i j` for `η ∈ [0, 1]` |
| `antitheticKernel_row_sum` | [L336](lean/Cascade/SplitHarmonicWindow.lean#L336) | `∑ j, P i j = 1` for `w`-centered features |
| `antitheticKernel_detailed_balance` | [L357](lean/Cascade/SplitHarmonicWindow.lean#L357) | `w i * P i j = w j * P j i` |
| `antitheticKernel_quadForm_eq` | [L368](lean/Cascade/SplitHarmonicWindow.lean#L368) | `∑ i j, w i f i P i j f j = (∑ i, w i f i)² - η ∑ m, (∑ i, w i f i u i m)²` |
| `antitheticKernel_variance_dominance` | [L410](lean/Cascade/SplitHarmonicWindow.lean#L410) | Loewner dominance `⟨f, P f⟩_w ≤ (𝔼_w[f])²` |
| `antitheticKernel_lag1_cov_nonpos` | [L421](lean/Cascade/SplitHarmonicWindow.lean#L421) | Non-positive lag-1 autocovariance for all observables `f` |
| `fixedOriginWindow2_violates_detailed_balance` | [L446](lean/Cascade/SplitHarmonicWindow.lean#L446) | **Counterexample**: fixed-origin `L = 2` violates detailed balance whenever `H(z₁) ≠ H(z₀)` and `Phi(z₁) ≠ z₀` |
| `fixedOriginWindow2_concrete_counterexample` | [L465](lean/Cascade/SplitHarmonicWindow.lean#L465) | Explicit bijective witness on `ℝ × ℝ` violating detailed balance |
| `randomOriginWindow2_detailed_balance` | [L498](lean/Cascade/SplitHarmonicWindow.lean#L498) | Random origin `J ~ Unif{0, 1}` restores exact Boltzmann detailed balance |

### 3. [`lean/Cascade/MultiChartTailBridge.lean`](lean/Cascade/MultiChartTailBridge.lean) (`Cascade.MultiChartTailBridge`)

| Theorem | Line | Statement Summary |
| --- | ---: | --- |
| `radialF_at_R` | [L59](lean/Cascade/MultiChartTailBridge.lean#L59) | `radialF R b R = R` |
| `radialFDeriv_at_R` | [L62](lean/Cascade/MultiChartTailBridge.lean#L62) | `radialFDeriv R b R = 1` |
| `radialFDeriv2_at_R` | [L65](lean/Cascade/MultiChartTailBridge.lean#L65) | `radialFDeriv2 R b R = 0` |
| `radialFDeriv_ge_one` | [L69](lean/Cascade/MultiChartTailBridge.lean#L69) | `1 ≤ radialFDeriv R b r` for all `r : ℝ` |
| `radialFDeriv2_eq_max` | [L81](lean/Cascade/MultiChartTailBridge.lean#L81) | `radialFDeriv2 R b r = exp(b * max 0 (r - R)) - 1` |
| `radialFDeriv2_continuous` | [L91](lean/Cascade/MultiChartTailBridge.lean#L91) | `Continuous (radialFDeriv2 R b)` across all of `ℝ` |
| `radialFDeriv_eq_max` | [L98](lean/Cascade/MultiChartTailBridge.lean#L98) | Closed-form `max`-representation of `radialFDeriv` |
| `radialFDeriv_continuous` | [L110](lean/Cascade/MultiChartTailBridge.lean#L110) | `Continuous (radialFDeriv R b)` across all of `ℝ` |
| `radialF_hasDerivAt` | [L159](lean/Cascade/MultiChartTailBridge.lean#L159) | `HasDerivAt (radialF R b) (radialFDeriv R b r) r` for all `r : ℝ` |
| `radialFDeriv_hasDerivAt` | [L195](lean/Cascade/MultiChartTailBridge.lean#L195) | `HasDerivAt (radialFDeriv R b) (radialFDeriv2 R b r) r` for all `r : ℝ` |
| `radialF_contDiff_two` | [L230](lean/Cascade/MultiChartTailBridge.lean#L230) | $C^2$ smoothness `ContDiff ℝ 2 (radialF R b)` |
| `radialF_strictMono` | [L245](lean/Cascade/MultiChartTailBridge.lean#L245) | Strict monotonicity `StrictMono (radialF R b)` |
| `radialFNaiveC1Deriv_not_differentiableAt_R` | [L262](lean/Cascade/MultiChartTailBridge.lean#L262) | **Spec Finding Counterexample**: naive 2-term formula fails twice-differentiability at `r = R` |
| `modeJumpAlpha_indep_phi` | [L316](lean/Cascade/MultiChartTailBridge.lean#L316) | Latent density `φ(z)` cancels identically from `modeJumpAlpha` for `φ(z) > 0` |
| `modeJump_detailed_balance` | [L333](lean/Cascade/MultiChartTailBridge.lean#L333) | `Π_β(j, z) K(j, k) α_β(j, k, z) = Π_β(k, z) K(k, j) α_β(k, j, z)` |
| `modeJumpKernel_row_sum` | [L357](lean/Cascade/MultiChartTailBridge.lean#L357) | Row-stochasticity `∑ k, modeJumpKernel ... j k = 1` |
| `modeJumpKernel_detailed_balance` | [L377](lean/Cascade/MultiChartTailBridge.lean#L377) | Full transition-matrix detailed balance w.r.t. `augWeight` |
| `modeJumpKernel_invariant` | [L389](lean/Cascade/MultiChartTailBridge.lean#L389) | Global stationarity of `augWeight` under `modeJumpKernel` |
| `modeJump_zero_weight_flux_zero` | [L405](lean/Cascade/MultiChartTailBridge.lean#L405) | **Counterexample**: `w k = 0` forces identically zero flux and zero off-diagonal entry probability into basin `k` |
| `pushforward_stein_unbiased` | [L428](lean/Cascade/MultiChartTailBridge.lean#L428) | `∫ z, (h (T z) - ψ z) ∂μ = ∫ θ, h θ ∂(Measure.map T μ)` for `∫ ψ = 0` |
| `sq_integral_ne_integral_sq_of_symmetric_pos_var` | [L439](lean/Cascade/MultiChartTailBridge.lean#L439) | `(∫ z, z ∂μ)² ≠ ∫ z, z² ∂μ` for any zero-mean positive-second-moment measure |
| `rademacherMeasure_isProbability` | [L450](lean/Cascade/MultiChartTailBridge.lean#L450) | `IsProbabilityMeasure rademacherMeasure` |
| `rademacherMeasure_symmetric` | [L457](lean/Cascade/MultiChartTailBridge.lean#L457) | `Measure.map (-·) rademacherMeasure = rademacherMeasure` |
| `rademacher_sq_integral_ne_integral_sq` | [L468](lean/Cascade/MultiChartTailBridge.lean#L468) | Concrete Rademacher witness: `∫ z = 0`, `∫ z² = 1`, `(∫ z)² ≠ ∫ z²` |

### 4. [`lean/Cascade/RefereeRisk.lean`](lean/Cascade/RefereeRisk.lean) (`Cascade.RefereeRisk`)

| Theorem | Line | Statement Summary |
| --- | ---: | --- |
| `split_ref_cross_algebra` | [L35](lean/Cascade/RefereeRisk.lean#L35) | `(q - a)(q - b) = (q - p)² - (q - p)(a - p) - (q - p)(b - p) + (a - p)(b - p)` |
| `single_ref_sq_algebra` | [L41](lean/Cascade/RefereeRisk.lean#L41) | `(q - a)² = (q - p)² - 2(q - p)(a - p) + (a - p)²` |
| `cross_replicate_algebra` | [L46](lean/Cascade/RefereeRisk.lean#L46) | `(q₁ - a)(q₂ - b) = (q₁ - p)(q₂ - p) - (q₁ - p)(b - p) - (a - p)(q₂ - p) + (a - p)(b - p)` |
| `split_ref_cross_unbiased` | [L90](lean/Cascade/RefereeRisk.lean#L90) | `𝔼[(Q - A)(Q - B)] = 𝔼[(Q - p)²]` under independent unbiased reference halves |
| `single_ref_sq_biased` | [L125](lean/Cascade/RefereeRisk.lean#L125) | `𝔼[(Q - A)²] = 𝔼[(Q - p)²] + 𝔼[(A - p)²]` |
| `single_vs_split_ref_bias_gap` | [L149](lean/Cascade/RefereeRisk.lean#L149) | Exact excess `Var(A)` and strict overestimation when `Var(A) > 0` |
| `cross_replicate_ustat_eq_sq_bias` | [L167](lean/Cascade/RefereeRisk.lean#L167) | `𝔼[(Q₁ - A)(Q₂ - B)] = (𝔼[Q₁] - p)²` |
| `cross_replicate_ustat_of_identDistrib` | [L209](lean/Cascade/RefereeRisk.lean#L209) | `IdentDistrib Q₁ Q₂ μ μ` specialization of the U-statistic identity |
| `mse_eq_bias_sq_add_var` | [L219](lean/Cascade/RefereeRisk.lean#L219) | `𝔼[(Q - p)²] = (𝔼[Q] - p)² + 𝔼[(Q - 𝔼[Q])²]` |
| `within_run_variance_isolation` | [L242](lean/Cascade/RefereeRisk.lean#L242) | `𝔼[(Q₁ - A)(Q₁ - B)] - 𝔼[(Q₁ - A)(Q₂ - B)] = Var(Q₁)` |
| `shared_ref_cross_replicate_biased` | [L258](lean/Cascade/RefereeRisk.lean#L258) | **Counterexample**: shared reference `A` yields `𝔼[(Q₁ - A)(Q₂ - A)] = (𝔼[Q₁] - p)² + Var(A)` |

### 5. [`lean/Cascade/LatentGeometry.lean`](lean/Cascade/LatentGeometry.lean) (`Cascade.LatentGeometry`)

| Theorem | Line | Statement summary |
| --- | ---: | --- |
| `solve_apply` | [L44](lean/Cascade/LatentGeometry.lean#L44) | The inverse affine solve recovers the input. |
| `apply_solve` | [L48](lean/Cascade/LatentGeometry.lean#L48) | Applying the affine map after its solve recovers the point. |
| `diagonal_whitening` | [L53](lean/Cascade/LatentGeometry.lean#L53) | Coordinate scaling, transpose scaling, division and the product of the scales agree with the dense diagonal matrix. |
| `left_inverse` | [L76](lean/Cascade/LatentGeometry.lean#L76) | Undo the outer map, transport and inner map in reverse order. |
| `right_inverse` | [L80](lean/Cascade/LatentGeometry.lean#L80) | The forward map reconstructs the original target point. |
| `bijective` | [L84](lean/Cascade/LatentGeometry.lean#L84) | The two inverse identities give a bijection for any middle equivalence, including `cgtt`. |
| `affine_deriv` | [L90](lean/Cascade/LatentGeometry.lean#L90) | The derivative of the affine map is its linear factor. |
| `composite_deriv` | [L94](lean/Cascade/LatentGeometry.lean#L94) | The Fréchet derivative has matrix `L_pre J L` for the supplied transport derivative `J`. |
| `composite_vjp` | [L107](lean/Cascade/LatentGeometry.lean#L107) | The base score pulls back through the three transposes in reverse order. |
| `hessian_congruence` | [L122](lean/Cascade/LatentGeometry.lean#L122) | The derivative of the prewhitened gradient has matrix `L_preᵀ H L_pre`. |
| `pullback_density` | [L134](lean/Cascade/LatentGeometry.lean#L134) | Restoring both affine log determinants yields the base density times the absolute determinant of the composite derivative. |
| `pullback_score` | [L150](lean/Cascade/LatentGeometry.lean#L150) | Include the varying log-Jacobian gradient before the inner transpose. Constant offsets have zero derivative. |
| `inverse_hessian_whitens` | [L168](lean/Cascade/LatentGeometry.lean#L168) | An exact factor of the inverse Hessian makes the congruence equal to the identity at the anchor. |

### 6. [`lean/Cascade/PlanSampling.lean`](lean/Cascade/PlanSampling.lean) (`Cascade.PlanSampling`)

| Theorem | Line | Statement summary |
| --- | ---: | --- |
| `deo_parity_compose` | [L11](lean/Cascade/PlanSampling.lean#L11) | Advancing parity twice agrees with advancing by the total completed rounds. |
| `deo_edge_tries_add` | [L14](lean/Cascade/PlanSampling.lean#L14) | Per-edge attempt counts add across arbitrary chunk splits with carried parity. |
| `deo_edge_tries_count` | [L20](lean/Cascade/PlanSampling.lean#L20) | The ceiling or floor formula equals the sum of the round-by-round parity indicators. |
| `fixed_stride_stationary` | [L30](lean/Cascade/PlanSampling.lean#L30) | A common marginal update fixing the initial law preserves it at every fixed stride index. |
| `budget_seven_bounds` | [L45](lean/Cascade/PlanSampling.lean#L45) | At cost `2 + Xᵢ`, budget seven covers two steps and cannot cover four. |
| `stopping_time_bias` | [L56](lean/Cascade/PlanSampling.lean#L56) | The realized endpoint is one on 10 of 16 fair paths. The fixed second draw is one on eight. |

### 7. [`lean/Cascade/RandomizedWalnuts.lean`](lean/Cascade/RandomizedWalnuts.lean) (`Cascade.RandomizedWalnuts`)

| Theorem | Line | Statement summary |
| --- | ---: | --- |
| `walnutsSoftAccept_at_zero` | [L56](lean/Cascade/RandomizedWalnuts.lean#L56) | Zero energy error gives unit acceptance probability. |
| `walnutsSoftAccept_pos` | [L60](lean/Cascade/RandomizedWalnuts.lean#L60) | Sixth-power soft acceptance is strictly positive for all inputs. |
| `walnutsSoftAccept_le_one` | [L65](lean/Cascade/RandomizedWalnuts.lean#L65) | Sixth-power soft acceptance never exceeds one. |
| `one_sub_walnutsSoftAccept` | [L70](lean/Cascade/RandomizedWalnuts.lean#L70) | Closed form `(e / δ)^6 / (1 + (e / δ)^6)` for level continuation. |
| `one_sub_walnutsSoftAccept_pos` | [L78](lean/Cascade/RandomizedWalnuts.lean#L78) | Positive error and tolerance yield strictly positive continuation probability. |
| `exp_walnutsLogContinue` | [L83](lean/Cascade/RandomizedWalnuts.lean#L83) | Exponentiating `-log(1 + exp(6(log δ - log e)))` equals `1 - a(e, δ)`. |
| `walnutsLevelProb_nonneg` | [L110](lean/Cascade/RandomizedWalnuts.lean#L110) | Each dyadic level probability is nonnegative when `aⱼ ∈ [0, 1]`. |
| `walnutsLevelProb_sum_eq_one` | [L142](lean/Cascade/RandomizedWalnuts.lean#L142) | Level probabilities over `0 .. K` with fallback `1` at `K` sum to one. |
| `walnutsLevelProb_coarse_ratio` | [L159](lean/Cascade/RandomizedWalnuts.lean#L159) | Time-symmetric acceptance at the chosen level cancels, leaving only `j < k` coarse ratios. |
| `walnutsLevelProb_zero_ratio` | [L176](lean/Cascade/RandomizedWalnuts.lean#L176) | Macro-step acceptance (`k = 0`) has unit reverse-to-forward ratio with zero reverse trials. |
| `intervalRootedProb_step` | [L191](lean/Cascade/RandomizedWalnuts.lean#L191) | Shifting the root across edge `i` swaps `fwd i` for `rev i`. |
| `intervalRootedProb_extend_right_rel_root` | [L238](lean/Cascade/RandomizedWalnuts.lean#L238) | Extending an orbit on the right leaves all existing root-relative weights invariant. |
| `intervalRootedProb_extend_left_rel_root` | [L249](lean/Cascade/RandomizedWalnuts.lean#L249) | Extending an orbit on the left leaves all existing root-relative weights invariant. |
| `intervalRootedProb_outward_right_step` | [L259](lean/Cascade/RandomizedWalnuts.lean#L259) | Advancing the right boundary updates the boundary ratio by `rev b / fwd b`. |
| `intervalRootedProb_outward_left_step` | [L289](lean/Cascade/RandomizedWalnuts.lean#L289) | Advancing the left boundary updates the boundary ratio by `fwd a / rev a`. |
| `biasedProgressive_labelled_flux_sym` | [L322](lean/Cascade/RandomizedWalnuts.lean#L322) | Cross-subtree biased-progressive Boltzmann flux is symmetric under labelled path weights. |
| `deterministic_vs_randomized_hysteresis_witness` | [L350](lean/Cascade/RandomizedWalnuts.lean#L350) | Witness where threshold WALNUTS rejects backward while sixth-power WALNUTS stays positive both ways. |
| `foldScan_deadband_no_split` | [L382](lean/Cascade/RandomizedWalnuts.lean#L382) | Hysteresis deadband prevents extra peak counts without dropping below the trough threshold. |
| `quadratic_slice_superlevel_convex` | [L397](lean/Cascade/RandomizedWalnuts.lean#L397) | Concave quadratic 1-D slices have convex superlevel sets, excluding interior troughs. |
| `foldScan_three_crossings_witness` | [L431](lean/Cascade/RandomizedWalnuts.lean#L431) | Alternating three-fold ridge sequence reaches peak count three. |
