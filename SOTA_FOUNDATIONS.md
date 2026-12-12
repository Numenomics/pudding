# SOTA Foundations — Lean 4 Theorem Inventory

This document records the Lean 4 (`v4.36.0`, Mathlib `v4.36.0`, `autoImplicit = false`, `relaxedAutoImplicit = false`) formalization of the mathematical foundations and counterexamples supporting the four new SOTA method pillars in `Cascade` and the `apin` Referee v2 anti-gaming spine.

All **88 new theorems** across 4 modules are compiled and axiom-audited under `Cascade` (`lake build Cascade` + `lake env lean Cascade/Audit.lean`), with **zero `sorry`**, **zero `admit`**, **zero `axiom`**, **zero forbidden tokens**, and **strictly standard axioms** (`[propext, Classical.choice, Quot.sound]`).

---

## Summary by Pillar

| Pillar | Module | Theorems | Role |
| --- | --- | ---: | --- |
| Track M1 — Multi-Driver CGTT & Hessian Commutator Algebra | [`lean/Cascade/MultiDriverCgtt.lean`](lean/Cascade/MultiDriverCgtt.lean) | 24 | Block-triangular bijectivity, `logaddexp` precision interpolation, B1-T2 pullback factorization, commutator rank-`≤ 2r` transverse cancellation & kernel, Gaussian-fiber score second differences |
| Track M2 — Frozen DPLR Split-Harmonic Flow & Antithetic Windowed Orbit | [`lean/Cascade/SplitHarmonicWindow.lean`](lean/Cascade/SplitHarmonicWindow.lean) | 29 | Unconditional 1D & `d`-D harmonic energy conservation, unit Jacobian determinant, symmetric residual kick reversibility, antithetic orbit kernel positivity/stochasticity/reversibility/Loewner variance dominance, fixed-origin `j = 0` counterexample & random-origin restoration |
| Track M3 & L4 — $C^2$ Tail Lightening, Multi-Chart Mode-Jump Bridge & Pushforward Stein | [`lean/Cascade/MultiChartTailBridge.lean`](lean/Cascade/MultiChartTailBridge.lean) | 24 | Genuine $C^2$ Johnson–Geyer radial map (`ContDiff ℝ 2`, strict monotonicity) + Spec Finding counterexample for the naive $C^1$ formula, fixed-`z` mode-jump detailed balance & zero-weight floor counterexample, pushforward Stein control-variate unbiasedness & Rademacher Jensen-gap counterexample |
| `apin` Referee v2 — Split-Reference Risk & Bias–Variance U-Statistic | [`lean/Cascade/RefereeRisk.lean`](lean/Cascade/RefereeRisk.lean) | 11 | Split-reference MSE unbiasedness vs single-reference `Var(A)` bias, cross-replicate U-statistic squared-bias isolation, within-run variance separation, shared-reference row-coupling bias counterexample |
| **Total** | **4 new modules (+ `Cascade.lean`, `Cascade/Audit.lean`)** | **88** | **Audited alongside all 157 prior `Cascade` theorems (245 total in `Audit.lean`)** |

---

## Spec Finding Caught by Formalization

### SF-SOTA-1: Naive 2-Term Johnson–Geyer Radial Map Is Only $C^1$, Not $C^2$

- **Naive draft formula (`radialFNaiveC1`)**:
  $$f_{\text{naive}}(r) = r + \frac{e^{b(r - R)} - 1 - b(r - R)}{b^2} \quad (r > R)$$
  has first derivative $f'_{\text{naive}}(r) = 1 + \frac{e^{b(r - R)} - 1}{b}$ for $r > R$, whose right-hand derivative at $r = R^+$ is $e^{0} = 1$, whereas the left-hand second derivative at $r = R^-$ is $0$.
  Proved impossible to be twice differentiable at $r = R$ in [`radialFNaiveC1Deriv_not_differentiableAt_R`](lean/Cascade/MultiChartTailBridge.lean#L262).
- **Genuine $C^2$ Johnson–Geyer formula (`radialF`)**:
  Subtracting the quadratic Taylor term $-\frac{(b(r - R))^2}{2}$ gives:
  $$f(r) = \begin{cases} r & r \le R \\ r + \dfrac{e^{b(r - R)} - 1 - b(r - R) - \frac{1}{2}(b(r - R))^2}{b^2} & r > R \end{cases}$$
  with exact derivatives:
  - $f'(r) = 1 + \frac{e^{b(r-R)} - 1 - b(r-R)}{b}$ for $r > R$ ($f'(R) = 1$, $f'(r) \ge 1$ everywhere),
  - $f''(r) = e^{b(r-R)} - 1$ for $r > R$ ($f''(R) = 0$, continuous across $r = R$).
  Proved genuinely `ContDiff ℝ 2 (radialF R b)` in [`radialF_contDiff_two`](lean/Cascade/MultiChartTailBridge.lean#L230) and strictly monotone in [`radialF_strictMono`](lean/Cascade/MultiChartTailBridge.lean#L245).
- **Implementation action**: Rust tail-lightening code in Track M3 MUST use the 3-term subtraction `exp(u) - 1 - u - u^2 / 2` (and `exp(u) - 1 - u` in the first derivative) to avoid a unit Hessian discontinuity on the shell `‖z‖ = R`.

---

## Complete Theorem Inventory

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
| `inner_abs_le_one` | [L310](lean/Cascade/SplitHarmonicWindow.lean#L310) | Cauchy–Schwarz bound `|∑ m, u i m * u j m| ≤ 1` |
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
| `radialF_contDiff_two` | [L230](lean/Cascade/MultiChartTailBridge.lean#L230) | Genuine $C^2$ smoothness `ContDiff ℝ 2 (radialF R b)` |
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

---

## Colab Verification Log Summary

Verified on a clean Google Colab High-RAM CPU runtime (`leanprover/lean4:v4.36.0`, Mathlib cache via `lake exe cache get`):

1. `lake build Cascade.MultiDriverCgtt Cascade.SplitHarmonicWindow Cascade.MultiChartTailBridge Cascade.RefereeRisk` — **0 errors, 0 warnings** (`18267 jobs`, exit `0`).
2. `lake build Cascade` — **Build completed successfully** (`18332 jobs`, exit `0`).
3. `lake env lean Cascade/Audit.lean` — **245/245 audited declarations** (157 existing + 88 new) depend strictly on `[propext, Classical.choice, Quot.sound]`, exit `0`.
4. Forbidden-token audit (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `opaque`, `implemented_by`, `extern`, `maxHeartbeats`) — **0 hits** across all new modules.
