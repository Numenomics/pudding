# Conditional shells and the limits of radial correction

Follow-up to [Gaussian shells and Metropolis flow](SHELLS.md). Theory only. We want an independent proposal for a posterior whose thickness changes with position. A thin shell at a fixed radius can be the wrong geometry even after global whitening.

**Decision.** For a weak interaction, tilt the direction of a Gaussian draw using its transverse radius. For a strong interaction, change the conditional width itself. Fit weights over frozen alternatives using the same convex rejection loss. Keep a defensive component and correct with the complete mixture density. No pilot or method has been benchmarked here.

## How accurately must the width be fitted?

Consider an idealized hierarchy in an orthogonal frame. A driver A is standard normal. Given A=a the k remaining coordinates U are centered Gaussian with standard deviation exp(βa) in each direction. The proposal has the same driver law and slope b instead of β. Write Δ = β−b. Let α denote stationary acceptance of independent Metropolis proposals, including all proposals that keep the same physical point by chance.

Conditional on a, the Gaussian affinity (integral of the square root of the product of the densities) is

    [2 exp((β+b)a) / (exp(2βa)+exp(2ba))]^(k/2)
      = cosh(Δa)^(−k/2).

The joint affinity H is its expectation over A. The affinity of the two product laws π × q and q × π is H². Their overlap, the integral of the pointwise minimum, is α. Thus

    1 − √(1 − H⁴) ≤ α ≤ H².

The upper bound follows from min(f,g) ≤ √(fg). For the lower bound apply Cauchy–Schwarz to |√f−√g|(√f+√g) in the total variation integral. The following explicit bounds for k ≥ 2 follow without numerical integration.

- Since log cosh x ≤ x²/2, H ≥ E exp(−k Δ² A² / 4) = (1 + k Δ²/2)^(−1/2). Hence **α ≥ 1 − √(1 − (1+k Δ²/2)⁻²)**.
- Since cosh x ≥ 1+x²/2, Bernoulli's inequality gives cosh(Δa)^(k/2) ≥ 1+k Δ² a²/4. Bound the standard normal density by 1/√(2π) and integrate the resulting reciprocal quadratic. For Δ ≠ 0, **α ≤ min(1, 2π/(k Δ²))**. For Δ = 0 every move accepts.

These bounds give a scale for the fitting error. If √k |Δ| tends to zero then α tends to one. If it stays bounded, α is bounded away from zero. If it tends to infinity, α tends to zero. At fixed k the bounds can be loose. An alternative calculation gives KL(π ‖ q) = k [exp(2Δ²)−1]/2 by averaging conditional Gaussian KL. All statements here assume the axis, driver marginal, conditional center and common transverse shape are correct. A misaligned frame or a missing mode changes the problem.

A bounded tilt h ≤ C relative to q can multiply α by at most C. In each orientation of the accepted flow, only the proposal factor changes. Both terms in the minimum grow by at most C. Thus for h = 1+t s with |s| ≤ 1 and |t| ≤ 1, even the best correction has acceptance at most 4π/(k Δ²) in the mismatched example. If the width is badly wrong, fitting more bounded features under the same ceiling cannot fix it. This conclusion applies to acceptance, without predicting effective sample size or wall time.

## A bounded interaction with a provable local gain

Assume a known unit axis v, a fixed transverse dimension k ≥ 1 and a standard Gaussian reference. Let a = vᵀz, u = z−av and x = ‖u‖². Under the reference, a and x are independent and x has the chi-squared law on k degrees of freedom. The conditional shell is informative because x has conditional mean k exp(2βa) under the target.

A signed change in the likelihood near β = 0 is proportional to a(x−k). We want a bounded substitute that keeps its sign and analytically preserves the first two moments. Set

    g(x) = (x/k)^k exp(k−x),        B(x) = (x−k) g(x) / M,
    M = max over x ≥ 0 of |(x−k) g(x)|,
    s(z) = tanh(a) B(x),            h_t(z) = 1 + t s(z).

The maximum is positive and finite. Evaluate at x = k + 1/2 ± √(k+1/4) since the two interior extrema satisfy (x−k)² = x. The limits at zero and infinity are zero. In numerical code evaluate the log of g near its maximum with a stable log1p expansion and bound M conservatively. Analytic formulas alone do not certify floating-point rounding.

**Centering without quadrature.** Multiplication of the chi-squared density by g yields a constant times a gamma density with shape 3k/2 and rate 3/2, hence mean k. Therefore E B(x) = 0. Oddness in a normalizes h_t and keeps the full radius distribution unchanged. The change to E[a] vanishes by E B = 0. Reflections of transverse coordinates give zero change to E[u]. Global inversion z ↦ −z makes every quadratic change vanish. The tilted proposal has mean zero and covariance I. These are latent moments. Only an affine outer map automatically transfers them to physical moments.

**One-call draw.** Take z from the base. Keep it with probability (1+t s(z))/2 and otherwise replace it by z−2av. The two paths add to density h_t relative to the base. Evaluate the target only at the selected point and use the full independent Metropolis ratio. The normalized tilt is positive for |t| < 1. This correction only chooses the driver sign. It cannot change the absolute driver or transverse length, explaining the need for a different map at large mismatch.

**Strict local improvement.** Fix k. For the hierarchy above with base b = 0, write

    w_β = exp(−kβa + (1−exp(−2βa))x/2),      D = a(x−k).

Then w_β = 1 + βD + O(kβ²) in L¹ of the base. Indeed the second derivative is w_β a²[(exp(−2βa)x−k)² − 2 exp(−2βa)x]. Under the tilted target conditional on a, exp(−2βa)x is chi-squared with mean k and variance 2k. The integrated absolute second derivative is at most 4k. Taylor's integral remainder and Tonelli give the claimed bound.

For t = λβ with fixed λ, twice the stationary rejection probability divided by |β| tends, as β → 0 through nonzero values, to

    L(λ) = E |D₁ − D₂ − λ(s₁ − s₂)|,

where subscripts denote independent Gaussian draws. This follows by the L¹ expansion in both orientations of [the flow loss](SHELLS.md#a-fitting-loss-that-measures-rejected-moves), since s is bounded. D is continuous in distribution, symmetric about zero, and has positive probability in each open interval. Differentiating the limiting loss by dominated convergence gives

    L′(0) = −2 E[(2 F_D(D)−1) s] < 0.

The strict inequality holds because s and D have the same sign almost surely. Therefore some fixed λ > 0 and all sufficiently small nonzero β give higher stationary acceptance than t = 0. The comparison uses the correctly oriented axis and slope sign. The result holds under a common orthogonal rotation of the model and the feature. It gives no universal gain for an estimated direction or a finite pilot. The limiting calculation differentiates an absolute loss in D after taking a small-slope limit. Differentiating at β = 0 with a fixed nonzero proposal tilt would instead encounter a tie at every pair.

## If the mismatch is large, fit a conditional scale

For a frozen driver a ~ N(m,σ²) and independent standard normal ξ, consider

    u = c + B(a−m) + exp(b(a−m) − b²σ²) L ξ.

This is the single-driver version of the [015 conditional map](https://github.com/Numenomics/planning/blob/main/research/cascade-next/015/README.md#a-reference-with-computable-moments). The k-dimensional transverse factor L is nonsingular. The compensating term gives mean squared scale one. Thus E u = c, Cov(a,u) = σ² Bᵀ and Cov(u) = σ² BBᵀ + LLᵀ. The transverse log volume is log |det L| + k[b(a−m)−b²σ²]. The driver Gaussian is scored separately. For the ideal hierarchy choose m = 0, σ = 1, c = B = 0 and L = exp(b²) I to recover the earlier comparison. In physical space use the full change of variables.

**A four-gradient diagnostic.** Given a candidate axis, suppose the transverse log density has the form

    ℓ(a,u) = d(a) − exp(−2ba) (u−m(a))ᵀ H (u−m(a))/2

for a constant positive definite H. For any nonzero transverse vector u, with G the transverse gradient, let

    K(a,u) = uᵀ[G(a,−u) − G(a,u)]/2 = exp(−2ba) uᵀHu.

The unknown center cancels. Two driver levels ±h with h > 0 give b = [log K(−h,u)−log K(h,u)]/(4h). The same u must be used at both levels. This is a diagnostic after choosing a frame. It is related to the [earlier exponential-axis work](lean/CascadeVNext/ExponentialAxis.lean). A varying transverse shape can produce different slopes in different directions. Even a quartic perturbation can fool every fixed probe if supported elsewhere. Require positive finite responses, test another direction and scale, and retain Metropolis correction even on perfect agreement. A large eigenvalue of residual score covariance is a candidate axis heuristic only. Unrelated anisotropy can dominate it.

### Freeze a dictionary before estimating weights

Freeze normalized component densities qⱼ from the pilot, including a defensive component. Let q₀ here denote the **pilot mixture** Σ bⱼ qⱼ with all bⱼ > 0. Draw fresh independent pairs from this mixture. Cache w = p̃/q₀ and all component ratios qⱼ/q₀. Optimize the convex pair loss of [ShellFlow](lean/CascadeVNext/ShellFlow.lean) for h = Σ αⱼ qⱼ/q₀. Require αⱼ ≥ ε bⱼ for every j and Σ αⱼ = 1 if protecting the whole pilot mixture. Protecting only the defensive component gives a weaker guarantee. The coefficient search needs no further oracle calls after the cache is populated. The pilot calls, component densities and optimization still cost work.

Relative to q₀, h ≤ maxⱼ αⱼ/bⱼ. Escaping the bounded Gaussian correction relies on building better **components** before this fit. Changing weights cannot create a missing component. The proposal first and raw second moments are convex combinations of the corresponding component moments. Include the between-component mean term when converting to covariance. Score the entire frozen mixture in production. No model-specific coordinate information is assumed.

## What fitting the rejection loss guarantees

For normalized target π and proposal q let V = TV(π,q), with TV equal to one half the L¹ distance. Put m(x) = min(π(x),q(x)). Then ∫m = 1−V. The accepted flow density min(π(x)q(y),q(x)π(y)) dominates m(x)m(y). Integrating it over y gives at most m(x). Hence (1−V)² ≤ α ≤ 1−V, or

    V ≤ rejection ≤ 2V − V².

If a feasible proposal's **population** rejection is within η of the minimum, its TV distance is at most 2V*−(V*)²+η, with V* the best attainable TV distance in the family. For a finite pilot η is unknown without additional guarantees. A pilot that misses an entire mode can have low observed rejection. These bounds neither imply a spectral gap nor rule out disastrous tail residence times.

### The correct slope and its tie penalty

Take X,Y independent from the frozen base Q. Write w = p̃/q₀, Z = E_Q w, E_Q s = 0 and |s| ≤ 1. For h_t = 1+t s, set

    A = w(X)−w(Y),     B = w(X)s(Y)−w(Y)s(X).

Stationary acceptance is α(t) = 1 − E|A+tB|/(2Z). Define sign(0) = 0. For the non-tied part, exchange X and Y in one of the two terms to get

    D₀ = −E[sign(A) B]/(2Z) = E[s(X) w(Y) sign(w(X)−w(Y))]/Z
       = E_{X∼Q}[s(X) (2 F^mid_{π,w}(w(X)) − 1)].

Here F^mid_{π,w}(u) = Pr_{Y∼π}[w(Y)<u] + Pr_{Y∼π}[w(Y)=u]/2. The feature point comes from Q and the comparison point is weighted by the target. Reversing these roles gives the wrong derivative. For example take Q uniform on [0,1], w(x) = 3x² and s(x) = 2x−1. The correct expression integrates (2x−1)(2x³−1) to 3/10. Weighting the feature point by π and using the base rank gives 2/5.

The one-sided derivatives are

    α′(0+) = D₀ − T,       α′(0−) = D₀ + T,
    T = E[1{A=0} |B|]/(2Z).

Boundedness of s and integrability of w justify differentiation on each side. Since α is concave, a strict gain in either direction exists exactly when |D₀| > T, provided both coefficient signs are locally feasible. At equality the base already maximizes acceptance. If w = 1 and s is a fair sign, every pair ties, D₀ = 0 and α(t) = 1−|t|/2. Midranks alone miss the kink.

For independent pilot pairs the sign of a proposed change can be checked without knowing Z. Compare the absolute sum of sign(A) B with the sum of |B| over ties, then use the weighted median for the actual one-dimensional fit. The normalizer cancels only in the comparison. Freeze feature selection independently of the assessment stream.

A separate obstruction comes from symmetry. If a base-preserving reflection preserves w and reverses s, then α(t) = α(−t), so zero is a maximizer. In particular any odd feature is ineffective on a globally even target. The three-sign example in [SHELLS.md](SHELLS.md) is a stress case. It does not motivate fitting a fixed triple of axes to a generic funnel.

## How much misspecification can a gain tolerate?

Let α(π,q) denote stationary independence acceptance. Since 1−α is the TV distance between π × q and q × π, the reverse triangle inequality and the product bound give

    |α(π,q) − α(π′,q′)| ≤ 2 TV(π,π′) + 2 TV(q,q′).

Indeed, change one factor at a time in each product. Tensoring with a common probability law leaves TV unchanged. Suppose a proposal q beats a fixed base by a margin G > 0 on the ideal hierarchy. On a perturbed target π′ with an approximate proposal q′, its advantage over that same base is at least

    G − 4 TV(π,π′) − 2 TV(q,q′).

For two features with the same base Q and coefficient t, the last penalty equals |t| E_Q |s_v−s_v′|. For the smooth transverse feature this tends to zero as the estimated unit vector v′ approaches v, by dominated convergence. Thus for each fixed weak funnel with strict improvement there is a neighborhood of targets and axes with positive gain. Reverse the sign of t if the axis is reversed. The guarantee shrinks as G tends to zero. This argument establishes local robustness only. A pilot cannot infer a global TV upper bound on an opaque posterior from its sample cloud.

## Proof boundary and disposition

[ShellOverlap.lean](lean/CascadeVNext/ShellOverlap.lean) adds 12 public results. It proves the TV and rejection bounds for arbitrary finite normalized rational tables, the near-optimality implication, the pointwise ceiling, and algebraic steps for slope exchange, ties, mixture protection, symmetry, paired scores and the affinity comparison. It does not formalize Gaussian integration, derivatives under the integral, continuous measures, a fitted direction or floating-point accuracy. The conditional funnel bounds and strict local improvement above are analytic derivations.

The standalone command `lean CascadeVNext/ShellOverlap.lean` from the Lean directory uses Lean 4.36 and Std. An initial proof split failed at a zero slope and was repaired by separating the strictly positive case. The final source and its axiom audit passed on a standard Colab CPU, with only propext, Classical.choice and Quot.sound. No benchmark or pilot was run.

**Research choice.** Use the centered transverse feature to isolate the weak-coupling effect and the conditional scale map as the candidate for strong coupling. Keep an unmodified affine control, charge every axis and diagnostic probe, and report unknown-axis failures separately from results with a supplied axis. Any supplied axis belongs solely in a mathematical control. A physical sampler must infer it. The independent held-out likelihood families, missing modes, public Frontier and both parameterizations of the hierarchy panel remain necessary for generalization claims.
