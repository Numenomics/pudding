# Learning a proposal on Gaussian shells

Theory for Cascade vNext. No sampler measurements. This note asks what a frozen proposal can learn from the radius of a whitened draw and what it will miss even if the radius is modeled perfectly.

**Decision after the [conditional shell analysis](CONDITIONAL_SHELLS.md).** Keep the spread of the radius. A bounded tilt is a useful control for small discrepancies. For strong changes of width, fit a conditional scale before optimizing mixture weights. Keep the final Metropolis test and the unchanged base as a control. Computing both members of a symmetric pair is a useful mathematical reference. There is a sharp limit on its benefit per density call.

## Which shell?

Let x = T(z) be a frozen invertible map into the unconstrained parameters. Use the standard Gaussian law Q on z. Include the forward Jacobian in

    w(z) = p̃(T(z)) |det DT(z)| / φ(z),       Z = E_Q w ∈ (0,∞).

Here p̃ is the unnormalized physical density and φ the standard Gaussian density. The transformed probability law is w dQ / Z. The identities also work for other base laws with the appropriate density ratio. All tuning below ends before production. Condition on the frozen pilot throughout.

Under Q, write z = R U. Direction U is uniform on the sphere and independent of R. The volume factor r^(d−1) gives a radius density proportional to r^(d−1) exp(−r²/2). Its mode is √(d−1) for d > 1, though the density in Cartesian coordinates peaks at zero. Also E R² = d and Var(R²) = 2d. Thus R/√d concentrates near one. The absolute spread of R remains of order one. Fixing R = √d makes the proposal singular and destroys all radial uncertainty.

This law belongs to the reference. For example, a Student distribution represented by a Gaussian divided by an independent √(V/ν), with V chi-squared on ν degrees of freedom, retains a random limiting relative radius √(ν/V) for fixed ν. A funnel can change its transverse radius by orders of magnitude. An unconditional Gaussian shell is a poor assumption for both.

### Use probability, not Euclidean width, as the radial coordinate

Let S = F_d(R²), with F_d the chi-squared CDF. Under Q, S is uniform on (0,1). A bin Iᵢ of length bᵢ costs the same base probability in any dimension for the same bᵢ. Give it probability aᵢ with Σ aᵢ = 1 and aᵢ ≥ ε bᵢ for a fixed 0 < ε ≤ 1. Draw a bin, S uniformly inside it, R from the inverse CDF and U independently. The tilted proposal has density h dQ where h = aᵢ/bᵢ. Include the two end intervals. In particular S near one remains possible.

The reference mean stays zero. For squared-radius endpoints lᵢ,uᵢ the covariance contribution of bin i after weighting is

    (aᵢ/bᵢ) [F_{d+2}(uᵢ) − F_{d+2}(lᵢ)] I.

Indeed s times the chi-squared density with d degrees of freedom equals d times the density with d+2, and E[UUᵀ] = I/d. This supplies analytic first and second moments for [control variates](CASCADE.md#experiment-015--gaussian-reference-and-residual-estimates) through any common affine T. A nonlinear T needs separate moment calculations or latent controls. Never add a second radial Jacobian to h, which is already relative to Q.

## A fitting loss that measures rejected moves

For independent proposals h dQ, require h ≥ ε and E_Q h = 1. Given the current x and proposed y in latent coordinates, the two unnormalized flows relative to Q × Q are

    F = w(x) h(y),       B = w(y) h(x).

Accept with probability min(1,B/F) when F > 0. Start at positive target mass, reject zero target mass and guard nonfinite arithmetic. The accepted flow is min(F,B) in both directions. The missing mass stays at the incumbent. This gives invariance. Convergence from arbitrary starts still needs the usual support and ergodicity conditions.

At stationarity the rejection rate is exactly

    R(h) = E_{X,Y iid Q} |w(X)h(Y) − w(Y)h(X)| / (2Z).             (1)

The forward rejected flow is F−min(F,B). Add its reverse and divide by two. The expectation is over two independent **base** draws, so the loss can be fitted without posterior training draws or a known Z. A common multiplicative scale on all w cancels. Arbitrary HMC warmup positions cannot be silently substituted for Q draws.

There is a second use. Suppose an observable f has known proposal mean m_h. Let X be the stationary incumbent, Y the proposal and X′ the post-decision state. The estimate f(X′)−f(Y)+m_h equals m_h plus C = 1{reject}(f(X)−f(Y)). For finite second moments,

    E[C²] = E_{Q×Q} (f(X)−f(Y))² |F−B| / (2Z).                  (2)

The same identity holds for squared vector norms. For a proposal family preserving m_h, minimizing (2) minimizes the single-step variance of that estimate because E[C] is fixed. For general h it minimizes the uncentered correction moment. Neither statement controls serial covariance, initialization bias or the error of posterior draws.

### A one-parameter fit without an iterative optimizer

Choose a bounded, centered feature s with |s| ≤ 1 and E_Q s = 0. Set h_t = 1+t s, |t| ≤ 1−ε. Use independent base pairs and a nonnegative symmetric cost D, either one for (1) or the squared difference for (2). For each pair form

    A = w(x) − w(y),       B₁ = w(x)s(y) − w(y)s(x).

The empirical objective is Σ D |A + t B₁|. For B₁ ≠ 0 this is weighted absolute distance to −A/B₁ with weight D|B₁|. Terms with B₁ = 0 are constant. Take a weighted median, then project onto the allowed interval. Prefer zero when the minimizer is nonunique and contains zero. If all weights vanish, leave t = 0. The fitting cost for n pairs is 2n target calls plus O(n log n) sorting and O(n) storage. Reuse the same base ratios for every prespecified feature. Take log-domain precautions for nearly equal terms, extreme weights, quantile endpoints and median ties. Per-pair rescaling without compensating the pair weight changes the objective.

For frozen components the same loss is convex in mixture weights, since each flow is linear in those weights. This does not imply convexity in the transport or feature directions. Fit and check on disjoint base pairs. An unseen mode can defeat either set. A sample average over independent pairs estimates the numerator at fixed t. Minimizing it on those pairs introduces selection optimism. Without a tail condition, even a fresh finite check cannot bound the missed mass.

**Protection.** At every pair of states the accepted flow is at least ε min(w(x),w(y)). Thus every nonnegative squared-difference integral against this flow is at least ε times its base counterpart. In particular the stationary reversible Dirichlet form and right spectral gap are bounded below by the same fraction of the base values, when those quantities are defined. A zero base gap remains uninformative. There is no universal speedup or protection against a poor base. This comparison assumes independent proposals, the same target and a frozen tilt. It does not compare the wall time to HMC.

## A failure invisible to radial diagnostics

For d ≥ 3 let A = +1 on the inner half of reference probability (S < 1/2), −1 outside. In any fixed orthonormal frame set B = sign(z₁z₂z₃). Consider the positive target ratio

    w(z) = 1 + δ A B,       0 < δ < 1.

Signs on measure-zero boundaries are immaterial. A and B are independent fair signs under Q. Since E[B | R] = 0 and E[A | U] = 0, the target has exactly the reference radius law **and** the reference direction law. Even conditional on the absolute coordinate magnitudes, every pair of signs is uniform. The mean is zero and covariance is I. Yet E_target[AB] = δ. A diagnostic that reports either marginal, or just first and second moments, will miss the entire interaction.

For any radial h, the event AB = +1 is independent of the radius under Q, so E[h | AB] = 1. In (1), condition on AB = +1 for X and −1 for Y. The expected signed flow difference is 2δ. The reverse pairing gives −2δ. Each occurs with probability 1/4. Jensen gives R(h) ≥ δ/2. The constant tilt attains the bound. The same proof rules out improvement by a purely directional tilt. A joint tilt h = 1 + δ AB instead accepts every proposal when δ ≤ 1−ε. Here w is discontinuous across the cuts. It is an adversarial control for density-based methods, not a smooth gradient benchmark.

### Draw from the joint tilt using one proposal evaluation

Suppose J is an involution preserving Q, with s(Jz) = −s(z). Draw Z₀ from Q. Return Z₀ with probability (1+t s(Z₀))/2 and JZ₀ otherwise. The two paths to z contribute (1+t s(z))/2 each relative to Q. This draws exactly from h_t dQ in real arithmetic. Only the chosen point needs a target evaluation if s uses the frozen fit alone. Cache its w and h on acceptance, retain the previous values on rejection.

For the example above flip one sign. More generally, use a bounded feature odd in each of three orthogonal coordinate signs. It may depend on the radius and absolute magnitudes. Its tilt preserves every first and second latent moment, since a monomial of degree at most two leaves at least one of the three signs unpaired. A smooth version multiplies a bounded smooth function of R² by three tanh terms on orthogonal projections. That version need not preserve the angular marginal. It retains sign symmetry for sampling and the moment identities.

The three-sign example is a stress test. It gives no reason to guess three special axes in a real posterior. Orthogonal frames must be fixed from target-agnostic randomness or a separate pilot. The one-call property disappears if choosing the sign requires a second exact target evaluation.

### A cheaper candidate for a first comparison

Start with one unit vector v and s(z) = A(R) sign(vᵀz). Define J as reflection through vᵀz = 0. Reflection and the projection cost O(d). With the same half-mass cutoff c = F_d⁻¹(1/2), the proposal moments are

    E_h z = t v √(2/π) [2 F_{d+1}(c) − 1],       E_h zzᵀ = I.

The second identity follows by inversion z ↦ −z. For the first, the mean is parallel to v. Weighting the chi radius law by R and normalizing shifts d to d+1, and E[R] E|vᵀU| = √(2/π). Use the shifted proposal mean for the 015 control, and subtract its outer product for the covariance. In particular (2) alone cannot prove a variance improvement for a linear observable with this feature.

A low-cost heuristic for v is the direction of Σ w(zᵢ) A(Rᵢ) Uᵢ on a separate base pilot. It targets a change of average direction across the two radial halves. Under a ratio 1 + δ A(R) sign(vᵀz), its population vector equals δ E|U₁| v by symmetry. Its length is O(|δ|/√d) whereas the root mean square fluctuation of an average of n bounded-weight unit vectors can be O(1/√n). Even in this favorable example, finding an unknown direction at fixed signal can cost order d observations. The vector vanishes in the three-sign counterexample. Do not select an arbitrary axis in response to a near-zero signal. Fit the feature, estimate its coefficient, and assess it on separate streams. When the evidence is weak retain the base and count the pilot cost.

## What if both points are evaluated?

Here J can also exchange inner and outer radii by S ↦ 1−S at fixed direction. It must preserve Q. A naive reflection of R about √d generally fails this test. Handle the measure-zero origin and quantile endpoints explicitly.

For a proposed orbit {z,Jz}, evaluate both ratios a = w(z), b = w(Jz). Use the average M = (a+b)/2 as the target-to-base ratio on the quotient by J. Propose a fresh orbit from the base each step and accept it with min(1,M_new/M_old). A zero-mass candidate is rejected. Initialize with positive M and cache the current pair. Given the retained orbit, choose the actual state with probabilities a/(a+b), b/(a+b). Alternatively integrate any observable f over those two points using the same weights. The quotient law is correct because Q is invariant under J, and the conditional probabilities restore the two target masses. Resampling the sign even when the orbit stays put is allowed. The conditional expectation removes within-orbit noise for an estimator. It is not a posterior draw.

**Sharp cost bound.** For two independent base orbits with values (a,b) and (c,d), define

    O = [min(a,c)+min(a,d)+min(b,c)+min(b,d)]/4,
    P = min((a+b)/2,(c+d)/2).

Then O ≤ P ≤ 2O. The first inequality is concavity of min. For the second, assume a+b ≤ c+d. For each x in {a,b}, min(x,c)+min(x,d) ≥ min(x,c+d) = x. Sum and divide by two. The other order is symmetric. Averaging over the orbits and dividing by Z gives the same bounds on stationary acceptance. Equal weights within each pair attain the lower bound. Pairs (a,0) on both sides attain the upper bound. Consequently two fresh density calls per candidate cannot increase **accepted orbit proposals per density call** compared with ordinary one-call independence MH from Q. This does not bound accuracy per call, sign resampling, parallel latency or the gain from integrating an observable. It also does not apply to a learned one-call choice.

A useful reference case is the three-sign example. Flipping one sign always gives M = 1, so the two-call version draws independent posterior points and computes E[AB | orbit] = δ with zero variance. This is a population identity for that example, not a forecast of performance on a hierarchy.

## What is checked

The following three files stand alone with Lean 4.36 and Std. From the lean directory run

```bash
lean CascadeVNext/ShellFlow.lean
lean CascadeVNext/ShellTilt.lean
lean CascadeVNext/ShellPair.lean
```

| File | Rational identities and inequalities |
| --- | --- |
| [ShellFlow.lean](lean/CascadeVNext/ShellFlow.lean) | Balance of accepted mass, symmetrized rejection, squared correction, pointwise flow protection, convexity over a finite list, two-bin rejection floor and attainment |
| [ShellTilt.lean](lean/CascadeVNext/ShellTilt.lean) | Paired sign probabilities, coefficient range, preservation of sign marginals, parity expectation and a subgradient certificate for optimality with ties and boundary solutions |
| [ShellPair.lean](lean/CascadeVNext/ShellPair.lean) | Both cost inequalities and their sharp cases, lifting balance through conditional selection, conditional integration and variance reduction for one sign |

All 24 public theorems were checked individually with `#print axioms` on a standard Colab CPU. Only the standard axioms propext, Classical.choice and Quot.sound appeared. The three sources also checked when combined in a single Lean file. No sampler runs, pseudo-data or release cases were used. The continuous Gaussian and measure arguments, choice of pilot, convergence, median implementation and numerical sampling are outside these Lean proofs. In particular the finite optimality certificate assumes the required subgradient conditions. It does not verify a sorting routine.

## Relation to previous work

- [Gibbsian polar slice sampling](https://proceedings.mlr.press/v202/schar23a.html) develops separate radial and angular updates. Here the proposed law can couple them in one independent proposal.
- [Perturbations of symmetry](https://arxiv.org/abs/0911.2342) provide precedent for the sign choice. [Learning Metropolis proposals by acceptance](https://arxiv.org/abs/1810.07151) precedes using rejection as a fitting objective.
- [Ensemble MCMC](https://arxiv.org/abs/1101.0387) discusses transitions on groups of states. [Variance reduction for the independent Metropolis sampler](https://arxiv.org/abs/2406.17699) studies control variates. See also the [015 calculation](CASCADE.md#experiment-015--gaussian-reference-and-residual-estimates).

These precedents preclude claiming novelty for the broad ideas. The research question for Cascade is whether a small, normalized correction selected on fresh pilot pairs earns its cost while preserving analytic controls and robustness.
