# From a pilot decision to an evidence estimate

A pilot can select a proposal and a batch size. Reusing the same favorable draws to estimate the normalizing constant can bias the answer. Even an estimator with the right expectation can become biased if we report only runs that happened to finish.

## What the proof says

[Phase2Spec](lean/CascadeVNext/Phase2Spec.lean) states `depth0_fresh_unbiased` for a fixed proposal and weights, with pilot-dependent sample size. [TceEvidence](lean/CascadeVNext/TceEvidence.lean) proves it and gives counterexamples for pilot reuse and conditioning on completion.

[`pilot_proposal_evidence`](lean/CascadeVNext/PilotProposal.lean) lets the proposal itself vary with a finite pilot. Read the weights as finite probability masses. Conditional on pilot outcome *p*, each production draw must have law *qₚ*. Every state with positive target mass must have proposal support. The pilot chooses a positive batch size before observing production weights.

For any pilot event A, the expected weight mean multiplied by the indicator of A is the target mass times the probability of A. The result uses only the marginal law of each draw. Dependence among draws still matters for variance. This is a first-moment statement about the unlogged estimate. It gives no guarantee for its logarithm, self-normalized posterior expectations, or a batch selected by its realized weights.

## Where the assumptions meet Rust

The source links use the engine measured at [9ed045a](https://github.com/Numenomics/numenomics/tree/9ed045a). The companion test lives in `crates/numenomics-vnext/tests/pilot_proposal.rs`.

| Assumption | Implementation | Remaining work |
| --- | --- | --- |
| The pilot fixes the proposal and size | [run_tce](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/tce.rs#L1572-L1599) caps production by the remaining budget. Fewer than two draws leave the request incomplete. | Check every early return and the event used to decide whether to report. |
| Each production draw follows the fitted proposal | [depth1_is_in](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/tce/smc.rs#L1395-L1426) keys draws by phase and lane. | Separate streams alone cannot prove the conditional law. Match each sampler to its density, including support boundaries. |
| The estimator averages unlogged weights | Rust computes log-sum-exp minus log batch size. | Bound floating-point error and specify zero mass, underflow and non-finite evaluations. |
| The result can support an evidence claim | [tce_result](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/dispatcher.rs#L640-L676) checks normalization provenance and completion. | Extend the finite model to continuous proposals and distinguish an unresolved claim from a zero estimate. |

The Rust test uses two intervals of unit length with target masses 2 and 1. Pilot draws select the left-bin probability and the batch size. For each realized batch, the test compares the returned estimate with the arithmetic mean computed directly from the bin counts. A separate [budget test](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/tests/routes.rs#L354-L392) exercises an exhausted pilot.

Run the following in the engine repository.

```bash
cargo test --locked -p numenomics-vnext --test pilot_proposal
cargo test --locked -p numenomics-vnext --test routes s29_depth_zero
```

## Next proof obligations

For each change, state the claim and counterexample first. Write down what the optimized code must preserve, then compare its output with an independent reference before timing it. Keep a failed hypothesis alongside the test that exposed it.

The [symmetry theorem](lean/CascadeVNext/Phase3SymmetryNrpt.lean) is a useful next case. It assumes a finite state space with a unique chamber representative. The [Rust implementation](https://github.com/Numenomics/numenomics/blob/9ed045a/crates/numenomics-vnext/src/symmetry.rs) acts on real vectors and probes generators at finitely many points. A continuous argument has to account for chamber walls, ties, and almost-everywhere uniqueness. The probes can falsify a proposed symmetry but cannot establish it globally.

## vNext experiment 002

[Refresh.lean](lean/CascadeVNext/Refresh.lean) studies a frozen affine chart with standard normal independence proposals. The log ratio equals the difference between two residuals. A global bound on residual error gives a lower bound on log acceptance. A pilot that sees only part of the domain gives no such guarantee. The counterexample gives every pilot location residual zero and one missed location residual ten.

The statements use rational log scores. They leave the Gaussian change of variables, floating-point implementation and mixing time outside their scope. The [Rust experiment](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/lib.rs) keeps the acceptance test even after a favorable pilot. Its analytic Gaussian test compares the actual mapped draws to an independent formula, and its curved example checks fallback.

Run `lean CascadeVNext/Refresh.lean` inside the Lean project. This file needs only the standard library.

## vNext experiment 003 · Exponential axis

[ExponentialAxis.lean](lean/CascadeVNext/ExponentialAxis.lean) checks the six-sample calculation in [`exponential_axis`](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/transport/conditional.rs#L229-L267). It assumes the [line model from experiment 003](https://github.com/Numenomics/numenomics/blob/main/docs/CASCADE-NEXT.md#identifying-the-direction). Each gradient component has the form gₖ = a + kb + rᵏ(c + ke + k²f), with the same r across components.

Over exact rationals, the four second differences satisfy D₃ − 3rD₂ + 3r²D₁ − r³D₀ = 0. For any residual h orthogonal to D₀ and D₁ with ⟨D₂,h⟩ ≠ 0, the Rust ratio recovers r. Substituting it into the returned vector gives exactly 2r²(r − 1)²f. At r = 1 the differences are constant, so the required nonzero projection is impossible.

The proof assumes the gradient model and residual orthogonality. It does not derive the model from a density, verify the projection loop or justify the floating-point threshold. Identifying a direction also requires a nonzero result and the model's geometric claim that f lies along the axis.

Run `lean CascadeVNext/ExponentialAxis.lean` inside the Lean project. Only the standard library is needed.

## vNext experiment 009 · Mixtures with different local tails

[LocalTails.lean](lean/CascadeVNext/LocalTails.lean) checks the log algebra in [the radial fit](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/transport/radial.rs). The sampler first selects a component, then draws within it. A wider normalized kernel gives a lower density at its peak. To match a specified peak coefficient, multiply by the integral of the unit-height kernel when choosing that component. The component integral cancels from the final score.

The proof also gives a two-peak counterexample if the volume is dropped. It checks a separate finite sum used by [the evaluation](https://github.com/Numenomics/apin/blob/main/research/tails/reference.py). Weighting a statistic by its posterior component probability gives the component expectation times its prior mass. A finite ratio of two such estimates need not have the same expectation as their population ratio.

The derivation of the continuous integral, peak discovery, numerical accuracy of the gamma function and coupling of the returned rows lie outside this argument. Run `lean CascadeVNext/LocalTails.lean` inside the Lean project with the pinned standard library.

## vNext experiment 010 · Finding a missing peak

[PeakDirection.lean](lean/CascadeVNext/PeakDirection.lean) checks the geometry behind the [gradient search](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/transport/radial/search.rs). Assume two components are radial in the same coordinates, with centers 0 and δ. At a point r u with unit u, their combined log gradient has the form a u + b δ. Removing its radial part gives t = b(δ − c u) where c = ⟨u,δ⟩.

For each informative probe write s = ⟨t,δ⟩ and q = ‖t‖². Then b s = q, so u c + t s/q = δ when q is positive. Each plane projector thus fixes the displacement. Their weighted sum scales it by the sum of the weights. This is the operator applied by the Rust iteration before normalization.

The Lean file checks the rational coordinate identities, the finite sum and a two-dimensional counterexample to uniqueness. It assumes the gradient model and expanded inner products. Multiple planes can share more than one direction. The result gives no convergence rate, no bound on error from the fitted center or precision and no guarantee of finding another peak. Run `lean CascadeVNext/PeakDirection.lean` inside the Lean project.

### What if the pilot whitens the entire mixture?

[PeakWhitening.lean](lean/CascadeVNext/PeakWhitening.lean) checks a refinement derived after the evaluation. The components need a common shape in the original coordinates. They need not be spherical after whitening. For two strictly decreasing profiles with negative derivatives, stationarity puts the origin on the line joining the centers. In exact Hessian coordinates the common precision A satisfies I = α A + β v vᵀ where v = A w, w is the transformed displacement and α is positive. Applying the identity to w shows that v and w are parallel. Applying it to a probe direction u puts A u in the span of u and v. The projector calculation still applies.

The formal check starts from the expanded stationarity and Hessian equations. It covers the collinearity identities, the score decomposition and a nonspherical example over rationals. The chain rule, positive definiteness, actual finite differences and power iteration remain outside it. Run `lean CascadeVNext/PeakWhitening.lean` inside the Lean project.

## vNext experiment 011 · Can the prescribed radii be balanced?

[Scatter.lean](lean/CascadeVNext/Scatter.lean) checks a necessary condition for the [radial ensemble](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/transport/ensemble/scatter.rs). Suppose the rows of an n by d matrix X have lengths rᵢ, their sum is zero and XᵀX = λI with λ > 0. Taking traces gives dλ = Σrᵢ². The matrix P = XXᵀ/λ is a symmetric projection and kills the constant vector. Its i-th row p has squared norm Pᵢᵢ = rᵢ²/λ. Thus

    0 ≤ ‖eᵢ − 1/n − p‖² = 1 − 1/n − rᵢ²/λ.

One large radius can violate the bound. The Rust test checks that even the infeasible lengths 100, 1, 1, 1, 1 in three dimensions survive the iteration. The implementation always restores the original lengths before the common random rotation.

The Lean file checks the sum of squares and its expansion for finite rational lists given the row identities. It also checks the one-dimensional version of random rotation by averaging the two signs. The continuous Haar distribution, convergence, rounding and the effect on accepted draws remain outside this check. Run `lean CascadeVNext/Scatter.lean` inside the Lean project.

## vNext experiment 013 · Reversing a guarded leapfrog path

[Leapfrog.lean](lean/CascadeVNext/Leapfrog.lean) checks a path property used by [the HMC worker](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/hmc.rs). Fix the step size ε and lower triangular factor L before production. A kick adds F(x) = ε Lᵀ ∇log π(x)/2 to momentum, and a drift adds D(p) = ε Lp to position. Each step uses a kick, a drift and another kick. The Rust guard rejects the trajectory if any displacement coordinate has absolute value above 16.

In exact arithmetic, negating the final momentum and repeating the last kick restores the negative midpoint momentum. Oddness of D reverses the displacement and preserves its absolute bound. Applying the first kick at the recovered position restores the negative starting momentum. Concatenating steps in reverse order gives the same result for every accepted path length. A one-sided bound would already fail on a displacement of −17.

Run `lean CascadeVNext/Leapfrog.lean` inside the Lean project. The statements concern completed steps on rational vectors with an arbitrary kick and an odd drift. They do not prove volume preservation, the Rust implementation of the linear maps, rounding behavior, convergence or the adequacy of warmup. The corresponding Rust tests check a non-diagonal example and the number of gradient rows charged even when proposals are rejected.

## After 013 · Finding the normal of a family of Gaussian slices

[The rotation diagnostic](https://github.com/Numenomics/planning/blob/main/research/cascade-next/011/rotation.md) motivates a coordinate-free search. Suppose a scalar t = aᵀx indexes slices with log density

    ℓ(x) = A(t) + b(t)ᵀx − xᵀC(t)x/2,

with differentiable coefficients and symmetric C. At fixed t, the restriction of C to the tangent space is positive definite. For v with aᵀv = 0, the part b(t) − C(t)(x+sv) of the gradient is affine in s. The remaining part is a quadratic in s times a, by the chain rule. Writing g = ∇ℓ, the symmetric difference therefore obeys

    S(v) = g(x+hv) + g(x−hv) − 2g(x) = −h²(vᵀC′(t)v) a.

One can search a two-dimensional plane for a zero of the odd function vᵀS(v) on its unit circle. Every tangent direction gives a zero. If the quadratic coefficient is nonzero at such a direction, normalize S(v) to obtain the normal up to sign. This works at finite h without approximating a derivative by taking h to zero.

**A zero is insufficient.** Take ℓ(t,y) = −(t²+y²+t²y²)/2 − t⁴/4, which is integrable and quadratic in y. For probe (u,v) and h = 1 the test is −6u[t(u²+v²)+yuv]. At (1,0) every nonzero root is tangent. At (1,5/2) the direction (1,−2) passes the test with signal (6,3), which is oblique to the true normal. Scaling that probe to unit length leaves the false root. At the origin all signals vanish. Constant conditional precision also eliminates the tangent signal.

[FiberNormal.lean](lean/CascadeVNext/FiberNormal.lean) checks the finite difference and collinearity identities after gradient expansion, the polynomial calculation, the good anchor and both failure examples. Run `lean CascadeVNext/FiberNormal.lean`. The proof uses rational arithmetic. Differentiation, root search, conditioning and numerical accuracy remain outside its scope. This is a proposed pilot for a future experiment. Keep separate probes for testing the estimated normal, check conditional residuals and retain a general fallback.

### Experiment 014 · Why change the anchor?

A symmetric score difference S(v) is even in v. Its contraction with v is therefore odd. On an oriented half circle with a continuous score, the endpoints of the contracted test have opposite signs or are already roots. A bisection locates a root but cannot tell us whether the direction is tangent.

The polynomial example above admits a stronger check. Suppose the same proposed tangent (u,v) gives zero contraction at two anchors (t,y) and (t′,y′). Multiply the first contraction by y′ and subtract y times the second. The cross term cancels, leaving

    −6(ty′ − t′y) u (u²+v²) = 0.

With linearly independent anchors and a nonzero probe this forces u = 0, the true tangent. The false normal at (1,5/2) survives a second probe at (2,5). Its magnitude doubles while its direction stays fixed. Probing farther along the same ray would give false confidence.

[The Lean file](lean/CascadeVNext/FiberNormal.lean) checks the two-anchor result for this polynomial, the second false positive and the sign identities. In the [Rust implementation](https://github.com/Numenomics/numenomics/blob/main/crates/cascade-next/src/transport/conditional/normal.rs), agreement between two candidate directions triggers four checks with newly sampled anchors and tangents. In two dimensions the tangent space is a line. Higher dimensions, finite precision, non-polynomial densities and random plane search lie outside the two-anchor result. Even exact agreement at finitely many points can miss a perturbation away from those points.

### Experiment 015 · Gaussian reference and residual estimates

Write x = T(z) for a frozen differentiable bijection with nonsingular Jacobian,
φ for the standard normal density and ℓ for the unnormalized target log density.
In the new coordinates define

    r(z) = ℓ(T(z)) + log |det DT(z)| − log φ(z).

The transformed density is proportional to φ exp(r). Even a constant r gives
an improper density if exp(r) is used alone on Euclidean space.

In a frozen orthonormal basis, pair each coordinate x with independent standard
Gaussian noise u. Form y = ax + bu and v = bx − au, with a² + b² = 1 and b > 0.
The joint map is an involution with determinant −1 and preserves x² + u².
Summing across coordinates preserves the joint Gaussian reference. The reverse
move from y uses v. Accept the whole proposal with log probability
min(0, r(y) − r(x)). In this scalar calculation x denotes a latent coordinate.
The two lp terms in [accepted_flux](lean/CascadeVNext/Residual.lean) include
the forward log volume. At a = 0 this gives the independent Metropolis move.
Changing a with the current state would invalidate this argument.

For a split z = (s,t), marginalizing t requires the factor
E[exp(r(s,t)) | s] under the reference. If r is independent of t, one may
regenerate t independently. Even r = ε s Σᵢ tᵢ changes the precision of s from
1 to 1 − kε² for k coordinates and kε² < 1. Completing the square gives
conditional means εs. With 5,000 shifts of 0.01s the variance of s doubles.
The scalar and aggregate arithmetic are checked in Lean.

**A separate estimator.** Couple a statistic A of the actual chain with a
reference statistic H of known mean m. For an independent proposal use every
proposal, including rejected ones. For a correlated move, a separate Gaussian
chain started at its reference law can use the same fresh noise and always
advance. Proposals from the posterior state alone generally lack that law.
For nonlinear T the mean of T(Z) may be unknown. Linear and quadratic controls
of the latent reference Z still have known Gaussian moments.

With C = H − m and a fixed coefficient b, A − bC has the same expectation
as A. For MSE relative to θ the change is

    b² E[C²] − 2b E[(A − θ)C].

A and H here are **whole-run averages**. Using a per-step regression ignores
lagged covariance. When E[C²] > 0 the optimum is Cov(A,H)/Var(H). Coefficients
may be fixed using separate pilot data if C is still centered conditional on
that pilot. The identity leaves initialization bias intact. It does not imply
a variance gain for every statistic or justify changing posterior draws.

The [standalone Lean file](lean/CascadeVNext/Residual.lean) checks rational
algebra and the estimator identities given linearity of expectation.
Run `lean CascadeVNext/Residual.lean` from the Lean directory. The continuous
change of variables, Gaussian integrals, mixing, tails, floating point and the
Rust implementation remain outside the proof. See the [finite example and
study design](https://github.com/Numenomics/planning/tree/main/research/cascade-next/015).

### Experiment 016 · What a sample cloud and an interval can buy

A finite empirical distribution is already normalized when its weights sum to
one. Its atoms occupy a set of zero volume under a continuous posterior.
Consequently a sample cloud alone cannot serve as a full-support independent
Metropolis proposal on that space. Two different uses of the cloud are worth
separating.

#### A pilot for an opaque target

Freeze centers cᵢ, weights wᵢ and positive-definite scales after a pilot. Let
q(x) = Σ wᵢ kᵢ(x − cᵢ), with normalized, centered, full-support kernels
of finite first moment and nonnegative weights summing to one. The reference
mean is exactly m = Σ wᵢ cᵢ conditional on the pilot. This says nothing yet
about the quality of m as an estimate of the posterior mean.

Draw an index, then its kernel. Evaluate the **whole** mixture for the usual
independence MH ratio. Using only the density of the sampled component in
that ratio generally changes the transition. Posterior normalization cancels.
For the observable f, suppose m is its known expectation under q. At each
proposal Y with incumbent X, the unit-coefficient estimate from 015 becomes

    f(X_next) − (f(Y) − m) = m + 1{rejected} (f(X) − f(Y)).

Only rejections contribute to this correction. The transition still needs the
actual acceptance decision, and rejected states stay in the output. At
stationarity the estimate has the right expectation. Initialization bias,
poor proposal coverage, rare large corrections and correlation can all persist.
A fixed estimate of m from a finite auxiliary run carries its own error even
as the production chain grows. A small shared pilot cannot be treated as a
known posterior moment. Here m is instead the integral of a specified mixture.

#### A density layer for a target with verified bounds

Let p be the unnormalized density. Given pointwise 0 ≤ L ≤ p ≤ H, decompose
p = L + (p − L). Now the residual is nonnegative. For any integrable f,

    Eπ[f] = (∫fL + ∫f(p−L)) / (∫L + ∫(p−L)).

Known integrals of L can replace a large part of each calculation. A ratio
of two finite Monte Carlo estimates still generally has bias. For sampling,
draw from H/∫H and draw a uniform height v in [0,H(x)]. Accept below L(x)
without a point evaluation. Otherwise test v < p(x). The accepted vertical
length is p(x). Conditional on needing the test, the unnormalized density of
accepted points is proportional to p−L. There is no need to know ∫p or choose
a mixture weight using an estimated residual mass.

[CROWN's cell constructor](https://github.com/Numenomics/numenomics/blob/2228861/crates/numenomics-algo/src/crown_os.rs#L277-L295)
queries a pointwise log interval and derives an integrated mass bound. Use
the outward lower density from the former for a squeeze. An integral bound
alone does not give a pointwise floor. The current [proposal test](https://github.com/Numenomics/numenomics/blob/2228861/crates/numenomics-algo/src/crown_os.rs#L336-L349)
evaluates the point. Pilot observations may suggest how to divide a domain.
They cannot certify a floor between probes. A bounded box also requires
separate treatment of the exterior to target the full posterior.

[ResidualBounds.lean](lean/CascadeVNext/ResidualBounds.lean) checks the
rejection identity, split-height test, a bound on truncation error and an
interval test for a Gaussian-reversible proposal. If both residuals and log U
have certified enclosures, disjoint intervals can settle a decision. A
straddling interval must be refined or the original test performed. A move
accepted without evaluating the new point may require that evaluation on a
later transition. The theorems use rational scores. They assume the enclosures,
and do not certify interval implementations or measure-theoretic claims.

#### A sufficient condition for constructing both envelopes

Let p denote an unnormalized integrable target and q a positive density on
its support. Work first on a finite partition of a box. Assume q has known
mass Qᵢ on each cell and admits sampling conditional on that cell. A uniform
reference on a rectangle is one example. Suppose the log residual
r = log p − log q is finite on cell i and admits a **certified** Lipschitz
bound Kᵢ in a specified norm. Let cᵢ be an anchor and Rᵢ an upper bound on
the distance to it within the cell. If r(cᵢ) lies in [aᵢ,bᵢ], put

    lᵢ = aᵢ − KᵢRᵢ,       hᵢ = bᵢ + KᵢRᵢ.

The Lipschitz inequality gives lᵢ ≤ r(x) ≤ hᵢ for every x in the cell.
Consequently L(x) = q(x) exp(lᵢ) and H(x) = q(x) exp(hᵢ) enclose p.
On a convex cell a certified upper bound on the dual norm of the residual
gradient supplies Kᵢ by integrating along line segments. A structured model
may supply one by interval evaluation of its derivative on the entire cell.
A point gradient or the largest observed gradient in a pilot is insufficient.
An unbounded derivative may require a different parameterization, a zero
floor with a separate integrable upper bound, or a fallback.

There are two distinct ordinary rejection procedures in ideal real arithmetic.

1. For the whole posterior in the box choose cell i with weight Qᵢ exp(hᵢ),
   draw X from q conditional on it, then draw V uniformly between zero and
   exp(hᵢ). If V < exp(lᵢ), accept immediately. Otherwise compare V to
   exp(r(X)). In the joint proposal, the factors Qᵢ and exp(hᵢ) cancel
   against the conditional and height densities. Integrating accepted heights
   leaves q(x) exp(r(x)) proportional to p(x).
2. For the residual alone choose weights Qᵢ[exp(hᵢ) − exp(lᵢ)], skipping
   zero widths. Draw the same conditional X and a uniform height between
   exp(lᵢ) and exp(hᵢ). The accepted length now gives p−L. If all widths
   vanish the residual is empty. Even with positive widths the true residual
   may have zero integral, in which case waiting for a residual draw would
   never terminate. Prefer the whole-target procedure for posterior samples.
   Appending an arbitrary number of residual draws to samples from L would
   change their proportions.

When all widths hᵢ−lᵢ are at most w, the chance of requiring a target
comparison per whole-target proposal is at most 1−exp(−w), since each
conditional shortcut probability is exp(lᵢ−hᵢ). This bounds the number
of expensive comparisons per proposal, leaving certification, partitioning
and conditional sampling costs outside the bound. A rectangular grid can
require exponentially many cells as dimension grows.

The construction assumes valid cell masses and sampling probabilities.
For rigorous finite-precision claims even categorical cell selection and
height comparisons need controlled rounding or refinable random bits.
Unresolved comparisons require refinement. A finite box only targets its
conditional law. Full-space rejection needs an integrable envelope and a
sampling scheme covering the exterior too. A small certified omitted
probability instead gives a quantified truncation error.

**Why an opaque oracle alone cannot certify this.** Run any finite adaptive
query sequence on a positive smooth integrable p. A small open ball avoiding
all queried points still exists inside any positive-volume open cell. Add
an arbitrarily tall smooth nonnegative bump supported inside the ball.
The new unnormalized density is still integrable and agrees at every probe
in both value and all derivatives. The same transcript cannot certify any
finite common ceiling there. Multiplying p by exp(−A times a smooth bump)
likewise defeats any proposed positive floor at its center as A grows.
This is a deterministic guarantee obstruction, even with smoothness and
properness. Additional structure or certified constants are essential.
This argument is analytic and is outside the rational Lean checks above.

#### Overlapping approximations without a spatial partition

This is a design note following experiment 016. It adds no benchmark result
or Lean theorem. There are two ways to use the same fitted shapes.

**Proposal.** An opaque pilot can fit overlapping components by
[variational boosting](https://proceedings.mlr.press/v70/miller17a.html)
or find local Gaussian fits along optimization paths as in
[Pathfinder](https://arxiv.org/abs/2108.03782). For example, freeze a mixture
q = (1−ε) Σ wᵢ qᵢ + ε q₀ where the weights sum to one, 0 < ε < 1 and q₀
is positive wherever the target is positive. Each qᵢ may have limited
support. A component selector is only a way to draw Y. The usual independence
Metropolis correction uses the whole q at both X and Y. The target's
unknown normalizer cancels. See the [existing radial scorer](https://github.com/Numenomics/numenomics/blob/2228861/crates/cascade-next/src/transport/radial.rs#L246-L283).
A proposal can have full mathematical support and still take too long to
reach a distant mode. Fit quality, missed modes and tail exploration need
separate tests. A variational objective alone cannot certify any density floor.

**Subtraction.** Write p for the unnormalized target and ℓ = log p. A
nonnegative density L ≤ p may be zero almost everywhere and still be valid.
The question is how much mass it integrates analytically. For any proposed
global Gaussian q, the largest scalar a allowing aq ≤ p is inf p/q. For
p(x) = exp(−x⁴), this is zero for every nondegenerate Gaussian, even one
that fits the bulk well. Local support can help here.

Take a center m and a positive definite precision matrix H. Let h = x−m
and E = {x : hᵀHh ≤ R²}. Assume ℓ is twice continuously differentiable in
a neighborhood of E. Obtain certified bounds b ≤ ℓ(m),
‖∇ℓ(m)‖_{H⁻¹} ≤ G and −∇²ℓ(x) ⪯ cH throughout E for c > 0. For a stationary
center with a negative definite log Hessian, taking H = −∇²ℓ(m) recovers
the usual local Laplace shape. The certificate requires curvature control
away from the center as well.

Taylor's integral remainder along m + th, 0 ≤ t ≤ 1, gives

    ℓ(m+h) = ℓ(m) + ∇ℓ(m)ᵀh + ∫₀¹ (1−t) hᵀ∇²ℓ(m+th)h dt
           ≥ b − GR − c hᵀHh/2.

The line segment remains in the ellipsoid. Exponentiating gives a local
floor Lᵢ equal to exp(b−GR−c hᵀHh/2) on E and zero elsewhere. Its mean
after normalization is m. Whiten by √c H^(1/2) to get its mass

    Mᵢ = exp(b−GR) (2π/c)^(d/2) Pr[χ²_d ≤ cR²] / √det(H).

This can be tiny in high dimensions. A bound on the Hessian at just one
point gives no such certificate. A general fitted map also needs its
Jacobian included in the log density in the coordinates being bounded.

**Accounting for overlap.** Two valid floors can each equal p at the same
point. Their sum would then double the available density. Instead choose
nonnegative coefficients αᵢ with Σ_{i : x ∈ Eᵢ} αᵢ ≤ 1 everywhere. Then

    L = Σ αᵢ Lᵢ ≤ p,      ∫L = Σ αᵢ Mᵢ,      ∫xL(x) dx = Σ αᵢ Mᵢ mᵢ.

One sufficient construction forms a graph connecting every pair whose
ellipsoids have not been certified disjoint. The active set at each point
is a clique. Constrain the sum of coefficients in each maximal clique to
at most one, and maximize Σ αᵢ Mᵢ. Pairwise constraints alone fail for
three coincident floors with weights 1/2. For a cheap conservative option,
set each coefficient to 1/(1+degreeᵢ). At a point with k active components,
each active degree is at least k−1. This proves the sum bound, even with
false positive overlap edges. Any optimized coefficients require a final
feasibility check with controlled rounding. A mistaken disjointness claim
can invalidate the floor. A pointwise maximum of floors is another valid
choice but loses the simple additive integral.

If ∫L is positive, one can sample L/∫L by selecting components proportional
to αᵢ Mᵢ and drawing from their truncated Gaussians. The residual p−L
still includes all mass outside the union. To produce full posterior draws,
use a valid whole-target correction or a global rejection envelope as above.
The analytic mass ∫L alone does not determine the fraction ∫L/∫p. On an
opaque target without certified curvature bounds, use the proposal route.

#### Learning from the typical shell

[Gaussian shells and Metropolis flow](SHELLS.md) develops a different use
of the same local fits. In whitened coordinates, learn a normalized change
in proposal probability across radii and directions. A single coefficient
can be fitted by a weighted median. The method retains a full Metropolis
check. The note includes an example where matching the radius distribution,
direction distribution and covariance still misses the interaction, and a
sharp cost limit for evaluating both points of a reflected pair.

### Experiment 017 · When does subtracting independent proposals help?

Freeze the fitted proposal q and condition on the pilot. At move t draw
Yₜ independently from q and use the usual independent Metropolis rule to
obtain Xₜ from Xₜ₋₁. Include rejections. For square-integrable f under both
laws consider the two averages

    A = Σₜ f(Xₜ)/n,    C = Σₜ [f(Yₜ) − E_q f]/n.

In 017 the correction is A − C. This uses the realized decision. Compare
[Liu, Dellaportas and Titsias, §3](https://arxiv.org/pdf/2406.17699), who
use the acceptance probability in their controlled estimator. Their variance
analysis cannot simply be transferred to this statistic. The derivation
below is a diagnostic for this particular choice of control.

**Stationary finite-run identity.** Assume X₀ has law π conditional on the
pilot, q covers π, and each transition uses fresh independent randomness.
Write P for the transition operator and cₖ = Covπ(f(X₀), f(Xₖ)). For k ≥ 0,

    Cov(f(Yₜ), f(Xₜ₊ₖ)) = cₖ − cₖ₊₁.

To see this, set g = Pᵏf. The left side is Cov(f(Yₜ), g(Xₜ)). Subtract
g(Xₜ₋₁) inside the covariance, since Yₜ is independent of the past.
The mean of the difference vanishes by stationarity. Only accepted moves
contribute to the resulting expectation. With symmetric accepted flux
w(dx,dy) = min{π(dx)q(dy), π(dy)q(dx)} this gives

    ∫ w(dx,dy) f(y)[g(y) − g(x)]
      = ∫ w(dx,dy) f(x)[g(x) − g(y)]
      = ⟨f, (I − P)g⟩π = cₖ − cₖ₊₁.

Later proposals have zero covariance with earlier states. For output t,
sum over proposals 1 through t to obtain c₀ − cₜ. Therefore

    n Cov(A,C) = c₀ − (c₁ + ⋯ + cₙ)/n
    n [Var(A − C) − Var(A)] = Var_q(f) − 2c₀ + 2(c₁ + ⋯ + cₙ)/n.

When Var_q(f) > 0 the optimal fixed coefficient under these assumptions
is [c₀ − (c₁ + ⋯ + cₙ)/n] / Var_q(f). Even when the average lag term tends
to zero the coefficient need not be one. The proposal variance for a
quadratic observable depends on fourth moments. Good mean estimates
alone say little about the gain for second moments.

**A sign reversal with equal variances.** On states 0 and 1 let π(1) = 1/10,
q(1) = 9/10 and f(x) = x. The transition probabilities 0 → 1 and 1 → 0
are 1/90 and 1/10. Thus cₖ = (9/100)(8/9)ᵏ, and Var_q(f) = c₀. At n = 1
the variance increases by 7/100. At n = 16 the variance decreases.
[ProposalLag.lean](lean/CascadeVNext/ProposalLag.lean) checks paired flux
algebra, the finite sum given the lag identity, and this sign change for
rational inputs. Stationarity and the probabilistic argument are assumptions
outside Lean. Run `lean CascadeVNext/ProposalLag.lean` from the Lean directory.

In [017](https://github.com/Numenomics/planning/tree/main/research/cascade-next/017)
the initial draw comes from q followed by 32 discarded moves. Conditional
stationarity is unverified. Subtracting C still leaves the expected estimate
unchanged, including initialization bias. Estimating a coefficient on the
same production draws could break that property. The formula above does
not license choosing a coefficient after looking at the observed errors.

### Experiment 018 · What force does a frozen change of coordinates need?

Freeze the 017 fit before the last step-size tuning window. For a scalar
driver a, k transverse coordinates z, slope g, vector c, and constant
invertible L and orthogonal reflection H, set

    s = exp(g(a − g))
    u = c(a² − 1) + sz
    x = m + LH(a,u).

Undo the translation, solve with L, then apply H to recover (a,u).
Since s > 0, subtracting the shift and dividing by s recovers z. In
(a,z) coordinates the triangular Jacobian of (a,u) has diagonal (1,s,…,s).
The transformed potential uses the negative of

    ℓ(a,z) = log p(x) + k log s

up to an additive constant. In particular there is no derivative of
the fitted parameters along a trajectory. Write b = HᵀLᵀ ∇log p(x).
The differential du = (2ac + gsz) da + s dz gives

    ∂ₐ ℓ = b₁ + b⊥ᵀ(2ac + gsz) + kg
    ∇_z ℓ = s b⊥.

The driver term kg matters even when the transverse coordinates vanish.
For example choose p to be the pushforward of independent standard
normals through this very map. Omitting the volume in the latent score
adds a linear term −kga to the log density and shifts the intended
standard normal driver mean to −kg. Omitting the term only in the force
instead changes integration error. A reversible volume-preserving
trajectory with a final Metropolis test using the full ℓ can still
preserve the intended density.

[WarpForce.lean](lean/CascadeVNext/WarpForce.lean) checks rational
identities for the inverse shift, coordinatewise differential pairing,
driver accumulation and the missing volume term. Run
`lean CascadeVNext/WarpForce.lean` inside the Lean directory.
[Leapfrog.lean](lean/CascadeVNext/Leapfrog.lean) covers reversal for
a fixed force and odd drift. In real arithmetic the triangular change
of variables and volume preservation of each kick and drift give the
usual joint momentum correction. These proofs leave the chain rule,
measure transformations, the fitting procedure, floating point and
finite-time exploration outside Lean. Reusing the last warmup states
requires converting their cached densities and gradients as well as
their positions. A draw at the end of tuning need not be stationary.

**Counterexample.** Let two independent symmetric drivers have magnitudes
1 or 2. Give each a transverse coordinate with independent fair sign
and magnitude twice its driver's absolute value minus one. The widths
change independently from 1 to 3. Global reflection preserves the joint
law and negates every coordinate of z(‖z‖² − d − 2), even after a fixed
linear whitening. No population direction can be recovered by this
statistic. Reflection also kills the quadratic shift regression and
linear log-scale slope. The [Rust tests](https://github.com/Numenomics/numenomics/tree/main/crates/cascade-next/src/shell)
exercise this grid and compare the nontrivial force to centered differences.
