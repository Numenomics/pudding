# Snapshot of papers#38

Copied from https://github.com/Numenomics/papers/issues/38 on 18 December 2026, before the issue was closed.

## Research candidate — exact iid posterior simulation with linear expected work after reading crossed binary data

## Why track it

Consider a complete binary array with $g$ rows, $g$ columns, log odds equal to the sum of two random effects and independent standard normal priors. Can we take exact independent draws of all $2g$ effects in expected work proportional to the output size after one data pass?

**Provisional leading theory candidate** as an extended result. The basic weak-signal proof survived a separate mathematical review. Two derivations now suggest arbitrarily small rejection at any fixed algebraic order. The extension to nonzero anchors and missing rectangles still needs independent scrutiny. This is separate from the approximation and Gaussian-pool obstruction in #37. Here fresh proposal attempts have random cost.

## Proposed result

* In a complete array with balanced margins or on specified good sets of weak-signal data, after $O(g^2)$ to read and compress observations to margins, a global product envelope gives exact iid vectors with conditional expected cost $O(g)$ each in ideal real arithmetic. A fourth-power inequality and a convex conjugate bound control the tails where ordinary Gaussian proposals have infinite weight variance.
* A stronger construction bounds the target between integrable polynomials relative to a shifted Gaussian and a second product measure. Its upper density is a sum of two nonnegative squared-polynomial tilts. Compute masses and conditional distributions by integrating fixed-degree polynomials in a finite list of power sums. For each fixed integer $J\ge1$ the proposed outer rejection probability, relative normalizer error and probability of a full likelihood calculation per attempt are $O_J(g^{-J})$. The expected work stays $O_J(g)$.
* At $g=4096$ with balanced margins, a rational enclosure for $J=1$ gives outer acceptance above $0.99449$ and a full-likelihood probability per attempt below $0.00551$. This improves the original envelope's outer acceptance by a factor exceeding 3.76 on the same input. Polynomial conditioning has a separate cost. This is not a wall-clock comparison.
* A parallel proof extends to a fixed number of nonzero group anchors, complete rectangles and bounded-degree missing cells. The posterior still has continuous effects. Investigate how much clustering is necessary.

## Required checks

- [ ] Verify the envelope, posterior normalization, univariate simulations and moment bounds under the tilted product measures. Independently reproduce the finite comparison.
- [ ] Audit the clustered construction, especially its signed cubic correction and the conditional integration for sparse omissions.
- [ ] Separate statements conditional on good margins from expectations over all possible data. A naive prior fallback can have exponential expected cost even with fair data. Do not claim a uniform guarantee from a high-probability statement.
- [ ] Bound polynomial state counts, arithmetic stability and the cost of certified comparisons. Interpreting a floating-point implementation as exact requires additional work.
- [ ] Assess priority against [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747), [Cui and Dolgov on squared transports](https://arxiv.org/abs/2007.06968), [Katsevich and Katsevich](https://arxiv.org/abs/2602.23151) and existing rejection samplers for generalized linear models.

The distinct candidate contribution is the combination of pointwise tail control, a fixed-order contraction for the proposal, an exact final decision and a conditional complexity theorem. No publication priority or implementation speedup has been established.

## Independent theorem check · 16 December 2026

The original global envelope and the clustered construction survived separate proof checks. A different, multiscale construction covers complete arrays with continuously varying effects. Its bounded-signal version now includes a proof of expected linear setup **from integer margins**, including the first draw. Reading a raw binary square still costs $O(g^2)$. Higher-cost exact conditional simulation on every input is the safeguard in #40. It is important to finish each attempted draw before deciding to use the safeguard. Timeouts depending on the proposed value can bias the answer.

* The strongest extension allows Gaussian-generated effects. The posterior still has known prior scales. The proposed average cost including exceptional data is $O(g^2+mg)$ from raw observations for $m$ independent posterior vectors. A strengthened margin-only proof goes further under an exponential-moment condition. The last extension needs its own review.
* **A decisive adverse result.** For the explicit constants of the general bounded-effect construction, even a balanced passing array has acceptance below $\exp(-4\cdot10^{15})$. The initial Gaussian extension requires $\log g>30396$ to pass and then has an even smaller upper bound on acceptance. Thus the asymptotic operation count alone provides no practical case for either proposal.
* The separate weak-signal calculation does have useful finite guarantees. At $g=4096$ with balanced margins, the independent proof confirmed the original floor and a revised proposal raised it above 99.90%. Higher-order coefficient counts are substantial. See #41 for a construction with one additive statistic on the exceptional path and a lower bound for all independent blocks.
* Pursue as a theory paper. The sharp comparison against likelihood tangents applies only to pieces with the specified curvature, and a different base measure can evade it. The discriminating practical question is a finite acceptance guarantee with realistic work on persistent, heterogeneous signals.

Additional evidence in the December 16 bundle includes proofs/envelope-review, proofs/rectangle-review, proofs/continuous, proofs/continuous-review, proofs/margins-review, proofs/bands-review and proofs/perfect-review. Compare [Nygren and Nygren](https://doi.org/10.1198/016214506000000357) and [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875). The unit-cost arithmetic and exact random primitives are assumptions. There is no claim of production performance or established priority.

## Admission tests, exceptional arrays and finite costs · 16 December 2026

An observable route to the conditional theorem is a uniform slack $\eta>0$ in the bipartite margin cut inequalities. The proof gives a linear test at specified slack and fitted range $O(\eta^{-1/2})$, with the exponent sharp. The expected work from integer margins includes fitting and the first vector. Reading all raw responses separately still costs $g^2$. Charge the exceptional arrays. Prior rejection alone can require at least $2^{g^2-2g}$ attempts on average under fair data. The polynomial perfect-sampling fallback in #40 matters even when admission fails rarely.

The reviewed comparison at dimension $d=2g-1$ and fixed acceptance $p_0$ requires
$$
M_{\min}\asymp\sqrt d\left(\frac{d}{2\log(1/p_0)}\right)^{d/2}
$$
pieces for the specified likelihood-tangent envelopes. Implicit representations and other base measures are separate questions.

**Two very different finite calculations.** The original general construction can force acceptance below $\exp(-4\cdot10^{15})$ even at balance when its admission checks pass. The separate balanced weak-signal calculation at $g=4096$ uses the even polynomial and a sharper product bound with clipping at $L=6$. It certifies acceptance above 0.99902857 and fewer than 8,200.04 scalar trials in expectation per 8,192-dimensional vector. Higher orders can require over 107 million coefficient slots per suffix. A high acceptance probability alone gives no practical cost guarantee.

[Envelope in Pudding](https://github.com/Numenomics/pudding/blob/main/lean/src/Foundations/Posterior/Envelope.lean) checks supporting inequalities. The generation costs, margin theorem, fallback and heterogeneous-signal extensions remain mathematical arguments. Next isolate finite constants for persistent signals and account for coefficient arithmetic as well as random primitives.
