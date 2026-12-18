# Snapshot of papers#41

Copied from https://github.com/Numenomics/papers/issues/41 on 18 December 2026, before the issue was closed.

## Research candidate — how much dependence does exact posterior rejection require after whitening?

## Why track it

A posterior can be close to a product Gaussian in total variation while every independent proposal rejects a substantial fraction of trials. How much dependence must be available to get acceptance approaching one? The new example is a complete $g$ by $g$ binary logistic array with independent normal effects, weak signals and a specific Gaussian whitening. This connects the representation questions in #32 with the exact sampler in #38.

**Provisional leading theory candidate.** An independent mathematical review reproduced the original block converse and all twelve finite ceilings. A new sharp constant and a converse after rotation require a further proof check. These claims concern an unchanged proposed vector kept by an exact acceptance decision.

## Proposed separation

1. At balance, optimal acceptance for a product over scalar coordinates converges to $1/e$. In the original basis the proposed sharp rejection coefficient for arbitrary independent blocks of size at most $b$ is $\sqrt{7/3}/b$ when $b\to\infty$ and $b=o(g)$. The upper construction for this optimization is an existence result.
2. After any orthogonal change of basis, a one-pass directed graph with arbitrary coordinate kernels needs order $g^2$ edges to achieve rejection $O(1/g)$. This counts dependence on previously generated output coordinates. A hidden common label or a summary of the entire prefix changes the model.
3. A constructive proposal draws from a product on almost all attempts. Rare components use a square or a fourth power of one additive statistic. A few suffix moments suffice for exact conditional simulation. The reported expected work is linear from the margins, with rejection $O(1/g)$ under the stated moment assumptions.
4. For a finite 8,192-dimensional posterior with 64 different row and column margins a rational certificate gives acceptance above 98.06%, while every scalar product in the specified coordinates is below 4.56%. A separate argument raises the lower bound above 98.93%. Unchanged-output acceptance does not measure total runtime.

## Required checks

- [ ] Review the coupled Gaussian block construction, the central-limit approximation with mixed blocks, clipping and the matrix comparison for the sharp constant.
- [ ] Try to refute the rotation and graph bounds, especially singular parent kernels, smoothing and collisions of nonadjacent coordinates. Determine the optimal growing-block coefficient with rotation.
- [ ] Check the global quartic majorant, rare label normalization, conditional arithmetic and charge every scalar retry. Separate what Lean proves from the written sampling and asymptotic arguments.
- [ ] Clarify the value of the gain when deterministic work, numerical precision and alternative changes of variables are allowed.

The December 16 local research bundle contains proofs/sums, proofs/blocks-review and proof-assistant/Sums.lean. Closest references include [Kumar and Koller](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3), [Lapidoth and Pfister](https://arxiv.org/abs/1607.02330), [Cui and Dolgov](https://arxiv.org/abs/2007.06968) and [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747). Priority remains open. This is a question about statistical representation and pointwise domination. Neither an arithmetic lower bound for all algorithms nor a speedup over general MCMC follows.

## Independent theorem check · 16 December 2026

The fixed-coordinate coefficient and the obstruction for sparse directed graphs survived a second mathematical check. At balance the latest proof proposes $\sqrt{5/3}$ as the optimal coefficient after **orthogonal** rotation, with $\sqrt{7/3}$ in the original coordinates. It uses a single plane rotation for attainability. With $m$ directed edges the new lower bound on negative log acceptance is $1/(1+2m/g)-O(1/g)$. The coefficient for general directed graphs is still open. The rotation theorem itself warrants a new proof check.

For $g=4096$, a second calculation gives a comparison on an observable class of **asymmetric** margins. Conditional on admissible margins, the revised proposal accepts above 99.3126%, whereas every independent-block proposal of size at most 64 accepts below 98.7673% in the specified coordinates. A relative advantage also holds through block size 128. The event has probability above 99.78% under independent fair trials and above 99.34% under the specified fixed, balanced effects $\pm\operatorname{atanh}(1/128)$ in both families. Neither probability is asserted for effects drawn from the model priors.

The first version of the asymmetric calculation used the within-family coefficient on the common shift. Its inequality was false. The revised proof uses $2g/(2g+4)$ on that direction and passes an independent exact check. Local sources include proofs/sums-review, proofs/blocks-review, proofs/asymmetric-review and proofs/rotation-review. The Lean file covers the pointwise identities and the two different eigenvalues. The full comparisons, sampling costs and asymptotic constants are written arguments. The main practical question is the cost of a reliable finite-precision implementation.

## What rotations and sparse graphs can change · 16 December 2026

For balanced arrays and $b\to\infty$ with $b=o(g)$, the proposed optimum over orthogonal changes of the whitened coordinates and arbitrary independent blocks of dimension at most $b$ satisfies
$$
b(-\log a_{\mathrm{rot}})\to\sqrt{5/3}.
$$
The original $\sqrt{7/3}$ coefficient is coordinate-specific. A single $\pi/4$ rotation of the common mean against a contrast on a vanishing fraction of rows attains the improvement. The remaining contrast of the two means costs a positive amount. Check the necessity argument against rotations moving many block means simultaneously.

For a **single** directed acyclic graph on the output coordinates with $m$ edges and bounded averaged sixth powers of the shifts, the proposed bound in any orthogonal coordinates is
$$
-\log a\ \ge\ (1+2m/g)^{-1}-O(1/g).
$$
Thus rejection $O(1/g)$ requires $\Omega(g^2)$ edges in this class. For $g\ll m\ll g^2$ the leading coefficient in units of $g/m$ lies between $1/2$ and $\sqrt{5/3}$ at balance. Resolving this gap is the open problem. A hidden mixture label or additional state changes the class.

The [three-square proof](https://github.com/Numenomics/pudding/blob/main/lean/src/Foundations/Posterior/Sums.lean) and [envelope proof](https://github.com/Numenomics/pudding/blob/main/lean/src/Foundations/Posterior/Envelope.lean) cover pointwise ingredients. The rotation and graph asymptotics still need independent review. Use the corrected common-shift eigenvalue in the asymmetric certificate above.
