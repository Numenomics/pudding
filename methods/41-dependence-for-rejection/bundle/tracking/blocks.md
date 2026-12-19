# Research candidate — how much dependence does exact posterior rejection require after whitening?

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
