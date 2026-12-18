# Research candidate — exact iid posterior simulation with linear expected work after reading crossed binary data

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
