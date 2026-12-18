# #20 · Query cost of many independent draws from a scalar posterior

[papers#20](https://github.com/Numenomics/papers/issues/20) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

One scalar posterior is reused for $M$ independent draws. On $[0,1]$ the log numerator is $f(x)=C+\sum_j\alpha_j\log((1-x)a_j+xb_j)$ with nonnegative $\alpha_j$ summing to at most one. The sampler sees exact point values of $f$, but not the factor list or the normalizer. How many evaluations does the whole sample need?

## Method

- Lower bound: hide a unit vector $\theta\in\mathbb R^k$ in the coefficients of $k\approx\log^2M/6400$ factors at geometric locations $t_i$. Each oracle answer is affine in $\theta$. From an accurate joint sample, bin counts recover $t_if'_\theta(t_i)$, and inverting a Cauchy matrix recovers $\theta$. After $r$ linear measurements the error is at least $1-r/k$, which forces order $k$ queries.
- Upper bound: strip $1/(8M)$ from each end, interpolate the log factors with Chebyshev values on $O(\log M)$ geometric panels, and use rejection with a cheap threshold test.

## Main claims and their scope

- The worst-case expected query count for the whole iid sample is $\Theta(\log^2(2M))$. The lower bound allows adaptive randomized samplers, bounded-order derivatives and joint TV below 1/8.
- A later review shows the squared log is specific to this class. Ordinary products $P(x)=\prod_j(1-x+\rho_jx)$ need $\Theta(\min(n,\log M))$ calls, and averaged logs need $\Theta(\min(n,L\min(L,\log B)))$ with $L=1+\log M$.

Exact real arithmetic is assumed. Writing the $M$ outputs still costs linear work.

## Proof status

Written arguments with one AI review. The audit compared 2,760,282 proposal decisions with direct evaluation and found no disagreement. The bin decoder, the inverse bound and the random stopping argument were not independently checked.

## Failure cases and why it was dropped

- The $\log^2M$ rate comes from one contrived function class with fractional powers and a growing number of factors.
- Evans and Swartz already give polynomial envelopes for this kind of target.
- A practical cubic variant used a median 30.5 calls for 1,048,576 draws against 300 for adaptive rejection, and 147 ms against 321 ms. On cheap targets it lost. That variant uses slopes and floating point and is separate from the theorem.
- Numenomics samples with gradients in many dimensions and has no many-draw scalar sampler that would use this.

## Files

`bundle/review/20/`: the review, `check.py`, `experiment.py` and `results.csv`. The checker ran without error on 18 December 2026.

## Related

[#15](../15-gradient-budgets/README.md) treats one draw from many independent blocks.
