# [Research candidate — sharp gradient budgets for a joint draw from many small posterior blocks](https://github.com/Numenomics/papers/issues/15)

## Independent theorem check · 16 December 2026

The exact expected-cost bound survived a second proof using likelihood densities that still applies when revealing coordinates destroys the rank of earlier measurements. In the scalar case, after division by $\log D/\log\log D$, the leading cost of an exact joint sample is 1 with any one total value plus gradients and 1/2 with separate values. Fixed-error deadlines and expected running costs are distinct. All claims use known scalar blocks, the specified Hessian bounds and exact real arithmetic.

A stronger proposed extension permits $D^{o(1)}$ adaptive, arbitrarily precise real linear combinations of the values per call without changing the first constant. Its small-ball comparison needs a separate audit. See **proofs/expected**, particularly §§4–5. A sampler with the specified scalar total-value oracle and uniform exact expected cost below $(0.99+o(1))\log D/\log\log D$ would refute the original endpoint.
