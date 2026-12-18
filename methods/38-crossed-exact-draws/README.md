# #38 · Exact iid draws for crossed binary arrays with linear expected work

[papers#38](https://github.com/Numenomics/papers/issues/38) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

A complete binary array has $g$ rows and $g$ columns, log odds equal to a row effect plus a column effect, and standard normal priors. Can we draw exact independent vectors of all $2g$ effects in expected work proportional to the output size, after one pass over the data?

## Method

- Compress the data to margins in $O(g^2)$. Build a global product envelope. A fourth-power inequality and a convex conjugate bound control the tails, where plain Gaussian proposals have infinite weight variance.
- Stronger version: bound the target between integrable polynomials relative to a shifted Gaussian and a second product measure. The upper density is a sum of two nonnegative squared-polynomial tilts. Masses and conditionals reduce to fixed-degree polynomials in a few power sums.
- Extensions cover a fixed number of nonzero group anchors, complete rectangles, bounded-degree missing cells, a multiscale construction for varying effects and Gaussian-generated effects.

## Main claims and their scope

- On balanced or otherwise good margins, each exact vector costs $O(g)$ in expectation, in ideal real arithmetic.
- For each fixed $J$, the outer rejection probability is $O_J(g^{-J})$ at $O_J(g)$ expected work.
- At $g=4096$ with balanced margins, the weak-signal calculation certifies acceptance above 0.99902857 and fewer than 8,200.04 scalar trials per 8,192-dimensional vector.
- Envelopes built from likelihood tangents need $M_{\min}\asymp\sqrt d\,(d/(2\log(1/p_0)))^{d/2}$ pieces at fixed acceptance $p_0$.

Guarantees are conditional on good margins. Exceptional data need the exact Gibbs safeguard from [papers#40](https://github.com/Numenomics/papers/issues/40). Plain prior rejection can need $2^{g^2-2g}$ attempts on average.

## Proof status

Written arguments. The global envelope and the clustered construction each passed a separate AI proof check. The Gaussian-effect and margin-only extensions have not had their own review. Supporting pointwise inequalities are proved in Lean in [`Envelope.lean`](../../lean/src/Foundations/Posterior/Envelope.lean) (namespace `Posterior.CrossedRejection`). Generation costs, the margin theorem and the fallback are not formalized.

## Failure cases and why it was dropped

- With the explicit constants of the general bounded-effect construction, even a balanced passing array has acceptance below $\exp(-4\cdot10^{15})$. The first Gaussian extension needs $\log g>30396$ before it applies.
- Higher-order rules can need over 107 million coefficient slots per suffix.
- Only complete, balanced or weak-signal arrays with known prior scales are covered. Real crossed designs are incomplete and unbalanced and have unknown variances.
- A timeout that depends on the proposed value biases the output. Every attempted draw must finish before the safeguard is used.

## Files

`bundle/proofs/`: `moment-design`, `exact-review`, `rectangle-review`, `envelope`, `envelope-review`, `continuous` (with `gaussian.md`), `continuous-review`, `margins-review`, `bands-review` and `perfect-review`, each with a checker and transcript. `bundle/tracking/` holds the brief and the cost correction.

All ten checkers ran without error on 18 December 2026.

## Related

[#37](../37-crossed-transport/README.md) approximates the same posterior with a transport. [#41](../41-dependence-for-rejection/README.md) asks how much dependence exact rejection needs.
