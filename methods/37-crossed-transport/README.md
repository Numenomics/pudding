# #37 · One fitted transport for crossed logistic effects

[papers#37](https://github.com/Numenomics/papers/issues/37) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

A complete $g\times g$ binary array with one observation per cell has $2g$ unknown effects, each seen in $g$ observations. A Gaussian captures the local curvature but misses a skew that persists across the whole vector. Can one fit recover the joint posterior?

## Method

- Fit a mode and Hessian and work in whitened coordinates. Add a quadratic displacement with a trace correction. Continue each scalar square linearly outside an interval scaled by leverage. The Jacobian perturbation then has operator norm at most 1/3 everywhere, so the map is globally invertible.
- Unknown variances: the likelihood has a direction $n=(\mathbf1,\mathbf1)/\sqrt{2g}$ with order-one posterior variance. Integrate it out before whitening. Fit once at unit precision, translate the Gaussian and weight the two precision coordinates analytically. Restore $q\mid\theta,\lambda\sim N(-\frac{\lambda_a-\lambda_b}{\lambda_a+\lambda_b}r^\top\theta,\ 2/(\lambda_a+\lambda_b))$ at the end.

## Main claims and their scope

- With bounded fitted logits and bounded weighted leverage, the sum of both KL divergences is $O(h_{\max}\sum_ic_ih_i)$, with $h_i=x_i^\top H^{-1}x_i$ and $c_i=b_ip_i(1-p_i)h_i$.
- With both variances unknown and a prior on a fixed compact rectangle of positive precisions, the joint KL sum is $O(1/g)$ with high probability. Fixed higher orders aim at $O_k(g^{-k})$.
- At success probability 3/4 in every cell, any rule that picks one unchanged vector from two Gaussian candidates has limiting TV above 0.07006 (above 0.0783 with independent candidates). A nonlinear map escapes this bound.

Complete arrays only. Missing cells, unbounded precision ranges and an extra intercept are excluded.

## Proof status

Written arguments. The first proof and the Gaussian obstruction survived one AI audit. The joint extension with unknown precisions had a separate AI review. The checkers run deterministic arithmetic on the constants. Nothing is formalized.

## Failure cases and why it was dropped

- Katsevich and Katsevich (arXiv:2602.23151, Theorem 8.3) already give polynomial transports of any fixed order. What remains (global invertibility, the leverage rate in both directions, the two-candidate bound) is incremental.
- A proof that treats all inverse Hessian eigenvalues as small loses the order-one direction. Any reuse must keep the integration step.
- No numerical constants, rounding guarantee or cost estimate exist for the joint result.
- Numenomics already detects crossed designs (`CrossedPlateStructure` in `numenomics-ir`), and Cascade fits frozen transport shells. A skew shell should start from the published transport literature rather than from this note.

## Files

- `bundle/proofs/replication/`: the fixed-replication derivation and checker.
- `bundle/proofs/map-review/`: the one-fit review (sections 1 to 6) and checker.
- `bundle/tracking/crossed.md`: the original brief.

Both checkers ran without error on 18 December 2026.

## Related

[#38](../38-crossed-exact-draws/README.md) and [#41](../41-dependence-for-rejection/README.md) treat exact rejection on the same arrays.
