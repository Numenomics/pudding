# Snapshot of papers#37

Copied from https://github.com/Numenomics/papers/issues/37 on 18 December 2026, before the issue was closed.

## Research candidate — one fitted transport for crossed logistic effects and their unknown variances

## Why track it

A complete $g\times g$ binary array has $2g$ unknown effects. Each effect occurs in $g$ observations. At one observation per cell, a Gaussian can capture local curvature while missing a persistent skew across the full vector. Can we recover the joint posterior with a single fit?

**Provisional leading mathematical statistics candidate.** The first written proof survived an independent mathematical audit. The joint extension and the precise sharp limits still need a separate check. This project concerns approximation accuracy. It makes no claim to a production speedup.

## Proposed separation

Consider the additive logistic model with independent Gaussian priors conditional on two population precisions, fixed replication and complete observations. The upper bound applies to uniformly bounded true logits or two independent populations of Gaussian true effects.

* Fit a mode and Hessian, work in whitened coordinates and add a quadratic displacement with a trace correction. Continue each scalar square linearly outside a leverage-scaled interval. The Jacobian perturbation has operator norm at most $1/3$ everywhere, so the map is globally invertible. For bounded fitted logits and bounded total weighted leverage the proposed sum of the two KL divergences is $O(h_{\max}\sum_i c_i h_i)$, where $h_i=x_i^\top H^{-1}x_i$ and $c_i=b_i p_i(1-p_i)h_i$.
* A stronger argument allows both variances to be unknown with a prior supported on a fixed compact rectangle of strictly positive precisions. Integrate the null direction, fit once at unit precision, translate the Gaussian and weight the two precision coordinates analytically. The proposed joint sum of KL divergences is $O(1/g)$ with high probability. Fixed higher orders aim for $O_k(g^{-k})$.
* At success probability $3/4$ in every cell, one trial per cell and fixed known prior precision, every rule selecting one unchanged vector from two Gaussian candidates has limiting TV error greater than $0.07006$ even with arbitrary dependence and different Gaussian marginals. This permits knowledge of the posterior. Allowing a nonlinear change to the vector escapes the lower bound.

## Priority and risks

[Katsevich and Katsevich, Theorem 8.3](https://arxiv.org/pdf/2602.23151#page=33) already give polynomial transports of arbitrary fixed order. The claims worth checking are global invertibility, the leverage rate in both KL directions, the joint precision law and the separation against all finite Gaussian pools. Compare [Katsevich and Rigollet](https://arxiv.org/abs/2301.02168) on Hermite cancellation and [Chen, Dafnis and Paouris](https://arxiv.org/abs/1306.2410) on correlated Gaussian products. The related hard-budget problem in #34 holds the proposal fixed.

- [ ] Audit uniform control across the precision rectangle, including the terms in the approximate marginal likelihood. Test whether a precision choice can violate the claimed uniform residual of order $g^{-1/2}$ after a common centering.
- [ ] Check the lower bound against all Gaussian marginals, in particular the cases where the fitted mean or spectrum escapes a compact region.
- [ ] Estimate actual cost of fit, outer integration and transformation. No numerical constants or rounding guarantee are established for the joint result.
- [ ] Identify graph conditions allowing incomplete arrays, and compare with established sparse crossed-effects methods. The present theorem excludes general missingness, unbounded precision ranges and an extra unknown intercept.

The research bundle contains the original derivation in §1 of the fixed-replication study, the one-fit review (§§1–6) and deterministic arithmetic checks. No external publication or formal verification of these claims has taken place.

## How to reconstruct the joint approximation · 16 December 2026

The likelihood has a direction of **order-one posterior variance**. After flipping the sign of the second family, write $n=(\mathbf1,\mathbf1)/\sqrt{2g}$, $r=(\mathbf1,-\mathbf1)/\sqrt{2g}$ and the effects as $\theta+qn$, with $\theta\perp n$. Integrate out $q$ before whitening. On the two within-family contrast spaces and $r$, the precision eigenvalues are $\lambda_a,\lambda_b,2\lambda_a\lambda_b/(\lambda_a+\lambda_b)$. At the end restore
$$
q\mid\theta,\lambda\sim N\left(-\frac{\lambda_a-\lambda_b}{\lambda_a+\lambda_b}r^\top\theta,\ \frac{2}{\lambda_a+\lambda_b}\right).
$$
A proof treating all inverse Hessian eigenvalues as small would lose this direction. Keep the prior quadratic and mean map displacement in the two-dimensional precision weights. Weak convergence of a score is insufficient for the KL proof. The reviewed argument also bounds polynomial moments under the posterior.

At fixed replication the original clipped correction and the Gaussian obstruction survived the audit. The proposed one-fit joint extension allows arbitrary mixing measures on a **fixed positive compact rectangle**, even point masses. The two-candidate lower limits at $p=3/4$ distinguish arbitrary dependence (above 0.07006) from independence (above 0.0783). Both concern unchanged candidates. A nonlinear transport can evade that comparison. The growing-batch optimization was outside this audit.

For a restart, first check uniformity in both precisions including the normalizing determinant. Compare the cost of the same fit plus the outer two-dimensional integration with #38. The shared-measurement example in #47 assumes a different observation structure.
