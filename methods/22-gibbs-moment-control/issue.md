# Snapshot of papers#22

Copied from https://github.com/Numenomics/papers/issues/22 on 18 December 2026, before the issue was closed.

## Research candidate — a conditional-moment control that changes the variance order of Gibbs estimates

## Why this could be a methods paper

In bipartite spike-and-slab models, a Gibbs sampler already computes each inclusion probability given its neighbors. The proposed estimator uses one additional conditional moment per site to capture interactions between the neighbors' responses. The candidate separation is against optimal additive power controls, including fixed degrees higher than the new feature. A further argument appears to transfer the separation to stationary deterministic-sweep asymptotic variance.

## Construction and candidate separation

The per-site base measure is a spike at zero plus a standard Gaussian slab weighted by $e^{b_i}$. Tilt by $\exp(h^\top x+x^\top Jx/2)$ with symmetric zero-diagonal bipartite $J=\epsilon K$ and $I-J\succ0$. For $t=h+Jx$ write $p=\mathrm{logistic}(b+t^2/2)$, $m=pt$, $v=p+p(1-p)t^2$. Choose a deterministic center $a$ near the fixed point of $m(h+Ja)$. Put $v_0=v(h+Ja)$.

The established control idea subtracts from each power of $(J(x-a))_i$ its expectation conditional on the color class containing $i$. Instead of adding one more power, also compute $H=J\mathrm{diag}(v_0)J$ and
$$
B=[H(x-a)]^2-[H(m-a)]^2-H^{\circ2}v .
$$
Squares are componentwise. This has zero mean by conditioning on the opposite color. Regress all $p_i$ on powers one through four plus $B$ using independent training folds. An analytic version can propagate Taylor corrections of the conditional means and variances four times. Its sparse cost for $N$ complete states, $d$ sites and maximum degree $\Delta$ is $O(Nd\Delta+d\Delta^2)$ including all sites.

For fixed invertible $K$, a row with at least two neighbors and nonzero $p_i''(h_i)$, the proposed optimal additive-power variance is $\Theta(\epsilon^8)$ for every fixed maximum degree at least four. The extra controls attain $O(\epsilon^{10})$. At zero coupling the normalized additive powers span only one-variable polynomials in $Y=K(x-m(h))$. The limit of $B_i/\epsilon^4$ contains a mixed product $Y_jY_k$ with strictly positive projection residual because the all-slab component has full support. The analytic recursion cancels the leading random fourth-order term. The comparison excludes general mixed dictionaries and growing degrees.

## Correlated sweeps

Let $\lambda=\|J\|_{\rm op}$. Absorb $-\lambda x_i^2/2$ into each base law and introduce a Gaussian auxiliary field with matrix $C^\top C=J+\lambda I$. If $v_*$ bounds the single-site variance under every further linear tilt and $2\lambda v_*<1$, the auxiliary negative log Hessian is at least $(1-2\lambda v_*)I$. Each color's block has $\|C_A\|^2=\lambda$. Poincaré and conditional variance decomposition then bound maximal correlation between colors by $r_*=\lambda v_* /(1-\lambda v_*)$. For the two conditional-expectation projections, stationary full-sweep asymptotic variance divided by one-draw variance lies in $[1/(1+r_*),1/(1-r_*)]$. This transfers both orders uniformly over fixed control coefficients as $\epsilon\to0$. Check this proof independently. It covers neither burn-in nor random fitted coefficients.

## What ran

- A six-site full-rank experiment gave empirical SD exponents 4.003 for five powers and 5.026 for four plus the propagated square. Checks of the two-projection calculation matched the extreme variance ratios on 210 finite tables to within $7\times10^{-15}$.
- Over 12 fresh batches using the same stationary-target model, the time-adjusted mean square gain over the better of two power fits was 6.56-fold on tightly regularized real OrchardSprays data, 2.36-fold at intermediate regularization and 0.60-fold under a broad prior. The Gibbs runs had finite warmup. These comparisons used independent enumerated references.
- Violating bipartiteness caused a silent error reaching 156 estimated standard errors in the control. Enforce the structural assumption or derive alternate conditional integrations.

## Closest work and tests

Compare [Berg et al.](https://arxiv.org/abs/1912.06926), [spatial Monte Carlo integration](https://arxiv.org/abs/2009.02165), [perturbative controls](https://arxiv.org/abs/2404.10707), [the two-projection analysis](https://arxiv.org/abs/2201.12500) and [crossed-effects inference](https://arxiv.org/abs/2103.10875). Test against learned low-rank cross-products, asymptotic-variance optimal fits and a sparse implementation at scale. A valid additive-power fit with smaller asymptotic order on the specified nondegenerate class would refute the lower bound. Keep numerical claims separate from the stationary theorem.

## Review of the control hierarchy and its cost · 16 December 2026

At weak coupling the additive lower bound extends from polynomial controls to arbitrary one-field functions under the stated rank conditions. The proposed hierarchy leaves variance of order $\epsilon^8$ for the additive class and generically $\epsilon^{10}$ even after adding every quadratic product. Two further products after the square give a cubic correction of order $O(\epsilon^{12})$. The rank tests also cover singular designs. The transfer to stationary complete Gibbs sweeps uses the sweep law and does not justify a fitted-start guarantee.

The independent calculation recovered standard-deviation slopes 3.96, 4.95 and 5.98. On the broad-prior Orchard example, adding the square to two powers and two sine/cosine pairs improved pooled error times CPU cost by a factor of 1.79 against the corresponding Fourier fit. With fixed frequencies the comparison against five powers was 5.31, falling to 1.14 after charging the frequency search over 16 batches. Direct enumeration remains competitive at that size, and the extra cubic work paid off only on the weak case.

Keep the specialist theory claim. Check the rank assumptions, variance under strong coupling and all tuning costs on larger sparse designs before making an implementation recommendation.
