# #22 · A conditional-moment control variate for bipartite Gibbs samplers

[papers#22](https://github.com/Numenomics/papers/issues/22) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

In bipartite spike-and-slab models a Gibbs sampler already computes each inclusion probability given its neighbors. Can one extra conditional moment per site reduce the variance of these estimates by a whole order in the coupling strength?

## Method

The base measure per site is a spike at zero plus a standard Gaussian slab weighted by $e^{b_i}$, tilted by $\exp(h^\top x+x^\top Jx/2)$ with bipartite $J=\epsilon K$. With $t=h+Jx$, put $p=\mathrm{logistic}(b+t^2/2)$, $m=pt$ and $v=p+p(1-p)t^2$. Pick a center $a$ near the fixed point and $v_0=v(h+Ja)$.

- The known control subtracts from each power of $(J(x-a))_i$ its expectation given the opposite color class.
- The new control adds $B=[H(x-a)]^2-[H(m-a)]^2-H^{\circ2}v$ with $H=J\,\mathrm{diag}(v_0)J$. It has zero mean by conditioning on the opposite color.
- Regress all $p_i$ on powers one to four plus $B$, fitted on separate folds. The sparse cost is $O(Nd\Delta+d\Delta^2)$.

## Main claims and their scope

- For fixed invertible $K$ and degree at least four, the best additive power control leaves variance $\Theta(\epsilon^8)$. The new control reaches $O(\epsilon^{10})$, and two further products reach $O(\epsilon^{12})$.
- A Poincaré argument bounds the maximal correlation between colors by $r_*=\lambda v_*/(1-\lambda v_*)$, so the orders carry over to stationary full-sweep asymptotic variance.

This covers weak coupling, bipartite graphs, fixed degree and stationary sweeps. It does not cover burn-in or fitted coefficients.

## Proof status

Written arguments with one AI review. Simulation recovered standard-deviation slopes 3.96, 4.95 and 5.98. The two-projection calculation matched 210 finite tables to $7\times10^{-15}$.

## Failure cases and why it was dropped

- On the OrchardSprays data the time-adjusted gain was 6.56 times with tight regularization, 2.36 times at intermediate regularization and 0.60 times (a loss) under a broad prior.
- A non-bipartite graph caused a silent error of 156 standard errors.
- Direct enumeration remains competitive at the tested sizes, and the weak-coupling Taylor term is predictable.
- Numenomics has no Gibbs sampler. Its control variates (`numenomics-cascade/src/tce/stein_zv.rs`) use gradients and do not need this construction.

## Files

`bundle/review/22/`: the review, `check.py`, `model.py`, `oracle.py`, `experiment.py` and outputs. `results.csv` (119 KB) is kept because the checker reads it. The checker ran without error on 18 December 2026.
