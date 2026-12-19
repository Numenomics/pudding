# Snapshot of papers#21

Copied from https://github.com/Numenomics/papers/issues/21 on 18 December 2026, before the issue was closed.

## Research candidate — estimating all posterior sensitivities by integrating exchange forests

## Why track it

In sparse models, linear response asks how every posterior mean changes under every small local perturbation. Independent draws give a dense sample covariance that can be useless in operator norm if the number of draws is small. The candidate method estimates the covariance through a partially revealed graph, with a matrix-free product in linear time after contraction. A proposed concentration result needs only logarithmically many independent pairs in dimension at fixed accuracy under explicit subcritical assumptions.

## Algorithm and theory

Start with two independent stationary posterior draws $X,Y$. Within each site, condition on the unordered pair of values. The remaining swap labels form a zero-field Ising model. The coupling on edge $ij$ is half the log cross-ratio of its four factor values. With $w_i=f_i(X_i)-f_i(Y_i)$ the raw covariance estimate is $ww^\top/2$.

- [Exchange clusters](https://arxiv.org/abs/2502.06578) sample all satisfied bonds at probability $1-e^{-2|K_{ij}|}$, retaining a raw entry iff its endpoints connect. Instead choose a spanning forest using only unordered values, independent priorities and already revealed bonds. Reveal chord bonds. Contract open chords with relative signs, delete closed ones and repeat until the quotient is a forest.
- Integrate the remaining signs exactly. The endpoint factor is the product of $\tanh K'_e$ along the unique forest path, corrected for known contraction signs, or zero across components. Two tree passes apply the resulting matrix. Revealing edges based on previously hidden satisfaction would invalidate the argument.
- The forest estimator is the conditional expectation of the full exchange estimator given the partial transcript. Hence it is unbiased and positive semidefinite and reduces variance for every fixed linear functional of one pair. On a zero-field chain with $t=\tanh J$ and distance $\ell$, its variance is at most $[(1+t)^2/(2(1+t^2))]^\ell$ times even the variance after unlimited bond replication on the same pair.
- For feature range at most $D$ and full-cluster sizes $S_i$ with $\sup_i E\exp(aS_i)\le L$, put $b=D^2/(2a)$. The candidate operator-error tail after $m$ pairs is at most $2d\exp[-m\min(t^2/(32Lb^2),t/(8b))]$. Each exchange block has rank one. Bound the absolute row sum of its $k$th power by $(D^2 S_i/2)^k$, then symmetrize the trace exponential. This guarantee also holds for the full exchange comparator. An independent-site testing lower bound matches the dimension dependence if only pairs and interaction cross-ratios are supplied.

## Follow-up and evidence

The original method lost on the full covariance at weak coupling. For binary spins replace only the diagonal by $1-E[X_i\mid X_{-i}]E[Y_i\mid Y_{-i}]$. This gives an unbiased drop in expected squared Frobenius error for either graph estimator. Positive semidefiniteness can be lost. Two equal and opposite configurations of a two-spin ferromagnet at $J=.6$ give a concrete counterexample.

Two small exhaustive graphs agreed with the exact covariance within $7.2\times10^{-15}$. On a 10 by 10 by 10 periodic spin grid with fixed noisy local fields, a fresh check used 24 blocks of 128 independent pairs from monotone coupling from the past. One-pair squared Frobenius risks divided by dimension were 0.2416 versus 0.2973 at coupling 0.08 and 2.3088 versus 2.6797 at 0.18 for four forest versus sixteen exchange evaluations, **both** with the corrected diagonal. Paired gaps were 0.05572 ± 0.00121 and 0.37088 ± 0.02401 over blocks. Local conditioning alone gave 0.8381 and 19.455. These experiments score Frobenius risk, not the operator tail. Ordinary consecutive MCMC draws need not satisfy the pair identity.

## Next tests

Compare to [spatial Monte Carlo integration](https://arxiv.org/abs/2009.02165), [graph-guided banding](https://arxiv.org/abs/1606.00451), tuned exchange replication and alternate conditional decompositions. See [linear-response sensitivity](https://jmlr.org/papers/volume19/17-670/17-670.pdf) and [matrix concentration](https://arxiv.org/abs/1004.4389). Check the concentration proof and whether graph regularization already recovers the same rate under the same information. Measure risk on real spatial or mixed-variable models at matched wall time. Downgrade the practical claim if the gain disappears against the best tuned alternative. This is a research prospect requiring independent mathematical and priority review.

## Review of the covariance guarantee and its limits · 16 December 2026

The concentration argument survives. The review derives its cluster condition on each fixed subcritical nearest-neighbor ferromagnetic lattice uniformly in mixed-sign fields. A lower bound on connected boxes also covers the off-diagonal problem. The logarithmic dependence on dimension is shared by the full exchange estimator. The proof of a variance floor for uniformly unbiased two-draw procedures with hidden fields applies even after exact averaging over all exchange labels. Pooling information across pairs escapes that restriction.

On the synthetic district exposure query at coupling 0.28 the relative squared errors were 0.04252 for four forests per pair, 0.05872 for sixteen exchange evaluations and 0.00368 for fitting the fields from the same draws and solving that fitted model. The latter was cheaper on this strip but scales exponentially in strip width. A cheaper Bethe approximation failed badly at 0.38.

**Revised direction.** Lead with operator estimation from posterior draws and known interactions. Keep the forest estimator as a variance reduction within a restricted class. The next comparison needs wider graphs, cross-pair competitors and a downstream response target. The current evidence supports a specialist methods study.
