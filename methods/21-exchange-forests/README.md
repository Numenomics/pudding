# #21 · Posterior covariance from exchange forests

[papers#21](https://github.com/Numenomics/papers/issues/21) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

Linear response asks how every posterior mean changes under every small local perturbation. That needs the posterior covariance. With few draws the sample covariance is useless in operator norm. Can a pair of draws and the known interactions give a better estimate?

## Method

- Take two independent stationary draws $X,Y$. At each site, condition on the unordered pair of values. The remaining swap labels form a zero-field Ising model with edge coupling equal to half the log cross-ratio of the four factor values. With $w_i=f_i(X_i)-f_i(Y_i)$ the raw estimate is $ww^\top/2$.
- Exchange clusters (arXiv:2502.06578) sample satisfied bonds and keep an entry when its endpoints connect. Instead, choose a spanning forest from the unordered values and revealed bonds, reveal and contract chords until the quotient is a forest, then integrate the remaining signs exactly. Two tree passes apply the matrix.
- For binary spins, replace the diagonal by $1-E[X_i\mid X_{-i}]E[Y_i\mid Y_{-i}]$.

## Main claims and their scope

- The forest estimator is the conditional expectation of the full exchange estimator. It is unbiased and positive semidefinite, and it lowers variance for every fixed linear functional of one pair.
- Under a cluster-size moment condition, the operator-norm error after $m$ pairs has tail $2d\exp[-m\min(t^2/(32Lb^2),t/(8b))]$. A review derived the condition on subcritical ferromagnetic lattices.
- A lower bound shows the logarithmic dependence on dimension is necessary for two-draw procedures that see only pairs and cross-ratios.

## Proof status

Written arguments with one AI review, which kept the concentration result. Two small exhaustive graphs matched the exact covariance to $7.2\times10^{-15}$. The 10×10×10 lattice runs measure Frobenius risk, not the operator tail.

## Failure cases and why it was dropped

- The $O(\log d)$ rate already holds for the existing exchange-cluster estimator.
- On the district exposure query at coupling 0.28 the relative squared errors were 0.04252 for forests, 0.05872 for exchange and 0.00368 for fitting the fields from the same draws. Field fitting was more than 11 times better.
- The corrected diagonal can lose positive semidefiniteness (two-spin counterexample at $J=0.6$).
- Consecutive MCMC draws need not satisfy the pair identity, so the method needs independent pairs.
- Numenomics has no linear-response feature and no Ising sampler that would supply such pairs.

## Files

`bundle/review/21/`: the review, `check.py`, the C++ experiment (`experiment.cpp`, `forest.hpp`) and its outputs. `blocks.csv` (206 KB) and `reference.csv` (131 KB) are kept because the checker reads them. The checker ran without error on 18 December 2026.
