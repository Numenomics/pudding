# #43 · Fair-bit limit for posterior reports, and a direct solver on logistic trees

[papers#43](https://github.com/Numenomics/papers/issues/43) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Salvaged as [numenomics#75](https://github.com/Numenomics/numenomics/issues/75)

## Problem

1. How many fair random bits does a whole batch of posterior draws need at a stated reporting precision?
2. On a logistic forest, can deterministic elimination give marginals, log evidence and draws without any Markov chain? Which subtrees have the same posterior, so their integrals can be reused?

## Method

Bit limit. Report $\lfloor X_i/h\rfloor$ with $h=2^{-40}$ at every coordinate, with joint TV at most $10^{-6}$ against equally rounded independent draws. The lower bound clips cell masses and compares them with the Gaussian clipped integral, conditioning on earlier intervals. The upper bound is a sequential decoder that uses conditional normal quantile intervals and gives each retained leaf its target probability plus a reserve of one address.

Tree solver. Each vertex has a standard normal prior. Each forest edge has one Bernoulli observation with logit $g_e+s_{ei}x_i+s_{ej}x_j$.

- Compute $r_e=2y_e-1$ and $h_i=\tfrac12\sum_{e\ni i}r_es_{ei}$ on the full graph and substitute $x_i=h_i+a_iz_i$. Each edge then becomes $1/(2\cosh((z_i-z_j+b_{ij})/2))$ with $b_{ij}=s_{ei}a_i(g_e+s_{ei}h_i+s_{ej}h_j)$.
- Two subtrees have the same normalized law, up to a signed permutation and a translation, exactly when one isomorphism preserves all directed labels $b_{ij}$ up to a common sign per component. Comparing raw factors misses this. In the small test, $X_2$ has the law of $X_1+1$.
- Approximate every message by positive polynomial panels on a box $[-W,W]$. Two passes give all one-coordinate marginals and the log evidence. Draws go parent-first.

## Main claims and their scope

- For $D=2^{26}$ reports, the minimum hard cap is 2,821,772,544 fair bits over all densities $\exp(-\|x\|^2/2-V(x))$ with convex $V$. One bit fewer gives a Gaussian witness with TV above $1.00040653\times10^{-6}$. The decoder's upper certificate on the forest is below $9.998725\times10^{-7}$.
- On a forest with $2^{20}$ vertices, the integer reference computes the log evidence with error below $2^{-95}$, and the marginal TV bound is below $2^{-87}$.
- For one joint surrogate with $n$ vertices, $m$ edges and maximum degree $D$, joint TV is below $\epsilon$ and log-evidence error below $\epsilon/2$ with $W\ge D/2+\sqrt{2\log(16n/\epsilon)}$ and panel degree $k=\lceil\log_2(4096(n+m)/\epsilon)\rceil$.

These are bounds on randomness and accuracy. The integer code needs large memory and costly preprocessing. No full-size run and no wall-time comparison exist.

## Proof status

Written arguments with several AI reviews: the cap (`cap-review`), the allocation (`reserve-review`), the arithmetic (`radial-review`), the evidence bound (`tree-review`) and the marginals (`marginal-review`). The finite allocation and error-accounting lemmas are proved in Lean in [`Resolution.lean`](../../lean/src/Foundations/Posterior/Resolution.lean) (namespace `Posterior.BitBudget`) and [`Reserve.lean`](../../lean/src/Foundations/Posterior/Reserve.lean) (namespace `Posterior.SequentialReserve`). The continuous approximation, the numerical backend and the shifted-tree criterion are not formalized. The structural checker tests 2,592 marked trees in exact rational arithmetic and rejects a cycle.

## Failure cases and why it was dropped

- Closing the last 12 bits of a 2.8-billion-bit budget at 512-bit, degree-420 cost is a curiosity with no practical use.
- Memory at high-degree hubs is the main implementation risk.
- The shift trick needs independent standard normal priors and unit-sign pairwise logistic factors. Wider separators need an ownership check: treating a shared variable as two copies is wrong (`bundle/proofs/revisit-compile/separators.md`).
- After the data are observed there may be no reuse at all.

## What was salvaged

Both screens recommended keeping the compiler part as engine work. [numenomics#75](https://github.com/Numenomics/numenomics/issues/75) proposes the shifted-tree key as a memo key next to the cell-aggregation pass in `numenomics-ir`, and a deterministic scalar-tree elimination pass beside the discrete and Gaussian passes. It names `revisit-compile/check.py` and `tree/tree.py` as test references.

## Files

- `bundle/proofs/tree/`: the bit proofs (`frontier.md`), integer implementation (`tree.py`, `arith.py`, `tape.py`), arithmetic analysis and continuous marginals.
- `bundle/proofs/radial/`: the sequential decoder that reaches the exact cap.
- `bundle/proofs/revisit-compile/`: the shifted-tree criterion, the joint surrogate and the separator supplement. `check.py` here is the script from the issue, and it imports `separators.py`.
- `bundle/proofs/cap-review`, `tree-review`, `marginal-review`, `reserve-review`, `radial-review`: reviews and checkers.
- `bundle/proofs/envelope/`: a dependency of `tree/check.py` and `radial/check.py`.
- `bundle/tracking/`: the brief and update.

All nine checkers ran without error on 18 December 2026. `tree-review` and `marginal-review` take about 40 s each.
