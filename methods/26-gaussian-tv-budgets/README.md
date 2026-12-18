# #26 · Two-noise Chebyshev Gaussian sampler with an exact TV bound

[papers#26](https://github.com/Numenomics/papers/issues/26) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Salvaged as [harlequin#60](https://github.com/Numenomics/harlequin/issues/60)

## Problem

How accurately can we draw from $N(0,A^{-1})$ using only products $v\mapsto Av$? What is the exact worst TV at a fixed number of products?

## Method

- Comparison lemma: for equal-mean Gaussians with $e^{-t}\Sigma_1\preceq\Sigma_2\preceq e^t\Sigma_1$ in dimension $D$, the worst TV is $W_D(t)=F_D(Dt/(1-e^{-t}))-F_D(Dt/(e^t-1))$, where $F_D$ is the chi-square CDF. The extremizer scales every coordinate the same way. The proof uses complete monotonicity and the Bernstein–Widder theorem.
- Sampler: with spectral bounds $[a_0,b_0]$, $\rho=(\sqrt\kappa-1)/(\sqrt\kappa+1)$, $\tau=-\log\rho$ and $n=2m+1$, the polynomial $(1-R_n(x))/(x\tanh(n\tau))$ built from $T_n$ is positive on the real line. Write it as $P^2+Q^2$ and return $P(A)z+Q(A)w$ for two white noises, using one Clenshaw recurrence with $m$ products.
- Conditioning: if the likelihood depends on $T=DX$ of rank $r$, draw $T$ from its posterior and return $X_0+B(T-DX_0)$ with $B=A^{-1}D^\top(DA^{-1}D^\top)^{-1}$.

## Main claims and their scope

- For $S$ iid draws, the exact minimax TV of one fixed degree-$m$ two-noise filter is $W_{dS}(2\operatorname{atanh}(\rho^{2m+1}))$.
- The conditioned batch has TV at most $W_{(d-r)S}(t_m)$ plus the error on $T$.
- Against randomized, spectrum-informed filters the same TV holds to relative error when $2m+1=o(d)$. Small dimensions allow improvements.
- For adaptive algorithms the single-output complexity is $L/(2\tau)+O(\log L)$, but the proof still misses a logarithmic term.

## Proof status

Written arguments with AI reviews. The checker verifies the formulas and the numerical comparisons in floating point. Rounding is not certified.

## Failure cases and why it was dropped

- Dogariu (arXiv:2611.15849, Lemma 5.4 and Proposition 5.5) already gives the odd Chebyshev polynomial, the two-noise construction and the leading depth constant.
- Priority for the TV formula against Barabesi and Pratelli (2024) is unresolved.
- Wrong spectral endpoints can make the error explode. Lanczos won clearly on a two-eigenvalue control.

## What was salvaged

The practical question stays open: does this sampler with its TV bound beat Lanczos and sparse Cholesky on real sparse problems? [harlequin#60](https://github.com/Numenomics/harlequin/issues/60) proposes a JAX prototype to answer it. The archived numbers to reproduce are TV 0.0513 against 0.3724 for inverse-root interpolation on a periodic grid at eight products, and on a 16,384-dimensional graph with 32 measurements, 504 of 1,024 draws in the event against 1,009 of 1,024 for Euclidean projection.

## Files

- `bundle/review/26/`: the review, `check.py`, `experiment.py` and `results.json`.
- `bundle/tracking/update-26.md`: the priority correction.

The checker ran without error on 18 December 2026.
