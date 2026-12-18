# #19 · One coupled exact simulation for all leave-one-out posteriors

[papers#19](https://github.com/Numenomics/papers/issues/19) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

When one observation is dropped from a logistic regression, every leave-one-out (LOO) posterior can share one latent sample if each fold moves it slightly differently. Can all folds be sampled exactly at once, including the rare cases where the shared draw is wrong, in expected linear time?

## Method

- Whiten to an identity Hessian. Pull each deletion back through $z+s_i+(H_i-T[s_i])z/2$, where $s_i,H_i$ are the row gradient and Hessian and $T$ is the full third derivative.
- Use one common rejection test with Taylor bounds and Poisson marks for row residuals. A second shared exponential or marked residual lists catch the exceptions. Each fit keeps its first success.
- Higher orders: expand the residual potential in Hermite polynomials and add a displacement that cancels its nonconstant terms, with a cutoff beyond radius $O(\log n)$.

## Main claims and their scope

- For fixed-dimensional logistic regression with $O(n^{-1/2})$ row norms after whitening, $S$ frames cost $O(n+S)$ work and storage in compressed form. Writing all draws costs $O(nS)$.
- The probability that any fold uses a different input is $O(n^{-1})$ for a translation and $O(n^{-3/2})$ for an affine map, with a proposed matching lower bound for affine maps.
- With a degree-$m$ polynomial displacement the probability is $O(n^{-(m+2)/2})$ per frame, with a matching obstruction in a scalar class.

## Proof status

Written arguments with one AI review. Only the scalar coefficients and uncorrected distances of the higher-order extension were tested numerically. The general higher-order simulator is a specification, not code.

## Failure cases and why it was dropped

- On the Wells data the RMS deletion-effect errors were $1.89\cdot10^{-4}$ for affine sampling, $7.1\cdot10^{-5}$ for a deterministic influence approximation, $2.40\cdot10^{-6}$ for a fourth-order control and $3.12\cdot10^{-12}$ for nine-node quadrature. Exact coupled draws were the least accurate way to estimate deletion effects.
- At ten parameters plain importance sampling won for means. High leverage breaks the simple envelope.
- The archived simulator returned the wrong second output in full mode. With eight identical rows, 645 of 8,192 frames needed repair, and the mean moved from −0.2202 to −0.4383 (direct integration: −0.4483). Treat any unpatched output as unreliable.
- Numenomics has no LOO feature. Its PSIS code (`numenomics-diag/src/psis.rs`) estimates tail indices and has no use for coupled deletion draws.

## Files

`bundle/review/19/`: the review, `check.py`, `controls.py`, `study19.py` and outputs. The large `trials.csv` (196 KB) is kept because `summarize.py` reads it.

`check.py` and most scripts here import `sampler` and `study` from an older collection (`tensor-cuts/explorations/frontier/06`) that no longer exists. They do not run as archived. `summarize.py` runs. The saved transcript is `checks.txt`.

## Related

Honest LOO intervals at the PSIS boundary are a separate candidate, [papers#25](https://github.com/Numenomics/papers/issues/25), which is still open.
