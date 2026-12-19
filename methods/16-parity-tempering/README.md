# #16 · Independent sampling across a parity phase transition

[papers#16](https://github.com/Numenomics/papers/issues/16) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

A sparse parity posterior can have two separated populations: a large cloud of assignments and a small set a few flips from a known aligned state. Can an independent sampler estimate both masses while ordinary tempering stays exponentially slow?

## Method

There are $k$ bits and $2k$ random parity rows with randomized odd lengths. With $t=\tanh\beta$, $r=(1-t)/(1+t)$ and $\lambda=2^{-k}(1+t)^{2k}$, the target is $\mu(x)=\lambda r^{|Ax|}$.

- Disordered branch: keep each row with probability $t$ and draw uniformly from the kernel of the kept rows. This lies below $\mu$.
- Aligned branch: with $H$ the raw hits on flipped bits and $C$ the per-row half-counts rounded down, $|Ax|=H-2C$. Use the positive truncation $O_J(x)=\lambda r^{H(x)}\sum_{j\le J}\binom Cj(r^{-2}-1)^j$, which also lies below $\mu$.
- Mix the two branches in proportion to their masses.

## Main claims and their scope

- For each fixed order $J$, the mixture has ensemble-average TV $O((\log^2k/k)^{J+1})$ at polynomial work. The average is over random matrices. It does not certify one realized matrix.
- In the critical window the normalizer tends to $1+\exp(b+e^{-a})$, and the flips near zero are asymptotically Poisson.
- Code Swendsen–Wang and parallel tempering with polynomially many replicas mix exponentially slowly from a worst start, even at the target replica. This covers local moves of $o(k)$ bits and swaps of whole replicas only.
- At 512 bits, directed arithmetic bounds the expected TV of the one-cancellation correction by 0.016980. Rank-filtered thinning has a lower bound of 0.706916.

## Proof status

Written arguments with one AI review. A directed rational computation (integer square roots, a series for $\log 2$ with remainder, outward rounding) checks the finite inequalities at 256 to 2,048 bits. That check depends on the combinatorial inequalities, which are only argued.

## Failure cases and why it was dropped

- The ensemble is hand-built. The independent sampler is given the aligned center for free.
- With 1/32 corrupted reports the two phases coexist only at an assumed error rate near 27%. At the calibrated rate the posterior concentrates on one configuration, so the Bayesian motivation falls away.
- On structured blocks of five bits the corrected method has TV above 0.90 at 500 bits. Plain thinning won all six exhaustive six-bit controls.
- The tempering bottleneck is standard (Woodard, Schmidler and Huber 2009), and Code Swendsen–Wang already has a bottleneck proof on another model.
- Harlequin already has a GF(2) parity sampler (`projects/74_syndrome_mcmc`). This ensemble adds nothing practical to it.

## Files

`bundle/review/16/`: the review, `check.py` (exact shell sums and interval checks), `finite.py`, `sample.py` and their outputs. The checker ran without error on 18 December 2026 (about 15 s).
