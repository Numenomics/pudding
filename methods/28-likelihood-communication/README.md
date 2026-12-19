# #28 · Bits needed to send a likelihood that works under any later prior

[papers#28](https://github.com/Numenomics/papers/issues/28) · [issue snapshot](issue.md) · Dropped 18 December 2026 · Not salvaged

## Problem

After Gaussian latent effects are integrated out, how many bits must a sender keep so that a receiver can choose any prior later and still recover the posterior to TV tolerance $\epsilon$?

## Method

- The experiment is $z\mid(t,\theta,C)\sim N(\sqrt E\,W\theta,\ I+t\,\mathrm{diag}(1/a_i)+WCW^\top)$ with a public design, $\|z\|^2\le E$ and $1\le a_i\le e^L$.
- Scalar case: the private energy curve is $F(t)=\sum_iq_ia_i/(a_i+t)$. The worst posterior TV between two curves is $\tanh(\mathrm{osc}(F-G)/8)$. A Cauchy determinant on a geometric grid gives the volume lower bound.
- Upper bound: split into log-scale blocks, round cumulative energies, and compress each block with Zolotarev rational sweeps. Allocate precision by the product of the coefficient and sensitivity contractions.
- Rank $r$: send $r+1$ scalar curves and recover the cross terms by polarization.

## Main claims and their scope

- With $p=\log(E/(L\epsilon))$ and $L,p\to\infty$, the optimal message length is $(1+o(1))(r+1)Lp^2/(2\pi^2\log2)$ bits.
- With at most $N$ distinct public scales, the leading length in nats is $(r+1)\sum_{j<N}(p-j\lambda(L))_+$, where $\lambda(L)$ is a ratio of complete elliptic integrals.

This is a worst case over public designs with agreed codebooks, deterministic one-way messages and uniform TV over responses and priors. A fixed design can need far fewer bits.

## Proof status

Written arguments with one AI review. The review found that the ascending-prefix rounding can lose almost a full step rather than half a step (0.9654455 steps in one example). Rounding suffixes fixes this at the same bit cost, and the leading constant survives. The floating-point decoder is not rigorously rounded.

## Failure cases and why it was dropped

- The rate and the elliptic-integral exponent are close to classical results: Zolotarev, Beckermann and Townsend (2019) on Cauchy matrices, and the metric entropy of Laplace and Stieltjes transforms. No priority search was done.
- The communication model is contrived. On a rank-two Eight Schools variant the message used 377 bits, against 48 bits for sending the data exactly. On a Boston GP example a vector code used 1,394 bits against 4,554 for the raw responses.
- No privacy or time saving is claimed, and nothing in the Numenomics code sends likelihood messages.

## Files

- `bundle/review/28/`: the review, `check.py`, `experiment.py`, `results.json` and `audit.txt`.
- `bundle/tracking/update-28.md`: the rounding correction.

The checker ran without error on 18 December 2026.
