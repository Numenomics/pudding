# Research candidate — a sharp fair-bit limit for posterior reports and a direct solver on trees

## Why track it

How many independent unbiased bits are necessary to generate an entire batch of posterior draws at a stated reporting precision? A sampler that spends random bits on every intermediate update may use much more than the final output requires. This is a different question from the number of ordered Gibbs scans in #40.

**Provisional leading theory candidate.** The two arguments below are written proofs with exact arithmetic checks. Independent mathematical, implementation and priority reviews are needed.

## Proposed separation

For the grid $h=2^{-40}$ report $\lfloor X_i/h\rfloor$ at every coordinate. Require joint TV at most $10^{-6}$ from the law of the whole identically reported array. For $D=2^{26}$ scalar reports the proposed minimum hard cap is **2,821,772,544 fair bits** over all positive densities proportional to $\exp(-\|x\|^2/2-V(x))$ with convex finite $V$. This allows a separate unlimited calculation per input. The reported standard Gaussian already forces the lower bound.

* For any clipping level $e^{-a}$, the sum of clipped cell masses is at most the corresponding continuous Gaussian clipped integral plus $Dh^2/4$. The proof conditions on earlier intervals and uses one-dimensional Gaussian contraction. Combined with integer probability rounding this resolves a single bit in the finite calculation, and gives a general threshold to within a vanishing fraction of one bit in the fine-grid regime.
* On a signed logistic forest with $2^{20}$ vertices, one Bernoulli observation per edge, standard normal priors and the specified bounded dyadic offsets, the proposed constructive cap for 64 independent target vectors is **only 12 more bits in total**. It uses deterministic elimination and a common arithmetic decoder with a truncated bit stream. It also gives a deterministic log-evidence bound. No complete Markov history needs to be sampled.
* This is a randomness bound. The integer implementation can require large memory and very costly preprocessing. No wall-time comparison or full-size execution is claimed.

## Questions before publication

- [ ] Independently verify the clipping lemma, the two fractional-part bounds and the gamma tail calculation at adjacent tape lengths. Check the changing-alphabet asymptotics.
- [ ] Challenge the conditional quadratures, high-degree vertices, extreme offsets, range rounding and the comparison between reported joint laws. Avoid comparing a discrete output in TV to the unrounded posterior.
- [ ] Determine whether the information optimum itself is attainable with moderate deterministic work.
- [ ] Check novelty relative to [Böcherer and Geiger](https://arxiv.org/abs/1307.6843), [Saad et al.](https://arxiv.org/abs/2001.04555), [Nomura and Han](https://arxiv.org/abs/1106.1879), [Draper and Saad](https://arxiv.org/abs/2505.18879) and [Ogden](https://arxiv.org/abs/1312.1903).

The December research bundle contains proofs/tree, including a standalone certificate for the cap and a separate conditional probability reference.
