# Snapshot of papers#16

Copied from https://github.com/Numenomics/papers/issues/16 on 18 December 2026, before the issue was closed.

## Research candidate — independent sampling across a phase transition that defeats ordinary tempering

## Why it might merit a theory paper

Consider a sparse parity posterior with two separated populations. One consists of a large cloud of assignments. The other lies a few flips from a known aligned state. The proposed independent sampler estimates both masses explicitly. The same ensemble appears to have an exponential stationary bottleneck for a broad family of Markov chains, even with polynomially many temperatures.

This is a candidate separation on a deliberately chosen ensemble. It needs independent checking. All signs are consistent, so it leaves hidden-mode discovery open.

## Target and proposed claims

There are $k$ bits and $2k$ independent parity rows. The raw row length is randomized between neighboring odd integers to have mean $(\log k+a)/(2p_*)$, $p_*=2-\sqrt2$. Raw positions are sampled uniformly with replacement. Keep multiplicities and reduce the checks modulo two into a matrix $A$. Write $t=\tanh\beta$, $r=(1-t)/(1+t)$, $\lambda=2^{-k}(1+t)^{2k}$. The unnormalized target is $\mu(x)=\lambda r^{|Ax|}$.

1. For each fixed order $J$, a polynomial-work mixture has $\sup_t E_A\mathrm{TV}=O_{a,J}((\log^2 k/k)^{J+1})$ and comparable expected relative normalizer error. The supremum is outside the expectation. This does not certify a specific realized matrix.
2. In the critical window $\lambda=e^b$, the normalizer tends in probability to $1+\exp(b+e^{-a})$. In a small fixed Hamming ball around zero the number of flips tends to Poisson with mean $e^{-a}$. Outside it the normalized distance concentrates at one half.
3. Worst-start mixing is exponentially slow with high probability for Code Swendsen–Wang, even for joint parallel tempering with polynomially many replicas, at least one in that window. Restrict to stationary updates of these kinds, local moves changing $o(k)$ bits and swaps or permutations of entire replicas. Modified Hamiltonians and additional global moves are serious competitors outside this claim.

## Construction and checks

Select each row with probability $t$ and sample uniformly from the kernel of the chosen rows. This disordered branch has mass one and lies below $\mu$ by rank at most row count. For the other branch let $H$ count raw hits on flipped bits, and $C$ sum the integer half-counts rounded down separately per row. Then $|Ax|=H-2C$. Use the positive truncation
$$
O_J(x)=\lambda r^{H(x)}\sum_{j=0}^J \binom Cj (r^{-2}-1)^j.
$$
This too lies below $\mu$. Mix proportional to their unnormalized masses. Use just the first branch for $t\le(\sqrt2-1)/2$. At order zero the second law is product Bernoulli. At order one, tilt by one marked row to correct a canceled pair.

Group by Hamming weight $h$. If $G$ is the raw length generating function, the expected true shell mass is $\binom kh 2^{-k}(1+tG(1-2h/k))^{2k}$. Bound unaccounted mass and the overlap of the two lower measures. Near zero control omitted cancellations by a factorial moment of $C$. For the tempering converse, bound stationary flow across the small ball uniformly in temperature by splitting the retained row count between $\sqrt2-1$ and $2-\sqrt2$ as a fraction of all rows. Swaps preserve the parity of the number of replicas in that ball.

At $a=b=0,k=512$, finite shell sums give an ensemble mean TV upper bound of 0.02189611101 for one cancellation and a lower bound of 0.25417242506 for conditioning the thinned rows on independence. The respective outward bounds at 2,048 bits are 0.00235321997 and 0.26337583729. A separate directed rational computation checked the inequalities at 256, 512, 1,024 and 2,048 bits. It encloses $\sqrt2$ by integer square root on a dyadic mesh, $\log 2$ by 64 terms of the atanh series with remainder, and long powers by repeated squaring with outward rounding. This verifies the arithmetic conditional on the combinatorial inequalities and random ensemble. On structured blocks of five bits with all ten triples per block the corrected method has TV over 0.90 at 500 bits. Plain thinning won all six exhaustive six-bit controls.

## Priority and falsifiers

[Code Swendsen–Wang](https://arxiv.org/abs/2510.08446) already proves a bottleneck on a different model. Compare the [Prange step](https://arxiv.org/abs/2609.40345), [full-row-rank rejection](https://arxiv.org/abs/2610.03566), [low-temperature sampling by phase](https://arxiv.org/abs/2611.08416) and [tempering via alternative families](https://arxiv.org/abs/2612.04551). The aligned signs differ from the random signs in the relevant simulation results.

- Audit the uniform shell estimates, high-probability flow at every temperature and order of quantifiers. Independently audit the summation inequalities and interval implementation.
- Test fixed lengths without replacement, biased or inconsistent observations, and a tempering path changing the interactions. A polynomial-mixing chain inside the stated class or a nonvanishing error on the specified ensemble would defeat a central claim.
- Keep this separate from claims about arbitrary multimodal posteriors or general quantum advantage.

## Review of the phase barrier and the sampling comparison · 16 December 2026

**Narrow the claim to the random ensemble.** The internal review extends the exponential obstruction to the target replica of ordinary parallel tempering, even when only that marginal is measured. The analysis covers specified local updates and swaps with a polynomial number of temperatures. It also permits a fraction of inconsistent signs and specified fixed-length checks without replacement. The aligned center remains available to the independent sampler.

For the original 512-bit, unit-center-mass setting, directed arithmetic bounds the expected TV of the one-cancellation correction by 0.016980. The rank-filtered thinning competitor has a lower bound of 0.706916. Even mixing it optimally with an arbitrary conditional law up to two flips from the center leaves at least 0.052225 error. The last comparison gives the rival the matrix and a fresh choice of mixing probability on each instance. All three are averages over matrices. Sixteen deterministic cases were checked.

**Bayesian limitation.** With 1/32 corrupted reports the two phases coexist at an assumed error rate around 27.06%. At the correctly calibrated error rate the posterior instead concentrates on a single configuration. A strong specialist question is whether adding a leg that changes the interactions can give polynomial target-marginal mixing with the same center information. That leg is outside the obstruction. The supporting calculation is the sparse parity review, sections on the signed sampler, shell bounds and the reported replica. These are written arguments pending external review.
