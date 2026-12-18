# Snapshot of papers#20

Copied from https://github.com/Numenomics/papers/issues/20 on 18 December 2026, before the issue was closed.

## Research candidate — sharp oracle cost for many independent draws from a scalar posterior

## Candidate claim

A fixed scalar posterior is reused for $M$ independent draws. For $x\in[0,1]$ assume the log numerator has the form
$$
f(x)=C+\sum_j \alpha_j\log((1-x)a_j+xb_j)
$$
with nonnegative coefficients, $a_j+b_j>0$, and $\sum\alpha_j\le1$. The sampler knows the class and support and receives exact point values of $f$. It has no list of factors or normalizer. Setup, rejections and fallbacks count. Real arithmetic and random bits are free.

The proposed optimal worst-case **expected** query count for the whole iid sample is $\Theta(\log^2(2M))$. The lower bound allows arbitrary adaptive randomized samplers, a fixed number of derivatives per query and even fixed joint TV error below $1/8$. The upper bound can be extended to $O(\log(2+W)+\log^2(2M))$ for a known total exponent bound $W$. Emitting $M$ values still requires linear work.

## Why the lower bound is interesting

An algorithm does not have to evaluate the density at its outputs. To constrain such algorithms, make the required output law carry many separately recoverable directions of a continuous unknown vector.

1. For $L=\log M,h=L/200,k=\lfloor hL/32\rfloor,t_i=e^{-i/h}/2$, hide a unit vector $\theta\in\mathbb R^k$ in
$$
f_\theta(x)=\tfrac14\log(1+x)+\tfrac14\log(2-x)+
\sum_{j=1}^k\frac{t_j^2(1+\theta_j)}{2k}\log\frac{x+t_j}{1+t_j}.
$$
The slope and curvature are uniformly bounded. Each oracle answer is affine in $\theta$.
2. With $\eta=M^{-1/8}$ and two adjacent bins starting at each $t_i$ of width $t_i\eta$, the scaled log count ratios recover $t_i f_\theta'(t_i)$ to $O(\eta)$ uniformly with high probability. Invert the Cauchy matrix $A_{ij}=t_i/(t_i+t_j)$ and the diagonal weights. Its inverse row sums are at most $4k\exp(\pi^2h)$ by the geometric mesh product. This leaves Euclidean error $O(k^{5/2}M^{1/16+\pi^2/200-1/8})=o(1)$.
3. For a uniform spherical prior, after at most $r$ adaptive linear measurements the residual mean squared error is at least $1-r/k$. Abort the sampler at $k/2$ queries and decode the output on success. Projection to the unit ball bounds the loss of imperfect joint sampling. This forces order $k$ expected queries. The constants are asymptotic and this hard family uses fractional powers and an increasing number of factors.

## Upper bound and application

With exponent sum at most one, a midpoint ceiling and uniform proposals give bounded expected proposals per success. Remove strips of width $1/(8M)$ at the two boundaries. On a geometric mesh of $O(\log M)$ panels use $O(\log M)$ Chebyshev values per panel. The log-factor interpolation remainder can be made $O(1/M)$ throughout the retained interval. Compare thresholds cheaply unless ambiguous. The expected number of direct fallback queries across the batch stays bounded. When concentration varies use concavity to find a central interval, exponential tail envelopes and the sign of all positive even derivatives.

[The sink polynomial theorem](https://arxiv.org/abs/2610.41502) supplies one observation model via real-rooted latent counts. Weighted matchings under independent Poisson clutter supply another. Conditioning on a fixed catalogue count can destroy the required structure. The lower bound need not hold on those particular finite matching models.

In simulated five-cycle detection with 65,536 survey terms, a practical cubic variant used a median 30.5 full calls for 1,048,576 draws versus 300 with adaptive rejection and 147 ms versus 321 ms. On cheap targets cubic processing lost. The practical variant uses slopes and ordinary floating point. It is separate from the asymptotic value-only algorithm.

## Prior work and kill tests

[Evans and Swartz](https://www.sfu.ca/~tswartz/papers/newgen.pdf) already give polynomial envelopes. Compare [Achdou et al.](https://arxiv.org/abs/1810.09390), [Chewi et al.](https://proceedings.mlr.press/v178/chewi22b.html), [Olver and Townsend](https://arxiv.org/abs/1307.1223), [Zhang on discrete interval weights](https://arxiv.org/abs/2612.22215) and [Xia and Yuan on spherical information bounds](https://arxiv.org/abs/2610.19652). The stronger publication case is the two-sided independent-output query rate.

Check the bin decoder, inverse bound and random stopping argument independently. A sampler with $o(\log^2 M)$ expected evaluations uniformly on the stated hard family at joint TV below $1/8$ would refute the theorem. Before deployment charge directed numerical checks and compare optimized numerical inversion on a held-out application.

## Review of likelihood powers and oracle cost · 16 December 2026

**The squared logarithm is specific to the class.** Set $P(x)=\prod_{j=1}^n(1-x+\rho_j x)$ on $[0,1]$ with $1\le\rho_j\le B$, $B\ge4$. For a hidden factor list with known $n,\beta,B$, use the log oracle $C+\beta\log P(x)$ and write $L=1+\log M$ for $M$ independent outputs. The reviewed upper and lower constructions give the following proposed minimax orders.

- Ordinary products, $\beta=1$, require $\Theta(\min(n,L))$ calls.
- Averaged logs, $\beta=1/n$, require $\Theta(\min(n,L\min(L,\log B)))$. An unbounded range can restore the full squared logarithm using a single common power.
- For ordinary products with every ratio known to lie in $[2,4]$, the order is $\Theta(\min(n,1+L/\log(2+n/L)))$.

The upper constructions target the exact product law. The lower bounds allow arbitrary randomized outputs at joint TV below a fixed $1/8$ and any fixed bounded-order derivative oracle. The proof assumes exact reals. Writing the sample already costs linear work in $M$. A separate data-only likelihood output can convey information outside this oracle. All 2,760,282 proposal comparisons agreed with direct evaluation in the audit. The theoretical separation is the specialist contribution. Practical savings depend on concentration and numerical certification.
