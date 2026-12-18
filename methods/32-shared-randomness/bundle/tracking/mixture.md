# Research candidate — how much shared randomness does a correctable Gaussian approximation need?

## The statistical question

A single common Gaussian effect can make the posterior correlation between any two coordinates vanish like $1/n$ while every fixed mixture of independent local proposals has asymptotically zero population importance ESS. How many common labels are necessary and sufficient for a prescribed ESS or rejection acceptance? Does it matter if one observed coordinate can be reused as a parent?

This is a theory candidate for probability or information theory. A continuous common normal samples the target exactly. The result concerns the cost of a **finite label architecture**, with no general lower bound on posterior sampling time.

## Proposed laws

Let $w=n^{-1/2}\mathbf 1$, $P=N(0,I+(v-1)ww^\top)$ with fixed $v>1$. Let each mixture component be a product over a partition into blocks of size at most $b$. Allow different partitions and arbitrary, even heavy-tailed local laws. Write $L=n/b\to\infty$ and take $a>1$, including infinity. Define $\ell=a/(a-1)$ with $\ell=1$ at infinity. Population ESS fraction is $e^{-D_2(P\Vert Q)}$, and maximal rejection acceptance is $e^{-D_\infty(P\Vert Q)}$.

1. With arbitrary probabilities for the shared label, the minimum count for $D_a(P\Vert Q)\le\epsilon$ at fixed $\epsilon>0$ stays bounded if $v\le\ell$. For $v>\ell$, put $c=\sqrt{\ell/v}$, $g=\log((1+c)/(1-c))$. The count is $(\log L)/g+O(1)$. The proof uses clipped block statistics under the proposal, a covering argument on two logarithmic rays, a finite discrete approximation in the center and a broad defensive component. At $v=2$ even one shared sign gives ESS $\sqrt{8/(\pi e)}\approx96.79\%$, with a proposed matching two-component asymptotic converse.
2. A follow-up argument extends the count to arbitrary label-specific directed acyclic graphs with at most $b-1$ earlier parents. A component may use nonlinear conditional kernels. The proposed uniform tradeoff for at most $K$ labels is $1+\inf D_a\asymp 1+L e^{-gK}$. The delicate step is showing that one configuration of all highly reused parents works at once for every tail radius. This part needs fresh proof review.
3. With **uniform** labels the proposed block count becomes $(\log L-\log\log\log L)/[(1-e^{-\epsilon})g]+O(1)$. For 90% acceptance the leading count increases tenfold. With $b\ge2$ an observable parent and label-dependent root laws can recover the free-weight order and leading constant. Partition the root quantiles and cycle the residual mixture through the labels. Check this distinction and the changing-accuracy extension independently.

## Evidence and adverse control

For $n=2^{20}$, $b=1$ and $v=4$, an explicit 18-component design guarantees ESS above 85.19% and a separate 34-component design guarantees rejection acceptance above 99.97%. A 160-bit interval computation checked the coefficients for 24 designs. Removing the broad component of probability below $1.04\times10^{-9}$ makes the weight second moment infinite. Individual tail labels can be much smaller, so direct machine-probability tables may silently invalidate the argument. This is a real-arithmetic calculation, not a certified floating-point generator.

At the critical spike, the fitted optimal product in $2^{22}$ dimensions has true ESS 2.894% while the median 4,096-weight pilot overstates it by a factor 16.46. On real radon designs at fixed representative scales, retaining two common Gaussian directions solves the conditional exactly. The practical implication is to preserve shared structure. The analytic value of the example comes from knowing the price of removing it.

## Nearest work and falsifiers

Compare [Xu, Liu and Chen on equicorrelated Gaussian common information](https://arxiv.org/abs/1301.2237), [Yu on Rényi common information](https://arxiv.org/abs/2407.06132) and [Gaussian synthesis](https://arxiv.org/abs/2608.26012), [Ma, Wu and Yang on location mixtures](https://arxiv.org/abs/2404.08913), [Barthe and Wolff on Gaussian minimizers](https://arxiv.org/abs/1805.02455) and [sparse inverse Cholesky approximation](https://arxiv.org/abs/2004.14455). The direction of divergence, one growing vector with a delocalized factor, finite support size and the graph restrictions all matter. The Gaussian optimizer in the independent-product case has precedent.

A sequence achieving bounded divergence with a fixed fractional deficit in the logarithmic count would refute the main result. Check the graph proof under rare, singular conditional laws and label-dependent orderings. Check the uniform-label second-order term. Resolve the two-label critical case for sparse graphs and test more than one common factor.

The December 16 research bundle contains the initial sparse-graph, pilot and mixture arguments under **experiments/memory**, and the two independent challenges under **challenge/memory** and **challenge/mixture**. No peer review or priority determination yet.
