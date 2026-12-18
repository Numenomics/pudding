# Snapshot of papers#32

Copied from https://github.com/Numenomics/papers/issues/32 on 18 December 2026, before the issue was closed.

## Research candidate — how much shared randomness does a correctable Gaussian approximation need?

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

## Research follow-up · 16 December 2026

**The graph converse passed a separate proof review.** Specifying versions of the conditional kernels and choosing a common high-degree-coordinate reference measure across all tail radii resolves the pointwise conditioning concern. The lower argument extends from a per-row indegree cap $b-1$ to at most $n(b-1)$ edges in each fixed graph. The original upper constructions already respect the per-row constraint.

**New proposed transition for uniformly weighted mixtures.** Write $L=n/b\to\infty$ with $b\ge2$, $\ell=a/(a-1)$ for Rényi order $a>1$ and $\ell=1$ for rejection. Assume fixed $v>\ell$ and a fixed positive divergence tolerance. Limit each output coordinate to at most $d\ge b-1$ children per label. If $\limsup d\log\log L/n\le\log(v/\ell)$, graph mixtures need the same leading count as the best independent blocks with uniform labels. If the liminf is strictly above that number, a common fixed graph can use strictly fewer labels to first order. This threshold concerns outdegree, even though each row can have only one parent.

For exact rejection targeting 90% acceptance with $v=2$, $b=2$ and $d\log\log L/n\to\log4$, the proposed forest of stars needs at most $g/(g+3\log3)<7/20$ of the optimal leading label count for uniform independent blocks, where $g=\log(3+2\sqrt2)$. This is an asymptotic representation result. One unrestricted Gaussian latent variable would sample the model exactly. The new transition and equality case need a further proof check. Determining the optimal constant above the transition is open.

See **proofs/shared** and **challenge/mixture** in the research bundle for the reconstruction, construction and exact algebraic check.

## Independent theorem check · 16 December 2026

The outdegree threshold, including its equality case, survived a separate proof. The new report distinguishes that established threshold from an open constant. Above the threshold at rejection order, the current lower constant cannot be attained under the specified finite outdegree scaling. A simultaneous displacement makes two neighboring labels fail. The exact finite comparison has margin at least 1/576.

An extension to unequal factor loadings and non-Gaussian latent laws gives a proposed threshold by reverse water-filling, with the example changing $\log 2$ to $\tfrac12\log(7/3)$. Review that extension and the simultaneous-contrast argument in **proofs/outdegree**. The unrestricted continuous latent representation still bypasses this entire resource question.

## A control that invalidates a broader interpretation · 16 December 2026

For $w=\mathbf1/\sqrt n$ and target $N(0,I+ww^\top)$, draw a fair sign once and then independent unit-variance coordinates shifted by that sign times $m/\sqrt n$. The second moment of the normalized weight is $\pi e^{m^2/2}/(2m\sqrt{2\pi})$ for $m>0$. Its minimum at $m=1$ gives about 96.7883% population ESS, uniformly in dimension. This takes a single shared bit and no observed parent. It escapes the product-only restriction. The earlier threshold remains meaningful for the specified graph class.

The graph review also isolates an important boundary case. At the proposed outdegree threshold equality still belongs to the lower regime. Above it one orthogonal displacement can defeat both neighboring labels at an otherwise optimal boundary. The first converse constant there is unattainable at rejection order. The optimal constant above the threshold is open. Keep the hidden-label experiment, the returned-parent experiment and the unrestricted continuous latent representation distinct. Related examples appear in #41 and #45.
