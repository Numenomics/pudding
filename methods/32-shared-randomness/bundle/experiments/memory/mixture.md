# How many product components does one Gaussian factor require?

[Overview](README.md) · [One-bit theorem and fixed mixtures](../../challenge/memory/README.md) · [Sparse conditional proposals](proof.md)

This note grew out of the one-bit counterexample in the [independent review](../../challenge/memory/README.md). Its finite-mixture reduction implies failure above a variance threshold for any fixed component count. Here is a proposed sharp answer when the count can grow. The lower bound allows a different partition in each component and arbitrary, possibly heavy-tailed local laws.

## Claim

Let $w=n^{-1/2}\mathbf1_n$, $P=N(0,I+(v-1)ww^\top)$ with fixed $v>1$. Take independent blocks of at most $b$ coordinates inside a mixture component, $1\le b\le n$, $L=n/b\to\infty$. Let $K_a(\epsilon)$ be the minimum component count among such mixtures $Q$ with $D_a(P\Vert Q)\le\epsilon$ for fixed $\epsilon>0$ and $1<a\le\infty$. All logs are natural. Put $\ell=a/(a-1)$ for finite $a$, $\ell=1$ at infinity, $c=\sqrt{\ell/v}$.

* If $v\le\ell$, then $K_a(\epsilon)=O_{a,v,\epsilon}(1)$.
* If $v>\ell$, the proposed sharp law is
$$
\boxed{ K_a(\epsilon) \sim \frac{\log L}{\log((1+c)/(1-c))}. } \tag{1}
$$

The leading constant is independent of the requested accuracy, however small and fixed. For population ESS fraction $e^{-D_2}$ the transition is at $v=2$. For maximal rejection acceptance $e^{-D_\infty}$ the logarithmic law holds at every $v>1$. One continuous shared normal samples the target exactly. This is a result about the expressive cost of a **finite discrete mixture**. It does not bound the time needed by general inference algorithms, the Shannon entropy of the label, or the number of bits for ordinary TV approximation.

### Why simple finite-dimensional approximation can mislead

Approximate $N(0,v)$ by a discrete location mixture with component variance one and leave orthogonal noise untouched. On a fixed compact interval, the density ratio can be made arbitrarily close to one by ordinary discretization of the latent $N(0,v-1)$. At $v>\ell$, any fixed collection of such means leaves an infinite forward order-$a$ cost in the far tails. A broad independent product can cover the far tails at the price of an exponentially small density in typical orthogonal directions. The missing region occupies a logarithmic range of distances. The hard step is proving that arbitrary products cannot circumvent this geometry.

## Converse using events visible under arbitrary block proposals

Suppose $K\le C\log L$, which suffices by the construction below. Write the $j$th component's own blocks as $B$. For each of its blocks set
$$
d_B=\sqrt{|B|/n},\qquad Y_B=\sum_{i\in B} X_i/\sqrt{|B|}.
$$
Then $\sum d_B^2=1$ and $\max d_B\le L^{-1/2}$. Let $r=\log L$, $f$ be clipping to $[-r,r]$ and define
$$
S_j=\sum_B d_B f(Y_B),\qquad H_j=\sum_B d_B^2 f(Y_B)^2,\qquad
\mu_j=E_{Q_j} S_j.
$$
Only the partition of component $j$ enters $S_j,H_j$. Its law enters $\mu_j$. Clipping is needed since we made no moment assumptions. Choose $\eta>0$ so $C_0=c+4\eta<1$, and sufficiently small that $(c+3\eta)^2/(1+3\eta)>c^2$. For any positive or negative $x$ with
$$
r^2\le |x|\le \sqrt L/r^5 ,
$$
use the **one common event**
$$
E_x=\bigcap_{j=1}^K\{ |S_j-x|\le \eta |x|,\ H_j\le1+\eta\}.
$$

Under $P$, $z=w^\top X\sim N(0,v)$. Conditional on $z$, in each partition $Y$ has mean $zd$ and covariance $I-dd^\top$. Uniformly for $|z-x|\le1$, we have $|E(S_j\mid z)-z|=o(|x|)$ and $E(H_j\mid z)\le1+z^2/L$. For the first assertion the mean of a clipped, centered normal is zero. Its derivative with respect to a shift of absolute size at most $|z|/\sqrt L=o(1)$ is $1-o(1)$ uniformly, including the zero variance limit. Sum the errors with weights $d_B^2$. The Gaussian variance inequality gives conditional variances at most $1$ and $4r^2/L$ respectively, by the Lipschitz bounds $1$ and $2r(\sum d_B^4)^{1/2}$. This inequality follows from the ordinary Gaussian Poincaré inequality by linear transformation, including singular matrices. Chebyshev and a union bound over $K$ yield
$$
P(E_x)\ge (1-o(1))P(|z-x|\le1)\ge \exp[-x^2/(2v)-o(x^2)]
$$
uniformly on the stated range.

If $E_{Q_j}H_j>1+2\eta$, Hoeffding's inequality for independent blocks bounds $Q_j(E_x)$ by $\exp(-2\eta^2 L/r^4)$ since $\sum d_B^4\le1/L$. Otherwise $\mathrm{Var}_{Q_j} S_j\le1+2\eta$. The centered summands have magnitude at most $2r/\sqrt L$. If $|\mu_j-x|>C_0|x|$, the event requires a one-sided deviation of at least $(c+3\eta)|x|$. Bernstein's inequality gives
$$
Q_j(E_x)\le \exp\left[-\frac{(c+3\eta)^2 x^2}{2(1+3\eta)}\right]
$$
for large $L$, using $r|x|/\sqrt L=o(1)$. The previous Hoeffding bound is smaller on this range. If no component covers $x$, the mixture therefore obeys the same exponential bound, strictly faster than $\exp[-c^2 x^2/2]$. Yet Hölder (or pointwise domination at infinity) requires
$$
Q(E_x)\ge e^{-D_a(P\Vert Q)}P(E_x)^\ell .
$$
This contradicts bounded cost. Thus every such $x$ is within $C_0|x|$ of at least one of the $K$ numbers $\mu_j$.

Each covering center can serve just one sign, and on that sign covers length at most $\log((1+C_0)/(1-C_0))$ in $\log |x|$. The combined length across both signs is $\log L-14\log\log L$. Divide, take the lower limit and send $\eta$ to zero. This proves the claimed lower bound, even if components or marginals have singular parts. With any fixed fractional deficit in (1), the same argument gives a divergence lower bound growing as a positive power of $L$, by starting the interval at $L^\alpha$ for small enough $\alpha>0$.

## Construction

Fix a small $\xi>0$. Use a central mixture, intermediate shifts of both signs, and one defensive component, with total masses $1-2\xi,\xi,\xi$. Write $\phi_\sigma$ for the scalar centered density with **variance** $\sigma$. A shift $N(uw,I_n)$ is an ordinary product. In coordinates $(z,y)$ along and orthogonal to $w$, all shifts have density $\phi_1(z-u)\phi^{n-1}_1(y)$.

1. **Remote tails.** Partition into $\lceil L\rceil$ blocks, each of size at most $b$. Inflate the independent block averages to variance $T>v$ while keeping all within-block contrasts standard. This component is a product over that fixed partition. The inflated subspace contains $w$. The target/proposal ratio using just its mass $\xi$ is bounded pointwise by
$$
\xi^{-1} v^{-1/2} T^{\lceil L\rceil/2}\exp[-(1/v-1/T)z^2/2].
$$
The remaining orthogonal factor is at most one. For a sufficiently large constant $A=A(v,T)$ this is less than one on $|z|>A\sqrt L$ for large $L$.

2. **Intermediate shifts when $c<1$.** Choose $0<c'<c$ and $D>1$ fixed. For $D\le z\le A\sqrt L$ start with $u_0=(1+c')D$ and multiply by $\lambda'=(1+c')/(1-c')$ until the right edge covers $A\sqrt L$. Mirror for negative $z$. Each shift covers $|z-u_j|\le c'|z|$. Give the pair at index $j$ mass proportional to $(j+1)^{-2}$ within $\xi$. With this finite mixture, the sum of the two tail integrals of $p^a q^{1-a}$ in this region, for finite $a$, is at most
$$
C_{a,v,\xi} \int_D^\infty (1+\log z)^{2(a-1)}
\exp\left[-\tfrac12(a-1)(c^2-c'^2)z^2\right]dz.
$$
This follows by using the covering component in the denominator, then integrating the common orthogonal density. The index is bounded by $C_{c'}(1+\log z)$, so the displayed constant may also depend on $c'$. The integral can be made arbitrarily small at fixed $\xi,c'$. At $a=\infty$ the pointwise ratio has the analogous decaying bound and is below one on the intermediate region for $D$ sufficiently large.

3. **When $c\ge1$.** This case is finite order for $v>1$. A single pair of shifts $\pm1$ with total weight $\xi$ suffices outside $[-D,D]$, with no defensive component needed. The exponent in the moment bound is at most $-(a-1)|z|+O(1)$ even at equality. Thus the tail integral is arbitrarily small for large $D$.

4. **Center.** Approximate $\phi_v$ on $[-D,D]$ by a finite location mixture of $\phi_1$ with relative lower error at most $\xi$. Truncate the mixing Gaussian, subdivide into short intervals and use midpoint locations. The omitted mass can be put at zero. Uniform continuity and the positive compact minimum ensure success. Allocate leftover mass here.

For finite $a$, the central contribution is at most $[(1-2\xi)(1-\xi)]^{1-a}$. The remote tails contribute at most $P(|z|>A\sqrt L)$, and the intermediate contribution was made arbitrarily small. For infinite order, bound the central ratio by $[(1-2\xi)(1-\xi)]^{-1}$. Choose $\xi$ small enough for the specified accuracy before fixing $D$. The number of shifts is at most $\log L/\log\lambda'+O_{a,v,\epsilon,c'}(1)$ when $c<1$. Now send $c'\uparrow c$ for the upper limit. This proves (1).

## Consequences that separate several notions of cost

* Every fixed fractional deficit in the logarithmic count forces a growing worst-case weight moment. Every fixed fractional surplus supports **arbitrarily small fixed forward divergence**. This leaves an open second-order problem near the integer boundary.
* The proposed construction can use a label distribution with bounded entropy for all $n$, at fixed slack and accuracy. Indeed $\sum_{j\ge0}\log(j+1)/(j+1)^2<\infty$. Bounding the number of labels is stronger than bounding average label information. For equal-weight mixtures one must redo the allocation.
* Under a much weaker target of fixed nonzero joint TV tolerance, finitely many shifts suffice for all $n$ by one-dimensional Gaussian approximation. Orthogonal coordinates cancel exactly. Thus ordinary sample accuracy and correction by importance or rejection ask different questions here.
* The [same model under a single fixed graph](proof.md) exhibits a different threshold. A continuous common normal bypasses both restrictions. No claim concerns unrestricted sampler complexity.

This direction differs from [Rényi common information](https://arxiv.org/abs/1709.02168) for sequences of iid pairs, [exact distributed simulation](https://arxiv.org/abs/1601.05875) and [Gaussian approximation by location mixtures](https://arxiv.org/abs/2404.08913). The distinction to check in priority review is the direction $D_a(P\Vert Q)$, global dense loading, changing dimension, growing component count and arbitrary component-dependent partitions. The clipping argument extends the [challenge report's fixed-mixture test](../../challenge/memory/README.md). I have not established priority.
