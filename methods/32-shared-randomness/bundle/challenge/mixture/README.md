# What one shared label buys in a sparse Gaussian proposal

**Decision — pursue for a leading journal.** I would open one tracking issue aimed at probability or information theory, with the directed-graph converse below as the main claim to check. The [growing-mixture note](../../experiments/memory/mixture.md) survives my audit. I obtain a bounded additive error, a uniform tradeoff below threshold, and the same count for arbitrary mixtures of sparse directed graphs. With **equal** label probabilities there is a further distinction. Independent blocks pay a factor depending on accuracy. One observed coordinate used as a parent throughout the graph removes that factor.

[Generator](evidence.py) · [35 designs](certificates.csv) · [1,369 positive-side cells](cells.csv) · [Independent check](check.py) · [Saved check](checks.txt)

These are research arguments. The delicate new part is getting one value of the highly reused coordinates to work at **every** tail scale even though their distribution under the proposal is unrestricted. I give the details below. No numerical experiment verifies that universal converse.

## Statement

Let $w=\mathbf1/\sqrt n$, $P=N(0,I+(v-1)ww^\top)$, $v>1$ fixed. For $1<a<\infty$ use $D_a(P\Vert Q)=(a-1)^{-1}\log\int(dP/dQ)^a\,dQ$, with cost infinite unless $P\ll Q$. Use the log essential supremum of $dP/dQ$ at infinity. Put $\ell=a/(a-1)$, with $\ell=1$ at infinity. Logs are natural. Let $1\le b\le n$, $L=n/b\to\infty$. A label selects a component. Compare two classes.

* **Blocks** permit any product of laws on disjoint blocks of at most $b$ coordinates.
* **Graphs** permit any directed acyclic graph on the $n$ output coordinates with at most $b-1$ parents per coordinate. Each conditional law is a probability kernel of its parents. This choice of $b$ includes the child, so a block can be generated in order. Partitions, orderings, graphs and kernels can depend on the label and on $n$. Each graph is fixed before sampling. The only internal common variable is the label. The coordinates themselves are observable.

Let $K(\epsilon)$ be the minimum number of labels for $D_a\le\epsilon$ at fixed $\epsilon>0$. Free weights are arbitrary probabilities. Uniform labels each have mass $1/K$, including duplicates. For $v\le\ell$, all counts are bounded. For $v>\ell$, define

$$
c=\sqrt{\ell/v},\qquad \lambda=\frac{1+c}{1-c},\qquad g=\log\lambda,\qquad N=\sqrt L .
$$

My results for this regime are

| Class | Minimum label count, up to $O_{a,v,\epsilon}(1)$ |
|---|---:|
| Blocks or graphs, free weights | $\log L/g$ |
| Blocks, uniform labels | $(\log L-\log\log\log L)/[(1-e^{-\epsilon})g]$ |
| Graphs, uniform labels and $b\ge2$ | $\log L/g$ |
| Graphs, uniform labels and $b=1$ | Same as uniform blocks |

In fact the uniform-block answer still holds for graphs whose outdegrees are all at most $n/N$, provided the class includes blocks. This separates a parent constraint from a constraint on the number of times a parent can be used. I do not identify the sharp transition in outdegree.

For the infimal divergence $D_K^*$ with **at most** $K$ free labels in either class, uniformly over positive integers $K$,

$$
\boxed{1+D_K^* \asymp_{a,v} 1+L\lambda^{-K}.} \tag{1}
$$

The plus one matters. This controls the diverging cost and the onset of bounded cost. It does not determine the cost of very high accuracy. The uniform-label formula at fixed accuracy is sharper than a first-order equivalent. For instance, targeting 90% population ESS or 90% rejection acceptance gives a factor ten in the leading count for uniform blocks.

The distinction grows if accuracy increases. For every fixed $p>0$ and $\epsilon=L^{-p}$, uniform blocks need
$L^p(\log L-\log\log L+O(1))/g$ labels. Free blocks and uniform graphs with $b\ge2$ need only $\Theta(\log L)$ labels. The last order bound leaves the leading constant open.

## Audit of the source claim

The [earlier fixed-rank argument](../memory/README.md) compares a fixed number of block products with unit-covariance location mixtures. That limit alone gives no uniform rate as the number of components increases. In the new note, the common clipped event repairs this problem. Conditional on $w^\top X=z$, each block sum in its own normalization has mean $d_B z$ and variance $1-d_B^2$. The clipped mean error sums as $o(|z|)\sum d_B^2$, even for many very short blocks. The two Lipschitz bounds give a union cost $O(K/x^2+K\log^2 L/L)$ at fixed slack. The tail of the block second-moment test is exponentially smaller than the required lower bound at the top of the stated range. The two signs together cost $\log L-14\log\log L$ in log length. The Hölder threshold uses $\ell/v$. At equality $v=\ell$, two opposite shifts leave exponential decay for finite $a$. A finite central approximation handles any fixed tolerance, and rounding its weights upward with a small normalization allowance gives uniform labels too.

I found no counterexample under those definitions. The growing note's fixed slack and shrinking interval leave a genuine remainder problem. The [later finite example](../../experiments/memory/finite.md) already uses summable slack for the upper count. The lower bound, uniform weights and the passage to graphs are the additions here.

## A converse for component-dependent directed graphs

Fix any proposal with finite cost $D$. It suffices to consider $K\le C_0\log L$ for an arbitrary fixed $C_0$ large enough for the bound being proved. Larger counts give the lower side of (1) trivially. Constants below can depend on $C_0,a,v$. Write $\Phi=N(0,I)$, $\phi$ for the scalar standard normal law, $[y]_r=\max(-r,\min(r,y))$. We will use

$$
Q(E)\ \ge\ e^{-D}P(E)^\ell . \tag{2}
$$

This follows by Hölder, with domination at infinity. All estimates under a component use its own topological ordering.

### 1. Charge conditional deviations along each path

Suppress the label temporarily. For row $i$ let $q_i$ be its conditional law at the observed parents. Define functions of those parents

$$
h_i^2=\int(\sqrt{q_i}-\sqrt\phi)^2,\quad
F_i=2\int y\sqrt\phi(\sqrt{q_i}-\sqrt\phi),\quad
A_j=\sum_i h_i^2.
$$

Here square roots use densities with respect to a common dominating measure in that row. Thus $|F_i|\le2h_i$. Denote the component likelihood ratio to $\Phi$ by $Z_j$, infinite on a singular support. Then

$$
E_\Phi[\sqrt{Z_j}\exp(A_j/2)]\le1. \tag{3}
$$

Indeed each one-step square-root expectation given the past is the affinity $1-h_i^2/2\le\exp(-h_i^2/2)$. Multiply and iterate. For singular kernels use the sequential reference with row law $(q_i+\phi)/2$. The joint densities are the corresponding products of row densities. On paths of positive $\Phi$ density their ratio gives the absolutely continuous part, and the omitted paths have zero $\Phi$ mass. This also shows that for every $u>0$,

$$
\Phi(A_j>u,Z_j>1)\le e^{-u/2},\qquad
Q_j(A_j>u,Z_j\le1)\le e^{-u/2}. \tag{4}
$$

The second estimate uses $Z_j\le\sqrt{Z_j}$ on that set. No integrability of the proposed coordinates is needed.

### 2. Compare many possible drifts on the same Gaussian sample

Let $H$ be the union over graphs of coordinates used as parents more than $n/N$ times in that graph. Then $\alpha=|H|/n\le K/N$ by counting edges. Write $h=X_H$ and $J=\sum_{i\in H} X_i/\sqrt n$. For $x=\pm R$, $1\le R\le\delta N$ with $\delta$ small and fixed, define $G_x$ to have independent unit-variance normal coordinates, with zero mean on $H$ and mean $x/\sqrt n$ elsewhere. **The law of $h$ is the same at every $x$.** We condition on $h$ under these auxiliary laws only.

For dyadic $s=1,2,4,\dots$ up to $2\delta N$ set

$$
e_s=(s/N)^{1/16},\quad t_s=s/(\sqrt n\,e_s),\quad
U_{js}=\frac1{\sqrt n}\sum_{i\notin H}[F_i]_{t_s},\quad
u_{js}(h)=E_\Phi(U_{js}\mid h).
$$

Also use $e_R$ for nondyadic $R$. Uniformly for each $h$, under $G_x$ with conditional probability $1-o(1)$,

$$
|U_{js}-u_{js}(h)|\le C s e_s
\quad\text{for all }j,\ s\ge R. \tag{5}
$$

To see this, any row reads at most $b-1$ remaining parents. Their shifted law differs from its unshifted law by at most $R/(2N)$ in TV by the Gaussian KL and Pinsker. Thus the change of expectation is at most $(s/e_s)R/N\le s e_s$. For variance, functions of independent inputs, each input read at most $d$ times, obey
$\operatorname{Var}(\sum f_i)\le d\sum\operatorname{Var}(f_i)$.
Reveal inputs in order and take the martingale differences of each function. For a given input at most $d$ differences can be nonzero. Apply squared Cauchy there and sum by orthogonality. Here $d\le n/N$ after fixing $h$, giving variance at most $s^2/(N e_s^2)$. Chebyshev and a union over all $K$ and $O(\log N)$ scales cost $O(K\log N\,N^{-3/4})$. This is a variance version of the [read-$k$ setting](https://arxiv.org/abs/1205.1478).

The use of **every larger scale** in (5) is important. If the clipping level changed with $x$ and we only tested the corresponding mean, a component could have different centers at the two ends of a long interval.

### 3. A scalar martingale test replaces independence of blocks

Put $r=\sqrt{N/R}$, $S=\sum_{i\notin H}[X_i]_r/\sqrt n$ and $Y=\sum_{i\notin H}X_i/\sqrt n$. Under each $G_x$ conditional on $h$, the following conjunction has probability at least $1/2$ for all large $N$,

$$
\text{(5)},\qquad |Y-(1-\alpha)x|\le4,\qquad
|S-x|\le C(1+R e_R). \tag{6}
$$

Both sums have variance at most one by independence and contraction. For the mean of $S$, the derivative of the clipped Gaussian mean at shifts of magnitude at most $R/\sqrt n$ is $1-O(\exp(-r^2/8))$ for small $\delta$. Also $\alpha=o(e_R)$. These give (6) by Chebyshev.

Under $Q_j$, let $d_j$ be the sum of the predictable means of the summands in $S$, and $V_j$ the sum of their conditional variances. The rows in $H$ contribute zero to this martingale, even if they occur late in the ordering. Set $B_R=32(R^2+\log(K+1))$. On $A_j\le B_R$,

$$
V_j\le 1+C e_R,\qquad
|d_j-U_{js}|\le C(1+s e_s)\quad(s\ge R). \tag{7}
$$

For details write $\sqrt{q_i}=\sqrt\phi+\Delta_i$. The $L^2$ norm of $[y]_r\sqrt{q_i}$ is at most $1+r h_i$. The variance sum is thus bounded by $(1+r\sqrt{B_R/n})^2$. Expanding the conditional first moment gives

$$
\left|d_j-\frac1{\sqrt n}\sum_{i\notin H} F_i\right|
\le 2\sqrt{B_R}\|y-[y]_r\|_{L^2(\phi)}+r B_R/\sqrt n .
$$

The remaining clipping of $F_i$ costs at most $4B_R/(\sqrt n\,t_s)$. To check uniformity, $\|y-[y]_r\|_2\le C/r$ by the fourth moment, $rR/\sqrt n\le\sqrt{R/N}$ and $e_s\log(K+1)/s\le N^{-1/16}\log(K+1)=o(1)$. Terms containing $\sqrt{\log(K+1)}$ in the variance are absorbed by $e_R$ since $\sqrt{R/N}\sqrt{\log(K+1)}/R=o(e_R)$. This proves (7).

The martingale $S-d_j$ has increments bounded by $2r/\sqrt n$. The [scalar Freedman inequality, Theorem 1.1 here](https://arxiv.org/pdf/1101.3039#page=2) gives

$$
Q_j\{|S-d_j|\ge t,\ V_j\le1+C e_R\}
\le2\exp\left(-\frac{t^2}{2(1+C e_R+2rt/(3\sqrt n))}\right). \tag{8}
$$

In particular no claim of conditional independence given $H$ is used under $Q_j$. Conditioning there could invalidate (8).

### 4. One hub configuration must work at all radii

Write $W=\sqrt{1+D}$. Consider the integer radii $MW\le R\le\delta N$, both signs. For a fixed $h$ say that component $j$ covers $x$ when

$$
|u_{js}(h)-x|\le c R + B(W+s e_s)
\qquad\text{for every dyadic }s\ge R\text{ in our grid}. \tag{9}
$$

The constants are chosen in the following order. Take $B$ large, then $M$ large and $\delta$ small. They are independent of $K,n,D$. I claim that some $h$ covers all the signed integers in this range, with a possibly different label for each.

Let $p_x$ be the common Gaussian probability of hub values with $|J|\le1$ at which no component covers $x$. Intersect this condition with (6) and delete $\{A_j>B_R,Z_j>1\}$ for every $j$ to form $E_x$. Under $G_x$ the deleted mass is at most
$K\exp(R^2/2-B_R/4)\le e^{-7R^2}$
by (4), Cauchy and $E_\Phi(dG_x/d\Phi)^2=e^{(1-\alpha)R^2}$. Consequently $G_x(E_x)\ge p_x/2-e^{-7R^2}$. On this event

$$
\log\frac{dP}{dG_x}=-\tfrac12\log v+
(1-1/v)(Y+J)^2/2-xY+(1-\alpha)x^2/2
\ge -R^2/(2v)-C_1(R+R^2e_R). \tag{10}
$$

Here $Y=(1-\alpha)x+O(1)$ and $\alpha\le e_R$.

For each $Q_j$, the portion of $E_x$ with $A_j>B_R$ has probability at most $e^{-B_R/2}$ by (4). Else some $s\ge R$ violates (9). By (5)–(7) the resulting deviation satisfies
$|S-d_j|\ge cR+B'(W+R e_R)$, where $B'$ can be made arbitrarily large by increasing $B$. For any fixed $C_2$, we can arrange

$$
Q(E_x)\le 3\exp[-c^2R^2/2-C_2(RW+R^2e_R)]. \tag{11}
$$

Indeed use (8) at $t=cR+B'(W+R e_R)\le 2R$, imposing $M$ large and $\delta$ small after $B'$ is fixed. The denominator inside the parentheses is at most $1+C_3 e_R$, with $C_3$ independent of $B'$. Relative to $c^2R^2/2$, the numerator gain in the exponent is at least $cB'R(W+R e_R)$ before division, and the denominator costs at most $2 C_3R^2 e_R$. Finally $C_2(1/M+\delta^{1/16})$ can be made small enough that the high-energy term fits (11). The component bounds average without any factor $K$.

By (2), (10) and (11),

$$
p_x/2\le e^{-7R^2}+3^{1/\ell}
\exp[C_1(R+R^2e_R)+D/\ell-C_2(RW+R^2e_R)/\ell].
$$

The quadratic terms cancel exactly because $c^2=\ell/v$. Since $D\le RW$, take $C_2$ large enough to give a summable $O(e^{-2R})$ bound. With $M$ large the sum over both signs is less than $1/2$, whereas $\Pr(|J|\le1)\to1$. This proves the claim without any interchange of a supremum and a conditional probability.

### 5. Count separate labels

If the same label covers points of magnitudes $R\le T$, take the same dyadic $s\in[T,2T)$ in the two inequalities (9). Opposite signs are impossible for sufficiently large $M$ and small $\delta$. For like signs,

$$
(1-c)T\le(1+c)R+C(W+T e_T).
$$

First this forces $T\le 2\lambda R$ by decreasing $\delta$ and increasing $M$, then
$T\le\lambda R+C_4(W+R e_R)$.
Starting at $R_0=\lceil MW\rceil$ select the next integer by rounding $\lambda R_i+(C_4+1)(W+R_i e_{R_i})$ upward. All selected points through $\delta N$ need different labels on each sign. The excess log growth over $\log\lambda$ through the first overshoot is bounded by

$$
C\sum_{R_i\le\delta N}(W/R_i+e_{R_i})=O(1)
$$

by geometric increase, summing the second term backwards. Hence

$$
K\ge\frac{2\log(N/W)}g-O(1)
=\frac{\log L-\log(1+D)}g-O(1). \tag{12}
$$

An empty range gives the same inequality trivially. This proves the lower side of (1). In particular the bounded additive error uses the whole range between a constant and a constant times $\sqrt L$.

## Matching free constructions

Write $z=w^\top X$ and $\phi_t$ for the scalar centered density of **variance** $t$. A shift $N(uw,I)$ changes only $z$. For the last component inflate the standardized sum on each of $\lceil L\rceil$ blocks independently to variance $T>v$, preserving all contrasts. Its density $q_b$ satisfies

$$
p/q_b\le v^{-1/2}T^{\lceil L\rceil/2}e^{-(1/v-1/T)z^2/2}.
$$

With any fixed positive mass on it, $|z|\ge H_*=A N$ is thus covered with $p/q\le1$ for large enough fixed $A$.

For the intervening region choose a constant margin $t>0$, start at $R_0>2t/c$ and set

$$
u_i=(1+c)R_i-t,\qquad
R_{i+1}=\lambda R_i-\frac{2t}{1-c},\qquad
R_i=t/c+\lambda^i(R_0-t/c).
$$

On this interval $|z-u_i|\le cz-t$. Reflect for negative $z$. Give the pairs a fixed total mass, in proportion to $(i+1)^{-2}$. For finite $a$ the part of $p^a/q^{a-1}$ integrated over the orthogonal variables is bounded there by
$C(i+1)^{2(a-1)}\exp[-(a-1)(ct z-t^2/2)]$ on the positive side. For infinity the ratio bound is $C(i+1)^2\exp[-ct z+t^2/2]$. Thus large fixed $R_0$ makes these contributions arbitrarily small. For fixed tolerance reserve small fixed masses for the pairs and the broad component. Approximate the central $\phi_v$ to any fixed relative accuracy on $[-R_0,R_0]$ by discretizing $\phi_{v-1}*\phi_1$ on a compact mixing interval. This takes a fixed number of labels. The total is $\log L/g+O(1)$.

For the upper side of (1), use the broad law alone when $K\le2$. Otherwise use it and $m=\lfloor(K-1)/2\rfloor$ pairs, starting at $R_0=2t/c+1+A N\lambda^{-m}$. The first positive shift alone on $[0,R_0]$ bounds the ratio by $\exp(O(1+R_0^2))$ since its weight is bounded below. Use its reflection on the other half. The central moment is bounded using $p^a/q^{a-1}=p(p/q)^{a-1}$. The preceding tail bounds are uniform as $R_0$ increases. This proves (1).

## Why uniform labels cost more with blocks

### Lower bound from mass spent far from the center

For blocks write each block sequentially. Every outdegree is at most $b-1\le n/N$, so $H$ is empty and the $u_{js}$ are constants. The following proof uses only that outdegree inequality. For fixed tolerance assume $K=O(\log L)$, as suffices by the upper construction below. By (12), $K\asymp\log L$.

Run the separation argument starting instead at $R_0=\lceil A_0\sqrt{\log K}\rceil$. It forces at least

$$
m_{\rm tail}\ge(\log L-\log\log K)/g-O(1) \tag{13}
$$

different labels. Each such label has $|u_{js}|\ge(1-c)R/2$ at the first dyadic $s\ge R$, by (9), after choosing $\delta$ sufficiently small. Apply (5) now under $\Phi$ itself, over **all** the dyadic scales, at failure probability $O(K\log N\,N^{-3/4})$. On this common event, $|U_{js}|\ge(1-c)R/4$, so $A_j\ge U_{js}^2/4$ by $|F_i|\le2h_i$ and Cauchy. It follows that $A_j\ge B_0\log K$ for every forced label, for any desired fixed $B_0$ by increasing $A_0$.

Delete also the sets $\{A_j\ge B_0\log K,Z_j>1\}$ to obtain the central event $E$. By (4), $\Phi(E^c)\le O(K\log N\,N^{-3/4})+K^{1-B_0/2}$, and every forced label has $Q_j(E)\le K^{-B_0/2}$. Since $dP/d\Phi$ has a fixed finite $p$th moment for $1<p<v/(v-1)$, Hölder gives $P(E)=1-O(K^{-2})$ for large enough $B_0$. With uniform labels (2) now implies

$$
e^{-\epsilon}(1-O(K^{-2}))\le Q(E)
\le 1-m_{\rm tail}/K+O(K^{-2}).
$$

Combining with (13) and $\log\log K=\log\log\log L+o(1)$ gives the stated lower bound. Free weights can assign vanishing total mass to the labels counted in (13).

### Upper bound using almost exactly one label per unit of central mass

Here $m$ is a large integer of order $\log L$. Set $s_0=v-1$, and take
$B=\sqrt{2v\,d\log m}$ with $1<d<v/s_0$. I first construct at most $m+O(1)$ unit-mass shifts whose sum dominates $m\phi_v(z)$ on $|z|\le B$. This one-sided accuracy is useful even for rejection.

Use the mixing measure with density $\nu(u)=m\phi_{s_0}(u)$ and choose $T_0>0$ with $\nu(T_0)=\sqrt{\log m}$. Thus $T_0\sim\sqrt{2s_0\log m}$. Partition $[-T_0,T_0]$ consecutively into intervals $I$ of length $h$ and mass $p_I$ by extending until

$$
p_I\exp((B+T_0)^2h^2/8)=1
$$

or stopping earlier at the final edge. For the conditional mean $\bar u_I$, dividing the cell's convolution by $\phi_1(z-\bar u_I)$ yields
$p_I E\exp((z-\bar u_I)(u-\bar u_I)-(u-\bar u_I)^2/2)$.
The bounded-variable exponential inequality gives at most one. For clarity, the log moment generating function of a centered variable in an interval of length $h$ has second derivative at most $h^2/4$ by the variance bound under each exponential tilt. This gives the factor $1/8$ after integration.

The number of cells exceeds their total mass by at most
$1+C\log m\sum h^2$. By Cauchy and $p_I\le1$, $h^2\le\int_I1/\nu$. Moreover
$\int_{-T_0}^{T_0}1/\nu\le C/(T_0\nu(T_0))=O(1/\log m)$,
using $T_0^2-u^2\ge T_0(T_0-u)$ on the positive half. This proves bounded overhead. For the right mixing tail divide its convolution by $\phi_1(z-T_0)$. The ratio is at most

$$
\nu(T_0)\int_0^\infty \exp[-(vT_0/s_0-B)y]\,dy=O(1)
$$

because of the strict upper bound on $d$. A bounded number of copies of the endpoint shift suffices. Reflect for the left tail.

### Exact interval count between the center and the broad component

Set $R_j=B\cosh(jg)$, $u_j=B(\cosh(jg)+c\sinh(jg))$. The identity $g=2\operatorname{atanh}c$ gives

$$
c^2 z^2-(z-u_j)^2=c^2B^2+(1-c^2)(z-R_j)(R_{j+1}-z). \tag{14}
$$

Use one label per interval and sign through $A N$ and one broad label. The number of pairs is $\lceil\operatorname{acosh}(A N/B)/g\rceil$. Hence the complete count is at most

$$
K_m\le m+(\log L-\log\log m)/g+O(1).
$$

Pad the core with shifts at zero if necessary to have at least $m$ central labels. The common probability is $1/K_m$. The broad component still gives $p/q\le1$ beyond $A N$ since $K_m=O(\log L)$. For infinity (14) bounds the intermediate ratio by $K_m m^{-d}/\sqrt v\le1$ eventually. For finite order, put $s=a-1$. The two intermediate integrals together are at most

$$
C K_m^s m^{-ad}\sum_{j\ge0}(R_{j+1}-R_j)^{-1}=O(m^{-1}).
$$

Indeed $s c^2 B^2/2=ad\log m$ and the integral of $\exp(-k y(h-y))$ over $[0,h]$ is at most $4/(kh)$ for $k>0$ by splitting at the midpoint. The lengths increase geometrically. The remote probability is exponentially small in $L$, and the core contributes at most $(K_m/m)^s$ at finite order. Therefore $D_a\le\log(K_m/m)+O(1/m)$ in either case.

Choose $m$ by rounding $e^{-\epsilon}(\log L-\log\log\log L)/[(1-e^{-\epsilon})g]$ upward and adding a sufficiently large **constant**. The resulting surplus in $m-e^{-\epsilon}K_m$ absorbs the bounded errors, proving the upper bound. This accounts for a negative triple logarithm in $L$ even though the count must be an integer. It does not specify the final bounded oscillation.

## Why one observable parent removes the uniform-label penalty

Suppose $b\ge2$. Write $\beta=v-1$, $\sigma=1+\beta/n$ and first draw the root coordinate $X_1$. Under the target it has law $p_1=N(0,\sigma)$. Conditional on $X_1=x$, subtract $\beta x/(n+\beta)$ from every remaining coordinate. The residual is independent of the root, with the original model in dimension $n-1$ and variance $v'=v/\sigma$ along the normalized all-ones vector. This follows by the Schur complement.

Apply the free construction to the residual with blocks of size $b-1$ and a common partition, giving weights $\pi_i$ and laws $R_i$, $0\le i<K$. Partition the root line into $K$ bins of equal $p_1$ probability. For uniform label $j$, on bin $r(x)$ prescribe the root law and the residual law by

$$
q_{j,1}(dx)=K\pi_{(j+r(x))\bmod K}\,p_1(dx),\qquad
Q_{j,\mathrm{res}\mid x}= R_{(j+r(x))\bmod K}.
$$

Add back the conditional mean. Each root law integrates to one. Within a residual block a row needs the root and at most $b-2$ earlier coordinates. A common partition is essential to this implementation because the graph cannot switch with the value of the root. Summing over $j$ gives the joint law $p_1(dx)\sum_i\pi_i R_i$ in the root and residual coordinates. The divergence equals the free residual divergence exactly. Leaving the root density unchanged would instead give uniform residual weights.

The residual size ratio $(n-1)/(b-1)$ lies between $L$ and $2L$ eventually, and $v'=v+O(n^{-1})$. All upper-bound constants can be chosen uniformly near a fixed $v>\ell$ by keeping the same margin, using a common compact truncation and mesh, and bounding $T$ away from the variances. Replacing $g(v')$ with $g(v)$ costs $O(\log L/n)$. This proves the final graph claim, using (12) for the converse. The root switching mechanism uses arbitrary measurable conditional kernels. A Gaussian-only graph family need not realize it.

## Polynomially small tolerance

Take $\epsilon=L^{-p}$ for fixed $p>0$. For uniform blocks the upper proof works with $m$ polynomial in $L$ and $m\gg\log L$. In particular $K_m=O(m)$, $B=o(N)$, the remote bound still absorbs $\log K_m$, and the error beyond $\log(K_m/m)$ remains $O(1/m)$. Choose

$$
m=\left\lceil L^p(\log L-\log\log L+C)/g\right\rceil .
$$

Now $\log\log m=\log\log L+O(1)$. Use $\log(K_m/m)\le(K_m-m)/m$ and make the constant $C$ large to obtain the claimed tolerance. This proves the upper count, since the extra $O(\log L)$ shifts are $O(L^p)$.

For the matching lower bound we may assume $K$ at most polynomial, and $H$ is empty. The only required improvement to (5)–(13) is the union bound in (5). For independent inputs and nonnegative functions, each input read at most $d_0=\lceil n/N\rceil$ times, repeated Hölder gives

$$
E\prod_i f_i\le\prod_i(E f_i^{d_0})^{1/d_0}.
$$

Indeed integrate one input at a time, using exponent $d_0$ on each dependent factor and padding with ones. The resulting norms combine into the same exponent on each function as more inputs are integrated. Apply this to exponentials of the centered summands of $U_{js}$. The bounded-variable estimate used in the central construction gives log moment generating function at argument $t$ at most $d_0t^2 s^2/(2n e_s^2)$. Thus deviations $s e_s$ cost at most $2\exp(-N e_s^4/4)$, smaller than any inverse polynomial even after all the unions. This works under both $\Phi$ and $G_x$. All errors involving $\log(K+1)$ in (7) remain bounded as stated since $\log K=O(\log N)$. The rest of the lower proof gives

$$
(1-e^{-\epsilon})K\ge(\log L-\log\log K)/g-O(1).
$$

Use $\log\log K\le\log\log L+O(1)$ and $1-e^{-\epsilon}\le L^{-p}$. This proves the asserted expansion, also under the preceding outdegree cap.

For free weights, the lower bound follows from (12). For the upper bound reserve $\xi=L^{-p}/16$ each for the broad component and the shift pairs. Start the free construction at $R_0=C\sqrt{\log L}$, with fixed margin $t=cR_0/3$. The decay $ctz-t^2/2\ge ct z/2$ for $z\ge R_0$ absorbs the factor $O(\xi^{-1}\log^2 L)$ in inverse pair weights. By increasing $C$, the intermediate moment contribution for fixed finite $a$ is $o(L^{-p})$, or the ratio at infinity is below one. The remote estimate also survives.

For the center use the [finite example's lattice calculation](../../experiments/memory/finite.md) with mesh $h=\eta/\sqrt{\log L}$ and unnormalized masses $h\phi_{v-1}(jh)$ on $|jh|\le C'\sqrt{\log L}$. Completing the square gives the infinite mixture ratio $h\sum_j\phi_\tau(jh-\tau z)$ with $\tau=1-1/v$. Its Fourier coefficients, by integrating over a period, are $\exp(-2\pi^2\tau k^2/h^2)$. The corresponding formula for the total mass uses $v-1$ in place of $\tau$. Taking $\eta$ small makes both nonconstant sums $o(L^{-p})$. Taking $C'>\tau C$ sufficiently large makes the omitted Gaussian tails $o(L^{-p})$ uniformly on the core, by comparison with the tail integral starting one mesh earlier. Normalizing the core therefore gives relative lower error $o(L^{-p})$ with $O(\log L)$ labels. The total divergence is at most $-\log(1-2\xi)+o(L^{-p})$. The same bounds hold for the root construction, uniformly in $v'$ near $v$ and with the original $\xi$. This proves the order claim.

## Numerical audit and falsifiers

In this directory run `python3 -B check.py` for the fast check. For full regeneration run `python3 -B evidence.py` followed by `python3 -B check.py`. Both use only Python's standard library in one process with one CPU thread. The generator and checker share only the CSV data. The generator writes [cells.csv](cells.csv) and [certificates.csv](certificates.csv). The checker prints [these results](checks.txt).

The experiment concerns rejection at $v=4$, $T=8$, singleton blocks, $L=2^k$ for $k=10,20,40,80,160,320,640$. These are scalar calculations with a symbolic dimension. No $L$-vector is allocated. With $m=8,32,128,512,2048$ I use the tighter rejection-specific start $B=\sqrt{2v\log(m/\sqrt v)}$ and terminal $H_*$ solving
$(1/v-1/T) H_*^2=L\log T+2\log(m/\sqrt v)$.
This ensures that $m$ times the target is bounded by the broad density beyond $H_*$ and by a single shift on each intervening cell by (14). The general central proof still works with this smaller $B$.

For practical constants replace the sufficient exponential bound in the central construction by the actual endpoint test. For a mixing cell $I$ and proposed mean $u$, the ratio
$m\int_I\phi_{v-1}(y)\phi_1(z-y)\,dy/\phi_1(z-u)$ is convex in $z$ as an integral of exponentials of affine functions. Its maximum is at an endpoint. Given $z$, the conditional mixing law is $N(\tau z,\tau)$ with $\tau=1-1/v$. Thus the log endpoint ratios are $\log\Pr_{N(\pm\tau B,\tau)}(I)+(\pm B-u)^2/2$. Balance the endpoints, clamping $u$ at $B$ on the positive half if needed. Extend each cell by bisection subject to log ratio at most $-10^{-9}$, and mirror. This yielded $m+2$ central labels in every saved case. I make no exact universal claim about that overhead.

For uniform labels $m/K$ is then a lower bound on acceptance and $q(0)/p(0)$ an upper bound **on that design**. The comparator uses exactly the same core, number of pairs and broad law. Assign core and broad masses $1/m$ per label before normalization. If there are $h$ pairs, use the constant-margin construction with
$t=cB[1-(H_*/B-1)/(\lambda^h-1)]$,
so the final edge is $H_*$. Give each shift unnormalized mass
$\max\{e^{-30},v^{-1/2}\exp(-ctR_i+t^2/2)\}$. The minimum quadratic exponent gain on the interval occurs at the left endpoint. Thus the sum dominates $p$ and its reciprocal total mass bounds acceptance from below. The floor is charged and prevents tiny probabilities disappearing in floating point. The minimum raw log mass and number of floored **pairs** are saved. This is a fixed-budget free-weight comparison, with no global optimization claim.

| $\log_2 L$ | $m$ | Total labels | Uniform acceptance interval | Free acceptance at least |
|---:|---:|---:|---:|---:|
| 10 | 32 | 43 | 74.41% to 76.13% | 84.30% |
| 20 | 32 | 49 | 65.30% to 66.81% | 83.39% |
| 40 | 32 | 63 | 50.79% to 51.96% | 85.07% |
| 20 | 128 | 145 | 88.27% to 88.48% | 95.35% |

The inputs are held fixed within each row. Neither rowwise comparison bounds the optimal uniform proposal. The [source’s finite designs](../../experiments/memory/finite.md) give stronger free-weight examples at $2^{20}$, including over 99.97% with 34 labels. If unrestricted, sampling $X=\xi+\sqrt{v-1}wZ$ with independent standard normals is exact at every dimension. The examples demonstrate a representation cost under specified constraints.

**Independent checks.** Direct Simpson quadrature of the original convolution ratios at both endpoints disagreed with the generator's log maxima by less than $2.05\times10^{-11}$, below the design slack. The audit reconstructs the equal-weight grid via quadratic roots and the free grid by affine interpolation in $3^j$. All 35 designs pass. The checker also sums all 512 ordinary paths of a nonlinear binary directed process whose final conditional can put mass on a third symbol outside the reference. The expectation in (3) was 0.794599478. Replacing $A_j/2$ by $A_j$ violates the bound in this example. In a separate exact four-label test the root switch preserves every joint cell. Omitting its reweighting produces TV $0.247059$ after rounding. Gaussian conditional regression is checked on three nonsymmetric vectors. At finite orders 1.5, 2 and 4 the audit compares the direct Gaussian log moment on 17 points of the first interval with (14), then checks its integral bound by 16,384 midpoint evaluations per order.

**Charges and limitations.** Generation took about 0.08 CPU seconds here, including all 70,933 cell evaluations, 50 bisections per nonterminal cell including rejected trial endpoints, both sets of 2,034 positive tail intervals, setup and CSV writes. There were no failed designs. All five cores are reused across seven dimensions. The checker takes well under a minute. These are floating-point cross-checks of real-arithmetic bounds. They provide no directed rounding guarantee or certified sampling implementation. In particular constructing the huge outer means as floats and subtracting nearly equal quadratic exponents would be unsafe. The checker uses factored identities instead. No timings of actual draws are compared.

**Decisive falsifiers.** An input violating a claimed envelope refutes that construction. A much stronger falsifier of the converse would be any sequence of admissible graph mixtures at $v=4,a=\infty$ with bounded divergence and $K-\log L/\log3\to-\infty$. For uniform singleton products, a sequence with acceptance at least $1/2$ and $K-2(\log L-\log\log\log L)/\log3\to-\infty$ refutes the stronger claim. A finite-dimensional improvement by a fixed number of labels cannot do this.

## Priority and publication judgment

* **Same approximation objective.** [Kumar and Koller, NeurIPS 2009, Eqs. 5–10](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3) explicitly cover a target with a small mixture of trees using the worst target-to-mixture density ratio and fractional covering. Their discrete problem anticipates both the motivation and the rejection objective. The present contribution would have to be the sharp Gaussian asymptotics over all sparse kernels and the weight distinction. Calling the covering objective new would be wrong.
* **Same covariance model.** [Xu, Liu and Chen, Corollary 1, Eq. 63](https://arxiv.org/pdf/1301.2237#page=19) give the multiterminal Wyner common information of equicorrelated Gaussians. Here rescaling gives $\rho=(v-1)/(n+v-1)$ and their formula becomes $\tfrac12\log v$ nats. The finite-label requirement here diverges even with this constant information value. An exact continuous latent variable is already classical.
* **Same divergence direction and uniform simulation idea.** [Yu, Eqs. 6 and 10–11](https://arxiv.org/pdf/2407.06132#page=3) expresses negative-order Rényi common information via $D_{1-\alpha}(\text{target}\Vert\text{synthesis})$ with a uniform shared label. Taking $\alpha=1-a$ gives precisely this direction. Their asymptotic setting uses iid copies of a fixed pair and vanishing discrepancies. Here the number of weakly dependent outputs grows in one Gaussian draw and the tolerance is fixed. [Yu's later Gaussian work](https://arxiv.org/abs/2608.26012) studies exact common information and channel synthesis for correlated pairs. The fixed-size support constraint is different from an entropy-rate constraint.
* **Location approximation.** [Ma, Wu and Yang, Eq. 1](https://arxiv.org/pdf/2404.08913#page=2) put the finite approximation in the first slot of the divergence. At $v>\ell$, any fixed finite set of unit-variance shifts has infinite cost in the direction here. A broad component is crucial in this construction. The [earlier positive-mixture study](../../../tensor-cuts/explorations/packing/proof.md) also uses a finite shared label but controls two-sided likelihood distortion for a different discrete model. I used no formal-math result from the named labs.

**Correctness.** I would retain the source theorem. The new proof addresses the supercritical graph question, including label-dependent hubs. A referee should especially audit the simultaneous comparison (5)–(9) and the probability of bad hub values in (10)–(11). The fixed-rank block reduction does not independently establish either step.

**Priority.** The problem has direct precedents in graphical approximation and common information. I did not locate the logarithmic count with bounded remainder, the uniform-label correction, or the sparse-graph converse in this search. Priority remains open. Check the theory of approximate nonnegative rank and negative-order source synthesis before making a firstness claim.

**Usefulness.** This quantifies discrete shared randomness for exact rejection and for population weight moments. It says little about unrestricted sampling time, pilot reliability or the variance of a particular integral. Equal allocation per label and iid sampling from the uniform mixture are also different sampling protocols. A graph may use the root trick only if label-dependent root marginals and nonlinear conditional laws are allowed.

**Fit and single next proof.** Pursue for a leading journal in information theory or probability. A sharp separation between uniform and free shared randomness that vanishes with one broadcast output is a stronger story than a computational memory lower bound. I would track this together with [the fixed-label theorem](../memory/README.md) and [the one-graph result](../../experiments/memory/proof.md). The single strongest next proof is to settle the critical case $a=v=2$ for two arbitrary sparse directed graphs. Does the optimal limiting ESS still equal $\sqrt{8/(\pi e)}$? The logarithmic argument needs $c<1$ and cannot decide that question. In particular, conditioning on the high-outdegree vertices under a proposal can create new dependencies. A proof that legitimately handles those dependencies, or a counterexample exploiting them, would complete the connection to the one-bit result. The bounded integer offset, the free-weight constant at polynomial accuracy, growing rank and the precise outdegree threshold are further open questions.
