# When does reusing an output save uniform mixture labels?

**Referee verdict.** I found no counterexample to the [sparse graph argument](../../challenge/mixture/README.md) under its fixed-graph assumptions. Choosing versions explicitly resolves the pointwise kernel issue. The simultaneous choice of the high-degree coordinates is valid. Below I rederive the converse using fixed exponential tilts, including the bounded remainder, and give a new threshold for a strict improvement over uniform independent blocks. The threshold is sharp to first order, including equality. The optimum above it is still open.

## Model and results

Write $w=\mathbf1/\sqrt n$, $\Phi=N(0,I_n)$, $P=N(0,I_n+(v-1)ww^\top)$ with fixed $v>1$, and $Q=\sum_{j=1}^K\pi_j Q_j$. Each component generates the **observed** coordinates once in a fixed topological order, drawing each coordinate from a probability kernel of its parents. Graphs, orders and kernels may depend on the label and dimension. There is no unobserved shared draw inside a component. A block proposal has independent blocks of at most $b$ coordinates, with arbitrary within-block laws. Blocks are a special case of graphs of indegree at most $b-1$. A uniform label has mass $1/K$, counting duplicates. Costs use the mixture density.

For $1<a<\infty$ put $D_a(P\Vert Q)=(a-1)^{-1}\log\int(dP/dQ)^a\,dQ$ and $\ell=a/(a-1)$. At infinity take the log essential supremum of $dP/dQ$ and $\ell=1$. The cost is infinite without $P\ll Q$. All logs are natural. Let $L=n/b\to\infty$, $N=\sqrt L$, and take fixed $\epsilon>0$. Except where stated otherwise, assume $v>\ell$ and write

$$
r=e^{-\epsilon},\qquad c=\sqrt{\ell/v},\qquad
g(u)=\log\frac{1+u}{1-u},\qquad g=g(c),\quad \lambda=e^g.
$$

Let $K_d$ denote the least uniform count for cost at most $\epsilon$ with indegree at most $b-1$ and outdegree at most $d=d_n\ge b-1$. Write $K_{\rm bl}$ for the uniform block count. The hypothesis on $d$ includes every block proposal.

**Results under review, reconstructed below.** For either blocks or unrestricted-outdegree graphs the optimal cost $D_K^*$ with at most $K$ free labels satisfies
$$
1+D_K^*\asymp_{a,v} 1+L\lambda^{-K}.
$$
At fixed accuracy the free count is $\log L/g+O(1)$. With uniform labels, one observed root available to every other row attains the same count when $b\ge2$. For blocks and also for $d\le n/N$,
$$
K_d=K_{\rm bl}+O(1)=
\frac{\log L-\log\log\log L}{(1-r)g}+O(1). \tag{1}
$$
With $b=1$ the original graph class consists of products. For $v\le\ell$ the fixed-accuracy counts are bounded.

**New result.** Suppose $b\ge2$ eventually. Define
$$
\gamma_n=\frac{d\log\log L}{n},\qquad
\gamma_*=\log(v/\ell),\qquad
c_t=\sqrt{\frac{c^2-t}{1-t}}\quad(0\le t\le c^2).
$$

* If $\limsup\gamma_n\le\gamma_*$, then $K_d/K_{\rm bl}\to1$. For $\gamma_n$ below a sufficiently small positive constant depending on $a,v$, even the bounded remainder in (1) holds.
* If $\liminf\gamma_n>\gamma_*$, then $\limsup K_d/K_{\rm bl}<1$ at **every** fixed positive tolerance. No root in the construction needs more than $O(n/\log\log L)$ children. All labels can use the same graph. With $b=2$ this graph is a fixed forest of stars.

More quantitatively, if $\limsup\gamma_n\le\gamma<\infty$ and $t_*=\min(c^2,e^{-\gamma})$, then
$$
\liminf\frac{K_d}{\log L}\ \ge\
\frac1{(1-r)g+r g(c_{t_*})}. \tag{2}
$$
For any integers $1\le k<q$ with $e^{-\liminf\gamma_n}<p=k/q<c^2$,
$$
\limsup\frac{K_d}{\log L}\ \le\
\frac1{(1-r)g+r g(c_p)/q}. \tag{3}
$$
The strict inequalities defining $p$ leave room for rounding and a finite construction. Density of the rationals proves the stated transition. There is a gap between (2) and (3) above the transition.

**Example.** For rejection with $v=2$, $r=9/10$, $b=2$ and $\gamma_n\to\log4$, take $p=1/3$. Then $g=\log(3+2\sqrt2)$ and $g(c_p)=\log3$. The construction needs at most
$$
\frac{g}{g+3\log3}<\frac7{20}
$$
times the leading label count of the **best** uniform independent blocks. In contrast, through $\gamma_n\to\log2$ there is no leading saving. For a fixed proposal, accepting each draw with probability $r\,(dP/dQ)$ is valid exactly when $D_\infty\le -\log r$, and any exact rule returning an accepted draw unchanged at rate $r$ must have this acceptance function $Q$-almost everywhere. The strict comparison is an algebraic certificate in [check.py](check.py).

All the lower bounds for graphs also hold if the indegree cap is replaced by **at most $n(b-1)$ edges in each component**. This permits even a few rows reading the full past. Retain the specified outdegree cap in statements involving $d$. The upper constructions already satisfy the original row cap.

## Reconstructing the graph converse

### Pointwise rows, singular paths and a common test

Let $\phi$ denote the standard normal law on the line. In a row with parent value $u$, choose a Borel probability kernel $q_i(u,dy)$ defined everywhere. If only regular conditional laws are specified, extend any exceptional parent values by a probability law. Sequential sampling is unchanged. For each $u$ use $\nu_u=(q_i(u)+\phi)/2$. Jointly measurable densities **valid for each $u$** can be made from ratios of cell probabilities along refining, finite, generating partitions of the real line. Use zero at null cells and the limsup of the ratios. For each fixed $u$ the ratios are bounded conditional expectations of the Radon–Nikodym derivatives under $\nu_u$, hence converge $\nu_u$-almost everywhere. One common exceptional set in $y$ for all $u$ is unnecessary.

Suppress the component index within a row. Using square roots of these densities set
$$
\Delta_i=\sqrt{q_i}-\sqrt\phi,\qquad
h_i^2=\int\Delta_i^2,\qquad F_i=2\int y\sqrt\phi\,\Delta_i,\qquad A_j=\sum_i h_i^2 .
$$
Integrals use the row reference. These are measurable parent functions and $|F_i|\le2h_i$. With the sequential product of the $\nu_u$ as joint reference, the densities of $Q_j$ and $\Phi$ are products of the respective row densities by successive integration. Use their ratio $Z_j$ wherever the denominator is positive and $+\infty$ elsewhere.

Under $\Phi$, the conditional expectation of the square root of the row ratio given the past is $1-h_i^2/2$. Multiplying by $e^{h_i^2/2}$ and iterating gives
$$
E_\Phi[\sqrt{Z_j}\,e^{A_j/2}]\le1,\qquad
\max\{\Phi(A_j\ge u,Z_j>1),\ Q_j(A_j\ge u,Z_j\le1)\}\le e^{-u/2}. \tag{4}
$$
For the second probability integrate $Z_j\le\sqrt{Z_j}$ on the absolutely continuous part. In the other direction, writing $D=D_a(P\Vert Q)<\infty$, Hölder or domination gives, for every common event $E$,
$$
Q(E)\ge e^{-D}P(E)^\ell . \tag{5}
$$
A different test event for each summand in (5) would invalidate the proof.

### A reference law with the same hub marginal at every radius

Assume first $K=O(\log L)$. Let $H$ be the union over graphs of coordinates with more than $n/N$ children in at least one graph. Counting edges gives $\alpha=|H|/n\le K/N$. Write $h=X_H$, $J=\sum_{i\in H}X_i/\sqrt n$. For $x=\pm R$, $1\le R\le\delta N$, let $G_x$ shift independent unit normals by $x/\sqrt n$ off $H$ and by zero on $H$. Conditional expectations given $h$ under these laws mean literal integration against the remaining product normals. Thus all versions below work for every fixed $h$.

Write $[y]_l=\max(-l,\min(y,l))$, $e_s=(s/N)^{1/16}$ and, for dyadic $1\le s\le 2\delta N$, set
$$
U_{js}=n^{-1/2}\sum_{i\notin H}[F_i]_{s/(\sqrt n e_s)},\qquad
u_{js}(h)=E_\Phi(U_{js}\mid h).
$$
Use $e_R$ also at nondyadic radii. For every $h$, under $G_x$ conditional on $h$,
$$
|U_{js}-u_{js}(h)|\le 2s e_s
\quad\text{for all }j,\ s\ge R \tag{6}
$$
with probability $1-o(1)$ uniformly. Indeed a row reading $m_i$ unfrozen parents sees total variation at most $R\sqrt{m_i/n}/2$ by the normal shift formula. Averaging this bound uses only $\sum m_i\le nb$ and Cauchy. The mean error is at most $(s/e_s)R/N\le s e_s$.

Here is the concentration argument used throughout. For nonnegative functions of independent inputs, each input appearing in at most $d_0$ functions, successive Hölder integration gives
$$
E\prod f_i\le\prod (E f_i^{d_0})^{1/d_0}.
$$
At each input use exponent $d_0$ for the functions that read it, filling vacant slots by ones. The resulting norms combine by iterated integration. Apply this inequality to exponentials. A centered variable of range length $l$ has log moment generating function at $z$ at most $z^2l^2/8$, by bounding its variance under exponential tilts by $l^2/4$ and integrating twice. With $d_0=\lceil n/N\rceil$ the tail at $s e_s$ about the shifted mean is at most $2\exp(-N e_s^4/4)$. This proves (6) even after a polynomial number of unions. For $n$ indicators of average mean $\mu$ and read bound $d_0$, the same argument with the exact Bernoulli moment generating functions gives
$$
\Pr(\bar I\ge y)\le \exp\{-n\,{\rm kl}(y\Vert\mu)/d_0\}\quad (y>\mu), \tag{7}
$$
where $\mathrm{kl}(y\Vert\mu)=y\log(y/\mu)+(1-y)\log((1-y)/(1-\mu))$. Use concavity of $\log(1+\mu_i(e^z-1))$ in $\mu_i$ before optimizing. The bounded-range version gives two-sided tails $2\exp(-2n t^2/d_0)$ at distance $t$, also for functions in $[0,1]$. This is the [read-$k$ theorem of Gavinsky, Lovett, Saks and Srinivasan](https://arxiv.org/pdf/1205.1478#page=2) in the indicator case.

Set
$$
l_R=\sqrt{N/R},\quad S=\sum_{i\notin H}[X_i]_{l_R}/\sqrt n,\quad
Y=\sum_{i\notin H}X_i/\sqrt n,\qquad B_R=32(R^2+\log(K+1)).
$$
With conditional probability at least $1/2$ we have (6) and
$$
|Y-(1-\alpha)x|\le4,\qquad |S-x|\le C(1+R e_R). \tag{8}
$$
Both variances are at most one. The derivative of the clipped Gaussian mean along our shifts is $1-O(\exp(-l_R^2/8))$ for small $\delta$, and $\alpha=o(e_R)$. Chebyshev leaves slack to add events of conditional probability $1-o(1)$ later.

### Predictable means and exponential tests

Under $Q_j$ use its own order, with zero summand for every row in $H$. Write $d_j$ for the sum of conditional means of $S$ given the successive pasts. For predictable multipliers $|a_i|\le1$ let $M(a)$ be the sum of the multiplied, centered increments and $V(a)$ its predictable variance sum. On $A_j\le B_R$,
$$
V(a)\le n^{-1}\sum_{i\notin H}a_i^2+C e_R,\qquad
|d_j-U_{js}|\le C(1+s e_s)\quad(s\ge R). \tag{9}
$$
In fact the row second moment is at most $(1+l_R h_i)^2$ before normalization. The first-moment expansion about $\sqrt\phi$ costs at most
$$
2\sqrt{B_R}\,\|y-[y]_{l_R}\|_{L^2(\phi)}+l_R B_R/\sqrt n
$$
to replace predictable means by the sum of $F_i/\sqrt n$, even over a predictable subset. Further clipping costs at most $4B_R e_s/s$. Use $\|y-[y]_{l_R}\|_2\le\sqrt3/l_R$, $l_R R/\sqrt n\le\sqrt{R/N}$ and $\log(K+1)=O(\log N)$. In particular the extra variance terms $2l_R\sqrt{B_R/n}+l_R^2B_R/n$ are $O(e_R)$, and $e_s\log(K+1)/s=o(1)$. The use of a common larger $s$ in (9) is essential for comparing two different radii.

For deterministic $|z|\le R$ we have
$$
E_{Q_j}\exp\left\{zM(a)-\frac{z^2 V(a)}{2(1-2|z|l_R/(3\sqrt n))}\right\}\le1 . \tag{10}
$$
Expand each conditional exponential, using the increment bound $2l_R/\sqrt n$ and $k!\ge2\cdot3^{k-2}$ for $k\ge2$, then iterate. This is the exponential argument behind [Freedman's scalar inequality, stated in Tropp, Theorem 1.1](https://arxiv.org/pdf/1101.3039#page=2). In (10) the denominator correction is $1+O(e_R)$. Conditioning on $h$ under $Q_j$ here would be wrong. For instance, in $X_2=X_1$ with $X_1$ a fair sign, conditioning on a later hub $X_2$ fixes $X_1$ and destroys its original martingale difference.

### Choosing one hub value for both signs and all scales

Put $W=\sqrt{1+D}$. For integers $MW\le R\le\delta N$ say label $j$ covers $x=\pm R$ at $h$ if
$$
|x-u_{js}(h)|\le cR+B(W+s e_s)\qquad\text{at every grid }s\ge R . \tag{11}
$$
Take $B$ large, then $M$ large and $\delta$ small. The following argument actually leaves a set of good $h$ of probability at least $3/4$ for large $N$.

Let $p_x$ be the Gaussian measure of $h$ with $|J|\le1$ and no covering label. Intersect this condition with (6), (8) and remove all $\{A_j>B_R,Z_j>1\}$, calling the resulting event $E_x$. The removed $G_x$ mass is at most $K\exp(R^2/2-B_R/4)\le e^{-7R^2}$ by (4) and $E_\Phi(dG_x/d\Phi)^2=e^{(1-\alpha)R^2}$. Hence $G_x(E_x)\ge p_x/2-e^{-7R^2}$. On it
$$
\begin{aligned}
\log(dP/dG_x)
&=-\tfrac12\log v+\tfrac12(1-1/v)(Y+J)^2-xY+(1-\alpha)x^2/2\\
&\ge -R^2/(2v)-C_1(R+R^2e_R).
\end{aligned} \tag{12}
$$

Under each $Q_j$ the high-energy portion of $E_x$ costs at most $e^{-B_R/2}$ by (4). On the rest, failure at **some** $s$ in (11), with (6), (8), (9), forces $|S-d_j|\ge cR+B'(W+R e_R)$, with $B'$ as large as desired. Apply (10) with all multipliers one and the two deterministic tilts $z=\pm cR$. One of its exponents is at least
$$
c^2R^2/2+cB'R(W+R e_R)-C R^2 e_R .
$$
No union over $s$ is needed. Thus for any fixed $C_2$ one can arrange
$$
Q(E_x)\le 3\exp\{-c^2R^2/2-C_2(RW+R^2e_R)\}. \tag{13}
$$
First increase $B$, then ensure $C_2(1/M+\delta^{1/16})\le1$ so the high-energy term fits. Averaging costs no factor $K$.

By (5), (12), (13), the $R^2$ terms cancel because $c^2=\ell/v$, giving
$$
p_x/2\le e^{-7R^2}+3^{1/\ell}
  \exp\{C_1(R+R^2 e_R)+D/\ell-C_2(RW+R^2e_R)/\ell\}.
$$
Use $D\le RW$ and choose $C_2$ large so the second term is $O(e^{-2R})$. Summing over signs and integers costs less than $1/8$ for large $M$, while $J\sim N(0,\alpha)$ off the degenerate case. This gives the claimed common choice. There is no conditioning of a proposal on a null fiber and no assertion about every hub value.

### Counting

For points of magnitudes $R\le T$ covered by the same label, use the same dyadic $T\le s<2T$ in both inequalities. Opposite signs are impossible for large $M$, small $\delta$. For like signs,
$$
(1-c)T\le(1+c)R+C(W+T e_T).
$$
Absorb the last error first to get $T\le2\lambda R$, then substitute back to obtain $T\le\lambda R+C'(W+R e_R)$. Starting at any integer $R_0\ge MW$, take the next integer by rounding $\lambda R+(C'+1)(W+R e_R)$ up. Each sign requires separate labels at every chosen radius. Through the first overshoot, the excess log growth is bounded by $C\sum(W/R+e_R)=O(1)$ by geometric growth, summing the second term backwards. Thus the number of labels serving these points is at least $2\log(N/R_0)/g-O(1)$. In particular,
$$
K\ge\{\log L-\log(1+D)\}/g-O(1). \tag{14}
$$
An empty range or $K$ larger than a sufficiently large multiple of $\log L$ gives (14) directly. When $H$ is empty, the entire proof works even with polynomially many labels, by (6).

## New converse with a bound on parent reuse

Fix the tolerance and suppose $K\asymp\log L$, as justified by (14) and the uniform block construction below. A label used in the center must be able to keep most row shifts small on some set of appreciable reference probability. A bound on parent reuse controls the probability of such a set. A second martingale test prices the part of a tail displacement that these small shifts leave uncovered.

### How many labels can afford large shifts on most rows?

Fix $0<t<\min(c^2,e^{-\gamma})$ and $t<\mu_0<e^{-\gamma}$. Set $R_0=\lceil A\sqrt{\log K}\rceil$ and take a small constant $\tau>0$. Use the **same** indicators at every radius, with the original graph of each label,
$$
I_{ji}=\mathbf1_{\{i\notin H,\ |F_i|\le\tau R_0/\sqrt n\}},\qquad
f_j=n^{-1}\sum_i I_{ji},\qquad
\mu_j=E_\Phi f_j,\qquad m_j(h)=E_\Phi(f_j\mid h).
$$
Call labels with $\mu_j\le\mu_0$ group I and the others group II. Let $k_1$ be the size of group I.

Choose a large constant $B_0$. On $A_j\le B_0\log K$, $|F_i|\le2h_i$ implies
$$
f_j\ge1-\alpha-\frac{4B_0}{\tau^2 A^2}.
$$
Choose $y<1$ so close to one that $y>\mu_0$ and $\mathrm{kl}(y\Vert\mu_0)>\gamma$, then $A$ large so the right side exceeds $y$. For group I, (7) with $d_0=d$ bounds the reference probability of this low energy by $K^{-1-\eta}$ for some $\eta>0$. Indeed $d\log K/n\le\gamma+o(1)$ and $\mathrm{kl}(1\Vert\mu_0)=-\log\mu_0$. For a graph with no edges, use $d_0=1$.

Form a common central event $E$ by deleting for group I the low-energy sets and the sets $\{A_j>B_0\log K,Z_j>1\}$. By (4),
$$
\Phi(E^c)\le K^{-\eta}+K^{1-B_0/2},\qquad Q_j(E)\le K^{-B_0/2}\quad(j\text{ in I}).
$$
The likelihood $dP/d\Phi=v^{-1/2}\exp((1-1/v)(w^\top X)^2/2)$ has uniformly bounded $s$th moment for $1<s<v/(v-1)$. Thus $P(E)=1-o(1)$. By (5) and equal weights,
$$
 r(1-o(1))\le Q(E)\le1-k_1/K+K^{-B_0/2},
 \qquad k_1\le(1-r+o(1))K . \tag{15}
$$
This step does not use a proposal marginal on the hubs.

### How much logarithmic length can group II cover?

Set $\Delta=(\mu_0-t)/3$. For fixed $h$ call a group II label regular if $m_j(h)\ge t+2\Delta$. Each summand defining $m_j(h)$ integrates out nonhub parents and is a $[0,1]$ function of just its hub parents. Under the reference law of $h$ the probability of irregularity is at most $2e^{-2n\Delta^2/d}=o(1)$. Hence with probability $1-o(1)$ only $o(K)$ labels are irregular, by Markov. The analysis below defines regularity **pointwise**, before choosing $h$.

Under $G_x$ for fixed $h$, $R_0\le R\le\delta N$, simultaneously for all regular labels $f_j\ge t$ with conditional probability $1-o(1)$. The average shift in expectation is at most $R/(2N)$ and the remaining inputs have read bound $\lceil n/N\rceil$. Use $\delta<\Delta$ and the concentration following (7). Also, with conditional probability $1-o(1)$, for all labels,
$$
 S_j^I=n^{-1/2}\sum_{i\notin H}I_{ji}[X_i]_{l_R}
      =x f_j+O(\sqrt{\log K}+R e_R). \tag{16}
$$
Here the superscript refers to the indicator, for either group. After fixing $h$, each mask is predictable in the component order on the remaining independent normals. The conditional mean error is $O(R e_R)$ by the clipped mean derivative. The variance sum is at most one, with centered increments bounded by $2l_R/\sqrt n$. The exponential estimate as in (10), at a sufficiently large constant times $\sqrt{\log K}$ (increase $A$ if needed), proves (16) after a union over $K$. These events may be added to (8).

Under $Q_j$ the predictable mean sum $d_j^I$ of $S_j^I$ satisfies $|d_j^I|\le\tau R_0+C(1+R e_R)$ on $A_j\le B_R$, by the first-moment expansion in (9). For any fixed $|u|\le1$ use multipliers $1$ on the masked rows and $u$ on the other nonhub rows. They are predictable under the **unconditioned** component even when a hub is late. Then $M(a)=u(S-d_j)+(1-u)(S_j^I-d_j^I)$. Apply (10) with $z=x$. On the good event above and $A_j\le B_R$, twice its exponent divided by $R^2$ is at least
$$
 f_j+(1-f_j)(2u-u^2)-2u\,d_j/x
       -C(\tau+A^{-1}+e_R). \tag{17}
$$
Indeed $V(a)\le f_j+u^2(1-\alpha-f_j)+C e_R$. This argument uses a predictable variance penalty inside the exponential, so no binning of the random $f_j$ is needed.

For $u=\pm c_t$, the first three terms of (17) are **exactly**
$$
 c^2+(f_j-t)(1-u)^2
    -2u\{d_j/x-(1-t)(1-u)\}. \tag{18}
$$
The slope in $f_j$ is nonnegative. Fix any small $\zeta>0$. In addition to (11), require every regular label covering $x$ to satisfy, at **all** the same larger scales,
$$
 (1-t)(1-c_t)-\zeta-C_3s e_s/R
 \le u_{js}(h)/x\le
 (1-t)(1+c_t)+\zeta+C_3s e_s/R. \tag{19}
$$
If the left end fails use $u=c_t$, and if the right end fails use $u=-c_t$. By (6), (9), $|d_j-u_{js}(h)|\le C(1+s e_s)$, so take $C_3$ sufficiently large. With $\tau$ small, $A$ large and $\delta$ small, failure gives an exponent at least $(c^2/2+c_t\zeta/4)R^2$ by (17)–(18). Constants can be chosen in that order after $t,\mu_0,\zeta$ are fixed. In particular $A$ can also enforce the central low-energy bound. We only use $t<c^2$ here.

Repeat the common-value argument with (19) imposed pointwise on regular labels. A failing label either fails the old test or triggers one of these two additional deterministic tests. The new exponent dominates the right-hand exponent cost in (13) after decreasing $\delta$ and increasing $A$ since $W$ is bounded. The prefactor can grow from three to five. The proof of (12) and the summable bound are unchanged. Thus we can select **one** $h$ covering every signed integer in the new range and with only $o(K)$ irregular labels. Selecting a different set of regular labels independently at every radius would not suffice.

For a regular label, compare any two covered radii $R\le T$ at the same first dyadic $s\ge T$. Multiplying (19) by the magnitudes gives errors at most $C\delta^{1/16}T$ from the last term. Opposite signs were already excluded by (11). Thus
$$
 \frac TR\le
 \frac{(1-t)(1+c_t)+\zeta}{(1-t)(1-c_t)-\zeta-C'\delta^{1/16}}.
$$
The other labels have log span at most $g+O(\delta^{1/16})+o(1)$ by (11). Covering the log intervals from each integer to the next adds at most $1/R_0$ per label to its span. The required total length over both signs is $2\log(\delta N/R_0)+o(1)=\log L-o(\log L)$. By (15), dividing by $K$, taking limits and sending $\zeta,\delta$ to zero gives
$$
\limsup\frac{\log L}{K}\le(1-r)g+r g(c_t).
$$
Now let $t\uparrow t_*$. This proves (2), including $\gamma=\gamma_*$ by continuity. At equality the limiting logarithmic span of a regular label is zero. It need not fail the test at an isolated radius.

### Bounded remainder for stronger caps

For (1) with $d\le n/N$ there is a shorter argument. Here $H$ is empty. Start the geometric count at $R_0=\lceil A\sqrt{\log K}\rceil$. Each of at least
$$
m_{\rm tail}\ge(\log L-\log\log K)/g-O(1) \tag{20}
$$
distinct labels has $|u_{js}|\ge(1-c)R/2$ at the first dyadic $s\ge R$ of its assigned radius. Under $\Phi$, impose (6) at every scale with $x=0$. These labels then all have $A_j\ge U_{js}^2/4\ge B_0\log K$ by Cauchy and sufficiently large $A$, small $\delta$. Delete the exceptional set and the high-energy, high-likelihood sets as in (15). The concentration error is smaller than every inverse polynomial in $N$, and $B_0$ can be made large enough for $P(E)=1-O(K^{-2})$. Consequently $(1-r)K\ge m_{\rm tail}-O(1)$. This also works for polynomial $K$ at bounded tolerance. For fixed tolerance $\log\log K=\log\log\log L+o(1)$.

For the stronger extension to sufficiently small constant $\gamma_n$, choose instead $c^2<t<\mu_0<1$. Use the group argument with these cutoffs, with no $c_t$ or (19). For a regular group II label, take $u=0$ in (17). Its exponent now exceeds $c^2R^2/2$ by a fixed multiple of $R^2$ on the good low-energy event. Such a label can be forbidden entirely in the covering test. For $n/d\ge C\log K$ with $C$ sufficiently large, the irregularity bound above gives **no** irregular labels with probability $1-o(1)$ by a union bound. Moreover the exponent in (7) for group I can be made a sufficiently large multiple of $\log K$ to ensure $P(E)=1-O(K^{-2})$ in (15), taking $B_0,A$ sufficiently large as well. The common choice forces (20) distinct group I labels and proves (1). This supplies a positive constant range for the bounded remainder, without identifying its largest endpoint.

## Reconstructing the upper bounds under review

Let $\phi_v$ be the scalar centered normal density of variance $v$, and $z=w^\top X$. A component $N(uw,I_n)$ changes only the $z$ density, to $\phi_1(z-u)$. The orthogonal density cancels. For finite $a$ the scalar integrand using a shift of mass $m$ in the denominator is
$$
C_{a,v}m^{1-a}\exp\left[-\frac{a-1}{2}\{c^2z^2-(z-u)^2\}\right]. \tag{21}
$$
At infinity use the pointwise ratio with constant $v^{-1/2}$, power $m^{-1}$ and exponent $-\{c^2z^2-(z-u)^2\}/2$. On the remote region use one broad component with a common partition into $\lceil L\rceil$ blocks, inflating each normalized block sum to variance $T>v$ independently, leaving the contrasts standard. The inflated subspace contains $w$, so the target-to-component density ratio is at most
$$
v^{-1/2}T^{\lceil L\rceil/2}e^{-(1/v-1/T)z^2/2}. \tag{22}
$$
This beats any polynomial inverse weight on $|z|\ge A_* N$ with $A_*$ large and fixed. At finite order the contribution there is then bounded by the target tail probability.

### Free labels, and one root

For the positive side choose $t_0>0$, start at $R_0>2t_0/c$, and take
$$
u_i=(1+c)R_i-t_0,\qquad
R_{i+1}=\lambda R_i-2t_0/(1-c),\qquad R_i=t_0/c+\lambda^i(R_0-t_0/c).
$$
On $[R_i,R_{i+1}]$ we have $|z-u_i|\le cz-t_0$. Reflect on the negative side. Give the pairs small fixed total mass proportional to $(i+1)^{-2}$ and reserve another small fixed mass for (22). By (21), exponential decay in $ct_0|z|-t_0^2/2$ absorbs the polynomial in $i$, and the intermediate contribution tends to zero as the starting radius grows. On the fixed central interval discretize $\phi_v=\phi_{v-1}*\phi_1$ to arbitrarily small relative error by truncation, compact uniform continuity and the positive minimum of $\phi_v$ there. This uses a fixed number of labels. Choose the reserved masses and central error small for the tolerance, then the starting radius large, then the discretization. The count through $A_*N$ is $\log L/g+O(1)$. For $v\le\ell$ the order is finite and two shifts $\pm1$ suffice beyond the center by (21), even at $c=1$ because the linear term gives decay. A fixed free mixture can then be made uniform at any slightly relaxed tolerance by rounding each of its weights up in units of $1/m$ and normalizing, with loss at most $\log(1+K/m)$.

For the free tradeoff use only the broad law for $K\le2$. Otherwise use it and $m=\lfloor(K-1)/2\rfloor$ pairs with fixed positive mass on the broad law, starting at $R_0=2t_0/c+1+A_*N\lambda^{-m}$. The first pair has weight bounded below, so its appropriate sign bounds the ratio by $\exp(O(1+R_0^2))$ throughout the center. The other estimates are uniform as $R_0$ increases. Since $R_0^2=O(1+L\lambda^{-K})$, this and (14) prove the tradeoff.

For one broadcast root, write $\beta=v-1$, $\sigma=1+\beta/n$. Under $P$ the root law is $P_1=N(0,\sigma)$. Given $X_1=x$, subtract $\beta x/(n+\beta)$ from every remaining coordinate. The Schur complement gives an independent residual with spike variance $v'=v/\sigma$ in dimension $n-1$. Use the free construction there with one fixed block partition of size at most $b-1$, weights $\pi_i$ and laws $R_i$. Divide the root line into $K$ equal-$P_1$ bins. For label $j$ and bin $l$ use root density $K\pi_{(j+l)\bmod K}$ relative to $P_1$ and residual law $R_{(j+l)\bmod K}$, restoring the regression mean. Each root law integrates to one, and summation over the uniform label gives exactly $P_1\otimes\sum_i\pi_i R_i$ in residual coordinates. The common partition makes the graph fixed, with at most $b-2$ earlier block coordinates and the root. Keeping the original root marginal in each label would give uniform residual weights and defeats this argument.

Here $(n-1)/(b-1)\in[L,2L]$, and $v'=v+O(n^{-1})$. All choices above can be made uniformly near the fixed supercritical $v$ by a strict tail margin, compact truncation and $T$ separated from $v$. The change in the leading count is $O(1+\log L/n)$. This proves the claimed uniform graph upper bound.

### Uniform blocks to bounded remainder

Here is a separate derivation of the central overhead and the unusual iterated logarithm. Take large integer $m\gtrsim\log L$ of at most polynomial size. Put $s=v-1$, $B=\sqrt{2v d_1\log m}$ with $1<d_1<v/s$. We want unit copies of shifts whose sum is at least $m\phi_v$ throughout $[-B,B]$.

Write $\nu(u)=m\phi_s(u)$ and choose $T_0>0$ with $\nu(T_0)=\sqrt{\log m}$. Then $T_0\sim\sqrt{2s\log m}$. Starting at $-T_0$, extend successive intervals of length $l$ and mass $p_I=\int_I\nu$ until
$$
p_I\exp((B+T_0)^2l^2/8)=1
$$
or the right endpoint $T_0$ is reached. The expression increases continuously with length, and for fixed $m$ full cells have a positive minimum length. At the conditional mean $\bar u_I$, one shift dominates the cell convolution. After dividing by $\phi_1(z-\bar u_I)$, discard the negative quadratic in $u-\bar u_I$ and use the bounded-range exponential estimate from (6). The number of cells minus their mass is at most $1+C\log m\sum l^2$. By Cauchy,
$$
\sum l^2\le\sum p_I\int_I \nu^{-1}\le\int_{-T_0}^{T_0}\nu^{-1}
\le\frac{4s}{T_0\nu(T_0)}=O(1/\log m).
$$
Use $T_0^2-u^2\ge T_0(T_0-u)$ on the positive half. For the right mixing tail divide by $\phi_1(z-T_0)$. Its ratio is at most $\nu(T_0)/(vT_0/s-B)=O(1)$ by integrating the linear exponential bound in $u-T_0$. Reflect for the left. Thus $m+O(1)$ central labels suffice, padding up to $m$ if necessary.

Set $R_i=B\cosh(ig)$, $u_i=B(\cosh(ig)+c\sinh(ig))$. Expansion using $\tanh(g/2)=c$ gives
$$
c^2 z^2-(z-u_i)^2=c^2B^2+(1-c^2)(z-R_i)(R_{i+1}-z). \tag{23}
$$
Use one label per interval and sign through $A_*N$ and one broad label. The number of pairs is $\lceil\operatorname{acosh}(A_*N/B)/g\rceil$. Hence
$$
K_m=m+(\log L-\log\log m)/g+O(1).
$$
At infinity, (23) bounds the intermediate ratio by $K_m m^{-d_1}/\sqrt v\le1$ eventually. At finite order the integral over both signs is bounded by
$$
 C K_m^{a-1}m^{-a d_1}\sum_{i\ge0}(R_{i+1}-R_i)^{-1}=O(1/m).
$$
Indeed $\int_0^l\exp(-k y(l-y))\,dy\le4/(kl)$ for $k>0$ by splitting at the midpoint. The lengths increase at least geometrically. By (22) the remote term is harmless. The central denominator is at least $m/K_m$ times the target, so $D_a\le\log(K_m/m)+O(1/m)$. Rounding $r(\log L-\log\log\log L)/((1-r)g)$ up and adding a sufficiently large constant gives $m$ with $m-rK_m$ large enough to absorb this error. Together with (20) this proves (1).

### Polynomial accuracy in the source

For $\epsilon=L^{-p_0}$, $p_0>0$ fixed, the same count with $m=\lceil L^{p_0}(\log L-\log\log L+C)/g\rceil$ suffices for large $C$, since $\log(K_m/m)\le(K_m-m)/m$. For $H$ empty, (20) and $(1-e^{-\epsilon})K\ge m_{\rm tail}-O(1)$ still apply for polynomial $K$, and $\log\log K\le\log\log L+O(1)$. This gives the expansion $L^{p_0}(\log L-\log\log L+O(1))/g$ for blocks and $d\le n/N$.

For free labels reserve $\xi=L^{-p_0}/16$ each for the pairs and the broad law. Set $R_0=C\sqrt{\log L}$, $t_0=cR_0/3$ in the free construction. In (21) the gain $ct_0|z|-t_0^2/2\ge ct_0|z|/2$ absorbs the inverse weights $O(\xi^{-1}\log^2 L)$ and makes the intermediate integral $o(L^{-p_0})$ for large $C$, or the ratio below one at infinity. On the center take the lattice weights $h\phi_{v-1}(jh)$, $h=\eta/\sqrt{\log L}$, $|jh|\le C'\sqrt{\log L}$. Before truncation the mixture divided by $\phi_v(z)$ is
$$
 h\sum_{j\in\mathbb Z}\phi_\rho(jh-\rho z),\qquad \rho=1-1/v,
$$
by completing the square. As a function of the offset $\rho z$ its Fourier coefficients are $e^{-2\pi^2\rho k^2/h^2}$ by integrating over one period. The mass has the same formula at zero with variance $v-1$. Both deviations from one are $o(L^{-p_0})$ for small $\eta$. The omitted terms obey the same bound uniformly by a Gaussian tail integral from $C'\sqrt{\log L}-\rho R_0-h$ for sufficiently large $C'$ (use zero offset for mass). Normalization therefore preserves the relative lower bound. This uses $O(\log L)$ labels and costs at most $-\log(1-2\xi)+o(L^{-p_0})$. The single-root reduction is uniform here as well with the original tolerance. Equation (14) supplies the order lower bound. This does not identify a leading constant for the free count at polynomial accuracy.

## New construction above the threshold

The task is to let the same uniform labels supply central mass and cover distant tails while restricting every root to a small fraction of the coordinates. Here is a construction with a density bound for **all** orthogonal contrasts. It proves (3). All codewords below are fixed before sampling. The existence argument uses no fitted data.

### Paying for the removal of root correlations

Fix $p=k/q$ as in (3). Choose a finite $\gamma'$ with $-\log p<\gamma'<\liminf\gamma_n$, put $m=\lceil\log\log L/\gamma'\rceil$, and designate $m$ observed coordinates as roots. Split the other $n'=n-m$ coordinates nearly equally among them, with one root per child. Then $\lceil n'/m\rceil\le d$ eventually. Inside each root's group make consecutive blocks of at most $b-1$ children, with all earlier children of the block available as additional parents. This one graph has indegree at most $b-1$ and outdegree at most $\max(\lceil n'/m\rceil,b-2)$. Only the broad label needs the extra edges. The number of blocks is at most $n'/(b-1)+m\le 2L+o(L)$, which suffices in (22) by increasing $A_*$.

Let $w'$ be the normalized all-ones vector on the nonroots, padded by zeros, $z=(w')^\top X$, $\beta=v-1$, $\delta_n=\beta\sqrt{m/n}$. Replace $P$ for the construction by $P^+$ with independent roots $N(0,1+\delta_n)$ and independent-of-roots residual vector with spike $v^+=v+\delta_n$ along $w'$. The difference of the two rank-one orthogonal projections $ww^\top-w'(w')^\top$ has norm $\sqrt{m/n}$ on their span, as seen in the orthonormal basis of the root and nonroot averages. The covariance increase $\delta_n$ on that span and the remaining root contrasts therefore gives $\Sigma^+\succeq\Sigma$. Pointwise,
$$
 p_P/p_{P^+}\le [(1+\delta_n)^m(v+\delta_n)/v]^{1/2}=e^{o(1)} . \tag{24}
$$
This adds $o(1)$ to the cost for every fixed order, including infinity. Simply dropping the root correlations without inflation need not give a finite ratio. Write $P_H^+$ for this product root law and $\Phi'$ for independent standard nonroots.

### Splitting the log range

Choose $0<\theta<1$, $0<c'<c$ and $0<h'<c_p$. Use the regions
$$
 |z|\le B,\qquad B\le|z|\le U=N^{1-\theta},
 \qquad U\le|z|\le A_*N,\qquad A_*N\le |z|.
$$
Here $B$ is a large fixed number chosen later. Cover the second region with ordinary shifts of the nonroots, using root law $P_H^+$. Starting at $B$, use successive intervals $[R,R e^{g(c')}]$ with shift $(1+c')R$ and reflect for the other sign. Stop at the first overshoot. For index $i=0,1,\ldots$ give each sign $\lceil \xi\log L/(i+1)^2\rceil$ identical labels for small fixed $\xi>0$. Their count is between $(1-\theta)\log L/g(c')+O(1)$ and this same expression plus $O(\xi\log L)$. One further label with root law $P_H^+$ and the broad law (22) on the nonroot blocks handles the last region.

For the third region start at $U$, use intervals $[R,R e^{g(h')}]$ and shifts $u=(1+h')R$, also with reflection. Use a group of **$q$ uniform labels** for each signed interval. The number of these labels is
$$
K_s=\theta q\log L/g(h')+O(1).
$$
They will also cover the center. Denote the grand total by $K$, so $K\asymp\log L$. In the second region the mass per shift is at least a constant times $\xi/(i+1)^2$. Since $\ell/v^+>(c')^2$ by a fixed margin eventually, (21) with $v^+$ gives an arbitrarily small integral for large $B$ at finite order, and ratio at most one at infinity. This follows by integrating a polynomial in $1+\log |z|$ times a decreasing Gaussian tail bound.

### Root bins and a pointwise guarantee in the third region

Partition each root line into $q$ equal bins under its own $P_H^+$ marginal, indexed by $\mathbb Z/q$. For each group choose a word $a\in(\mathbb Z/q)^m$ and a bounded central shift $u_0$ common to the group. In its label $l\in\mathbb Z/q$, root $i$ matches when its bin is in
$$
a_i+l+\{0,\ldots,k-1\}\pmod q .
$$
Use independent root laws with density relative to their reference marginal equal to $(1-\omega)/p$ on a match and $\omega/(1-p)$ otherwise, with $\omega=(\log L)^{-2}$. These integrate to one. Each child adds independent standard Gaussian noise to its mean. The mean is $u_0/\sqrt{n'}$ on a match of its own parent and $u/\sqrt{n'}$ otherwise. These labels use only the star edges of the fixed graph, with no global test of the roots.

At any vector of root values, each child sees exactly $k$ matching labels in the group. The **average log conditional density relative to $\Phi'$** across the $q$ labels is exactly
$$
 p(u_0 z-u_0^2/2)+(1-p)(u z-u^2/2). \tag{25}
$$
The equality holds for all child values, because the coefficient of every child averages separately. At least one log density is at least the average. Every label's joint root density relative to $P_H^+$ is at least $\omega^m$ eventually. Thus the full proposal density relative to $P_H^+\otimes\Phi'$ is bounded below by the exponential of (25) times $\omega^m/K$ on this interval. In particular orthogonal contrasts cannot spoil this bound by making one subset sum large and negative.

For finite $a$ the resulting exponent in the scalar moment integrand, apart from a bounded constant and the factor $a-1$, is at most
$$
 \log K +m\log(1/\omega)+O(1+|z|)
 -\tfrac12\big[(\ell/v^+-p)z^2-(1-p)(z-u)^2\big]. \tag{26}
$$
The same expression bounds the log ratio at infinity with $\ell=1$. The bracket exceeds a fixed positive multiple of $z^2$ since $|z-u|\le h'|z|$ and $(1-p)(h')^2<c^2-p$. All setup penalties are $O((\log\log L)^2)$ plus the displayed linear term. As $U=N^{1-\theta}$, the integral is $o(1)$ or the ratio is below one. This remains true for any fixed bound on $|u_0|$.

### Using the same labels at the center

Choose a finite central mixture with weights $\pi_s>0$, shifts $u_{0,s}$ and density at least $(1-\eta)\phi_{v^+}$ on $[-B,B]$ for all sufficiently large $n$. Discretizing $\phi_v$ on that compact set suffices by $v^+\to v$. Assign the groups to these types with proportions $\pi_s+o(1)$ and take the corresponding $u_0$. There is a choice of words such that **simultaneously for every root bin vector and type** at least a fraction $(1-o(1))p^m$ of its labels match at every root.

To prove this, choose a uniform word independently per group in an existence argument. For any one bin vector the count of all-root matches in a group lies in $[0,q]$ and has mean $q p^m$. After division by $q$, the sum over groups of a fixed type has mean
$$
\asymp (\log L)p^m\asymp(\log L)^{1+\log p/\gamma'}.
$$
The exponent is positive. For independent $[0,1]$ summands of total mean $M$, the lower tail below $(1-\eta')M$ is at most $\exp(-(\eta')^2M/2)$ by the exponential chord bound and Markov. Choose $\eta'\to0$ slowly enough to union over the $q^m$ bin vectors and finitely many types, since $\log(q^m)=O(\log\log L)$. Thus a fixed table exists. If desired, choose words successively to minimize the conditional expected number of failed constraints, which initially is less than one. The conditional counts have finite distributions computable by convolution. This is a finite design cost. For $k=1$ the simpler deterministic choice cycles through the $q^{m-1}$ orbits of simultaneous cyclic translation separately within each type. Each complete cycle covers every bin vector exactly once, and the incomplete cycle costs a vanishing relative fraction.

An all-root match gives full central shift $u_0$ and relative root density $((1-\omega)/p)^m$. Hence uniformly in the roots and throughout the center,
$$
 q_Q/p_{P^+}\ \ge\ (K_s/K)(1-o(1))(1-\omega)^m(1-\eta).
$$
Here $q_Q$ denotes the Lebesgue density of the proposal. Dropping the root density factors would leave the vanishing factor $p^m$. The central recovery and (25) are distinct uses of the same labels.

Finally put $A=q/g(h')$, $B_1=1/g(c')$. Choose $\theta$ so that
$$
 \frac{\theta A}{\theta A+(1-\theta)B_1}=r'>r.
$$
Choose $\xi,\eta$ sufficiently small to leave strict slack above $r$ in the central bound. At finite order the central contribution is then strictly below $r^{1-a}$. Increase $B$ to absorb the second region within the slack, then choose the fixed central mixture and take $n$ sufficiently large. Equations (22), (24), (26) give cost at most $\epsilon$ also at infinity. The count divided by $\log L$ is at most
$$
 \theta A+(1-\theta)B_1+O(\xi)+o(1)
 =\frac1{(1-r')g(c')+r'g(h')/q}+O(\xi)+o(1).
$$
Take the upper limit for each fixed design, then send $\xi$ to zero, $r'$ down to $r$, $c'$ up to $c$ and $h'$ up to $c_p$. This proves (3). The construction charges the $q$ copies, all ordinary shift repetitions and the broad label.

## Exact checks and adverse cases

Run `python3 -B check.py` here. That is the full reproduction of the finite certificates. It uses integer arithmetic in one process, no input files, numerical integration, fitting or simulations. The [checker](check.py) verifies the polynomial identities (18) and (23) by interpolation on grids larger in each coordinate than the respective degree. In (23) it first clears the next edge denominator. It also checks the following independent consequences.

* In a three-row process with two reference symbols and a third singular symbol, all 27 paths are enumerated. The product of affinity-normalized square-root factors integrates to one under the reference. This implies (4) for that fixture since $1-h_i^2/2\le e^{-h_i^2/2}$. The first row is fair, yet given the middle row is zero its odds become $49:1$. This invalidates an argument that freezes arbitrary hubs under the proposal before using the original predictable means.
* For three roots and $(q,k)=(3,1),(5,2)$ it enumerates all 152 bin vectors against the complete word table grouped by simultaneous cyclic translation. For each vector, exactly $k^3$ of $q^3$ words match every root. With $\omega=1/16$, their total density relative to the reference after mixture averaging is $(15/16)^3$. Omitting the reweighting gives only $(k/q)^3$. The count of matching labels at **each child** also proves (25) on these tables regardless of group size or child values.
* The claimed $7/20$ upper bound reduces to $(3+2\sqrt2)^{13}<3^{21}$. The checker proves it in $\mathbb Z[\sqrt2]$ by a sign check and squaring.

These certificates isolate algebraic mistakes. The asymptotic claims rest on the proofs. A decisive disproof of the threshold would be a sequence at $v=2$, $a=\infty$, $b=2$, $d\log\log L/n\to\log2$ with $D_\infty\le\log(10/9)$ and $\liminf K/\log L<10/\log(3+2\sqrt2)$. A bounded change in label count would leave this test inconclusive.

## Priority and judgment

**Correctness.** I would retain the [growing block argument](../../experiments/memory/mixture.md) and the [graph extension](../../challenge/mixture/README.md). The [fixed-label block reduction](../../challenge/memory/README.md) does not give the needed uniformity as the number of labels grows. In the reconstruction, the sensitive points are the reference used in (4), conditioning solely under the auxiliary laws, and applying a common scale to both assigned points in (11). The new parts are the total edge extension, the predictable subdivision in (17)–(19), the outdegree threshold and the matching strict-improvement construction. These are mathematical arguments subject to review. The case $v=\ell$ with a prescribed small number of unrestricted graphs, such as the two-label optimum at $a=v=2$, remains outside this proof.

**Priority.** The closest published methods and adjacent results I found separate the objectives as follows.

* [Kumar and Koller, NeurIPS 2009, equations 5–10](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3) use the worst target-to-mixture density ratio and fractional covering to learn a small mixture of trees. That is a direct precedent for the objective at infinity. Here the comparison is with the optimal uniform block class and arbitrary sparse kernels, in a growing Gaussian model.
* [Yu, equations 6–11](https://arxiv.org/pdf/2407.06132#page=3) uses a uniform shared label and writes the negative-order synthesis criterion as a positive order divergence with target first. The setting has independent repetitions of a fixed pair. [Xu, Liu and Chen, Corollary 1, equation 63](https://arxiv.org/pdf/1301.2237#page=19) give the equicorrelated Gaussian common information. Substitution of correlation $(v-1)/(n+v-1)$ yields $\tfrac12\log v$ in nats. [Yu's exact Gaussian synthesis result](https://arxiv.org/abs/2608.26012) concerns rates for a correlated pair. Neither an information rate nor an entropy bound fixes the finite support size in this problem.
* [Braun, Jain, Lee and Pokutta](https://eccc.weizmann.ac.il/report/2013/158/) link common information to amortized nonnegative rank under small $\ell_1$ perturbations. [Han et al.](https://arxiv.org/abs/1904.03271) study shared coins on subsets of players with blackboard communication. The subset structure resembles the forest here, but the roots here are observed coordinates and their densities count in the approximation.
* [Ma, Wu and Yang, equation 1](https://arxiv.org/pdf/2404.08913#page=2) put the finite location approximation first in their divergence. In the direction used here, any fixed finite collection of unit-variance shifts has infinite cost when $v>\ell$ by the quadratic tail term. The broad component matters.
* The [local positive-mixture study](../../../tensor-cuts/explorations/packing/proof.md) also charges support size, for two-sided likelihood distortion on discrete patterns. Its packing arguments do not imply this graph theorem. The fixed-tilt and read-bound estimates have classical ingredients cited above. No formal-mathematics result from the suggested labs was needed.

I found no direct antecedent for the threshold in this search. Priority is unconfirmed.

**Usefulness.** This is a label-count guarantee for forward weight moments and rejection envelopes. The method requires reweighted root marginals, nonlinear bin selection, and a table fixed in advance. A general table may be expensive to construct. Each label needs a root word of length $m$ and shifts, and evaluating a mixture may require work for all labels. There is no claim of faster sampling, of a finite-dimensional gain at a specified $n$, or of a guarantee for variance of an arbitrary integral. With one unrestricted shared Gaussian, $\xi+\sqrt{v-1}\,w Z$ with $\xi\sim\Phi$ and $Z\sim N(0,1)$ independent is already exact. The gain concerns a restriction on observable dependence and discrete sharing.

**Publication fit — pursue for a leading journal** in information theory or probability, conditional on independent scrutiny of the new proof. The main result is the threshold at which a fixed sparse graph can strictly improve on independent blocks with uniform labels. **The single next proof** is to determine the optimal leading constant for fixed $\gamma>\log(v/\ell)$, resolving whether the factor $q$ in (3) is necessary to control orthogonal contrasts simultaneously or can be reduced by a different allocation of labels to intervals.

