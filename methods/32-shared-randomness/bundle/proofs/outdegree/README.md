# The outdegree threshold survives. The converse constant above it can fail to be sharp

**Verdict on [the proposed threshold](../shared/README.md) for [issue 32](https://github.com/Numenomics/papers/issues/32).** Retain the transition, including equality, for fixed graphs of observed variables. I get the same first-order threshold by a different test. Above it I can rule out equality in the proposed lower bound for every finite superthreshold parameter at rejection order, including the example with variance two. This leaves the optimum open. The proof below also gives a sharp threshold for a larger class of priors and unequal loadings. It requires a change to the construction as well as the converse.

## Model and claims

Let $X=\xi+wZ$ with $\xi\sim \Phi=N(0,I_n)$ independent of a scalar $Z$ of fixed law $\Pi$. Write $\phi$ for the standard normal density and $f=\phi*\Pi$. Assume

$$
\|w\|=1,\quad A_i=nw_i^2\le C,\qquad
\frac1n\sum_i\delta_{A_i}\Rightarrow \nu,\qquad
\log f(\sigma R)=-R^2/(2v_\sigma)+o(R^2)\quad(R\to\infty),
\tag{1}
$$

where $\sigma=\pm1$ and $1\le v_\sigma<\infty$. Signs of the loadings can be arbitrary. The law $\nu$ on $[0,C]$ has mean one. These hypotheses allow atoms in $\Pi$. For example, take any positive mixture of a bounded law and finitely many signed half-normals $\sigma |N(0,s)|$ with $s>0$. Convolution of one half-normal with $\phi$ gives $2\phi_{1+s}(z)\Pr\{N(0,1)\le \sigma z\sqrt{s/(1+s)}\}$ by completing the square, with subscripts denoting variances. On each side the largest $1+s$ for that sign wins, or $v_\sigma=1$ if absent. For the opposite sign the convolution is bounded above by $\phi(z)$ and below by a constant times $\phi(|z|+1)$ there. Thus even a very small fixed prior mass can set the threshold. The flat Gaussian study has $A_i=1$ and $\Pi=N(0,v-1)$.

For the target $P=\mathcal L(X)$ require $D_a(P\Vert Q)\le\epsilon$ at fixed $\epsilon>0$. For $1<a<\infty$ this is $(a-1)^{-1}\log\int(dP/dQ)^a\,dQ$, with $\ell=a/(a-1)$. At infinity take the log essential supremum of $dP/dQ$ and $\ell=1$. Without $P\ll Q$ the cost is infinite. Set $r=e^{-\epsilon}$. Logs are natural.

A uniform label selects one of $K$ laws $Q_j$, counting duplicates, and the denominator uses $Q=K^{-1}\sum_jQ_j$. A free mixture can instead use arbitrary probabilities. Each law uses a fixed directed acyclic graph on the **observed** coordinates with at most $b-1$ parents and at most $d$ children per coordinate, where $d\ge b-1$. A row is any Borel probability kernel of its parents, used once in topological order. Labels may have different graphs, orders and kernels. There is no further common draw. Write $K_d$ for the minimum count and $K_{\rm bl}$ for the minimum using independent blocks of size at most $b$, with arbitrary laws and partitions per label. Assume $b\ge2$ eventually and put

$$
 L=n/b\to\infty,\quad N=\sqrt L,\quad
 \gamma_n=d\log\log L/n,\quad c_\sigma^2=\ell/v_\sigma,\quad
 g(u)=\log\frac{1+u}{1-u}.
$$

Work with a nonempty set $\mathcal S=\{\sigma:c_\sigma<1\}$ of supercritical tails. Define

$$
 F=\frac12\sum_{\sigma\in\mathcal S}\frac1{g(c_\sigma)},\qquad
 D(\lambda)=\int\min(A,\lambda)\,d\nu(A),\qquad
 B(\lambda)=\int\log^+(A/\lambda)\,d\nu(A)
$$

with the integrand zero at $A=0$. For $0<s<1$ define $\Gamma(s)=B(\lambda)$ at the unique $\lambda$ with $D(\lambda)=s$. For $\gamma>0$ put $t_\gamma=D(\lambda)$ at $B(\lambda)=\gamma$ and $t_0=1$. These inverses exist by continuity and strict monotonicity below the upper end of the support. Equivalently,

$$
 t_\gamma=\min\left\{\int A p(A)\,d\nu(A)\ \middle|\ 0<p\le1,\quad
                  \int -\log p(A)\,d\nu(A)\le\gamma\right\}. \tag{2}
$$

Indeed $Ap-\lambda\log p$ is minimized at $p=\min(1,\lambda/A)$, with $p=1$ at zero. Integrate and use the budget. This is the reverse water-filling calculation of [Cover and Thomas, Theorem 13.3.3](https://static.ias.edu/pitp/archive/2012files/Cover_and_Thomas_Chptr13.pdf#page=13), with twice the parallel Gaussian rate in nats. The variables here are probabilities of small row shifts.

**Theorem 1.** The minimum count with freely weighted labels, for either graph or block mixtures, is $(F+o(1))\log L$. Uniform blocks need $(F/(1-r)+o(1))\log L$. The exact threshold for any strict first-order reduction from the latter count is

$$
 \boxed{\quad\gamma_*=\Gamma\left(\max_{\sigma\in\mathcal S} c_\sigma^2\right).\quad} \tag{3}
$$

If $\limsup\gamma_n\le\gamma_*$ then $K_d/K_{\rm bl}\to1$. If $\liminf\gamma_n>\gamma_*$ then $\limsup K_d/K_{\rm bl}<1$ at every fixed tolerance. A single graph shared by all labels suffices for the reduction, a forest of stars when $b=2$. All converses allow the indegree bound to be replaced by at most $n(b-1)$ edges per graph.

For symmetric rates $v_\pm=v>\ell$, write $c=\sqrt{\ell/v}$. If $\limsup\gamma_n\le\gamma<\infty$, put $p=t_\gamma$ and $h=\sqrt{(c^2-p)_+/(1-p)}$ for $p<1$, with $h=0$ at $p=1$. Then

$$
 \liminf K_d/\log L\ \ge\ \frac1{(1-r)g(c)+r g(h)}. \tag{4}
$$

**Theorem 2.** When $0<p<c^2$, inequality (4) is **strict** if $p\ne 1/2$, or if $p=1/2$ and $1-c^2>(\ell-1)h^2$. This includes every finite superthreshold $\gamma$ at rejection order. It proves a gap without evaluating its size. At $p=1/2$ with the reverse weak inequality I have no strictness result.

For the flat problem $t_\gamma=e^{-\gamma}$ and $\gamma_*=\log(v/\ell)$. For the [shared study's example](../shared/README.md) $v=2$, $a=\infty$, $r=9/10$, $\gamma_n\to\log4$, we obtain, writing $g_0=g(1/\sqrt2)$,

$$
 \frac{g_0}{g_0+9g(1/\sqrt3)}
 < \liminf \frac{K_d}{K_{\rm bl}}
 \le \limsup \frac{K_d}{K_{\rm bl}}
 \le \frac{g_0}{g_0+3\log3}<\frac7{20}.
$$

The upper bound is the reviewed construction. The lower endpoint is unattainable, and optimality of the upper endpoint is open. With half the $A_i$ equal to $1/4$ and half equal to $7/4$ instead, the threshold at $c^2=1/2$ drops to $\tfrac12\log(7/3)$ from $\log2$. A design and a rational certificate appear below.

## Proof of the converse

The argument uses only radii $\log L\le R\le N/\log L$. This is sufficient for leading constants. It gives no independent proof of a bounded remainder. Throughout assume $K=O(\log L)$, as suffices by the constructions. First we derive a necessary condition for several different directions of displacement at one common configuration of the highly reused coordinates.

### Singular proposals and predictable quantities

For every row and every parent value use the reference $(q_i+\phi)/2$ where $q_i$ is the kernel at that value. Densities can be chosen jointly Borel and valid for each parent value. Use ratios on the atoms of increasing finite partitions generating the Borel sets, zero on null cells, and take limsups. For each fixed parent the bounded ratios are the conditional expectations of the derivatives and converge almost everywhere under that row reference by martingale convergence. A row specified only almost surely can first be given a Borel kernel version on the whole parent space. Changes on null parent sets preserve the sequential law by induction. No uniform exceptional set of child values is needed.

In the following integrals use this reference and the corresponding densities. Suppress the label when convenient. Set

$$
 \Delta_i=\sqrt{q_i}-\sqrt\phi,\quad H_i^2=\int\Delta_i^2,\quad
 F_i=2\int y\sqrt\phi\,\Delta_i,\qquad A_j^{\rm row}=\sum_i H_i^2.
$$

The row quantities are measurable functions of their respective parents and $|F_i|\le2H_i$ by Cauchy. Against the sequential product of the row references the joint densities of $\Phi$ and $Q_j$ are the respective products, by iterated integration. Define $Z_j$ as proposal density divided by reference-normal density where the latter is positive and $+\infty$ elsewhere. Under $\Phi$ the conditional expectation of each square-root ratio is $1-H_i^2/2$. Consequently

$$
 E_\Phi[\sqrt{Z_j}\exp(A_j^{\rm row}/2)]\le1,\qquad
 \max\{\Phi(A_j^{\rm row}>u,Z_j>1),\,Q_j(A_j^{\rm row}>u,Z_j\le1)\}
 \le e^{-u/2}. \tag{5}
$$

Use $Z_j\le\sqrt{Z_j}$ for the second bound, which excludes singular mass by definition. For any **common** event $E$, Hölder or domination gives

$$
 Q(E)\ge r P(E)^\ell . \tag{6}
$$

### Rows with small shifts after fixing only highly reused parents

Let $H$ be the union over labels of coordinates with outdegree exceeding $n/N$ in their graph. By edge counting $|H|/n\le K/N$, so $\alpha=\sum_H w_i^2=o(1)$. Use $z_H=X_H$ under $\Phi$ and integrate all remaining variables against their product standard normals. Every such conditional expectation below means that literal integral for every $z_H$.

We use the following elementary version of [read-$k$ concentration](https://arxiv.org/pdf/1205.1478#page=2). For nonnegative functions of independent inputs, each input read by at most $k$ functions, $E\prod_i f_i\le\prod_i(E f_i^k)^{1/k}$. Apply Hölder at one input at a time, padding missing factors by ones. The $k$th powers cancel earlier $k$th roots on each successive integration. Applied to centered exponentials of variables with range lengths $l_i$, this bounds the log moment generating function of their sum by $k z^2\sum l_i^2/8$ at argument $z$. The individual bound follows by integrating twice the variance under the exponential tilt, at most $l_i^2/4$.

The next step for uniform mixtures assumes $K\asymp\log L$, justified independently by the scalar test below, and $\limsup\gamma_n\le\gamma<\infty$. Put $M=\log K$. Call a label central if

$$
 \Phi(A_j^{\rm row}\le M^2)\ge 1/(KM).
$$

Delete from the whole space the low-energy sets for noncentral labels and their sets $\{A_j^{\rm row}>M^2,Z_j>1\}$. By (5) the remainder $E$ has $\Phi(E)\to1$. Since $dP/d\Phi=f(w^\top X)/\phi(w^\top X)$ has a fixed integrable distribution under $\Phi$, $P(E)\to1$. Each noncentral $Q_j(E)\le e^{-M^2/2}$. Thus (6) requires at least $(r-o(1))K$ central labels.

For each label and $i\notin H$, define

$$
 I_{ji}=\mathbf1_{\{|F_i|\le M^2/\sqrt n\}},\qquad
 J_{ji}(z_H)=\mathbf1_{\{E_\Phi(I_{ji}\mid z_H)\ge1-M^{-1/2}\}} .
$$

Set both to zero on $H$. Crucially, $J_{ji}$ depends only on the **hub parents of row $i$**. It is predictable even in the original proposal order. The entire vector $J_j$ will also be fixed under each conditional test law.

On low energy at most $4n/M^2+|H|$ indicators $I_{ji}$ vanish. Given $z_H$, the nonhub inputs have read bound $d_0=\lceil n/N\rceil$. Thus the average of $I_{ji}$ differs from its conditional mean by more than $M^{-2}$ with probability at most $2\exp(-2n/(d_0 M^4))$. For each central label this gives

$$
 \Pr_\Phi\left\{\frac1n\sum_i J_{ji}(z_H)\ge1-O(M^{-3/2})\right\}
 \ge 1/(2KM).
$$

Indeed the deficit in the conditional average is $O(M^{-2})$ there, and a missing $J$ costs at least $M^{-1/2}$ in that deficit. Write $p_i=E_\Phi J_{ji}$ for this label. Using the full read bound $d$ on the hubs, apply the product inequality to $\exp(-z\sum_i(1-J_{ji})/d)$ with $z=M^{1/4}$. It follows that

$$
 \frac1n\sum_i-\log\big(p_i+(1-p_i)e^{-z}\big)
 \le \frac{d}{n}\log(2KM)+O(zM^{-3/2})\le\gamma+o(1). \tag{7}
$$

Apply the pointwise minimum in (2) to these smoothed probabilities and use weak convergence, since the minimized function of $A$ is continuous and bounded. Removing the smoothing costs $o(1)$ in the weighted mean. At $\gamma=0$ use $\lambda=C$. Hence $\sum w_i^2 p_i\ge t_\gamma-o(1)$ uniformly. By the read bound again, $\sum w_i^4\le C/n$ and $d/n\to0$, the random fraction

$$
 f_j=\sum_i w_i^2 J_{ji}(z_H)
$$

is at least $t_\gamma-o(1)$ for all but $o(K)$ central labels with probability $1-o(1)$. For instance take deviations $(d/n)^{1/4}$, then use Markov on the fraction failing. Call these successful central labels regular. This step uses no proposal marginal on $H$.

### Simultaneous tests in directions off the shared factor

Use signed integers $x=\sigma R$ with $\sigma\in\mathcal S$ and $T=\log L\le R\le N/T$. The following test works without the preceding central classification, omitting all $J$ terms when only the scalar bound is desired. For functions of $z_H$ supported off $H$ write $\langle V,W\rangle_w=\sum_{i\notin H}w_i^2 V_i W_i$. Take any list of $O(T^C)$ Borel vectors $V(z_H)$, including zero, with

$$
 \langle V,1\rangle_w=0,\quad |V_i|\le \rho,\qquad
 \max_{\sigma\in\mathcal S} c_\sigma^2+\ell\rho^2<1.
$$

Here $\rho$ is a small fixed constant. Vector entries may depend on **all** the hubs. They enter only the auxiliary test laws. Write $b_j(V)=\langle J_j,V\rangle_w$ and $C_V=c_\sigma^2+\ell\langle V,V\rangle_w$.

**Test lemma.** There is one $z_H$ with the regularity conclusion above when applicable, and a real number $D_j$ per usable label, such that for every $x,V$ some usable label satisfies

$$
 (1-D_j/x)^2\ \le\ C_V+o(1), \tag{8}
$$

and, when masks are used, simultaneously for $|u|,|s|\le 3$,

$$
 2s(f_j+b_j(V))+2u(1-f_j-b_j(V)-D_j/x)
       -s^2 f_j-u^2(1-f_j)\ \le\ C_V+o(1). \tag{9}
$$

Errors are uniform. The numbers $D_j$ do not vary with the point or the direction. A label with no qualifying point can be discarded. In particular with $s=1$ the left hand side in (9) is

$$
 f_j+(1-f_j)(2u-u^2)-2uD_j/x+2(1-u)b_j(V). \tag{10}
$$

**Proof.** Let $G_{x,V}$ keep the hubs standard independent normals and, given $z_H$, shift independent unit normals off $H$ by $xw_i(1+V_i)$. Put $B=T^{1/4}$, write $[y]_l$ for clipping to $[-l,l]$ and take

$$
 S=\sum_{i\notin H}w_i[X_i]_B,\quad S_j^J=\sum_{i\notin H} w_i J_{ji}[X_i]_B,\qquad
 U_{jm}=\sum_{i\notin H}w_i[F_i]_{Bm/\sqrt n},\quad
 d_{jm}(z_H)=E_\Phi(U_{jm}\mid z_H).
$$

Use all dyadic $m$ from the first at least $T$ through the first at least $N/T$, including both. At every fixed $z_H$ the following events hold jointly with conditional probability $1-o(1)$ under $G_{x,V}$,

$$
\begin{gathered}
 S=x+o(R),\quad S_j^J=x(f_j+b_j(V))+o(R),\quad
 \sum_{i\notin H} w_i X_i=x+o(R),\\
 \sum_{i\notin H}w_i(1+V_i)X_i=x(1-\alpha+\langle V,V\rangle_w)+o(R),\\
 U_{jm}=d_{jm}(z_H)+o(m),\qquad
 \sum_i w_i^2 J_{ji}(1-I_{ji})=o(1).
\end{gathered} \tag{11}
$$

The first two lines use variance $O(1)$, a union over $O(T)$ labels with e.g. tolerance $T^{-1/4}R$, and the derivative $1-o(1)$ of the clipped normal mean at shifts of magnitude $O(R/\sqrt n)=o(1)$. For the last line a row reading $l_i$ nonhub parents sees total variation at most $C'R\sqrt{l_i/n}$ by the normal shift formula. Its average is $O(R/N)$ by $\sum l_i\le nb$. This changes the conditional means by $O(Bm/T)$ and $O(1/T)$ respectively. The second mean before shifting is at most $M^{-1/2}$ by the definition of $J$. Apply the read-$d_0$ estimate with squared range sums $O(B^2m^2/n)$ and $O(1/n)$, respectively, and deviations $T^{-1/4}m$ and $T^{-1/4}$. This covers all labels and scales. There is no union of the conditional events over $x,V$.

Under $Q_j$ let $d_j,d_j^J$ be the predictable mean sums of $S,S_j^J$ in its own order. On $A_j^{\rm row}\le 64R^2$, the row expansion gives

$$
 \left|d_j-\sum_{i\notin H}w_i F_i\right|
 \le 16R\|y-[y]_B\|_{L^2(\phi)}+64BR^2\max_i|w_i|=o(R).
$$

The same holds for any predictable subset. Further clipping of $F_i$ costs at most $4\max_i|w_i|\,64R^2\sqrt n/(Bm)=o(m)$ for $m\ge R$. On (11) the masked sum has magnitude at most $M^2+16R(\sum_i w_i^2J_{ji}(1-I_{ji}))^{1/2}=o(R)$ by Cauchy. Thus on these paths,

$$
 |d_j-d_{jm}(z_H)|=o(m)\quad(m\ge R),\qquad |d_j^J|=o(R). \tag{12}
$$

For predictable coefficients $a_i$ bounded by three, zero on $H$, let $M_j(a)$ be the sum of the centered increments of $S$ multiplied by $a_i$, and $W_j(a)$ its predictable variance sum. The second moment of a clipped row before weighting is at most $(1+BH_i)^2$. Hence on the low-energy event $W_j(a)\le\sum_i a_i^2w_i^2+o(1)$ by Cauchy and $BR\max_i|w_i|=o(1)$. With $l=6B\max_i|w_i|$ we have

$$
 E_{Q_j}\exp\left\{xM_j(a)-\frac{x^2W_j(a)}{2(1-Rl/3)}\right\}\le1. \tag{13}
$$

Expand the conditional exponential using the increment bound $l$ and $k!\ge2\cdot3^{k-2}$ for $k\ge2$, then iterate. This is the argument behind [Freedman's scalar inequality, stated in Tropp, Theorem 1.1](https://arxiv.org/pdf/1101.3039#page=2). For $a_i=s$ on $J_j$ and $u$ on its complement off $H$, twice the exponent divided by $R^2$ is at least the left side of (9) with $d_j$ in place of $D_j$, up to $o(1)$ by (11)–(12). These coefficients are predictable under the **unconditioned** $Q_j$. Conditioning there on a later hub would ruin the argument, for instance if a later hub copies an earlier fair sign.

Here are details turning the pathwise estimate into simultaneous, fixed centers. For $m\ge R$ use $d_{jm}(z_H)$ in place of $D_j$ in (9), allowing slack $\eta_n m/R$ with $\eta_n\downarrow0$ sufficiently slowly. Require the inequality for every such $m$ and a mesh of $s,u\in[-3,3]$ of step $1/\lceil T\rceil$ including $0,\pm1$. In the scalar-only version use just $s=u$. A label qualifies precisely when all these requirements hold. This is a Borel test on $z_H$.

For a fixed $x,V$ consider the set of hub values with $|\sum_H w_iX_i|\le1$ and no qualifying label. Intersect this condition with (11) and delete $\{A_j^{\rm row}>64R^2,Z_j>1\}$ for every label to form $E$. By (5), Cauchy and $E_\Phi(dG_{x,V}/d\Phi)^2\le e^{2R^2}$ (take $\rho<1$), the deletion costs at most $Ke^{-15R^2}$. The density lower bound on $E$ is

$$
 \log(dP/dG_{x,V})\ge -\tfrac12 R^2(1/v_\sigma+\langle V,V\rangle_w+o(1)).
$$

Indeed $w^\top X=x+o(R)$ there, and the change from $\Phi$ uses the second line of (11). The term $\langle V,V\rangle_w$ **can depend on the hubs**. Partition the missing hub values into bins in this term using a regular mesh of width $\eta_n/(16\ell)$ and apply the following estimates to each bin separately. Write $p'$ for its missing mass and $C_-$, $C_+$ for the extremes of $C_V$ in the bin. Then $G_{x,V}(E_{\rm bin})\ge p'/2-Ke^{-15R^2}$ and

$$
 P(E_{\rm bin})\ge G_{x,V}(E_{\rm bin})
        \exp\{-R^2(C_++o(1))/(2\ell)\}.
$$

Under every $Q_j$ the high-energy portion costs at most $e^{-32R^2}$ by (5). On the rest, failure at any $m$ forces one of the mesh exponents in (13) to exceed $R^2(C_-+\eta_n/2)/2$. Indeed replacement by $d_j$ costs only $o(m/R)$ in the normalized inequality and (13) has uniform $o(1)$ errors. Union over the mesh gives a polynomial in $T$ times $\exp(-R^2(C_-+\eta_n/2)/2)$ in addition to the high-energy bound. The same holds for the mixture. Choose $\eta_n$ to dominate all deterministic vanishing errors above, with $\eta_n\ge T^{-1/4}$. Since $C_+-C_-\le\eta_n/16$, (6) makes $p'$ at most a polynomial in $T$ times $\exp(-c_0\eta_n R^2)$ for some $c_0>0$. This sums to $o(1)$ over bins, signs, all listed directions and all the integers. The hub sum has variance $\alpha=o(1)$. We can therefore choose **one** $z_H$ with every required qualification and the earlier typical regularity.

For a qualifying point the tests $s=u$ bound $d_{jm}/x$ between $(1-\max C_V)/2-o(1)$ and $2+o(1)$ whenever $m/R$ is bounded, using $s=u=1,-1$. Compare two qualifying points of one label using the first dyadic above the larger radius. For the smaller point the upper bound in absolute value after multiplying by its radius is $2R_{\rm small}+O(\eta_n m)$. Thus their radii have bounded ratio, and then their signs agree. For each usable label take $D_j=d_{jm}$ at the first dyadic at least its largest qualifying radius over **all** directions. Errors are now uniformly $o(1)$ for its qualifying points. The mesh can be extended by continuity with bounded coefficients. Maximizing over $s=u$ gives (8), as $1-D_j/x$ lies in $[-3,3]$. This proves the lemma.

### Counting lengths and treating equality

On the axis $V=0$, (8) assigns each label to at most one sign with log span at most $g(c_\sigma)+o(1)$. The required log length on each sign is $\tfrac12\log L-o(\log L)$ and gaps between successive test points are at most $1/T$. This already gives the free lower bound and $K\asymp\log L$ in the range of interest.

For a regular label, take $0<t<\min(c_\sigma^2,t_\gamma)$, $u=\pm h_t$ with $h_t=\sqrt{(c_\sigma^2-t)/(1-t)}$. The expression in (10) at $V=0$ equals

$$
 c_\sigma^2+(f_j-t)(1-u)^2
            -2u\{D_j/x-(1-t)(1-u)\}. \tag{14}
$$

Consequently $D_j/x$ is between $(1-t)(1-h_t)-o(1)$ and $(1-t)(1+h_t)+o(1)$. Its log span is at most $g(h_t)+o(1)$. When $t_\gamma\ge c_\sigma^2$, first take the dimension limit for fixed $t$, **then** let $t\uparrow c_\sigma^2$. The limiting span is zero. There is no claim of exclusion at an isolated radius. No test divides by a tilt equal to zero.

With $\gamma\le\gamma_*$, on every supercritical sign only the at most $(1-r+o(1))K$ other labels supply nonvanishing lengths. Sum required lengths divided by the respective $g(c_\sigma)$, allowing a mesh error per label, to get $K\ge (F/(1-r)-o(1))\log L$. Blocks satisfy the hypotheses with $d=b-1$, $\gamma_n\to0$. For common rates at any finite $\gamma$, use the regular lengths with $t\uparrow\min(c^2,t_\gamma)$ after the dimension limit. The regular fraction is at least $r-o(1)$ and $g(h_t)\le g(c)$, giving (4). Equality in the threshold follows once the block construction is given.

## Proof of Theorem 2. Why adjacent labels cannot attain (4)

Assume a sequence attaining (4) with $0<p<c^2$ and let $k=1-p$, $h=\sqrt{(c^2-p)/k}$ and $m_0=g(h)>0$. Include in the test lemma for every pair of labels, allowing equal indices, the centered indicators of the union and the intersection of their $J$ sets, multiplied by amplitudes on a $1/T$ mesh in $[0,\rho]$. Center on the nonhubs with weights $w_i^2/(1-\alpha)$. Only $O(T^3)$ vectors are needed. We can use any fixed amplitude in this range with $o(1)$ errors, by rounding before choosing a qualifying label.

A nonregular usable label gets the axis interval in log radius defined by $1-c\le D_j/x\le1+c$ on its sign. A regular one gets $k(1-h)\le D_j/x\le k(1+h)$ by (14) with $t=p$, since $f_j\ge p-o(1)$. Enlarge the intervals on both ends by a common $o(1)$ to cover all tested axis points. For a probe of size $\|V\|_\infty\le e\le\rho$ the serving label has to be within $O(e)+o(1)$ of its interval. This follows by (8), (10) and (14), since the ratio endpoints are strictly positive. For nonregular labels the enlargement is only $O(e^2)+o(1)$.

The count being sharp forces $(r+o(1))K$ regular labels, $o(K)$ unusable labels and $o(K)$ total wasted length, counting multiplicity in overlaps and length beyond the required two log ranges. Indeed the summed lengths are at most $K[(1-r)g(c)+rg(h)]+o(K)$ and the mesh leaves at most $O(K/T)=o(K)$ uncovered. Moreover $f_j=p+o(1)$ for all but $o(K)$ regular labels. For each fixed excess $f_j-p>0$ bounded away from zero, (14) would shorten the actual axis interval by a fixed positive amount, which the same count forbids. Take vanishing cutoffs slowly.

Here is the local consequence of this count. There is a regular interval with a right endpoint $\log R_*$ such that only it and its next neighbor are within a fixed neighborhood of this endpoint, and the next interval starts at $\log R_*+o(1)$. Both obey the preceding typical conclusions. To see this, discard intervals wholly outside the tested ranges, of which there are $o(K)$. Sort the rest on each sign by left endpoint. When inserting each interval, the sum of its overlaps with the preceding **union** over all insertions is $o(K)$, including any parts outside. All but $o(K)$ insertions thus have overlap $o(1)$ and length at least $m_0-o(1)$. Such an insertion starts within $o(1)$ of the previous running right edge and advances it by at least $m_0-o(1)$, except at the first insertion. For a start behind that edge, the preceding interval realizing the edge covers the part up to it, and for a start ahead, any gap inside the range is at most the test mesh. Choose a regular insertion with two typical subsequent insertions and one typical predecessor, away from the ends, possible since $r>0$. Earlier right edges and all later starts beyond the next are then separated from the chosen join by at least $m_0/2$ eventually. Entirely exterior intervals cannot intrude. This proves the consequence, passing to subsequences to fix the sign and the type of the neighbor.

At this join the left label has $|D_j|/R_*\to k(1-h)$. A regular right neighbor has $|D_{j'}|/R_*\to k(1+h)$ and a nonregular one has $|D_{j'}|/R_*\to1+c$. Small fixed displacements of the test radius or vector cannot bring in a third label. In what follows round the radius to a nearest integer, which changes ratios by $o(1)$.

* **Nonregular neighbor.** Use the left mask alone, centered and multiplied by $e>0$. Then $b_j(V)=e(p(1-p)+o(1))$. At radius $R_*(1-e^{3/2})$, (10) with $u=h$ for the left label exceeds $c^2$ by $2(1-h)e p(1-p)+O(e^{3/2})+o(1)$. The right label fails (8) by a positive term of order $e^{3/2}$ against allowed extra cost $O(e^2)$. Take $e$ small and fixed, then $n$ large.
* **Two regular labels with $p\ne1/2$.** At radius $R_*$, if $p<1/2$ take the centered union times $e$. Each $b$ is at least $e[p(1-2p)-o(1)]$. If $p>1/2$ take the centered intersection times $e$. Each $b$ is at least $e[(2p-1)(1-p)-o(1)]$. For the left label use $u=h$ and for the right use $u=-h$ in (10). Both prices rise linearly in $e$, while $C_V-c^2\le\ell e^2$. Both fail.
* **Two regular labels with $p=1/2$.** Put $y=1-\delta$ with $\delta>0$ small and test at radius $yR_*$. Take the centered left mask times $2e$ with $e=h\delta/y$. Then $\langle V,V\rangle_w=e^2+o(1)$, and the two $b$ values are respectively $e/2+o(1)$ and at least $-e/2-o(1)$. Maximize (9) separately over $s,u$. At $f_j=1/2+o(1)$ and $d=|D_j|/R_*$ the maximizing values are $1+2b+o(1)$ and $1-2b-2d/y+o(1)$, in the permitted range. The price is
  $1-2d/y+2d^2/y^2+4db/y+4b^2+o(1)$.
  It increases with $b$ on this small range since both limiting $d$ values are positive. Use the respective lower bounds on $b$ and limiting $d=(1\mp h)/2$. For both labels the excess over $C_V$, multiplied by $y^2$, is bounded below by
  $$
  (1-c^2)y^2-2dy+2d^2\ \pm 2dye-(\ell-1)y^2e^2+o(1)
   = [1-c^2-(\ell-1)h^2]\delta^2+o(1).
  $$
  The upper signs refer to the left label. This is positive under the stated condition.

Each applicable case contradicts simultaneous coverage. In particular removing the denominator $q$ from the earlier construction while keeping its scalar span and taking match probabilities down to $e^{-\gamma}$ would contradict this result in the flat rejection model. The proof does **not** show that $q$ is optimal.

## Constructions for Theorem 1

### Common density bounds and the baseline count

The density of $P$ relative to $\Phi$ is $\exp\chi(w^\top X)$, where $\chi(t)=\log(f(t)/\phi(t))=\log\int e^{tu-u^2/2}\,d\Pi(u)$. It is convex, smooth and $|\chi(t)|\le C_1(1+t^2)$ by (1). Bounding the derivative by secants of length $1+|t|$ gives $|\chi'(t)|\le C_2(1+|t|)$.

We may reserve $m=O(\log\log L)$ observed roots for the later construction. In the baseline take $m=0$. Let $\beta$ be the squared loading on the roots, $w'$ the normalized restriction to the children and $z=(w')^\top X_{\rm child}$. Write $\Phi'$ for independent standard children and $G$ for independent roots with variance $1+C_3\sqrt\beta$ each. Uniformly in the coordinates,

$$
 \frac{dP}{d(G\otimes\Phi')}
 \le \exp\{\chi(z)+o(1)+O(\sqrt\beta)z^2\}. \tag{15}
$$

Indeed $|w^\top X-z|\le\beta |z|+\sqrt\beta\|X_{\rm root}\|$. The derivative estimate bounds the difference of $\chi$ values by $C_4\sqrt\beta(1+z^2+\|X_{\rm root}\|^2)$. The change of root density cancels the last term for large fixed $C_3$ and costs $O(m\sqrt\beta)=o(1)$ in normalization. This step is essential for a pointwise guarantee at infinity.

Let $q_{\rm rel}=dQ/d(G\otimes\Phi')$ in the constructions. For $z$ on side $\sigma$ set $a_\sigma=1-c_\sigma^2$. If

$$
 2\log q_{\rm rel}\ge (a_\sigma+\eta)z^2-2E(z),\qquad \eta>0, \tag{16}
$$

then for sufficiently large $|z|$ and $n$ the finite-order moment integrand relative to $G\otimes\Phi_\perp\otimes dz$ is at most
$C\exp((a-1)(E(z)-\eta z^2/4))$, where $\Phi_\perp$ is the standard normal on the child contrasts. The log ratio at infinity is at most $E(z)-\eta z^2/4+O(1)$. To see this, at finite order include the factor $\phi(z)$ from $\Phi'$ and use $a(1-1/v_\sigma)-1=(a-1)a_\sigma$. The asymptotic error in (1) and the quadratic one in (15) are absorbed by the strict margin.

One broad label with root law $G$ covers $|z|\ge A_*N$. Partition the children into $O(L)$ blocks, independently inflating the normalized restriction of $w'$ in each nonzero block to variance $T_*> \max_\sigma v_\sigma$. Keep other directions standard. The inflated span contains $w'$ so $2\log q_{\rm rel}\ge(1-1/T_*)z^2-O(L)-2\log K$ with uniform labels. This also holds with a fixed positive weight in place of $1/K$. By (15) its target-to-weighted-density ratio is exponentially small in $z^2$ for large fixed $A_*$. At finite order use $p_P^a q^{1-a}=p_P(p_P/q)^{a-1}$ there.

On $B_0\le |z|\le A_*N$ an ordinary label with root law $G$ shifts children by $\sigma u w'$ with $u=(1+c')R$ on $[R,e^{g(c')}R]$ in $|z|$, $0<c'<\min(c_\sigma,1)$. Its twice log relative density without weight is $2u|z|-u^2\ge (1-(c')^2)z^2$. Use successive intervals starting at $B_0$, the last allowed to overshoot. For each sign give interval number $i\ge1$ a weight at least a constant times $\xi/i^2$ for small fixed $\xi>0$. With $K\asymp\log L$ uniform labels use $\lceil \xi\log L/i^2\rceil$ copies. In (16) the weight penalty is $O_\xi(1+\log(1+\log|z|))$. Thus the total intermediate contribution can be made arbitrarily small at finite order and the ratio below one at infinity by increasing the fixed $B_0$.

On $[-B_0,B_0]$ take finitely many shifts $u_0w'$ with positive weights giving a scalar density at least $(1-\eta_0)f$ for any fixed $\eta_0>0$. Truncate $\Pi$, partition the compact interval finely and use uniform continuity of the Gaussian kernel and the positive minimum of $f$. Redistribute omitted mass arbitrarily. Without roots this gives the free upper count by reserving small positive masses for the broad and intermediate regions and the rest for the center. For uniform blocks take $K=\lceil C_0\log L\rceil$ with $C_0>F/(1-r)$. As $c'\uparrow\min(c_\sigma,1)$ the ordinary count before repetition divided by $\log L$ tends to $F$ after the dimension limit. The extra copies cost $O(\xi\log L)$. Thus for suitable fixed $c',\xi$, a fraction strictly greater than $r$ remains for the center. Round the central proportions with $o(1)$ error. Taking $\eta_0$ small gives a strict margin below $r^{1-a}$ for the central moment or below $1/r$ for the central ratio. Take $B_0$ large enough for the remaining margin before fixing the finite discretization. In the baseline the broad blocks have size at most $b$. This completes the baseline constructions.

### Choosing root groups above the threshold

Choose one supercritical side with $\gamma_*=\Gamma(c_\sigma^2)$ and write $c=c_\sigma$ for this construction only, $a_0=1-c^2$. If $\liminf\gamma_n>\gamma_*$, choose a finite positive $\gamma'<\liminf\gamma_n$ and a piecewise constant function $p(A)=k_t/q$ on finitely many classes $t$, $1\le k_t\le q$, such that

$$
 \int -\log p(A)\,d\nu<\gamma',\qquad
 \int A p(A)\,d\nu<c^2 . \tag{17}
$$

Indeed first take the solution of (2) at a budget strictly between $\gamma_*$ and $\gamma'$, then approximate uniformly by positive rationals of a common denominator. The function being approximated is continuous and bounded away from zero. Choose class boundaries of zero $\nu$ mass inside $[0,C]$.

With $n_t$ coordinates of class $t$, reserve
$m_t=\lceil(n_t/n)\log\log L/\gamma'\rceil$ of them as roots, zero for an empty class. Divide the remaining coordinates of that class evenly among its roots. The largest number of children per root is at most $\lceil n\gamma'/\log\log L\rceil\le d$ eventually. In each group add within-block predecessor edges for blocks of at most $b-1$ children, used only by the broad component. This gives one fixed graph with the prescribed bounds and at most $n/(b-1)+\sum m_t=O(L)$ blocks. Let $p_i$ denote the match probability of child $i$ according to its class. Define

$$
 k_n=\sum_{\rm child}(1-p_i)(w_i')^2\to k=1-\int A p(A)\,d\nu>a_0,\qquad
 t_i=(1-p_i-k_n)w_i'.
$$

Thus $t\perp w'$ and $\|t\|\le1$. For unequal loadings $t$ need not vanish. A residual linear term in $t^\top X$ would invalidate a pointwise rejection bound.

### A group of labels serving both the center and a tail endpoint

Use groups of $q$ uniform labels. Each group is assigned a positive radius $R$, a bounded scalar central shift $u_0$, and one word with a symbol in $\mathbb Z/q$ per root. Split the line of each root into $q$ equiprobable bins under $G$. In label $l$ a root of class $t$ matches if its bin minus its word symbol minus $l$ belongs to $\{0,\ldots,k_t-1\}$ modulo $q$. The root density relative to $G$ in that coordinate is $(1-\omega)/p_i$ on a match and $\omega/(1-p_i)$ otherwise, with $\omega=(\log L)^{-2}$. Here $p_i$ is the class probability, also defined for an empty child group. When $p_i=1$ always match and leave the density unchanged. Root laws are independent. Each child has unit normal noise, with mean $w_i'u_0$ on a match of its own root and $w_i'(u_0+\sigma R)$ otherwise.

At any fixed vector of bins the average, over these $q$ labels, of twice the conditional log density relative to $\Phi'$ is exactly

$$
 2(u_0+\sigma k_n R)z+2\sigma R\,t^\top X_{\rm child}
       -u_0^2-2\sigma k_n R u_0-k_nR^2. \tag{18}
$$

Every child sees exactly $k_t$ matches. Adding $u_0$ also on the unmatched rows keeps the whole bounded shift parallel to $w'$. The mixture's twice log density is at least (18) minus $2\log K+2m\log(1/\omega)$, because the maximum is at least the average and each root factor is at least $\omega$.

For the center, suppose the number of such groups is asymptotic to a positive constant times $\log L$. Assign central types according to the finite positive weights above. Words can be chosen so that for **every** bin vector, within each type a fraction at least $(1-o(1))P_m$ of its labels match at every root, where

$$
 P_m=\prod_t(k_t/q)^{m_t},\qquad
 (\log L)P_m=(\log L)^{1-\int(-\log p)\,d\nu/\gamma'+o(1)} .
$$

Indeed in a proof by existence take independent uniform words for the groups. For one bin vector the fraction matching all roots in a group lies in $[0,1]$ with mean $P_m$. For independent such variables of total mean $M_0$, the probability of falling below $(1-\delta)M_0$ is at most $\exp(-\delta^2 M_0/2)$ by applying the exponential chord bound and Markov. Since the exponent of $\log L$ above is positive, $\delta\downarrow0$ slowly permits a union over all $q^m$ bin vectors and finitely many types. Fix a successful table in advance. No extra randomness is shared at sampling time. All matches have root density factor at least $(1-\omega)^m/P_m$. Thus the all-match submixture recovers at least $1-o(1)$ of the total assigned weight **within each central type**, uniformly in the roots. A single group need not contribute at all at a specified bin vector. Without the root density change the lower bound would lose $P_m$.

### Cancelling the unequal-loading contrast

We can now lengthen an ordinary interval by a fixed amount while preserving (16) for **every** contrast. Write $\lambda=(1+c)/(1-c)$, $y=|z|/R$ and $A=1+c$. On an interval of magnitudes $[R,\Lambda R]$ with $\Lambda>\lambda$ place one ordinary label of child mean

$$
 \sigma R(Aw'-\delta t)
$$

and root law $G$. Provide endpoint groups (18) at radii $R$ and $\Lambda R$, the latter reusable as the former for the next interval. For either $l=1$ or $l=\Lambda$, average the ordinary twice log density and the group bound at $lR$ with relative coefficients $1,\delta/l$, dividing by $1+\delta/l$. These coefficients combine log density bounds. The proposal still gives every label the same weight. The mixture dominates each bound separately after the respective weight costs. The contrast cancels exactly. After subtracting $a_0 z^2$ and multiplying by $(1+\delta/l)/R^2$, the result is bounded below by

$$
 V(y)-\delta^2\|t\|^2+\frac{\delta}{l}W_l(y)-o(1),\qquad
 \begin{aligned}
 V(y)&=2Ay-A^2-a_0 y^2,\\
 W_l(y)&=2kly-kl^2-a_0 y^2 .
 \end{aligned} \tag{19}
$$

The error is uniform for $R\ge N^\eta$ for any fixed $\eta>0$. It includes the bounded central shifts, $k_n-k$, and $O((\log\log L)^2)$ log costs before division. Now $V$ is positive on $(1,\lambda)$ and vanishes at both ends, while $W_l(l)=(k-a_0)l^2>0$. At $\Lambda=\lambda$, take fixed small endpoint neighborhoods where the respective $W_l/l$ are bounded below positively. On the compact interval between them $V$ has positive minimum. Thus the maximum of the two lower bounds without the $o(1)$ is strictly positive uniformly for sufficiently small fixed $\delta>0$, even replacing $\|t\|^2$ by one. By continuity the same holds for some $\Lambda>\lambda$, including the extended interval. This gives a fixed positive margin in (16). Merely averaging the groups without the perturbed ordinary label would leave an uncontrolled contrast.

To count labels, use these intervals on $N^{1-\theta}\le |z|\le A_*N$ on the chosen side only, $0<\theta<1$ small and fixed. Use baseline ordinary intervals elsewhere between the center and broad region. Before baseline repetitions, as baseline slopes increase to their limits the number of ordinary labels divided by $\log L$ tends to

$$
 F_\theta= F-\frac{\theta}{2}\left(\frac1{g(c)}-\frac1{\log\Lambda}\right)< F.
$$

The endpoint groups use $q\theta\log L/(2\log\Lambda)+O(1)$ labels. Fix $\theta$ small enough to choose

$$
 \frac{F_\theta}{1-r}<C_0<\frac{F}{1-r},\qquad
 C_0-F_\theta>\frac{q\theta}{2\log\Lambda}.
$$

Such a choice exists since $r>0$. Set $K=\lceil C_0\log L\rceil$. Maintain both strict inequalities when fixing ordinary slopes and the small repetition budget. Use all spare labels as pure central shifts with law $G$ on roots, rounding central types separately among the endpoint groups and the pure shifts. Combined, they supply a fraction strictly larger than $r$ in the center by (15) and the all-match estimate. As before choose the central approximation slack small, then $B_0$ large, then the fixed central mixture. In the new region (19) makes the moment contribution vanish or the rejection ratio fall below one. This proves strict savings at every fixed tolerance.

### The flat upper bound under review

In the symmetric problem with $A_i=1$ there is a simpler way to spend the groups. For any rational $p'=k'/q$ strictly between $e^{-\liminf\gamma_n}$ and $c^2$, use $p_i=p'$ everywhere. Now $t=0$ in (18), and one group per signed interval of log length $g(h')$ suffices for any $0<h'<\sqrt{(c^2-p')/(1-p')}$. Indeed center its tail shift magnitude at $(1+h')$ times the left endpoint. The quadratic margin relative to $a_0 z^2$ is at least $[c^2-p'-(1-p')(h')^2]z^2$. Use groups alone in a terminal fraction $\theta$ of **both** log ranges, ordinary shifts of slope $c'<c$ in the rest. The two leading counts per $\log L$ are $\theta q/g(h')$ and $(1-\theta)/g(c')$ before repetitions. Set their group fraction to $r'>r$, then use sufficiently small repetition budget and central error as before. Sending the slacks to zero yields

$$
 \limsup K_d/\log L\le
 \frac1{(1-r)g(c)+r g(\sqrt{(c^2-p')/(1-p')})/q}.
$$

This verifies the proposed upper constant as a sufficient count. It also explains why the factor $q$ affects the count even with a perfectly balanced table.

## Exact certificates and adverse cases

Run `python3 -B check.py` in this directory. The [checker](check.py) uses integers and rational arithmetic. The [saved output](checks.txt) is the full reproduction target. There are no input data, parameter searches, simulations or timing claims.

* For the two equal-size classes $A=1/4,7/4$ at $c^2=1/2$, water level $3/4$ gives $p=(1,3/7)$ and $\Gamma=\tfrac12\log(7/3)$. Set $\gamma_n\to\tfrac12\log(7/2)$ and use $p=(1,1/3)$ in (17), of cost $\tfrac12\log 3$. This allows strict savings **below** the flat threshold. The limiting $k=7/12$ and $\|t\|^2=7/144$. In (19) take $\delta=1/24$ and $\Lambda=35/6$. We have $1457/250<\lambda=3+2\sqrt2<35/6$. Replace $V(y)=(y-1)(\lambda-y)/2$ by its lower bound using $1457/250$ and $\|t\|^2$ by one. Use $l=1$ on $[1,2]$ and $l=\Lambda$ on $[2,\Lambda]$. Both lower bounds are concave quadratics. Exact endpoint evaluation gives a minimum of $1/576$ before asymptotic errors. This verifies a continuous interval, including its gain over the optimal ordinary span.
* Without the ordinary correction, (18) contains a nonzero contrast. There is also a direct failure for the group by itself. Take child coordinates supported only on the weak class with $(w')^\top X_{\rm child}=z$. Every label has just the bounded central shift on that class. On the other coordinates, which are zero, squared means can only lower the relative density. For roots in bounded bin interiors the entire group's log density relative to the reference is at most $O(1+|z|+\log\log L)$, whereas at rejection order the required leading gain on this tail is $a_0 z^2/2$. This defect persists in open neighborhoods. The full construction cancels the contrast exactly before bounding the scalar terms.
* The checker enumerates all 27 bin vectors for three roots with match fractions $1,1/3,1/3$ against a complete cyclic word table. With $\omega=1/16$, the recovered central density factor is $225/256$ versus $1/9$ without reweighting. It checks both coefficients of each coordinate's Gaussian log density. It verifies (14) and the two half-mask join identities by polynomial interpolation on grids exceeding the degree in each variable. It checks the flat $7/20$ comparison by $(3+2\sqrt2)^{13}<3^{21}$ in $\mathbb Z[\sqrt2]$.

These finite checks do not certify the limiting probability arguments. A decisive falsifier of Theorem 2 is a flat admissible sequence at $v=2$, $a=\infty$, $b=2$, $r=9/10$, $\gamma_n\to\log4$ attaining the **left** endpoint of the ratio displayed after (4). A sequence strictly beating the block leading constant at $\gamma_n\to\log2$ in the same model would disprove the equality case of Theorem 1.

## Referee assessment and priority

**Correctness.** The [growing block study](../../experiments/memory/mixture.md), [graph extension](../../challenge/mixture/README.md) and [shared study](../shared/README.md) have distinct roles. The first gives the need for many shifts, the second makes all label orders face a common event, and the third prices rows kept near the center under a reuse constraint. I found no fatal flaw in the shared threshold. In its notation the masked test uses $u=\pm c_t$ only for $t<c^2$. At equality it is the length that tends to zero. The dyadic comparison must use a scale valid for both points. The all-match count only works with the root likelihood factors restored. The [single-graph optimizer](../../experiments/memory/proof.md) does not by itself constrain this mixture denominator. I did not use the bounded-remainder or changing-accuracy claims.

The additions here are the predictable hub-only mask with its rowwise logarithmic budget, the simultaneous off-axis tests and obstruction to equality in (4), and the sharp threshold with heterogeneous loading and general scalar mixing law (1). The most sensitive new step is the passage from coverage of the two log ranges with vanishing average overlap to a join with only two competing labels. The proof uses all probe directions when assigning the single center of each label, including labels that never qualified on the axis. An argument discarding those labels solely on the basis of axis coverage could admit an uncounted rescue.

**Priority.** The closest work depends on the objective.

* [Kumar and Koller, NeurIPS 2009, equations 5–10](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3) already optimize a maximum target-to-mixture density ratio by fractional covering over trees. This is direct precedent for the rejection objective. The present question asks for a sharp asymptotic threshold over arbitrary kernels with an explicit reuse budget.
* [Yu, equations 6–11](https://arxiv.org/pdf/2407.06132#page=3) uses a uniform shared label and the same direction of Rényi divergence via negative orders in the reverse convention. The source consists of iid replications of a fixed pair. [Yu's exact Gaussian synthesis paper](https://arxiv.org/abs/2608.26012) treats rates for correlated pairs. [George, Hsieh and Chitambar](https://arxiv.org/abs/2301.04301) give one-shot distributed simulation bounds via smooth entropy, and [Braun, Jain, Lee and Pokutta](https://eccc.weizmann.ac.il/report/2013/158/) treat amortized nonnegative rank under small perturbations. Here the number of outputs grows in one draw and forward moments constrain very rare tails. At fixed total variation accuracy a bounded number of shifts suffices by discretizing $\Pi$ in the scalar convolution.
* [Xu, Liu and Chen, Corollary 1](https://arxiv.org/pdf/1301.2237#page=19) give common information $\tfrac12\log v$ in nats after substituting $\rho=(v-1)/(n+v-1)$ for the flat Gaussian. [Hasan, Wei and Moharrer](https://arxiv.org/pdf/1901.06466#page=1) treat heterogeneous Gaussian stars through determinant factor analysis. [Moharrer et al.](https://arxiv.org/abs/1608.04484) synthesize latent Gaussian trees in total variation. [Han et al.](https://arxiv.org/abs/1904.03271) allow common coins shared by subsets and blackboard communication. The observed root densities and the maximum number of children of an observed output matter here.
* [Ma, Wu and Yang, equation 1](https://arxiv.org/pdf/2404.08913#page=2) approximate Gaussian location mixtures with the finite mixture in the first slot. In our direction any finite collection of unit-variance shifts has infinite cost on a supercritical side by (1). A broad component is needed in these designs. Reverse water-filling, read bounds and conditional exponential inequalities are classical ingredients credited above.

I found no direct antecedent for (3) or the strictness in Theorem 2. That is a limited priority assessment. No claim of firstness rests on a search.

**Usefulness and fit.** Pursue for a leading journal in probability or information theory, subject to independent review of the new steps. The conclusion concerns finite uniform label counts at fixed forward weight cost. A sampler allowed the scalar $Z$ is already exact. The table for the upper bound may be costly to choose, its root marginals are label dependent, and evaluating the mixture can require all labels. There is no runtime or general posterior-variance claim. I would lead with the threshold and its dependence on the loading distribution. The strongest next proof is a matching converse and construction for the flat variance-two rejection example above. A scalar interval count alone cannot provide that converse.
