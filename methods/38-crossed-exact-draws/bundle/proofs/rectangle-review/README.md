# Exact crossed logistic draws beyond finitely many levels

[Argument audited, §§3–8](../exact-review/README.md) · [Exact arithmetic checks](check.py) · [Recorded output](checks.txt)

## Verdict and new results

I found no counterexample to the nonzero-anchor construction. The all-orders argument survives, including the likelihood squeeze and the cost of updating the conditional integrals. The source's fallback to rejection from the prior can make the unconditional mean exponential. Switching only on failure of the finite tests would still leave the cost of repeated vector rejections on difficult data uncontrolled.

I obtain the following stronger results. All work bounds count exact real arithmetic, comparisons, elementary functions and ordinary independent scalar random draws. Write $\widetilde O$ for an upper bound suppressing fixed powers of $\log(2+g)$. No integration, quantile or posterior oracle is allowed.

1. **Every response array.** A perfect Gibbs sampler costs $\widetilde O(g^2)$ in expectation per independent vector given compact margins and mask, uniformly in the binary outcomes. Even for a completely arbitrary bipartite mask supplied as adjacency lists the bound is $\widetilde O(g^3)$. This solves the fallback problem.
2. **Clustered signals, including fair coins.** One complete outer attempt of the audited sampler followed, only if necessary, by the perfect sampler gives **unconditional** mean $O_r(g^2+mg)$ from raw data for $m$ independent outputs. Conditional on the observations the law is exact for every array. The probability of calling the fallback for a particular output is $O_r(g^{-r})$ for each chosen fixed integer $r\ge1$. Section 4 gives the precise switching rule.
3. **Continuous, bounded signals.** A different initialization and a coupled update of the unidentifiable shift give an unconditional mean of $\mathbf{O(g^2)+\widetilde O(mg)}$ for independent Bernoulli data at *arbitrary uniformly bounded true effects*. The effects may all differ. No true levels, signal cap, or clustering labels are inputs. This result loses logarithmic factors and makes no outer-rejection claim. It also gives a data-conditional theorem under explicit deterministic checks. Sections 5–7 are the part most deserving an independent proof challenge.

The compact mask throughout consists of a fixed number of known row and column groups of sizes $\asymp g$, selected complete rectangles meeting every group, and a list of additional missing cells of bounded maximum degree on both sides. Connectedness is unnecessary. The input after the raw pass is the individual success counts, the compact mask and the group memberships. Reading a raw masked grid takes $O(g^2)$ time and $O(g)$ working space. The storage bounds below exclude the input. All effects have independent standard Gaussian priors. The model has conditionally independent observed cells with $\Pr(Y_{ij}=1\mid\theta)=1/(1+\exp(-\theta_i-\theta_j))$ for a row vertex $i$ and column vertex $j$. The sampling target never restricts posterior coordinates to a cluster, a box or a grid.

I would **pursue the combined result for a leading journal**, subject to independent review of the accelerated proof. The main signal is exact independent sampling in nearly output-linear arithmetic over a continuum of persistent signals, together with a worst-dataset safeguard. The constants in the constructive proof are prohibitive. A claim of practical superiority would be unsupported. The isolated finite-order envelope improvements look more suitable for a specialist venue.

## 1. Independent audit of the rectangle envelope

### 1.1 Coordinates and the global inequality

For this section use the original plus sign for the two effects. The anchor may be selected from the data. Equation numbers in §1 refer to the [source](../exact-review/README.md). Write $n$ for the total number of effects, $K$ for the number of groups and $n_k$ for their sizes. Let $X$ contain all base cells, $o$ the observed cells and $\mathcal M$ the holes. Write $A(t)=\log(1+e^t)$, $p=A'$, $w=A''$, $B_t(u)=A(t+u)-A(t)-p(t)u$. At a bounded group-constant anchor $c$, set $t=Xc$, $H=I+X^\top\operatorname{diag}(w(t))X$, $D^\top H D=I$, $\eta=D^\top[X_o^\top(y-p(t_o))-c]$. At $\theta=c+Dx$, $u=XDx$, the posterior against $Q=N(\eta,I)$ is proportional to $e^F$ with
$$
 F=\tfrac12\sum_{\rm base}w(t_a)u_a^2-\sum_o B_{t_a}(u_a).
$$
Hence a hole **adds** $B$ to the full-base expansion. Its quadratic term remains positive. Using imputed zeros in the score here would be wrong. The auxiliary fit is free to do so.

On within-group contrasts $H$ is scalar, of order $g$. In the orthonormal mean basis its matrix is $I+\sum_{k\sim l}n_kn_lw_{kl}v_{kl}v_{kl}^\top$ with $v_{kl}=e_k/\sqrt{n_k}+e_l/\sqrt{n_l}$. If this is $LL^\top$, use $D_m=L^{-\top}$. The summands give $\|v_{kl}^\top D_m\|\le(n_kn_lw_{kl})^{-1/2}$. Consequently $\sqrt g\,u_{ij}$ is a bounded-coefficient linear form in $x_i,x_j$ and the group averages. The claim would fail for arbitrary rotations of the whitening matrix. The specified one handles disconnected masks, including every prior-only shift. For powers $j\ge1$, convexity applied to that form bounds $\sum |u|^j$ by $C_jg^{-j/2}\sum |x_i|^j$ times $g$ on the base, or times one on the holes. This uses the maximum deleted degree, including for the endpoint terms.

Write $\sqrt g\,C=-\sum A'''(t)u^3/6$, $V=-\sum A^{(4)}(t)u^4/24$ on the base and $J=\sum_{\mathcal M}wu^2/2$. Use group moments $m_{kj}=n_k^{-1}\sum_{i\in k}x_i^j$ through order four and, for each deletion matching within each rectangle, sums of $x_i,x_j,x_i^2,x_j^2,x_ix_j$ over its edges divided by $g$. Expansion of $u$ expresses the three polynomials in these statistics. $C$ only contains $m_3,m_2m_1,m_1^3$. $V$ is affine in fourth moments with constant slopes. The fifth and third order absolute remainders give $O(g^{-3/2})\sum(1+x_i^6)$, as claimed. At zero logits with no holes, two integrations of $z^2-2z^4/3\le\tanh^2 z\le z^2$ in half-logit units give the one-sided quartic bound and sixth-order gap.

I checked the delicate tilt in the source's (9) independently. With $p=p(t)$ the conjugate $B_t^*(wv)$ is the Bernoulli relative entropy at $p+wv$ relative to $p$. Its first nonzero terms are $wv^2/2-A'''(t)v^3/6$. On $|v|\le1/2$ both probabilities stay at least half the original ones, yielding the stated fourth derivative bound. Test Fenchel at $v=u(x_b)$ where $x=\eta+S(y-\eta)$, $b$ clips $y$ at $T=g^{1/16}$, $x_b=\eta+S(b-\eta)$, $S=I+(\sqrt{1+\delta}-1)\Pi$, $\Pi$ projects onto means, $\delta=1/8$. Here $y$ denotes a new proposal variable, distinct from the fixed binary observations. The incomplete part costs at most $\sum_{\mathcal M}(u(x_b)^2/8+|u(S(y-b))|)$. The quadratic cost after the Gaussian density change is exactly
$$
 \tfrac12\|y-b\|^2-\tfrac\delta2\|\Pi(b-\eta)\|^2
             -\delta\langle \Pi(b-\eta),y-b\rangle .
$$
The cubic retains its sign. Freeze the first moments of $b$ at their $Q$ values in $C$, leaving $m_2,m_3$ untouched. Every monomial of the difference from $C(x_b)$ contains a mean deviation $d_k=\bar b_k-\bar\eta_k$. After one such factor is removed the rest is bounded by a constant times $U=1+\sum b_i^2/g$. Thus the cost is at most $\sqrt g\,K_c\|d\|U$. Young's inequality cancels the negative square exactly, using $U^2\le(1+n/g)(1+\sum b_i^4/g)$. This verifies the source's constants with $\nu=\min n_k/g$, including the use of $1/\nu$ rather than a factor diverging with $g$. The remaining cross term costs at most $2\delta T\|y-b\|_1$. With the source's tail checks the exponential rates are at least $3T/8$. The Jacobian is $(1+\delta)^{K/2}$ even in a disconnected design.

Here is an explicit version of the bound sufficient to implement the all-orders variant. Let $B_0$ be the maximum sum of absolute coefficients of the linear forms for $\sqrt g\,u$. For a cell set $I$ let $D_I$ be the sum over rectangles of the larger of the maximum within-rectangle degree in $I$ and the within-rectangle count in $I$ divided by $\min n_k$. The earlier power bound is $B_0^j D_I g^{-j/2}\sum |x_i|^j$. Compute $K_c$ by expanding the cubic difference after substituting $\bar b_k=E_Q\bar x_k+d_k$ and $x_{b,i}=b_i+\alpha d_k$, $\alpha=\sqrt{1+\delta}-1$. Multiply the sum of absolute coefficients by $\max(1,\nu^{-1},H_1,H_1^2)$ where $H_1=\nu^{-1/2}+\max_k|E_Q\bar x_k|$. This works since $|d_k|\le H_1\sqrt U$ and $m_{k2}(b)\le U/\nu$. With $I_b$ denoting the base and $I_h$ the holes, set
$$
\begin{aligned}
 M_j&=3^{j-1}[(1+\alpha^j)(1+n/g)+\alpha^j\sum|\eta_i|^j/g],\\
 K_*&=\max_t w(t)^4[2/(p(t)/2)^3+2/((1-p(t))/2)^3]/24,\\
 C_1&=K_c^2(1+n/g)/(2\delta\nu)+K_*B_0^4 D_{I_b}M_4/g+B_0^2D_{I_h}M_2/8,\\
 C_0&=C_1+|V(\mu)|+|J(\mu)|,\qquad
 \gamma=2\delta T+B_0 D_{I_h}(1+\alpha)/\sqrt g .
\end{aligned}
$$
Here $\mu$ collects the expectations of the statistics under $Q$. Jensen gives $\sum|x_{b,i}|^j/g\le M_j(1+\sum b_i^4/g)$ for $j=2,4$. For $i$ in group $k$ put
$$
 r_i(v)=C_1v^4/g+\frac{\sqrt g}{n_k}\sum_{j=2}^3
 \partial_{kj}C(\mu)(v^j-E_Q x_i^j).
$$
Writing $q=\prod q_i$ for the density of $Q$, $J_S=\det S$ and $f_0=(\sqrt g\,C+V+J)(\mu)$, the resulting pointwise bound is
$$
 J_S q(x(y))e^{F(x(y))}
 \le J_S e^{f_0+C_0}\prod_i q_i(y_i)
 \exp\{r_i(b_i)+(y_i-b_i)^2/2+\gamma|y_i-b_i|\}.
$$
Require $\|\eta\|_\infty\le T/4$, $B_0(1+2\alpha)T/\sqrt g\le1/2$ and $\gamma\le3T/8$.

### 1.2 Mass, all orders and cost

The constant in (9) is bounded *relative to* $e^{f_0}$. Dropping $f_0$ when comparing masses would be unsafe. For the first construction the residual after linearizing the base loses every group fourth moment. The shift $x_i=y_i+\alpha(\bar y_k-\bar\eta_k)$ preserves this cancellation. In deviations $\Delta$ of the remaining statistics the residual has zero constant, linear coefficient sum $a_1=O(1)$ from holes only and higher coefficient sum $a_2=O(\sqrt g)$, improved to $O(1)$ at zero logits. On $\|\Delta\|\le1$ it is bounded above by $a_1\|\Delta\|+a_2\|\Delta\|^2$. Outside, the fractional deficit is at most one. These give (10) with $K_2=1+a_1/(2\sqrt g\,\varepsilon)+a_2/(g\varepsilon)$ multiplying $\varepsilon(1+g\|\Delta\|^2)$, where $\varepsilon=g^{-1/2}$ or $g^{-1}$ in the improved case. Using (9) on that deficit, and one forced exponential tail whenever outside, indeed dominates everywhere. The denominator must be the sum over labels in a common coordinate system.

Here are the moment estimates for both arguments. Assume $\max|\eta_i|=O(\sqrt{\log g})$, $\sum |\eta_i|^6=O(g)$. Each scalar log tilt has a centered cubic of coefficient size $O(g^{-1/2})$ or lower powers at that scale, plus terms at scales $O(g^{-1})$ through degree four and possibly $O(g^{-3/2})$ through six. For each tilt family the sum of means and sum of second moments are bounded, by the sixth moment for the leading terms and the maximum for higher powers. Higher fixed powers summed from order three on are $o(1)$ by the maximum bound. For either positive polynomial approximation $P$ of the exponential, the product of scalar masses is $e^{O(1)}$, and the scalar normalized density ratios have summed squared $L^2(Q_i)$ distances from one of order $O(1)$. This follows by expanding $P$ and then $\log E P$ at one for its positive argument.

Split the holes into at most $2d-1$ matchings for $d>0$, then by rectangle. Each individual empirical statistic is a sum of independent singletons or disjoint pairs under either base product. For degree at most three in the source's reduced list, its squared deviation from $\mu$ has mean $O(g^{-1})$. For the bias use Cauchy–Schwarz across blocks with the summed squared distances of the block density ratios and the summed variances of the scaled summands. For higher fixed powers or higher empirical degrees one gets the corresponding $L^p$ bound $g^{-1/2}(\log g)^{O_p(1)}$ by expanding centered even moments and counting only repeated indices. The second-moment estimate without logarithms matters for the first envelope. Thus its additional mass is $O(e^{f_0}g^{-1/2})$, improved to $O(e^{f_0}/g)$ at zero logits without holes. Tail mass is $e^{f_0}O(g e^{-cT^2})$. Under the main product the expected positive part of the log excess is bounded using $\log P(h)\le h+C h^4$, the residual absolute moment and Taylor error, of the same order after removing $e^{f_0}$. Jensen gives the asserted acceptance. The degree-five squeeze has expected width $O(1/g)$ after mixture weighting, since the correction label contributes at most $O(g^{-1/2})$ times logarithmic factors to the mean empirical sixth moment.

For order $r$, put $k=r+2$, $D_*=2r+6$. The odd Taylor polynomial through $2k-1$ plus $3t^{2k}/(2k)!$ dominates $e^t$ for $t\le1$, is positive everywhere and has log at most $t+C_k|t|^{2k}$. Expand the observed $B$ through $D_*-1$ and add $L_{D_*}\sum_{\rm base}u^{D_*}/D_*!$ to obtain $\widehat F$. The interval width $w_*$ is twice the added term. Here $L_j$ can be taken as $2^{j-1}(j-1)!$ by §2.1 below. With $a_i$ the centered first derivative tilt of the cubic alone and $R_*=\widehat F-f_0-\sum_i a_i$, the following bounds hold under either base product, in its corresponding coordinates,
$$
 \|R_*\|_p\le g^{-1/2}(\log g)^{O_{p,r}(1)},\qquad
 \|w_*\|_p\le g^{-r-1}(\log g)^{O_{p,r}(1)} .
$$
For clarity, $a_i(v)$ is the sum in $r_i$ extended down to $j=1$ with the $C_1$ term dropped. Require $a_i\le1$ on $[-2T,2T]$ and $r_i\le1$ on $[-T,T]$ by summing absolute coefficients times the radius powers. All these finite tests hold eventually by the stated moment bounds and $T=g^{1/16}$. Denote the order-$k$ exponential majorant above by $P_k$. Form
$$
\begin{aligned}
 G_i(v)&=q_i(v)(1+r_i(v)+r_i(v)^2/2+r_i(v)^3/6+r_i(v)^4),\\
 M(x)&=e^{f_0}P_k(R_*)\prod_i q_i(x_i)P_k(a_i(x_i)),\\
 N(y)&=J_S e^{f_0+C_0}R_*(x(y))^{2k}\prod_iG_i(y_i),\\
 L(y)&=J_S e^{f_0+C_0}\sum_i T_i(y_i)\prod_{j\ne i}(G_j(y_j)+T_j(y_j)).
\end{aligned}
$$
Each $G_i$ is univariate, and $R_*$ is a fixed-degree aggregate polynomial because $x(y)$ adds only group-mean shifts and the hole list has bounded degree. Here $T_i$ is zero on $[-T,T]$ and equals the corresponding factor in the preceding pointwise bound outside. Its two pieces integrate as exponentials. The quartic in $G_i$ is positive and dominates the exponential at arguments at most one by Taylor's theorem. Mix $M,N,L$ in proportion to their integrals in their own coordinates. For $L$ choose the forced index with weights $\int T_i/\int(G_i+T_i)$ then draw the other scalar mixtures. Convert $y$ labels to $x$ and accept against $q e^F$ with denominator $M+(N+L)/J_S$ at corresponding arguments. Compare log densities first with $F\in[\widehat F-w_*,\widehat F]$ and evaluate all cells if undecided. The two base products used in the norm estimates are normalized $\prod q_i P_k(a_i)$ and normalized $\prod G_i$.

To see the displayed estimates, the remaining cubic has two deviations times $\sqrt g$, the quartic and hole quadratic have lost their constants, and higher base and hole powers cost $g^{2-j/2}$ and $g^{1-j/2}$ respectively up to logarithms. Group shifts preserve these estimates by expansion. The main mass is $e^{f_0+O_r(1)}$, with residual weight $P_k(R_*)$ bounded in fixed norms and bounded away from zero. On the central box the main term suffices for $R_*\le1$ and the majorant (9) times $R_*^{2k}$ suffices otherwise. Its integral relative to $e^{f_0}$ is $O(g^{-k}(\log g)^{O_r(1)})$. Under the normalized main term the mean log excess is at most
$$
 E\big[w_*+C_k|R_*|^{2k}+C_k\sum_i |a_i|^{2k}\big]
 \ \le\ (g^{-r-1}+g^{-k}+g^{1-k})(\log g)^{O_r(1)}=O_r(g^{-r}).
$$
Cauchy–Schwarz absorbs the residual weight. Jensen now bounds rejection. Independently, the density of $\log U$ for a fresh uniform is bounded by one, so ambiguity has probability at most the expected width on the main term plus the other labels' probabilities. Both outer rejection and full-check probability are $O_r(g^{-r})$. No uniformity in $r$ follows.

For completeness, write the aggregate vector as sums of single-coordinate and deleted-pair polynomials. Conditional on fixed past coordinates under the **base product**, the formal log of the joint moment series through the required degree is a sum of connected cumulants. Independence splits the log for disjoint supports. At degree $j$, retain ordered tuples with repetitions. Each connected tuple lies within graph distance $j$ of its first term. There are $O_j(g)$ such tuples and $O_j(1)$ affected by fixing any one coordinate. Keep the original overlap graph even when supports shrink. Update those terms symbolically in the next coordinate, exponentiate the finite series, and integrate the aggregate weight by coefficient extraction. This gives a nonnegative univariate polynomial times the scalar Gaussian-polynomial factor. Integrating signed coefficients against Gaussian moments is exact. Sampling via the absolute monomials costs bounded mean work uniformly in the coefficients by norm equivalence in the fixed polynomial space. The proposal proportional to $|x|^a\phi(x)$ is a fair signed norm of $a+1$ standard normals. Skip zero masses. This verifies the linear update claim, with no moment generating function assumption. Repeated full integrations, or treating overlapping holes as independent, would invalidate it.

Construction, evaluation, and expected scalar work are $O_r(g)$, apart from the $O(g^2)$ final comparison when ambiguous. This is $O_r(g)$ in expectation. The work per accepted vector is the mean attempt cost divided by its success probability by renewal, without assuming independence within an attempt. For the preliminary anchor and margin tests see §4 below. These conclusions concern ideal reals and fixed group counts. They do not validate a data-independent bound for the original prior fallback.

## 2. A scalar update that is exact and almost a common quantile

Negate the column effects. The logit on a row-column edge is now $x_i-x_j$. Use the observed graph only. In this section and §3 let $n$ count the vertices, $N=n+2\ge4$. For a row use its successes as $k$, for a column use its failures. The labels at a fixed vertex affect its conditional only through this count. At a vertex of degree $d$ with neighbors $b=(b_j)$ the scalar log density up to a constant is
$$
 \ell_b(z)=-z^2/2+kz-\sum_{j=1}^d A(z-b_j),\qquad 0\le k\le d\le n .
 \tag{1}
$$
This sign flip will also make the unidentifiable shift a common translation. Let $F_b,f_b,Q_b$ denote its normalized CDF, density and quantile function. Write $h=N^{-9}$ and $\xi=N^{-8}$.

**Scalar lemma.** There is an exact update for (1) with two distinguished independent uniforms $U,V$. For each input, on the *same* event
$$
 \xi\le U\le1-\xi,\qquad V\le1-\xi,                                      \tag{2}
$$
its output is within $h$ of $Q_b(U)$ almost surely. Remaining randomness may be private. It costs $\widetilde O(1+d)$ in expectation. On the compact design a whole side of conditionally independent updates, sharing seeds only across copies of the chain, costs $\widetilde O(n)$ in expectation. No exact inverse CDF is a primitive.

### 2.1 A computable sandwich

We have $1\le-\ell''\le1+d/4\le N$, and the mode is in $[-n,n]$. Bisect the score to find $a$ with $|\ell'(a)|\le1/8$ in $O(\log N)$ evaluations. Put $f=\exp(\ell-\ell(a))$, $H=100\log N$, $\epsilon=N^{-200}$. Its integral is at least $1/N$ by integrating over $|z-a|\le1/N$. On either side of $a$ choose an endpoint with
$$
 -H-1\le\log f\le-H .
$$
Bisect between $a$ and $a\pm2H$ and retain the outside endpoint. Strong concavity puts the outer bracket below the level, and the score is bounded in absolute value there by $2H N+1$ throughout the search. This takes $O(\log N)$ evaluations. At each endpoint the outward log slope is at most $-1$ since the drop from the maximum is at least $H$ and strong concavity bounds that drop by the squared slope divided by two. The two exterior exponential tangents have total mass at most $2N^{-100}$. On the retained interval $\log f\in[-H-1,1]$.

Partition into panels of length at most $1/8$. On each, compute a polynomial $P$ with $|P-f|\le\epsilon$ by the following real operations. Interpolate $\log f$ at $j$ equally spaced distinct nodes using degree $j-1$, $j\ge3$. Differentiating $A^{(m)}$ as a polynomial of $p$ multiplies the absolute coefficient sum by at most $2m$ at the next step. Hence $|A^{(j)}|\le2^{j-1}(j-1)!$ and the real interpolation remainder is at most $n4^{-j}$. Choose $j$ so this is at most $\epsilon/100$. Compose with the exponential series through degree $s-1$ with $e^2(H+2)^s/s!\le\epsilon/2$. Such $s=O(\log N)$ exists by $s!\ge(s/e)^s$. This proves the claimed error, including exponentiating the interpolation error. All degrees and the number of panels are polylogarithmic. These estimates are insensitive to the size of the neighbor values.

On the panels use the lower density $l=P-\epsilon$ and upper density $u=P+\epsilon$. Outside use $l=0$ and the two exponential tangents for $u$. On the panels $l\ge f/2>0$. With $L=\int l$, $D=\int u$,
$$
 1-L/D\le N(8H\epsilon+2N^{-100})\le N^{-90}.                         \tag{3}
$$
All integrals are elementary. Sample the proposal $u/D$ as $l/L$ with probability $L/D$ using $V$, otherwise from $(u-l)/(D-L)$, a mixture of uniform pieces and exponential tails. Always accept the lower label. On the other label accept with probability $(f-l)/(u-l)$, repeating the whole scalar trial with fresh seeds on rejection. The accepted density is proportional to $f$. Using $f/u$ on just the other label would be incorrect.

On the first lower label, use $U$ to locate its quantile **panel and subinterval** by polynomial antiderivatives, bisecting the panel to length at most $h/2$. Then use fresh randomness to draw exactly from $l$ conditional on this subinterval. This preserves $l/L$ because the interval probabilities are its exact masses. Uniform rejection within the interval costs bounded mean trials since $l/f\in[1/2,1]$ and $|\ell'|\le2HN+1$ there. For example use the value of $f$ at the left endpoint times $\exp((2HN+1)h/2)$ as an upper height. The output is within $h/2$ of the lower-law quantile.

The CDF of $l/L$ differs from $F_b$ by at most $1-L/\int f\le N^{-90}$. On either side of the mode the corresponding outer tail is at most the density at its inner endpoint times $\int_0^\infty e^{-s^2/2}ds<2$. Thus $f_b(Q_b(v))\ge\min(v,1-v)/2$. On (2) the quantile perturbation is at most $4N^{-90}/\xi<h/2$. The lower branch is forced by (3), proving the simultaneous guarantee. This argument uses a common high-probability event independent of the input. Small error in total variation of a stand-alone scalar approximation would not give that guarantee.

### 2.2 Accounting for the dense edges

For a compact mask, a whole batch of one log or score query per vertex on the updating side costs $\widetilde O(n)$. For each opposite group form
$$
 P_b(t)=\prod_{j\ {\rm in\ group}}(1+e^{-b_j}t).
$$
The sum of $A(z-b_j)$ over it is $\log P_b(e^z)$ and the sum of $p(z-b_j)$ is $e^z P_b'(e^z)/P_b(e^z)$. Add incident group contributions and subtract the holes directly. The same operation evaluates the complete log likelihood from margins and a vector. All query points can depend on previous rounds.

For the arithmetic count, multiply factors by a balanced tree and evaluate at all points by a remainder tree, including repeated points. A polynomial is reduced modulo the product of linear factors at the descendant points, ending with constant remainders. Degree-$m$ products cost $O(m\log(2+m))$ by radix-two convolution with real pairs representing complex numbers. Roots of unity of power-of-two order can be constructed by half angles. Reversal and doubling $b\mapsto b(2-ab)$ for the reciprocal of a reversed monic divisor give division to any required degree with at most logarithmic overhead. One can recompute subtree products in depth-first order to use linear working space at another logarithmic factor. These are classical operations, see also [Giorgi, Grenet and Roche](https://arxiv.org/abs/2002.10304). No fast numerical stability conclusion follows.

All panel construction, antiderivative queries and the first rejection tests have polylogarithmic depth in rounds of such batches. For linear space, split the $n$ sites into batches of size at most $n$ divided by an upper bound on the polylogarithmic storage per site, with a minimum batch size of one. Repeating group work a polylogarithmic number of times suffices. For scalar rejection loops one may run in synchronized rounds, with a geometric tail uniformly per coordinate, so the expected maximum number of rounds is $O(\log N)$ by a union bound. Equivalently, on the very rare upper-minus-lower label finish that scalar directly in $\widetilde O(n)$ conditional expected cost. This proves the scalar lemma's batch bound and $O(n)$ working space. On an arbitrary graph use direct neighbor sums for $\widetilde O(n+|E|)$ per sweep.

## 3. Perfect sampling for all outcomes

### 3.1 Contraction without a compactness assumption

The score is increasing in every neighbor. Increasing the neighbors gives a nondecreasing likelihood ratio in $z$, hence stochastic order by a single crossing. If the neighbors rise by at most $a\ge0$, compare the shifted new score at $z+\rho a$ to the old one at $z$, where $\rho=n/(n+4)$. Their difference is at most
$$
 -\rho a+(d/4)(1-\rho)a\le0 .
$$
The same comparison at shift $d$ works for completely arbitrary neighbors since the sum of probabilities varies by at most $d$. Consequently
$$
 |Q_b(u)-Q_{b'}(u)|\le\min\{d,\rho\|b-b'\|_\infty\}.                     \tag{4}
$$
This also holds for modes by comparison of score zeros. An isolated vertex draws from its prior.

Couple a chain from an arbitrary input to a reference starting at zero by (2), updating all rows and then all columns. Pair the uniforms per vertex, independently across vertices and updates. After one sweep their distance in sup norm on the common event is at most $n+2h$. After another $t=\lceil N\log(8N^6)\rceil$ sweeps it is at most
$$
 (n+2h)e^{-t/N}+2Nh \le r_0=N^{-4}.
$$
Indeed the error recursion for each new half is $D_{\rm new}\le\rho D_{\rm opposite}+2h$, with $1/(1-\rho)\le N$. Both halves have at least $t$ further updates. Exact arithmetic ceilings here and below can be obtained by doubling and binary search.

### 3.2 A certified common output and why it must be used carefully

For a final row update with the two sets of neighbors within $r_0$, take an exact proposal $z$ from the reference conditional (1). For the actual conditional accept on the first trial with probability
$$
 \exp\{\ell_b(z)-\ell_{b_{\rm ref}}(z)-d r_0\}.
$$
The log difference has absolute value at most $d r_0$ by $|A'|\le1$. The accepted subdensity is proportional to the desired conditional and the probability is at least $e^{-2nr_0}$. On rejection simply draw a fresh exact actual conditional. If the distance test fails, use the actual conditional directly. Do the same for columns using the updated rows. In the successful case all rows already agree. The reference always keeps its own proposals. This correction, including first-trial decisions, batches by §2.2.

Flag the block successful only if (2) held at every contraction update and all final first uniforms are at most $e^{-2nr_0}$. The flag depends on shared randomness alone. For each fixed starting state the output on that event coincides almost surely with the reference output. We need no intersection of uncountably many probability-one statements. The probability of failure is bounded by
$$
 3\xi n(t+1)+2n^2r_0<1/2
$$
using $t+1\le8N^2$ for $N\ge4$. All conditional updates still give exact Gibbs kernels on averaging over the randomness.

Here is the read-once argument, following [Wilson](https://arxiv.org/abs/math/9910050) and [Beskos and Roberts, §2](https://discovery.ucl.ac.uk/10050410/1/Beskos_BeskosRoberts05.pdf). The block kernel $K$ preserves the posterior $\pi$. Its successful part is $p\nu$ independent of the input, with $p\ge1/2$. Write its failure part $(1-p)R$. Iterating $\pi=p\nu+(1-p)\pi R$ yields
$$
 \pi=\sum_{j\ge0}p(1-p)^j\nu R^j .                                     \tag{5}
$$
Start anywhere, run independent blocks through the first flag, continue from its output and return the state **just before the second flagged block**. Equation (5) proves exactness. Returning the first flagged output alone could give the wrong law. Restart the entire procedure independently for each requested vector. Each block has a uniform conditional bound on its mean cost, so summing over the probabilities of reaching each call costs at most four times that bound. This avoids conditioning a runtime estimate on success.

There are $O(n\log N)$ sweeps per block. The all-data expected work is $\widetilde O(n^2)$ for compact designs, $\widetilde O(n(n+|E|))$ for general masks. The only required state storage beyond the input is linear. Negate the column outputs again to return to the requested coordinates. Large signal, all successes, disconnectedness and single-row separation cause no exception.

## 4. Repairing the unconditional cost of the audited sampler

Use a predetermined fixed upper bound on the number of fitted groups in the clustered theorem, large enough for the asserted family. For the fair case use one group per exposure stratum and the deliberate zero anchor. In the clustered case assume each known stratum has finitely many levels separated by a fixed positive gap within it, each subgroup has size $\asymp g$, and true effects are within $C/\sqrt g$ of the bounded levels. Counting sort the margins within strata and split at gaps above $g^{3/4}$. Stop clustering and use §3 if the bound is exceeded. The following checks of §8 of the source also quantify the exceptional sets.

* Within one level expected counts differ by $O(\sqrt g+d)$, where $d$ here is the deletion degree bound. Between levels monotonicity on the true compact logit interval gives a gap $\Omega(g)$. All individual errors are at most $C_A\sqrt{g\log g}$ except with probability $O_A(g^{-A})$ for each fixed $A>0$, by the bounded Bernoulli exponential moment bound and a union bound. Hence the groups are recovered on that event for large $g$.
* For group vector $a$ minimize the auxiliary negative log likelihood with holes counted as zeros, scaled by $g^{-2}$. Its linear term is $-g^{-2}\sum Y_k^+a_k$ and its nonlinear term is $g^{-2}\sum_{k\sim l}n_kn_l A(a_k+a_l)$. The score is in the span of the incident $e_k+e_l$. Project the true group levels onto that span, preserving all logits. At that point the score is $O(g^{-1/2})$ except with probability $O(e^{-c g})$ by bounding each true rectangle noise total by $g^{3/2}$. The deterministic contributions are $O(g^{-1/2})$ from the local shifts and $O(1/g)$ from holes. On the ball around the projection of radius its norm plus one, the restricted Hessian is bounded below by a positive constant, and globally bounded above by $L=1+\sum n_kn_l/(2g^2)$ with the sum over edges of the group graph. Integrating the Hessian on the segment from the projection gives contraction by $1-\kappa/L$ plus score error divided by $L$. Starting at zero, induction keeps the $g$ fixed gradient steps in that ball for large $g$. Their final error is $O(g^{-1/2})$.
* Dividing true individual count noise by $\sqrt g$ gives uniformly subgaussian variables independent within each side. The centered sum of their sixth powers has $2j$-th moment $O_j(g^j)$, by the repeated-index argument. Thus a fixed empirical sixth-moment bound fails with probability $O_j(g^{-j})$. The fitted score's individual biases are $O(\sqrt g)$. Within-group contrast whitening divides by order $\sqrt g$. Each rectangle contributes at most $O(g^{3/2})\|D_m^\top v_{kl}\|=O(\sqrt g)$ to the orthonormal mean coordinates, and $\|D^\top c\|\le\|c\|=O(\sqrt g)$. Dividing those coordinates by group square roots gives bounded entries. This establishes both hypotheses on $\eta$ with exceptional probability $O_A(g^{-A})$. One works with the fixed true groups and intersects events after the calculation. Conditioning on a successful fit before using independence could fail.

**Switching rule.** Use §3 on failed preliminary or finite tests. Otherwise run exactly one complete outer attempt at the selected fixed order. Return the target value on acceptance. On rejection use an independent fresh §3 draw. Given the observations the accepted sublaw is a constant multiple of the posterior, so the mixture is exact. Stopping a proposal at a scalar trial budget or switching merely because the squeeze was ambiguous does not have this justification.

On the good event the attempt has expected cost $O_r(g)$, including its rare full comparison. With bounded group count even on bad data the cost of constructing and trying it once is at most $O_r(g^2)$ in expectation. The scalar norm bound is uniform in coefficients, conditional integrals have fixed order and a full comparison always suffices. The valid preliminary checks require only linear work after the margins. Choose, for example, order $s=\max(2,r)$ and exceptional exponent $A>s+2$. Then a particular output calls §3 with probability $O_r(g^{-s})$, paying at most $\widetilde O(g^2)$ conditional mean when called. This proves $O_r(g^2+mg)$ in joint expectation, even when the same margins serve all outputs. The order slack absorbs logarithms. This result leaves the source's lower bound for its specific prior-rejection fallback intact.

## 5. Removing signal levels by localizing every initial state

Now suppose the mask is compact. Treat each connected component of the **group** graph separately, writing $n$ for its vertex count and $N=n+2$. In each component let $K$ be its number of groups, $\nu$ its minimum group proportion and $d_0$ the maximum deleted degree. All of these are read from the mask. Require $2d_0\le \nu n/2$. If this or any deterministic test below fails use §3. Constants may depend on the mask bounds. The construction will pass eventually on bounded fitted centers. The tests can be extremely conservative.

Write $\mathcal V(x)$ for the full negative log posterior after the sign flip,
$$
 \mathcal V(x)=\tfrac12\sum_i x_i^2+
 \sum_{ij\in E}\{A(x_i-x_j)-y_{ij}(x_i-x_j)\}
$$
where edges are oriented from rows to columns. Mean $\bar x\sim N(0,1/n)$ is independent of the centered part. Resetting it by an independent such draw preserves the law. This step will remove a slow common translation. We initially require a centered vector $c$ with
$$
 B=\|c\|_\infty,\qquad \|\nabla\mathcal V(c)\|_\infty\le1 .                \tag{6}
$$
The algorithm computes $B$ and uses that value throughout. Section 7 proves that such a bounded $c$ can be obtained economically.

### 5.1 A graph inequality

Put $L_0=2K$. For every ordered vertex pair choose a walk in the group graph of length $2\le l\le L_0$ between their types. Extend by backtracking if necessary. There are at least $(\nu n/2)^{l-1}$ observed vertex walks over that type walk with those endpoints. Each successive internal vertex avoids at most $d_0$ forbidden neighbors, and the last avoids at most $2d_0$. Repetitions are permitted. This also proves connectivity of the observed component.

For either $\psi(t)=t^2$ or the convex Huber function equal to $t^2$ on $|t|\le1$ and $2|t|-1$ elsewhere, Jensen along the walk bounds $\psi(z_i-z_j)$ by $l$ times the sum over its edges, since $\psi(lt)\le l^2\psi(t)$. Average over walks. Summing over ordered endpoints, an unoriented edge in a fixed position occupies at most $2n^{l-1}$ sequences, counting all endpoints. For centered $z$, another Jensen gives
$$
 \sum_{ij\in E}\psi(z_i-z_j)\ge \frac n{C_G}\sum_i\psi(z_i),
 \qquad C_G=2\sum_{l=2}^{L_0} l^2(2/\nu)^{l-1}.                          \tag{7}
$$
The bound is deliberately loose. It uses no numerical eigenvalue estimate.

### 5.2 One independence Metropolis step

Put $\lambda=w(2B+1)/(2C_G)>0$. Taylor's integral formula out to distance one and the tangent beyond it give
$B_t(u)\ge w(2B+1)\psi(u)/2$ for $|t|\le2B$, with Huber $\psi$. Thus (6) and (7) imply
$$
 \mathcal V(c+z)-\mathcal V(c)\ge\lambda n\sum_i\psi(z_i)-\sum_i |z_i|
 \quad(\bar z=0).
$$

For a proposal on the centered subspace choose a uniform pin $j$, set $u_j=0$, draw the other $u_i$ independently with density $(\sqrt n/2)e^{-\sqrt n|u_i|}$ and propose $c+z$ with $z=u-\bar u{\bf1}$. The density up to a common constant is
$$
 q_*(z)=\frac1n\sum_{j=1}^n\exp\left(-\sqrt n\sum_i|z_i-z_j|\right),
 \qquad e^{-2\sqrt n\sum_i|z_i|}\le q_*(z)\le1 .                         \tag{8}
$$
The inverse for pin $j$ is $u_i=z_i-z_j$ and the volume factors agree by permutation. Jensen proves the lower bound. Sorting and two prefix sums evaluate every distance sum in $O(n\log n)$ work. A single fixed pin would lose this lower bound if the pin were the only outlier.

Let $W(z)=\exp(\mathcal V(c)-\mathcal V(c+z))/q_*(z)$. Use the actual independence Metropolis probability $\min(1,W(z_{\rm prop})/W(z_{\rm old}))$ on centered states. For $\lambda n/2\ge3\sqrt n$,
$$
 \log W(z)\le -(\lambda n/2)\sum_i\psi(z_i)+9n/(2\lambda).
$$
Indeed maximize $3\sqrt n |t|-(\lambda n/2)t^2$ inside the unit interval and use $\psi(t)\ge|t|$ outside. On $\|u\|^2\le16$, $\|z\|\le4$ and $\log W(z)\ge-20n$ by the global Hessian bound $\nabla^2\mathcal V\preceq NI$ and (6), since $4\sqrt n+8N\le20n$ for $n\ge2$. The good proposal event has probability at least $7/8$ by $E\|u\|^2=2(n-1)/n$.

Choose $R=5+(21+9/(2\lambda))/\lambda$. For $\|z\|_\infty>R$ the upper bound is below $-20n$. Therefore on the good proposal event **every** initial centered state ends within distance $R$ of $c$ in sup norm. Points already inside may accept or reject. The proposal need not be a good approximation in the bulk. It only has to dominate sufficiently far out. Reset the mean by a shared independent Gaussian. The same initialization is applied to a reference starting at $c$.

## 6. Contract the differences that matter for likelihood

Use $L_0$ alternating half-sweeps, rows first, and then reset the mean with a common independent draw. Call this one round. The method repeats a deterministic number of rounds before the final common update of §3.2. We need a bound for all input pairs on the same event, with a success probability independent of the actual input. Here are explicit tests and constants.

### 6.1 Conditional quantile derivatives

Let $a_0=N^{-1/4}$, $H=B+2R+6$, $\kappa=(\nu/2)w(2H)$. On $[-H,H]$, when all neighbors belong to that interval, $-\ell''\ge n\kappa$ by the degree bound. Require
$$
 n\kappa a_0\ge4,\qquad
 N\exp(2a_0-n\kappa a_0^2/2)<\xi,\qquad
 2N e^{-n\kappa/2}\le1,\qquad
 \frac{8N^2(2H+3)e^{-n\kappa/2}}{\xi}\le\frac1n.                        \tag{9}
$$
For baseline neighbors $c_j+\mu$ with $|\mu|\le1$, the score at $c_i+\mu$ is bounded by two by (6). The conditional mode and every quantile with $\xi\le U\le1-\xi$ are within $a_0$ of $c_i+\mu$. Indeed at either endpoint the log drop is at least $n\kappa a_0^2/2-2a_0$, the outward slope is at most $-1$, and the normalizer relative to the baseline height is at least $1/N$ by integration within $1/N$ of the mode.

Now allow $|b_j-c_j|\le2R+3$. By (4) at $\mu=0$ the conditional mode is at least one unit inside $[-H,H]$. For $s$ outside the interval the normalized density is at most
$$
 N e^{-n\kappa/2} e^{-(|s|-H)} .
$$
Use the curvature on the first unit from the mode and the outward tangent thereafter. In particular $E|X|\le H+1$ for this scalar law by (9).

The following identity is useful for checking the dependence on all neighbors. Put $q=Q_b(U)$, $f=f_b$. Differentiating the normalized CDF gives
$$
 \frac{\partial q}{\partial b_j}
 =\frac{1}{f(q)}\int_{x<q<y} f(x)f(y)\int_x^y w(t-b_j)\,dt\,dx\,dy .     \tag{10}
$$
The derivative of the unnormalized log density with respect to $b_j$ is the bounded function $p(x-b_j)$. Centering it and splitting at $q$ proves (10). Replacing $w(t-b_j)$ by $1+\sum_j w(t-b_j)$ gives exactly one, since its integral is $\ell'(x)-\ell'(y)$ and integration of $f'$ on each side gives $f(q)$. The deficit from row sum one is exactly the same expression with integrand one. More explicitly, the integrated score term equals $f(q)(1-F_b(q))+F_b(q)f(q)$, since $f$ vanishes at both infinities.

In the identity for one, the part with either endpoint outside $[-H,H]$ is at most $1/n$. To see this, bound the inner integral by $N|y-x|$, use $f(q)\ge\xi/2$ and
$$
 E[|Y-X|1_{\{|X|>H\ {\rm or}\ |Y|>H\}}]
 \le 2\int_{|s|>H} (|s|+E|X|)f(s)\,ds
 \le 4N(2H+3)e^{-n\kappa/2}
$$
for independent $X,Y$. On the remaining pairs compare integrands pointwise. Since $1+n/4\le n$, all neighbors have influence at least $a/n$ and the deficit is at most $D/n$, where
$$
 a=w(2H)/2,\qquad D=1+1/\kappa .                                        \tag{11}
$$
Indeed the good part of the identity for one is at least $1-1/n$, and the local curvature is at least $n\kappa$. Integration along a segment of neighbor vectors gives these same bounds for the coefficients expressing the difference of two quantiles. The compactness condition needs to hold along the whole segment. The box is convex.

### 6.2 Rounds, overlap and a computable success flag

Define
$$
 \omega=\nu\, a^{L_0}(\nu/2)^{L_0-1},\qquad
 J=\left\lceil (2/\omega)\log(8RN^4)\right\rceil .
$$
Use the following deterministic admission tests in addition to those above. A failed test selects §3 for the component before running the accelerated sampler.
$$
\begin{aligned}
 &2L_0D/n\le\omega/2,\qquad 8L_0h/\omega\le r_0/2,\qquad
 J\le\lceil(\log N)^2\rceil,\\
 &2JL_0(a_0+h)\le1,\qquad
 2(J+1)e^{-n/2}+3\xi nJL_0+2n^2r_0\le 3/8 .                            \tag{12}
\end{aligned}
$$
For the cap check compare the real expression for $J$ before taking a potentially very large ceiling. For fixed bounds on $B,K,1/\nu,d_0$ all tests eventually hold. In particular $R,H,1/\kappa,1/\omega$ are then bounded independently of $n$.

Require for a flag the good proposal of §5.2, all $J+1$ Gaussian means of magnitude at most one, event (2) at every contraction update, and the final first uniforms of §3.2. The exceptional probability is at most $1/8$ plus the last sum in (12), using the Gaussian exponential bound. We verify the certificate on these events.

* **Staying in the box.** Immediately after a mean reset to $\mu$, deviations from $c+\mu{\bf1}$ have mean zero. Initially their span (maximum minus minimum) is at most $2R$. During the round compare to the fixed baseline $c+\mu{\bf1}$. A deviation interval containing zero expands at each end by at most $a_0+h$ per half-sweep by monotonicity, (4), the baseline bound and (2). Keep a bounding interval even when the actual deviations no longer straddle zero. Recentering preserves span and restores zero mean. By (12) throughout the run all coordinates differ from $c$ by at most $2R+2$. This supplies the box required for (10) on both chains.
* **Forgetting the centered input.** At the start of a round let $z$ be the difference of actual and reference states and $S$ its span. They have the same mean, so $\|z\|_\infty\le S$. For each half-sweep the true quantile difference is a substochastic matrix on the opposite side by (10)–(11), with output errors of at most $2h$ from the coupler. Complete each row to a stochastic row by adding the deficit to any neighbor. Compare the resulting ideal stochastic products, starting at $z$, with the actual differences. The ideal sup norm never exceeds $S$. At each half-sweep the sup error increases by at most $DS/n+2h$ since the original matrices are substochastic. This comparison does not freeze the matrices at the initial state.
* **Overlap of every pair of rows of the product.** At the end, row outputs use $L_0-1$ factors and column outputs use $L_0$, all acting on the initial columns. For every final vertex and every initial column a group walk of exactly the required parity and length exists by connectivity and backtracking. The path count in §5.1 and the entry floor $a/n$ give at least $a^{L_0}(\nu/2)^{L_0-1}/n$ in that column of every product row. There are at least $\nu n$ initial columns. Removing this common mass leaves span at most $(1-\omega)S$ in the ideal outputs.

After the shared mean reset, the new span is therefore at most
$$
 (1-\omega+2L_0D/n)S+4L_0h\ \le\ (1-\omega/2)S+4L_0h .
$$
Starting with $S\le4R$, after $J$ rounds the span and hence the sup norm are at most $4R e^{-J\omega/2}+8L_0h/\omega\le r_0$. Apply §3.2. On the flag the result agrees with the reference for each starting state. On its complement all actual kernels still have to be implemented, including the Metropolis decision and the final Gibbs update. It is the **unconditional** block that preserves $\pi$. The input-independent success subkernel and (5) now prove exact independent simulation. In particular simply simulating a favorable box trajectory and discarding the other blocks would invalidate the proof.

## 7. Finding the center without signal labels

For each component start gradient descent at zero on $\mathcal V$ with step $1/N$ for $\lceil(\log N)^2\rceil$ steps. The sum of the gradient coordinates equals the sum of the state coordinates, so all iterates are centered. Compute (6) and the other tests. This uses $\widetilde O(n)$ work by §2.2. A raw observation pass is charged separately. Once admitted, the initialization including evaluating the Metropolis ratio, the $J$ rounds and the final common update cost $\widetilde O(n)$ in conditional expectation, including failed blocks by (5). The deterministic caps ensure a uniform $\widetilde O(n^2)$ bound even if the fitted signal grows and §3 is used.

Here is why admission is typical for unclustered effects. Center the sign-flipped truths separately in each component to get $b$ with $\|b\|_\infty\le B_0$ fixed. On an event of probability at least $1-O(n e^{-c\sqrt n})$, $\|\nabla\mathcal V(b)\|_\infty\le 2n^{3/4}$ by bounded independent sums and the bounded prior term. Consider the centered solution $x(s)$ of
$$
 \nabla\mathcal V(x(s))=(1-s)\nabla\mathcal V(b),\qquad 0\le s\le1 .
$$
It exists uniquely and continuously by strong convexity and coercivity after subtracting the specified linear functional. It starts at $b$ and ends at the mode. If $\|x(s)-b\|_\infty\le1$, the integrated Hessian is $I$ plus a graph Laplacian with weights between $w_0=w(2B_0+2)$ and $1/4$. On centered vectors it dominates $(nw_0/C_G)I$ by (7). For $z=x(s)-b$ this gives
$$
 \|z\|_2=O(n^{1/4}),\qquad
 (1+\nu n w_0/2)|z_i|
 \le 2n^{3/4}+\sqrt n\,\|z\|_2/4 .
$$
Thus $\|z\|_\infty=O(n^{-1/4})$, excluding a first exit for large $n$. The centered mode is bounded. An $L^2$ bound alone would not have proved this.

The Jacobian of one gradient step is entrywise nonnegative with row sums $1-1/N$, by the Laplacian structure. Distances from the mode in sup norm cannot increase, so the entire path from zero stays bounded. On that compact set (7) again gives a lower Hessian bound of order $n$ on centered vectors, and globally the upper bound is $N$. The integrated step therefore contracts Euclidean distance on the centered space by a fixed factor below one. The stated number of steps reduces an initial $O(\sqrt n)$ distance to $o(1/N)$, proving (6) and bounded $B$. The same event suffices for all deterministic tests for large $n$. Its complement times the uniform $\widetilde O(n^2)$ safeguard contributes $o(1)$ to expected work per output.

There are only a fixed number of components with $n\asymp g$. They sample independently. This proves the continuous-signal result stated at the start. In fact uniformly bounded true **edge logits** suffice here since the observed components have bounded diameter by §5.1, so centering gives bounded truths. A Gaussian generative prior with no fixed bound on the realized effects is outside this near-linear mean theorem. The worst-array result still applies.

## 8. Priority, limitations and the next proof

**Closest methodological precedent.** [Beskos and Roberts, §§2–6](https://discovery.ucl.ac.uk/10050410/1/Beskos_BeskosRoberts05.pdf) already combine a read-once construction, a bounding phase, Gibbs contraction, an initial independence step and a final one-shot coupling. Their treatment includes a version avoiding normal quantiles and a discussion of non-Gaussian extensions. [Wilson](https://arxiv.org/abs/math/9910050) supplies the read-once protocol. [Roberts and Rosenthal](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/GeneralState/OneShotCouplingRobRos2002.pdf) develop the one-shot coupling principle. [Møller and Nicholls, §3.2](https://www.maphysto.dk/publications/MPS-RR/1999/25.pdf) give perfect tempering for a modified logistic example. Priority for these ideas or for perfect logistic simulation in general would be untenable.

**Closest model comparisons.** After negating column effects the model is also the two-sided Rasch likelihood. [Marsman et al.](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0169787) treat Rasch ability sampling and exchange updates. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) develop scalable crossed logistic fitting. [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875) give scalable Bayesian updates with local centering for crossed models. [Polson, Scott and Windle](https://arxiv.org/abs/1205.0310) give the Pólya–Gamma representation. The ordinary cellwise implementation draws one latent variable per observed cell. A strong comparison would also use multipoint evaluation for unaugmented Gibbs or gradient-based updates with the same margins. Those methods can exploit the same arithmetic saving per sweep. The extra guarantee here is an independent whole-vector output with an explicit expected cost and no burn-in choice.

**Narrow claim worth pursuing.** I found no matching theorem in these primary accounts for the simultaneous worst-array perfect-sampling bound and near-linear mean after preprocessing under bounded continuous truths. The pieces to compare are the common-event scalar construction for a vector of arbitrary neighbor locations, efficient batched evaluation, a proposal mixing over translation pins, and a quantitative span contraction for the coupled nonlinear updates. In the audited method connected cumulants are standard, see [Féray](https://arxiv.org/abs/1605.03836). The potentially distinctive part there is maintaining the integrals through conditioning inside a globally valid rejection mixture. This targeted priority check cannot establish a first.

**Adverse controls and falsifiers.**

* At the fair-data fallback event in the [original audit, §1.4](../exact-review/README.md), a first row of successes forces the old scalar tail test to fail. For a prior predictive mass $m(y)$ on labeled arrays the mean attempt contribution under fair data is at least $2^{-g^2}|\mathcal B|^2=2^{g^2-2g}$ by Cauchy–Schwarz. This is already $2^{6560}$ at $g=82$. That row has probability only $2^{-g}$, yet its contribution alone destroys the mean bound.
* With deviations $(-1,\ldots,-1,15)$ of length 16, choosing the last pin alone gives distance sum 240 while twice the total absolute deviation is 60. The mixture in (8) matters. The first-flag return rule also fails on a two-state kernel with success probability $2/3$, common output zero and a flip on failure. Its stationary probability of zero is $3/4$.
* Any scalar input for which an implementation on (2) departs from its common quantile by more than $h$ with positive probability would invalidate the contraction argument. At the accelerated stage, a pair on the flag event passing all deterministic tests that escapes the proved box or violates the stated one-round span inequality would invalidate the accelerated certificate. Omitting the mean refresh leaves a near-unit translation direction. Dropping repeated cumulant indices breaks the polynomial integration lemma.
* The localization radius can be immense even for a complete balanced design. Through $w(2H)$ the resulting test may reject virtually every feasible problem size. The theorem does not show fast finite performance. Unit-cost arithmetic hides severe cancellation in the polynomial calculations. There is no certified floating-point implementation, bit-complexity bound, unknown-variance result, or guarantee for incorrectly inferred masks. Allowing an increasing number of exposure groups or growing holes also changes the arithmetic count.

**Strongest next proof.** Seek an independently checkable compact-region coupling bound that can be certified at a realistic dimension, by exploiting actual row influences and the fitted likelihood in place of the successive worst-case bounds in (7)–(12). A leading computational statistics submission needs a convincing account of these constants or a clearly theoretical positioning. I would keep the fallback and continuous-signal theorems together, and seek specialist publication for the rejection refinement alone.

## 9. Reproduction

Run `python3 -B -W error check.py` in this directory and compare stdout with [checks.txt](checks.txt). The [checker](check.py) uses only standard Python integers and rational arithmetic. It checks a nonzero-anchor Taylor series by a formal logarithm independent of the derivative recurrence, the dual cubic and mean-change signs, overlap-aware conditional cumulants under tilted Gaussian moments, and exact integration of a scalar split. It also checks a finite cross-cut identity underlying (10), polynomial products and scores against explicit cells, path overlap and graph inequalities with holes, pin distances, the old fallback count and the adverse first-flag return rule. There is no simulation, empirical search or timing evidence. These finite checks cannot prove the analytic estimates, eventual admission, implementation stability or priority.

