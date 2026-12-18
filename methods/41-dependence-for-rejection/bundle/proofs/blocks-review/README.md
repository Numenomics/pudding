# How much dependence does a crossed logistic proposal need?

[Reviewed converse](../sums/blocks.md) · [Sampling theorem](../sums/README.md) · [Independent checker](check.py) · [Certified intervals](checks.txt)

## Verdict

**The submitted block converse is correct.** I independently reproduce all twelve finite ceilings and all twelve relative bounds. The stated scalar optimum at balance is sharp. For growing blocks the original converse misses a positive contribution from the joint fluctuations of the first and third empirical moments.

My main results are the following. Write $a_b^*$ for the supremum of exact one-attempt acceptance over arbitrary independent blocks of at most $b$ scalar coordinates, optimizing the partition as well as every block law.

* At balance in the specified Gaussian coordinates, uniformly for $1\le b\le g$,
  $$
  -\log a_b^*=\frac{\sqrt{7/3}}{b}+O(b^{-3/2}+g^{-1}).                 \tag{A}
  $$
  Thus $b(1-a_b^*)\to\sqrt{7/3}=1.527525\ldots$ whenever $b\to\infty$ and $b/g\to0$. This gives a leading constant in that regime only. The proof covers blocks mixing the two families, incomplete blocks and arbitrary singular laws.
* After **any orthogonal rotation** of the Gaussian coordinates, $\log a\le-1/b+O(1/g)$ for independent blocks. This needs only a bounded averaged sixth moment of the shifts. It also removes the sign, class, and divisibility assumptions for this weaker coefficient. Together with the scalar construction, even an optimized orthogonal basis has limiting scalar optimum $e^{-1}$ at balance.
* In the same unrestricted orthogonal basis, a single directed acyclic graph on the output coordinates with $m$ edges and arbitrary conditional laws needs **$\Omega(g^2)$ edges** for rejection $O(1/g)$. This allows hubs, arbitrary orders and full dependence on selected parents. The theorem rules out representing the full sparse-label proposal by such a graph with a subquadratic number of edges. An extra state containing a sum of the past is different from a small set of past output coordinates.
* A Gaussian change of measure sharpens the finite comparison without changing the sampler. For the third input the sparse proposal has acceptance above **98.9365%**, beats every scalar product in the original basis by a factor above **22.3317**, and beats every orthogonally rotated block proposal with $b\le64$ by a factor above **1.00449**.

I would **pursue the combined theorem for a leading journal in computational statistics**, subject to independent review of the new arguments. The original coloring bound alone is specialist material. The case for a broader audience rests on a sharp optimum and a basis-independent obstruction for one-pass graphical proposals on the very posterior for which an exact linear-work sampler escapes the bound. There is no lower bound on wall time or on arbitrary exact algorithms.

## 1. Target and scope of the comparison

There are $g$ rows and $g$ columns. Given independent standard normal effects $\theta$, the independent binary trials have logits $\theta_i+\theta_{g+j}$. With design rows $X_{ij}=e_i+e_{g+j}$, let
$$
 B=(I+X^\top X/4)^{-1/2},\qquad \theta=Bx,\qquad
 \eta=BX^\top(Y-1/2),\qquad Q=N(\eta,I_{2g}).
$$
Completing the square and diagonalizing on the two contrast spaces and two family means gives
$$
 P(dx)=e^{F(x)}Q(dx)/Z,\quad Z=E_Q e^F,\quad
 F=\sum_{ij} f((Rx)_{ij}),\quad f(t)=t^2/2-\log\cosh t,
$$
$$
 R=XB/2,\qquad (Rx)_{ij}=\frac{x_i+x_{g+j}-D(\bar x_A+\bar x_B)}{\sqrt{g+4}},
 \qquad \rho^2=\frac{g+4}{2g+4},\quad D=1-\rho,\quad r=\frac{g^2}{(g+4)^2}.
$$
Bars are empirical averages over each side. Balance means $\eta=0$. Define $C_j=\sum (Rx)_{ik}^j$, $U=C_4/12$. Then
$$
 0\le F,\qquad U-C_6/45\le F\le U.                                      \tag{1}
$$
Indeed $f''=\tanh^2$, bounded above by $t^2$ and below by $t^2-2t^4/3$ by integrating $1-\tanh^2 t\ge1-t^2$ and using nonnegativity when the lower bound is negative. Integrate twice. Gaussian prior integrability in the original coordinates gives $Z<\infty$.

The candidate $q$ is a probability law for **one proposed vector**. The rule may use any internal randomness, but on acceptance must return that vector unchanged with conditional law $P$. Equivalently $aP\le q$ as measures. Necessity follows by dropping the acceptance event, sufficiency by accepting with the Radon–Nikodym derivative of $aP$ against $q$. This covers fitted laws conditional on the fit when the exactness assertion holds conditionally. The supremum over rules for fixed $q$ equals $\exp[-D_\infty(P\Vert q)]$. A shared label whose components compensate for each other changes the relevant $q$ to the whole mixture. No step below can charge each label separately in that case.

### A certificate including arbitrary marginal laws

Let $Q'=N(\xi,vI)$, $v>0$, and $K=D_{\rm KL}(Q'\Vert Q)=\|\xi-\eta\|^2/2+g(v-1-\log v)$. In any orthogonal coordinates both Gaussian references are products. Take $W\ll Q'$ with $W_I=Q'_I$ for every proposal block $I$. If $a>0$, write $p_I$ for the density of the absolutely continuous part of $q_I$ with respect to $Q'_I$. The absolutely continuous part of the full product has density $\prod_I p_I$ because all other terms live on a finite union of null cylinders. Taking logs in the domination inequality gives
$$
 \log a\le\log Z-E_W F+K+\sum_I E_{Q'_I}\log p_I
          \le\log Z-E_W F+K.                                             \tag{2}
$$
The Gaussian log ratio has expectation $K$ under $W$ since it is additive. Positive log parts have integrals bounded by $\int p_I\,dQ'_I\le1$. The sum of logs is bounded below by $\log a-\log Z+\log(dQ/dQ')$ using $F\ge0$. This lower bound is integrable, so every negative part is integrable too. Jensen proves the second inequality. At $a=0$ the conclusions hold in their nonlogarithmic forms.

For a singular coupling with the correct marginals, replace $X\sim W$ by $\xi+\sqrt{1-\epsilon^2}(X-\xi)+\epsilon\sqrt v\,G$ with an independent standard Gaussian vector $G$. This preserves each Gaussian block law and gives an everywhere positive density. Pass to the limit in (1) using polynomial moments. All coordinate moments exist, so mixed moments are finite by Hölder. No choice of a candidate density on the support of a singular coupling enters the argument.

Let $B_*$ be any lower bound for $E_W F-K$ obtained this way. For the proposal of mass $Z_2$ in [equation (5)](../sums/README.md#5-two-actual-proposals) the exact comparisons are
$$
  a\le Z e^{-B_*}\le Z_2 e^{-B_*},\qquad
  a_{\rm sparse}=Z/Z_2\ \ge\ a e^{B_*}/Z_2 .                            \tag{3}
$$
In the second comparison $Z$ cancels. Using $W=Q'$ also gives $\log Z\ge E_{Q'}F-K$ by Jensen directly.

## 2. Referee checks on the submitted converse

**Coloring.** Each side has $2L$ signed classes of equal size, with shifts $\pm u_l$ and $u_l\ge0$. Treat the signs of zero as distinct labels. For $b\mid g/(2L)$ cut each class into packets of size $b$. Join proposal blocks to packets by one edge per coordinate. Parallel edges cause no difficulty. Pad by isolated vertices until the two sides have equal size. The two sums of degree deficits are then equal, so adding arbitrary parallel edges can complete the graph to degree $b$. In any positive regular bipartite multigraph, counting edges out of a subset proves Hall's condition. Removing a perfect matching repeatedly colors the edges with $b$ colors. Every original packet sees each color once, and every block sees distinct colors.

Assign independent $N(0,1)$ variables $Z_c$ to the colors. For an index with sign $\sigma$ and magnitude $u$ take $X_i=\sigma(u+\sqrt v Z_c)$, first with $v=1$. The family means vanish identically. Conditional on the signed classes of a uniform row and column, the probability of equal colors is $1/b$. With $U_0,V_0$ independent uniform magnitudes, define
$$
 L(m,t)=r\left[
 \frac{m^4+6m^2t+3t^2}{12}
 -\frac{m^6+15m^4t+45m^2t^2+15t^3}{45(g+4)}\right].
$$
The auxiliary bound in (2) is
$$
 J_v(c)=\tfrac12 E[L(U_0+V_0,2v(1+c))+L(U_0-V_0,2v(1-c))],
 \qquad
 B_*=(1-1/b)J_v(0)+J_v(1)/b-K.                                         \tag{4}
$$
Equal signs and opposite signs each have probability one half. In the equal-color, opposite-sign case the noise cancels exactly. This gives the submitted $B_b$ when $v=1$, $\xi=\eta$. The same formula holds with the magnitudes replaced by the corresponding magnitudes of $\xi$ if the classes remain paired. The fourth-power gain before multiplication by $r$ is $v^2+2v(EU_0)^2$. The sixth-power term is uniformly $O(1/g)$ for bounded magnitudes. Consequently the submitted coefficient $1+2(EU_0)^2$ is correct.

**No divisibility at balance.** Use one last packet of size below $b$ per side. Counts per color per side differ by at most one. After coloring, choose signs within each side and color with imbalance at most one. A family mean then has variance at most $b/g^2$ and covariance of magnitude at most $1/g$ with any one noise. The centering in $R$ changes cell variances by $O(1/g)$ for $b\le g$. The equal-color fraction is $1/b+O(b/g^2)$ by expanding the two count lists around $g/b$. The signed difference on equal-color pairs divided by $g^2$ is bounded by $b/g^2$. Both errors are small enough. Section 5 gives an independent proof that also covers arbitrary rotations.

**Scalar attainment.** For two equally frequent shifts $\pm u$ with $u$ bounded, the limiting averaged uncentered Gaussian fourth moment per coordinate is $u^4+6u^2+3$. The [product envelope](../sums/README.md#4-global-tail-protection) has log mass $2(u^4+6u^2+3)/3+o(1)$ at clipping level $g^{1/4}$, by summing its one-coordinate polynomial and exponentially small tail masses. The log target mass is $2u^4/3+2u^2+1+O(1/g)$ by the argument in §3 below. Their difference gives $1+2u^2+o(1)$ as claimed. This computation **does not** establish scalar sharpness for multiple distinct positive magnitudes.

**Feasibility and numerical scope.** The margin argument is sound. For $g/4\le k\le 3g/4$, concavity of $\min(k,c)$ on $[g/4,3g/4]$ puts the sum over columns above $g(g/4+k)/2$ when the average is $g/2$. This dominates the smaller of $3gk/4$ and $g^2/4+gk/4$. For smaller or larger $k$ use $gk$ or $g^2/2$. The integral flow condition follows, and the checker independently verifies every sorted cut. I find no issue with the orientation of either comparison, the rounding in the table or the powers and signs in the submitted numerical converse. The original checker prints the bounds without asserting every published decimal. My checker asserts the stated intervals. The separate scalar-generation and retry accounting are outside this review.

## 3. Sharp asymptotics at balance

Here and in §4 the blocks are in the specified $x$ coordinates. I prove (A) by matching a witness to an upper envelope. The first three empirical Hermite coefficients carry the relevant interaction. Their first and third components must be coupled by a reflection to obtain the constant.

### Gaussian normalizing mass

For later use suppose $\sum_i|\eta_i|^6=O(g)$. Then
$$
 \log Z=E_Q U+O(1/g).                                                   \tag{5}
$$
Here is a short proof, including global tail control. Put $L_g=g^{1/4}$, clip $x$ to $y$ at $\pm L_g$, and let $C$ be the convex conjugate of $\log\cosh$. As $R^\top R+B^2=I$, applying the conjugate inequality at $Ry$ and the tangent bound to $\|Bx\|^2/2$ at $By$ gives
$$
 F(x)\le \|x-y\|^2/2+\sum_{ij}\{C((Ry)_{ij})-(Ry)_{ij}^2/2\}
 \le \|x-y\|^2/2+U(y)+C_0g^{-2}\sum_i |y_i|^6.                          \tag{6}
$$
Indeed $C''(t)=1/(1-t^2)$, so for $|t|\le1/2$ its expansion after $t^4/12$ has remainder bounded by a constant times $|t|^6$. The clipped cells meet this condition eventually. For $j=4,6$, the power-of-a-sum inequality and Jensen on the means give $C_j(y)\le C_0 g^{1-j/2}\sum_i|y_i|^j$. Constants $C_0,C_1,\ldots$ in estimates are positive, independent of $g,b$, and can increase between displays.

The right side of (6) is bounded by $\|x-y\|^2/2+(C_1/g)\sum |y_i|^4$. On the central box the second moment of its exponential is bounded by a product of $1+(C_2/g)E_Q|x_i|^4$, using the chord on $|y_i|^4/g\in[0,1]$. Outside the box the first exponential moment restricted to that event is exponentially small in $\sqrt g$. Indeed $\max|\eta_i|=O(g^{1/6})$ and each one-dimensional tail after multiplication by the clipping residual has initial Gaussian height and rate $L_g\mp\eta_i$, with only a bounded extra factor. A union bound with the other product masses proves the assertion.

For $V=U-E_QU$, $\|V\|_4=O(g^{-1/2})$. To see this, use an independent copy of the Gaussian noise, rotate the pair from angle 0 to $\pi/2$, and integrate the derivative. The velocity is standard normal independent of the current point. Jensen for the independent endpoint and Minkowski thus bound $\|V\|_4$ by a constant times $\|\|\nabla U\|\|_4$. Since $\|R\|\le1$, $\|\nabla U\|^2\le C_6/9$. The cell formula and Gaussian moments give $\|C_6\|_2=O(1/g)$ by summing the sixth powers of $(1+|\eta_i|+|\eta_{g+j}|)/\sqrt g$ (the family means are bounded). On the box, $e^V\le1+V+V^2(1+e^V)$, and Cauchy with the preceding second moment bound costs $O(1/g)$. Restricting $1+V$ to the box changes its integral by an exponentially small amount. Off the box use (6) for $e^F$. The lower bound follows from Jensen and (1). This proves (5). In particular $E_Q U=1+O(1/g)$ at balance. For zero family means and uniformly bounded shifts it equals the independent uncentered cell fourth moment divided by twelve, up to $O(1/g)$.

### Quadratic part of the cell polynomial

For $z\in\mathbb R$ define the vector
$$
 H(z)=\left(z,\ (z^3-3z)/\sqrt6,\ (z^2-1)/\sqrt2\right).
$$
For a standard normal input it has zero mean and identity covariance. Write $A,B'$ for the empirical averages of $H$ in the two families, $A=(a,h,j)$, $B'=(d,k,l)$, and $s_\pm=(A\pm B')/\sqrt2$. Use $\lambda=\sqrt2-1$ and define symmetric matrices
$$
 M_+=\begin{pmatrix}0&\lambda/\sqrt6&0\\ \lambda/\sqrt6&0&0\\0&0&1/2\end{pmatrix},
 \qquad
 M_-=\begin{pmatrix}-1&-1/\sqrt6&0\\-1/\sqrt6&0&0\\0&0&-1/2\end{pmatrix}.
$$
Put $\mathcal Q(A,B')=s_+^\top M_+s_++s_-^\top M_-s_-$ and
$\ell(z)=(z^4-3+6(z^2-1))/12$. Then
$$
 U=r\left[1+g^{-1}\sum_i\ell(x_i)+\mathcal Q(A,B')+\mathcal E\right],\qquad
 |\mathcal E|\le C_0\sum_{W=A,B'}\{\|W\|^2/g+\|W\|^3+\|W\|^4\}.           \tag{7}
$$
For a direct derivation denote the empirical second and third moments by $J,K,T,V$ respectively, in family order within each pair. The cross terms in the fourth-power numerator are $4(Td+Va)+6JK$. The centering adds
$$
 -4D(a+d)(T+V+3Jd+3Ka)+6D^2(a+d)^2(J+K+2ad)+(D^4-4D^3)(a+d)^4.
$$
Insert $J=1+\sqrt2j,\ K=1+\sqrt2l,\ T=3a+\sqrt6 h,\ V=3d+\sqrt6 k$. At $\rho=1/\sqrt2$ the pure mean quadratic divided by 12 is $-(a-d)^2/2$. The mixed mean and cubic part is $\sqrt6\{hd+ka-D(a+d)(h+k)\}/3$, and the even part is $jl$. This is precisely $\mathcal Q$. Changing $\rho$ to the exact value changes the quadratic coefficients by $O(1/g)$. All other nonlinear terms have degree three or four, proving (7).

### Matching matrix inequality

Let $N=M_+-M_-$, $\mathcal R=\operatorname{sign}(N)$, $Y=(M_++M_-+|N|)/2$. The odd block of $N$ is $\left(\begin{smallmatrix}1&c\\c&0\end{smallmatrix}\right)$ for $c=1/\sqrt3$. Write $s=\sqrt{7/3}$. Its sign is $\left(\begin{smallmatrix}1&2c\\2c&-1\end{smallmatrix}\right)/s$. On the even coordinate the sign is $+1$. Thus $\mathcal R$ is orthogonal and symmetric. Both $Y-M_\pm$ are positive semidefinite by spectral decomposition. Also $Y$ itself is positive definite. Its last entry is $1/2$, and the first two diagonal entries and off-diagonal entry are respectively
$$
 (5/(3s)-1)/2,\quad 1/(3s),\quad (1/\sqrt3-2/\sqrt6+1/\sqrt7)/2.
$$
They exceed $.045,.218,0$ respectively, with the last below $.070$. The determinant of the odd block is positive. Consequently
$$
 \mathcal Q(A,B')\le A^\top YA+B'^\top YB',\quad
 2\operatorname{tr}Y=s,\quad
 E\mathcal Q(G,\mathcal R G)=s\quad(G\sim N(0,I_3)).                     \tag{8}
$$
For the last identity the two transformed vectors lie in the two spectral subspaces of $N$ where the respective inequalities are equalities. Equivalently take $\operatorname{tr}(M_++M_-+N\mathcal R)$. This equality is why the mean and third-moment dependence matters.

### Converse for all partitions

Coarsen the proposed partition by merging any two blocks whose total size is at most $b$ until impossible. There are now at most $4g/b+1$ blocks, because at most one has size at most $b/2$. Preserving the Gaussian law on a merged block preserves the required original marginals. Denote by $n_{I,A},n_{I,B}$ the two counts in a merged block.

Take a common $G\sim N(0,I_3)$. For each block construct two independent standard Gaussian three-vectors $G_{I,A},G_{I,B}$, having respective conditional means given $G$
$$
 \sqrt{n_{I,A}/b}\,G,\qquad \sqrt{n_{I,B}/b}\,\mathcal R G.
$$
Indeed, the stacked six-by-three loading $T_I$ satisfies $T_I^\top T_I=(|I|/b)I_3$. Add to $T_I G$ an independent Gaussian of covariance $I_6-T_I T_I^\top$, independently across blocks. Unconditional covariance within each block is exactly $I_6$, hence independence of its two vectors. A singular residual is harmless.

For each nonempty family portion of size $n$ in a block, couple $G_{I,A}$ or $G_{I,B}$ to
$n^{-1/2}\sum_{i=1}^n H(X_i)$ for iid standard normals $X_i$ with root mean square error $O(n^{-1/2})$. This is the fixed-dimensional case of [Bonis, Theorem 1](https://arxiv.org/pdf/1905.13615#page=5), since $H(X)$ has mean zero, covariance $I_3$ and finite fourth moment. Disintegrate a coupling to recover the full tuple given the Gaussian vector, using independent conditional randomizations for the portions. Equivalently, sample the statistic with its conditional law and then a tuple with that statistic. Euclidean regular conditional distributions suffice. Independence of the two driving Gaussian vectors within the block gives exactly the desired full Gaussian block marginal. No independence across blocks is required.

For the leading constant alone, the rate theorem can be dropped. The ordinary multivariate central limit theorem gives convergence in distribution and the normalized sums have bounded fourth moments. Couple on a finite partition of a large cube into small cubes, matching the common mass on each cell and coupling the leftovers arbitrarily. The unmatched mass on a fixed cube vanishes at continuity boundaries, and the tail second moments vanish uniformly by the fourth moments. This gives errors $\epsilon_n\to0$ in root mean square. Then $\sup_{1\le n\le b}\sqrt{n/b}\,\epsilon_n\to0$, sufficient below.

The two empirical statistics in this coupling satisfy
$$
 (A,B')= b^{-1/2}(G,\mathcal R G)+V+R_0,\qquad
 E[V\mid G]=0,\quad \|V\|_{L^2}=O(g^{-1/2}),\quad \|R_0\|_{L^2}=O(1/b).
$$
Indeed the common term is weighted by $\sum_I n_{I,A}/g=1$ on the first side, and likewise on the second. The independent residuals have squared weights summing to $2/g$. Each portion contributes $O(1/g)$ in root mean square coupling error, and the coarsening bounds the number of portions. Thus (8) and Cauchy give
$$
 E\mathcal Q(A,B')=s/b+O(g^{-1}+b^{-3/2}).
$$
The cross term with $V$ vanishes by conditioning, a point needed for the $O(1/g)$ remainder. For every fixed $p\ge2$ the $L^p$ norms of the empirical statistics are $O_p(b^{-1/2})$ by summing the within-portion bounds $C_p\sqrt n/g$ and applying Cauchy to the counts. Those bounds follow by expanding centered even moments and then using monotonicity. Hence (7) costs $O(b^{-3/2}+1/g)$ in expectation beyond the quadratic, and the linear term has mean zero. The expected $C_6$ is $O(1/g)$ from its deterministic power bound and the scalar marginals. Apply smoothing, (1), (2) and (5) to obtain the lower bound on $-\log a_b^*$ in (A).

## 4. A matching independent-block proposal

Take pure blocks in each family, each of size $b$ except for at most one remainder on each side. Now clip at $L_g=g^{1/16}$ in (6). For each block of size $n_I$ let $w_I$ be its average of $H(y_i)$. A pointwise block-additive log majorant is
$$
 \begin{split}
 \mathcal L(x)&=\|x-y\|^2/2+r+\sum_I T_I(y),\\
 T_I(y)&=\frac r g\sum_{i\in I}\ell(y_i)+\frac{C_1}{g^2}\sum_{i\in I}|y_i|^6\\
 &\quad+\frac{r n_I}{g}\left[
 w_I^\top Y w_I+C_2\{\|w_I\|^2/g+\|w_I\|^3+\|w_I\|^4\}\right].
 \end{split}                                                            \tag{9}
$$
Choose absolute constants large enough for (6) and (7). Indeed (8) bounds the quadratic by two positive semidefinite forms. Each form and each power of a norm in (9) is convex. Jensen within a family with weights $n_I/g$ proves $F\le\mathcal L$ for every vector once $g$ is large. Thus the normalized law proportional to $e^{\mathcal L}dQ$ is a product on the chosen blocks and admits exact acceptance $e^{F-\mathcal L}$.

Here are the details that keep the log mass sharp even when $b$ grows nearly linearly. Write $n=n_I$. For unclipped independent coordinates, $Ew_I=0$, $Ew_Iw_I^\top=I_3/n$ and $\|w_I\|_{L^p}=O_p(n^{-1/2})$ for fixed $p\ge2$. Clipping changes all fixed-order polynomial moments and the norms used here by $O(e^{-c g^{1/8}})$, by the Gaussian tail and Minkowski. Therefore
$$
 ET_I=r\operatorname{tr}(Y)/g
      +O\left(\frac{1}{g\sqrt n}+\frac{n}{g^2}\right),
 \qquad \|T_I\|_{L^4}=O(\sqrt n/g).
$$
For the latter bound the centered sum of $\ell$ contributes $O(\sqrt n/g)$, each nonlinear term is $O(1/g)$ or smaller, and $n/g^2\le\sqrt n/g$.

Jensen also gives $|T_I|\le(C_3/g)\sum_{i\in I}(1+|y_i|^{12})$. Each scalar exponent is bounded, because $L_g^{12}/g=g^{-1/4}$. The chord bound and independence give $E e^{2|T_I|}\le(1+C_4/g)^n=O(1)$. Taylor's inequality and Cauchy imply
$$
 \log E e^{T_I}\le ET_I+O(n/g^2).
$$
The clipping residual was excluded here. For the full mass the extra contribution of any coordinate outside the box is bounded by the product of the preceding scalar upper factors with $\exp\{(|x_i|-L_g)_+^2/2\}$ included for all coordinates. Its one-coordinate tail integral is $O(e^{-c g^{1/8}})$ by the exponential-tail computation in §3. Summing over the coordinates bounds the total extra mass by $O(g e^{-c g^{1/8}})$. The product of the clipped integrals without the residual is bounded below by Jensen. In particular no second moment of the unbounded tail exponential is being used.

Summing the expectations over $2\lceil g/b\rceil$ blocks, including the two possible remainders, gives
$$
 \log E_Q e^{\mathcal L}\le 1+2\operatorname{tr}(Y)/b+O(b^{-3/2}+g^{-1}).
$$
Use (5) at balance and $2\operatorname{tr}Y=s$ to prove the other direction of (A). The construction establishes existence in the comparator class. It makes no efficient generation claim for the normalized block laws.

## 5. All orthogonal bases, including nonzero shifts

Let $O$ be any orthogonal matrix. We work on $O^\top x$. Put
$$
 h_i=O^\top(e_i-D{\bf1}_A/g),\qquad k_j=O^\top(e_{g+j}-D{\bf1}_B/g),
 \qquad z_{ij}=h_i+k_j,\quad \alpha=1-1/(2g+4),\quad t=2\alpha .
$$
Here $\mathbf{1}_A,\mathbf{1}_B$ are the family indicators. Then $\|h_i\|^2=\|k_j\|^2=\alpha$, $\|z_{ij}\|^2=t$, and their two spans are orthogonal. Write $\langle\cdot\rangle$ for an average over all $g^2$ cells and put $\mu_{ij}=z_{ij}^\top O^\top\xi$.

### A signed Gaussian coupling

For any proper coloring of the coordinates, use noise $\sqrt v\,\varepsilon_l Z_{c(l)}$ in rotated coordinate $l$, with independent fair signs and independent standard normals by color. Add the rotated mean $O^\top\xi$. A block with distinct colors has exactly its $Q'$ marginal. For a fixed cell write $z=z_{ij}$ and
$$
 T=\sum_c\left(\sum_{l:c(l)=c}\varepsilon_l z_l\right)^2,\qquad
 C_*=\sum_{\substack{l\ne d\\c(l)=c(d)}} z_l^2 z_d^2.
$$
The pairs are ordered. Conditional on the signs the numerator of that cell is $N(\mu_{ij},vT)$. Averaging over signs gives
$$
 E T=t,\qquad E T^2=t^2+2C_*,\qquad
 E T^3=t^3+6tC_*+8\!\!\!\sum_{\substack{l,d,p\ {\rm distinct}\\c(l)=c(d)=c(p)}}\!\!z_l^2z_d^2z_p^2
 \le t^3+14t C_* .
$$
To verify, expand $T-t$ as the ordered sum of off-diagonal pairs. In its square a pair must be repeated, and in its cube the three edges must form a triangle for all sign exponents to be even. In particular $C_*\le t^2$. Plugging these moments into $L$ yields the following finite certificate after averaging over any further randomness of the proper coloring:
$$
 B_*\ \ge\ B_0+
 r v^2\left\langle\left[\frac12-\frac{2\mu_{ij}^2+(14/3)vt}{g+4}\right]E C_*\right\rangle,
 \qquad B_0=\langle L(\mu_{ij},vt)\rangle-K.                             \tag{10}
$$
Here take $B_*$ equal to the expected lower polynomial minus $K$. For $Q'=Q$ and bounded averaged sixth moments, (5) gives $B_0=\log Z+O(1/g)$. The negative correction to the coefficient in (10) then contributes $O(1/g)$ uniformly, since $\langle\mu_{ij}^2\rangle=O(1)$. No asymptotic maximum bound on an individual shift is needed beyond the sixth-moment assumption.

### Collision weight for blocks

Independently in each block assign a uniform injection into $b$ colors. With $P_I$ the coordinate projection onto a block,
$$
 E C_*=\left(t^2-\sum_I\|P_I z\|^4\right)/b,\qquad
 \left\langle E C_*\right\rangle\ge
 \frac1b\left[2\alpha^2-\frac{b+2+8\alpha\rho}{g}\right].                \tag{11}
$$
For the inequality write $p_I=\|P_I h_i\|^2$, $q_I=\|P_I k_j\|^2$, $u_I=h_i^\top P_I k_j$. Expand $\sum_I(p_I+q_I+2u_I)^2$.

* The summed pure squares are at most $2\alpha^2$. Put $A_0=\sum_i h_i h_i^\top$, $B_0'=\sum_j k_j k_j^\top$. Each is bounded by the projection onto its family span and the projections are complementary. Thus $\langle p_I\rangle+\langle q_I\rangle\le |I|/g$. Independence of the two uniform indices gives $2\sum_I\langle p_I q_I\rangle\le\sum_I|I|^2/(2g^2)\le b/g$.
* For $4\sum_I\langle u_I^2\rangle$, the numerator before dividing by $g^2$ is $4\sum_I\operatorname{tr}(P_I A_0 P_I B_0')$. On the block subspace let $J_I$ be the compression of the first family projection. By positivity and trace monotonicity each trace is at most $\operatorname{tr}[J_I(I-J_I)]\le |I|/4$. The result is at most $2/g$.
* Since $\|\bar k\|=\rho/\sqrt g$, Cauchy gives
  $$
  \left|\sum_I\langle p_I u_I\rangle\right|
  \le \alpha\left(\sum_I E_i(h_i^\top P_I\bar k)^2\right)^{1/2}
  \le\alpha\rho/g.
  $$
  Use $A_0\preceq I$ in the last step. Interchanging the families gives the other term.

Subtract from $t^2=4\alpha^2$. Equations (2), (10) and (11) show, uniformly over rotations and partitions,
$$
 \boxed{\log a\le-1/b+O(1/g).}                                          \tag{12}
$$
The exponent $1/b$ remains a valid obstruction in every orthogonal basis. The stronger coefficient in (A) uses the original basis. An arbitrary nonsingular linear change need not preserve a product Gaussian reference, so (12) asserts no such extension.

## 6. A quadratic edge requirement for one-pass graphical proposals

Fix a directed acyclic graph on the $2g$ **observed output coordinates** in any of the bases of §5. In topological order, each coordinate is sampled once from an arbitrary Borel probability kernel of its parents, with fresh independent randomness. The graph and all choices may depend on the input array. There is one law $q$, with no additional latent common draw. Write $m$ for the number of edges. For any sequence $m=o(g^2)$ and bounded averaged sixth moments,
$$
 -\log a\ \ge\ c\,\frac{g}{g+m}-O(1/g)                                  \tag{13}
$$
for an absolute $c>0$. In particular, if $m/g\to\infty$ while $m/g^2\to0$, the leading lower bound here can be taken as $(1-o(1))g/(2\mathrm e\,m)$. A subsequence with $m/g^2\to0$ contradicts $1-a=O(1/g)$. Thus $m=\Omega(g^2)$ is necessary. A family of pure blocks of size $b$ uses at most $g(b-1)$ edges by the chain rule, so (A) also matches the order of (13) at balance when $g\ll m\ll g^2$.

### Why the directed edges suffice

Use $Q'=Q$. A proper coloring of the underlying undirected graph gives every child its base Gaussian conditional law under $W$ given all its parents. This remains true under smoothing and under a random choice of proper coloring. The parents may be dependent among themselves. This distinction avoids adding edges between all co-parents.

For precision about singular kernels, in rotated coordinates write the reference as $\prod_l Q_l$ and the proposal kernels as $K_l(u,dy)$. For each $l$ take a measurable density $r_l(u,y)$ of the absolutely continuous part of $K_l(u,\cdot)$ with respect to $Q_l$, for reference-almost every parent tuple $u$. Such versions follow by Lebesgue decomposition of $Q_{\rm pa}(du)K_l(u,dy)$ against $Q_{\rm pa}\otimes Q_l$ and disintegration. Indeed the singular part is supported on a product-measure null set whose sections are $Q_l$-null for almost every $u$, and equality on a countable generating class gives the conditional decomposition. Here $Q_{\rm pa}$ is the reference product on parents. In a sequential expansion, the first singular draw yields a null cylinder for the whole reference. Equivalently, induct on prefixes, retaining the already singular prefix as singular and using the decomposition only on the absolutely continuous prefix. Thus $dq_{\rm ac}/dQ=\prod_l r_l$ reference-almost everywhere. The smoothed $W$ has absolutely continuous parent marginals, and
$$
 E_W[\log r_l\mid X_{\rm pa}]\le\log\int r_l(X_{\rm pa},y)\,Q_l(dy)\le0 .
$$
The integrability reasoning of (2) applies with $K=0$. Smoothing and passing to the limit prove (10) for this graphical class as well.

### Enough collisions on nonedges

For ordered pairs define $w_{ld}=\langle z_l^2 z_d^2\rangle$. Write $S$ for the diagonal and the two orientations of every graph edge, and $W_0=\sum_{(l,d)\notin S}w_{ld}$. Then
$$
 W_0\ge t^2-\left(\sqrt{2\alpha^2+2/g}+
                       2\sqrt{|S|}/g\right)^2\ge 2-o(1)                 \tag{14}
$$
if $m=o(g^2)$. For the first bound, on $S$ decompose $z_lz_d$ into $h_lh_d+k_lk_d$ and $h_lk_d+k_lh_d$, suppressing the cell indices. The squared norm is the sum over $S$ averaged over cells. The first piece has squared norm at most $2\alpha^2+2/g$ because the cross contribution is bounded by $2\|A_0\|_F\|B_0'\|_F/g^2\le2/g$. The second has squared norm at most $4|S|/g^2$ by independence of the indices and $A_0,B_0'\preceq I$. Use the triangle inequality and $|S|=2g+2m$. In addition,
$$
 \sum_d w_{ld}=t\langle z_l^2\rangle\le t\,2\rho^2/g .
$$
Indeed $g\langle zz^\top\rangle$ has eigenvalues $1$ on the contrasts, $2\rho^2$ on the common direction and $0$ on the opposite direction.

Give the vertices independent provisional colors uniform in $\{1,\ldots,K_c\}$, $K_c\ge2$. If a vertex shares its provisional color with a parent, replace its color by a private, globally unique one. The resulting coloring is proper. For nonadjacent $l,d$ the probability of a final collision equals
$$
 K_c^{-1}(1-1/K_c)^{|\mathrm{pa}(l)\cup\mathrm{pa}(d)|}.
$$
Condition on their common provisional color. Neither is in the other's parent set, and every parent in the union has to miss it. The weighted average size of this union over nonedges is at most
$$
 D_0=\frac{4t\rho^2 m}{g W_0}
$$
by the row sum estimate and the sum of indegrees. Jensen for the decreasing convex exponential yields
$$
 \langle E C_*\rangle\ge (W_0/K_c)(1-1/K_c)^{D_0}.                      \tag{15}
$$
Take $K_c=\max(2,1+\lceil D_0\rceil)$. The power is at least $e^{-1}$ by $\log(1-u)\ge-u/(1-u)$. Equations (10), (14) and (15) give (13). If $m/g\to\infty$, then $D_0\to\infty$ because $W_0\le t^2$. Using $W_0\ge2-o(1)$ gives $D_0\le(2+o(1))m/g$ and the stated coefficient. The auxiliary colors are integrated over to prove a bound. They are never supplied to the proposal.

This result counts dependencies between actual output coordinates. It does not charge a lower bound of $m$ arithmetic operations to a dense conditional law. For instance a running sum of a long prefix can be updated in constant time even if its functional dependence on that prefix is dense.

## 7. A finite improvement without a different sampler

The three examples have $g=4096$ and both sides have the same symmetric lists of displacements from $g/2$. For displacement $d$ the corresponding shift is $u=2d/\sqrt{g+4}$. Set $m_2=E U_0^2$ for the original magnitudes. Use the auxiliary Gaussian of (2) with the signed means and variance
$$
 \xi_i=\eta_i+\frac{r}{3g}\eta_i(\eta_i^2+3m_2+6\alpha),
 \qquad v=1+\frac{2r}{g}(m_2+\alpha).                                   \tag{16}
$$
This choice comes from the gradient of $E_{Q'} U$ at $(\eta,1)$, with the quadratic Gaussian KL penalty. No optimizing or fitting is necessary. For the mean each partial derivative is the expected third power of a cell numerator averaged over its opposite family times $r/(3g)$. The contribution from differentiating the grand mean vanishes by symmetry. For the variance the derivative is $r t(2m_2+t)/2$. Dividing by $g$ and replacing the leading factor $t/2$ by one gives (16). Any choice of the reference is valid if the full $K$ is subtracted. Here $K=g[E(\xi_i-\eta_i)^2+v-1-\log v]$, using a uniform coordinate.

In (4) use magnitudes from $\xi$. Then $B_0=J_{v\alpha}(0)-K$ is the Jensen lower bound on $\log Z$ and gives the acceptance floor $e^{B_0}/Z_2$. For the rotated bounds put $M=2\max|\xi_i|$. The coefficient
$$
 w=r v^2[1/2-(2M^2+(14/3)vt)/(g+4)]
$$
is positive on all three inputs. Take $B_*=B_0+w\langle EC_*\rangle_{\rm lower}$, taking (11) for blocks. For graphs the conditional argument in §6 applies verbatim with base $Q'$ because all scalar marginals match $Q'$ and the Gaussian log ratio is additive. Use (14) with $m=8g$ to lower-bound $W_0$ for every $m\le8g$. This gives $D_0\le20$, so take $K_c=21$ and collision lower bound $W_{0,\rm lower}(20/21)^{20}/21$. These choices give the following outward bounds from [checks.txt](checks.txt).

| Displacements | Sparse acceptance above | Original scalar ceiling below | Original $b=64$ ceiling below | Rotated $b=64$ factor above | Rotated graph $m\le8g$ factor above |
|---|---:|---:|---:|---:|---:|
| All zero | 0.99867054 | 0.36935925 | 0.98561207 | 1.014168 | 1.013090 |
| $\pm1,\ldots,\pm32$ | 0.99738160 | 0.21775059 | 0.97866942 | 1.012803 | 1.011730 |
| $\pm2,\ldots,\pm64$ | 0.98936517 | 0.04477922 | 0.96215351 | 1.004495 | 1.003444 |

A factor is a lower bound for $a_{\rm sparse}/a$ when $a>0$. On the last example the rotated $b=64$ ceiling of $0.99552415$ exceeds the sparse floor. The strict improvement follows from (3), which is stronger than comparing the separate endpoints. The examples concern the same fixed posterior under every proposal.

### Independent reconstruction of the denominator

For completeness the following specifies precisely which envelope is integrated. It also checks the pointwise facts needed to interpret $Z_2$ as a normalizing upper bound in this comparison. The algorithm for generating it is in the [original note](../sums/README.md).

Set $p=1+m_2$, $A_i=r(x_i^4+6p x_i^2)/(12g)$ and
$$
 G=e^{-rp^2/2}\prod_i(1+A_i+A_i^2/2).
$$
Use the following four squares, with $c=r/(12g^2)$ and $\tau_i$ equal to $+1$ on rows and $-1$ on columns:
$$
 \frac{c(2\rho-1)}2\left(\sum_i (2x_i+x_i^3/2)\right)^2,\quad
 \frac c2\left(\sum_i\tau_i(2x_i-x_i^3/2)\right)^2,\quad
 3c\left(\sum_{i\in I}(x_i^2-p)\right)^2\quad (I=A,B).
$$
Together with each $A_i^3/6$ these form terms $R_l$, of sum $R_*$. Then $F-\log G\le R_*$. To check, write $a,d$ for the empirical means, $J,K$ for second moments, $T,V$ for raw third moments, $u=J-p,\ v'=K-p$ and $s_0=a+d$. Subtract $-rp^2/2+\sum_i A_i$ from $U$ and multiply by $12/r$. Expansion gives
$$
 \begin{split}
 &4[T(d-Ds_0)+V(a-Ds_0)]+6uv' -6D(1-D)s_0^2(J+K)\\
 &\quad+6Ds_0(a-d)(u-v')+12D^2s_0^2ad-D^3(4-D)s_0^4 .
 \end{split}
$$
The first two displayed squares on this scale dominate the bracket including its factor four, with slack equal to the same squares after reversing the cubic signs. Use $2ad\le J+K$ and $(a-d)^2\le2(J+K)$. Completing the square in $s_0$ bounds the remaining terms by $6uv'+3D(u-v')^2/(1-2D)\le3(u^2+v'^2)$. Finally $\log(1+A+A^2/2)\ge A-A^3/6$ for $A\ge0$ by differentiation.

For $L=7$, $\zeta=9L^2/g$, define
$$
 k=\frac{(1+1/g)^4}{3g}\left(1+\frac{2\zeta}{5(1-\zeta)}\right),\quad
 \omega=kL^4,\quad k_8=(e^\omega-1-\omega)/L^8,
$$
$$
 H_*=\prod_i[1+kx_i^4+k_8x_i^8+
       \mathbf1_{\{|x_i|>L\}}e^{\omega+(|x_i|-L)^2/2}].
$$
Then $e^F\le H_*$. For an explicit verification of the fourth-norm step, for independent empirical draws $X,Y$ set their means to $a,d$, variances to $p_1,p_2$, third and fourth central moments to $t_i,w_i$, and $l=(a+d)/\sqrt2,\ u=(a-d)/\sqrt2$. Subtract $E(X-a+Y-d+l)^4$ from $4E(X^4+Y^4)$. The constant part is $l^4+12l^2u^2+2u^4$. Besides $-6p_1p_2$, the contribution from $X$ is
$$
 3w_1+(16a-4l)t_1+(24a^2-6l^2)p_1
 \ \ge\ 3p_1^2+(8a^2+32al-22l^2)p_1/3
$$
by $w_1\ge p_1^2+t_1^2/p_1$ and completion of the square, with zero variance immediate. The moment inequality is Cauchy applied to the centered variable and its centered square. Add the corresponding $Y$ term. The only indefinite term is $(8+16\sqrt2)lu(p_1-p_2)/3$, absorbed by $12l^2u^2+3(p_1-p_2)^2$. Replacing $1/\sqrt2$ by $\rho$ in the common mean multiplies the fourth-norm upper bound by at most $1+1/g$ by Minkowski, $|a+d|\le2^{3/4}(EX^4+EY^4)^{1/4}$, and $\rho-1/\sqrt2\le1/(\sqrt2(g+2))$. Thus $C_4(y)\le4(1+1/g)^4\sum y_i^4/g$.

In (6) use $|(Ry)_{ij}|^2\le\zeta$ and
$C(t)-t^2/2=\sum_{j\ge2}t^{2j}/[2j(2j-1)]\le t^4[1+2\zeta/(5(1-\zeta))]/12$.
This gives $F\le\|x-y\|^2/2+k\sum y_i^4$. On the box, factor $x^8$ out of the exponential series after its linear term in $kx^4$. Off the box use the extra tail. This verifies the stated product bound including the unbounded region.

Let $E_G,E_H$ denote integration against the normalized $GQ,H_*Q$, of masses $Z_G,Z_H$. Set $\beta_l=(E_H R_l^2)^{1/2}$ and $\beta=\sum_l\beta_l$. Omitting any zero terms, the proposal and its mass are
$$
 M_2=G(1+R_*)+\frac{\beta H_*}2\sum_l R_l^2/\beta_l,\qquad
 Z_2=Z_G(1+E_G R_*)+Z_H\beta^2/2 .
$$
For $z=F-\log G>0$, $1-e^{-z}(1+z)=\int_0^z t e^{-t}dt\le z^2/2$. Now $z\le R_*$ and $R_*^2\le\beta\sum_l R_l^2/\beta_l$ by Cauchy. If $z\le0$, $G$ suffices. Thus $M_2\ge e^F$ everywhere and (3) applies.

## 8. Reproduction, falsifiers and priority

Run `python3 -B check.py` in this directory. The [standalone checker](check.py) reads no other files, uses one process and requires no third-party packages. It completed in under five seconds with a 192 MiB virtual-memory limit here. Its [saved output](checks.txt) is deterministic. It uses no sampled data, fitted coefficients or random trials.

* The mass calculation uses direct binomial Gaussian moments and integration by parts on both shifted exponential tails. For a sum of independent variables it multiplies their exponential generating functions truncated at degree four, pairing opposite shifts. Extracting coefficients times factorials gives the required second and fourth moments. It uses no cumulant code from the submitted checker.
* Endpoints use 55-digit directed decimal arithmetic. Monotone square roots, logarithms and exponentials are widened one representable number on both sides after nearest rounding, as specified by [Python's decimal arithmetic](https://docs.python.org/3/library/decimal.html). The identity $\pi/4=\arctan(1/2)+\arctan(1/3)$ and alternating remainders enclose $\pi$. Printed comparison intervals from the submission enter only in assertions after the independent calculation.
* The Hessian calculation works exactly in $\mathbb Q(\sqrt2,\sqrt3,\sqrt7)$. Polarization checks the six diagonal and fifteen off-diagonal coefficients against the raw fourth-power polynomial. The checker verifies the reflection, trace and semidefinite inequalities. It checks the signed second and third variance identities by monomial comparison and the graph collision formula on all 729 provisional colorings of a specific graph with overlapping parent sets. The general proofs are above.
* An adverse control for (A) is a coupling whose two family empirical means and cubic moments vanish. It can reach the original second-moment gain $1/b$ and misses the remaining $(\sqrt{7/3}-1)/b$. At $b=1$ the original product envelope actually attains the limiting exponent one. Extrapolating (A)'s leading term to fixed $b$ would be false. For the graph restriction, a single block of size $2g$ can draw the posterior itself with acceptance one and has the full chain-rule graph. An unrestricted common latent draw can also encode that full vector in a single uniform variable by measurable transport. These controls explain the graph and output restrictions.
* **Decisive falsifier.** At balance, a sequence of original-coordinate product-of-blocks envelopes with $b\to\infty$, $b=o(g)$ and $\limsup b\log(Z_{\rm env}/Z)<\sqrt{7/3}$ would contradict the converse of (A). A valid lower bound strictly above that constant would refute (9) or its mass estimate. Independently, a single observed-coordinate DAG with $o(g^2)$ edges after orthogonal rotation and exact unchanged-output rejection $O(1/g)$ would refute (13). A shared-label sampler, a bound in total variation or a favorable average on a simulated sample does not test those claims.

**Priority.** The closest conceptual precedent I found for the graphical objective is [Kumar and Koller, equations (5)–(6)](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf#page=3), who minimize the worst probability ratio using a mixture of trees. [Lapidoth and Pfister](https://www.mdpi.com/1099-4300/21/8/778) study Rényi optimization over product laws on two finite alphabets. The fixed-marginal witness in (2) is a weak duality argument in the spirit of [Kellerer's marginal problems](https://doi.org/10.1007/BF00532047). [Block and Polyanskiy](https://proceedings.mlr.press/v195/block23a.html) analyze approximate selection from multiple independent draws. For this statistical model, [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) develop scalable crossed logistic regression. The [earlier local graph analysis](../shared/README.md) already uses a total edge budget for a Gaussian target with a rank-one covariance spike, where an orthogonal change can diagonalize the target. Here the obstruction arises from a fourth-order residual after whitening. The claimed advances are the sharp growing-block constant, the obstruction under arbitrary orthogonal rotations and the comparison on the same nonlinear posterior. The literature check does not establish priority by absence.

**Usefulness and next proof.** The separation is in outer acceptance, conditional on weak-signal inputs and exact arithmetic. Neither efficient generation of the optimal block laws nor a time advantage follows. A practically cheap comparator can still win on time, and the [higher-order envelope](../envelope-review/README.md) is another way to escape these restrictions. The single most useful next proof is to determine the sharp growing-block constant after optimizing the orthogonal basis. Equations (A) and (12) place all subsequential limits of the optimized scaled rejection between $1$ and $\sqrt{7/3}$ at balance. Closing that gap would establish how much of the mean–cubic penalty is intrinsic to the target.
