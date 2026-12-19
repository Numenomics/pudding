# Exact independent draws for continuously varying crossed logistic effects

[First product envelope](../moment-design/README.md#3-exact-iid-sampling-with-a-random-work-budget) · [Clustered extension](../exact-review/README.md#3-extension-to-nonzero-anchors-and-incomplete-rectangles) · [Arbitrary-order weak-signal bounds](../envelope/README.md) · [Deterministic checks](check.py)

**Read this before considering implementation.** On every balanced example passing the displayed tests, the [review](../continuous-review/README.md#2-a-finite-obstruction-on-balanced-data) proves acceptance below $\exp(-4\cdot10^{15})$ for these constants. This construction establishes an asymptotic complexity bound. For usable finite acceptance bounds see the [separate weak-signal calculation](../sums/README.md). The [margin-only extension](../margins-review/README.md) includes setup in linear work. The [Gaussian extension](gaussian.md) and its [independent review](../bands-review/README.md) address averaging work over data.

**The obstacle.** In a binary array a row effect can interact with every column effect. If different cells have genuinely different fitted probabilities, the Hessian is dense. An exact rejection sampler must also dominate tails where a quadratic fit fails. The [Gaussian obstruction](../map-review/README.md#6-the-obstruction-even-with-dependent-gaussian-candidates) shows why choosing from a fixed number of unchanged Gaussian proposals need not solve this problem.

**Proposed solution.** Sort the fitted row and column effects separately and split each axis into dyadic intervals. Averages at all resolutions can be applied in linear work on a tree. Widen the Gaussian in these directions. The total log-volume cost is bounded independently of dimension. A convex dual bound cancels the otherwise dangerous cross term between the clipped and unclipped vectors. Only a *signed* individual cubic remains. Finally compare the exact acceptance threshold with successively more terms of a separable series. Absolute errors in this comparison use the same tree. A uniform random threshold makes the expected number of terms bounded.

## 1. Theorem and model

Use sign-reversed column effects. On a complete $g\times g$ array let
$$
 \Pr(Y_{ij}=1\mid\theta)=p(\theta_i-\theta_{g+j}),\qquad
 p(t)=\frac{e^t}{1+e^t},\qquad A(t)=\log(1+e^t).
$$
Given $\theta$ the observations are independent. The prior is standard normal on $\mathbb R^{2g}$. Put $X_{ij}=e_i-e_{g+j}$ and stack their transposes into $X$. Write
$$
 V(\theta)=\frac{\|\theta\|^2}2+
    \sum_{ij}[A((X\theta)_{ij})-Y_{ij}(X\theta)_{ij}]
$$
for the negative log posterior up to an additive constant. The data enter through row and column totals.

**Theorem.** Suppose a center $c$ with mean zero satisfies, for fixed $K\ge1$ and $H_0<\infty$,
$$
  \max_i |c_i|\le K,\qquad \|\nabla V(c)\|_\infty\le H_0.                 \tag{1}
$$
Conditional on any such array, for all sufficiently large $g$, there is an exact rejection sampler with the following properties in the real arithmetic model.

* Setup costs $O_{K,H_0}(g^2)$ including all likelihood preprocessing. Space after streaming the observations is $O_{K,H_0}(g)$. Each **independent full posterior vector** including the likelihood-null coordinate costs $O_{K,H_0}(g)$ expected operations. Thus $m$ draws cost $O(g^2+mg)$ in conditional expectation.
* Outer acceptance is bounded below by a strictly positive constant depending on $K,H_0$ alone. The comparison with a uniform threshold needs all cells with probability $O_{K,H_0}(1/g)$ per attempt. Constants in these results can be very poor.
* If all true logits are bounded by a fixed constant, such a center is obtainable with probability tending to one by the same setup budget. The number of distinct true or fitted effects is unrestricted. A deterministic check of (1) is part of the construction. No tail assumption on the posterior is added beyond the specified model.

Operations include exact arithmetic, comparisons, exp, log, square roots, and draws of independent real uniforms and normals. The complexity covers failed attempts and scalar sampling. There is no bit complexity or roundoff claim. The conditional expectation does not bound the average cost of an arbitrary fallback over all possible failed data sets. The variance components are fixed. The higher-order rejection result for finitely many levels needs separate ideas and is not asserted here.

## 2. Remove the null direction before controlling correlations

Let $w_{ij}=p_{ij}(1-p_{ij})$ with $p_{ij}=p(c_i-c_{g+j})$. The common lower bound $a=(e^K+e^{-K})^{-2}>0$ satisfies $a\le w_{ij}\le 1/4$. Form the diagonal matrix $D$ of the $2g$ row and column sums of $w$ and put $h_i=D_{ii}/g$. Let $W$ be the symmetric bipartite weight matrix with zero diagonal blocks and rectangular block $w$. Put $n=\mathbf1/\sqrt{2g}$, $P_\circ=I-nn^\top$, and
$$
 u=\frac{D^{1/2}n}{\|D^{1/2}n\|},\quad
 R=P_\circ D^{-1/2}+nu^\top,\quad
 G=D^{-1/2}P_\circ D^{-1/2},\quad
 T=D^{-1/2}W D^{-1/2}.
$$
We have $Ru=n$ and $R$ maps $u^\perp$ bijectively to $n^\perp$. In particular
$$
 (XRz)_{ij}=\Delta_{ij}(z)=\frac{z_i}{\sqrt{g h_i}}-\frac{z_{g+j}}{\sqrt{g h_{g+j}}}.
$$
The matrix $R$ costs linear work to apply. The Hessian at the center in these coordinates is
$$
 M=R^\top \nabla^2V(c) R = I-T+uu^\top+G,\qquad M\succeq d I,\quad d=4a .
                                                                         \tag{2}
$$
Indeed $Tu=u$ and $Gu=0$. On $u^\perp$, for $v=D^{-1/2}z$, the complete bipartite sum of squared differences is at least $g\inf_t\|v-t\mathbf1\|^2$. Multiplication by $a$ and $D_{ii}\le g/4$ give $4a\inf_t\|z-t D^{1/2}\mathbf1\|^2=4a\|z\|^2$. The null coordinate has curvature one.

Define the convex functions $B_{ij}(t)=A(c_i-c_{g+j}+t)-A(c_i-c_{g+j})-p_{ij}t$. Thus for
$$
 \Psi(z)=\tfrac12\|Rz\|^2+\sum_{ij}B_{ij}(\Delta_{ij}(z))
$$
we have $V(c+Rz)-V(c)=\langle R^\top\nabla V(c),z\rangle+\Psi(z)$.

## 3. A bounded-trace operator on a sorted list

Use a separate dyadic partition of $[-K,K]$ on each family. Level zero consists of one interval for that family. Bisect every interval at each step, assigning boundary points consistently to one child. Let $L$ be the least nonnegative integer with $4^L\ge g$ and $P_l$ the orthogonal projection onto functions constant on nonempty cells at level $l$, with the ordinary counting inner product. Use $P_{-1}=0$ in this section only. The level-zero projection is the family-average projection, distinct from the null complement $P_\circ$ in Section 2. Write $Q_l=P_l-P_{l-1}$ here. Put
$$
 B=\sum_{l=0}^L (3/8)^l Q_l+\frac1g(I-P_L),\qquad
 \mathcal B(y)=y^\top B y .                                             \tag{3}
$$
The projections in (3) have orthogonal ranges. Since $\operatorname{rank} P_l\le2^{l+1}$,
$$
 \frac1{4g}I\preceq B\preceq I,\qquad \operatorname{tr} B\le 10 .
$$
For the lower bound $(3/8)^L\ge4^{-L}>1/(4g)$, also for $g=1$. Both $B$ and $(I+\Lambda B)^{-1}$ for fixed $\Lambda\ge0$ have operator norm at most five in every $\ell^q$, $1\le q\le\infty$. Expand in $P_l$ and $I$. Each averaging operator is contractive, the coefficients before differencing are monotone in $l=0,\ldots,L$, and the residual coefficient in $[0,1]$ costs at most one extra change. This proves the claimed bound by telescoping.

Once the leaves containing each coordinate are known, an upward pass computes cell sums and a downward pass accumulates the contributions of all ancestors. Work and storage are linear since $2^L\le2\sqrt g$. Empty cells are skipped. The projection hierarchy need never be represented as a dense matrix.

For a vector $b$ supported on one family with $b_i=f(c_i)/\sqrt g$, where $|f|\le U$ and $f$ is $V_1$-Lipschitz, we have
$$
 |b^\top y|\le (U+6KV_1)\sqrt{\mathcal B(y)} .                            \tag{4}
$$
To check this, $\|Q_0 b\|\le U$ and $\|Q_l b\|\le 2K V_1 2^{1-l}$ for $l\ge1$, by the length of the parent interval. The residual norm is at most $2K V_1 2^{-L}$. Use Cauchy–Schwarz with weights (3) and $\sum_{l\ge1}4^{1-l}(8/3)^l=8$, $g4^{-L}\le1$. This gives $\|B^{-1/2}b\|^2\le U^2+36K^2 V_1^2$. No lower bound on cell occupancy is needed.

## 4. Controlling analytic interactions with the tree

Write $M_e(z)=g^{-1}\sum_{i=1}^{2g}|z_i|^e$ and let $J_1(z)=\sqrt{\mathcal B(z)}$, $J_e(z)=M_e(z)$ for integer $e\ge2$. For $r=2,\ldots,5$, the derivative $A^{(r)}(t)$ is a polynomial $\sum_{b=1}^r p_{rb}p(t)^b$. Generate it by $p(1-p)\partial_p$ starting at $p$ for the first derivative. Let $C_r=\sum_b |p_{rb}|$ also for $r=6$, a global derivative bound.

Take $s_i=\tanh(c_i/2)$ and $\tau=\tanh(K/2)\in(0,1)$. For opposite families the exact identity
$$
 p(c_i-c_{g+j})^b
 =2^{-b}(1+s_i)^b(1-s_{g+j})^b
       \sum_{l\ge0}\binom{l+b-1}{b-1}(s_i s_{g+j})^l                   \tag{5}
$$
converges absolutely. Let $A^{(r)}_{[d']}$ use only terms $l<d'$ and let the tail matrix $E^{(r)}_{d'}$ be the exact derivative matrix minus this truncation. For $e,f\ge1$ with $e+f=r$ we have the following bound with any two vectors $y,z$:
$$
 \left|\sum_{ij}(E^{(r)}_{d'})_{ij}
   \left(\frac{y_i}{\sqrt{g h_i}}\right)^e
   \left(\frac{z_{g+j}}{\sqrt{g h_{g+j}}}\right)^f\right|
 \le C_{r,e,f}\tau^{d'} J_e(y) J_f(z).                                   \tag{6}
$$
This constant depends only on the indicated orders and $K$. This is a deterministic quadrature error for the specified input vectors.

To prove (6), the moment function $h_i$ on either family is the value of a function of $c_i$ with range $[a,1/4]$ and Lipschitz constant at most one, since the opposite family is fixed. For the factor
$$
 (1\pm s_i)^b(s_i/\tau)^l h_i^{-e/2},
$$
a uniform bound is $A_{be}=2^b a^{-e/2}$ and a Lipschitz bound in $c_i$ is $A_{be}(b/4+l/(2\tau)+e/(2a))$. Define $U_{be}=A_{be}[1+6K(b/4+1/(2\tau)+e/(2a))]$. With $e=1$, apply (4). With $e\ge2$, use $g^{1-e/2}\le1$ and absolute values. In either case the sum over that family after division by $g^{e/2}$ is bounded by $U_{be}(1+l)J_e(y)$. The product gives (6) upon using $\tau^{2l}\le\tau^{d'}\tau^l$ on the tail. One computable constant is
$$
 C_{r,e,f}=\sum_{b=1}^r |p_{rb}|2^{-b} U_{be}U_{bf}
             \frac{b(b+1)}{(1-\tau)^{b+2}},
$$
because $(1+l)^2\binom{l+b-1}{b-1}\le b(b+1)\binom{l+b+1}{b+1}$. In particular (6) at $d'=0$ bounds the full matrix. Evaluating one extra term for all the mixed products costs $O(g)$ operations by keeping successive powers and forming the one-family sums.

## 5. Widening directions at bounded volume cost

By (6) with $r=2$ and (4) applied to $u$, a constant $C$ depending only on $K$ satisfies
$$
 |y^\top (M-I)z|\le C\sqrt{\mathcal B(y)\mathcal B(z)},\qquad
 \|(M-I)y\|\le C\sqrt{\mathcal B(y)}.                                   \tag{7}
$$
For explicit values the first term of $C$ from $T$ is $2 C_{2,1,1}$. The normalized vector $u_i=\sqrt{h_i}/\sqrt{\sum h_i}$ has the form in (4) on each family, with both function and Lipschitz bounds at most $1/a$ after multiplying by $\sqrt g$. Thus add $[2(1+6K)/a]^2$ for $uu^\top$ and $4/a$ for $G$ since $\|G\|\le1/(ga)$. The second inequality follows by duality and $B\preceq I$.

Let $\Lambda=1+C+C^2/d$, $S=I+\Lambda B$, $b_0=\Lambda/(1+\Lambda)^2$. The identity
$$
 M^{-1}=I-(M-I)+(M-I)M^{-1}(M-I)
$$
and (2), (7) imply $M^{-1}\preceq I+(\Lambda-1)B$. It follows that
$$
 S^{-1}M^{-1}S^{-1}\preceq I-b_0 B,\qquad
 0\le\log\det S\le10\Lambda .                                           \tag{8}
$$
Indeed $S^2-M^{-1}\succeq\Lambda B$ and $S$ commutes with $B$. The upper covariance assigned to the main coupled directions has bounded volume cost even with many distinct fitted probabilities.

We need two more norm estimates. Every entry of $M-I$ is at most $2/(ag)$ in absolute value. With $z=M^{-1}t$, $z-t=-(M-I)z$ gives $\|z-t\|_\infty\le(2\sqrt2/a)\|t\|_2/(d\sqrt g)$. Thus $\|M^{-1}\|_{q\to q}\le 1+4/(ad)$ for $2\le q\le\infty$, by the two dimension factors in the norm comparison. For $z=M^{-1}S^{-1}b$ we therefore have
$$
 \|z\|_q\le C_z\|b\|_q,\qquad
 \|z-b\|_2\le C_D\sqrt{\mathcal B(b)},\quad
 C_z=5(1+4/(ad)),\quad C_D=\Lambda+C/d.                                \tag{9}
$$
The second bound uses $(M^{-1}-I)S^{-1}b$ and $(S^{-1}-I)b$ separately with (7). Importantly this matrix inverse appears **only in the proof**.

## 6. A global bound using a dual center

Use $\theta=c+RSy$ and write $l=-S R^\top \nabla V(c)$. From (1), the null orthogonality and the tree norm bound, $\|l\|_\infty\le(1+5\Lambda)H_0/\sqrt{ga}$. The unnormalized target measure on $y$ is
$$
 (2\pi)^{-g}\exp(l^\top y-\Psi(Sy))\,dy .
$$
Let $t_0=g^{1/12}$ and clip each $y_i$ to $b_i\in[-t_0,t_0]$. Require $2C_z t_0/\sqrt{ga}\le1/2$ and $\|l\|_\infty<t_0/2$, which hold eventually. There are elementary constants depending only on $K$ so that
$$
 -\Psi(Sy)\le
  -\|y\|^2/2+\|y-b\|^2/2+\frac1{\sqrt g}\sum_i\kappa_i b_i^3+C_*M_4(b), \tag{10}
$$
where
$$
 \kappa_i=-\frac{\epsilon_i}{6g h_i^{3/2}}
   \sum_{\text{cells incident to }i} A'''(c_{\rm row}-c_{\rm col}),
 \qquad
 \epsilon_i=\begin{cases}1&\text{row},\\-1&\text{column}.\end{cases}
$$
In the cell subscript the column uses its full index. In particular $|\kappa_i|\le C_3/(6a^{3/2})$.

**Proof.** Put $z=M^{-1}S^{-1}b$. Then $|\Delta_{ij}(z)|\le1/2$. For the conjugate of $B_{ij}$ at $w_{ij}v$ use the Bernoulli relative entropy at $p_{ij}+w_{ij}v$ relative to $p_{ij}$. Taylor's theorem for $|v|\le1/2$ gives
$$
 B^*_{ij}(w_{ij}v)\le w_{ij}v^2/2-A'''(c_i-c_{g+j})v^3/6+C_0 v^4
$$
with $C_0=2/a^3$, since the shifted probability and its complement stay at least half the respective original probabilities. The fourth derivative in probability is $2/r^3+2/(1-r)^3$.

Use the quadratic prior tangent at $Rz$, and this conjugate inequality at every $\Delta_{ij}(z)$. The linear part is exactly $\langle Mz,Sy\rangle=b^\top y$. Thus with $C^{(3)}(z)=-\sum A'''\Delta_{ij}(z)^3/6$,
$$
 -\Psi(Sy)\le-b^\top y+\tfrac12 b^\top S^{-1}M^{-1}S^{-1}b+
       C^{(3)}(z)+C_0\sum\Delta_{ij}(z)^4.
$$
This choice of the linear part eliminates a potential cross term between the clipped vector and the tails. The quadratic part on the right is bounded by $\|b\|^2/2-b_0\mathcal B(b)/2$ by (8).

The fourth-power sum is bounded by $8 a^{-2} C_z^4 M_4(b)$ using (9) and $(u-v)^4\le8(u^4+v^4)$. A bound on the cubic gradient at any $x$ is
$$
 |\partial_i C^{(3)}(x)|\le\frac{C_3}{a^{3/2}\sqrt g}(|x_i|^2+M_2(x)),\qquad
 \|\nabla C^{(3)}(x)\|\le3 C_3 a^{-3/2}\sqrt{M_4(x)}.
$$
Use $M_2^2\le2M_4$ for the second bound. Integrate along the segment from $b$ to $z$. By (9), the difference from $C^{(3)}(b)$ is bounded by $3 C_3 a^{-3/2} C_z^2 C_D\sqrt{\mathcal B(b) M_4(b)}$. The mixed terms of $C^{(3)}(b)$ are bounded by $(C_{3,2,1}+C_{3,1,2})\sqrt{\mathcal B(b) M_4(b)}$ by (6). The pure terms are exactly the sum of signed cubes in (10). Let $C_4'$ be the sum of the three constants multiplying $\sqrt{\mathcal B M_4}$. Young's inequality absorbs these terms with the negative quadratic. Take
$$
 C_*=8 C_0 a^{-2} C_z^4+(C_4')^2/(2b_0).
$$
Finally $-b^\top y+\|b\|^2/2=-\|y\|^2/2+\|y-b\|^2/2$. This proves (10).

## 7. Exact generation and total mass

The right side of (10) is separable. Generate independent coordinates from the following unnormalized factors, writing $\phi$ for the standard normal density and $b(t)$ for scalar clipping:
$$
 q_i(t)=\phi(t)\exp\left(l_i t+\tfrac12(t-b(t))^2+
       \frac{\kappa_i}{\sqrt g} b(t)^3+\frac{C_*}g b(t)^4\right).          \tag{11}
$$
On $|t|\le t_0$ use the Gaussian shifted by $l_i$, with total untruncated envelope mass
$$
 \exp\left(l_i^2/2+|\kappa_i|t_0^3/\sqrt g+C_* t_0^4/g\right).
$$
For each tail $\epsilon t>t_0$, $\epsilon=\pm1$, use its value at the boundary $q_i(\epsilon t_0)$ times $\exp[-(t_0-\epsilon l_i)(|t|-t_0)]$. Its integral is the boundary value divided by the rate. Choose one of these three components by their masses. Keep every tail proposal. For a Gaussian-component proposal discard draws outside the box and otherwise accept by the ratio of (11) to that component's envelope. Repeat that coordinate until accepted.

Let $Z_i=\int q_i$. On the central box the entire exponent multiplying $\phi$ is uniformly $o(1)$ as $g\to\infty$ with fixed $K,H_0$. Its odd terms integrate to zero by symmetry. Its even term and squared exponent integrate to $O(1/g)$ against $\phi$ by fixed Gaussian moments. The two tails and any fixed absolute moment there are exponentially small in $g^{1/6}$ up to a polynomial. Therefore
$$
 Z_i=1+O(1/g),\qquad |E y_i|=O(1/\sqrt g),\qquad E|y_i|^r=O_r(1)          \tag{12}
$$
under the normalized product proposal. The first-moment assertion follows by multiplying the Taylor bound by $t$. The mass product is $O(1)$, and each coordinate takes a bounded expected number of elementary operations.

For the target mass compare with $Y$ standard normal on $\mathbb R^{2g}$. Jensen gives the lower bound
$$
 \exp E[\|Y\|^2/2+l^\top Y-\Psi(SY)] .
$$
The expectation is bounded below. Taylor expansion through the cubic has a fourth-order remainder bounded by $C_4\sum\Delta_{ij}(SY)^4/24$. Its expectation is $O(1)$ by the uniform operator bound on $S$, the $O(1/g)$ row variances, and $g^2$ cells. The linear and cubic terms vanish by symmetry. The quadratic contribution is $\operatorname{tr}(I-SMS)/2=O(1)$ since
$$
 |\operatorname{tr}(M-I)|\le C\operatorname{tr} B,\qquad
 |\operatorname{tr}(M(S^2-I))|\le\|M\|(2\Lambda+\Lambda^2)\operatorname{tr} B
$$
by (7) and the spectrum of $B$. Hence the ratio of target to proposal mass is bounded below by a strictly positive constant. This is precisely outer acceptance, since the decision uses the unnormalized densities in (10)–(11).

## 8. Expected linear cost of an exact decision

We still need to decide acceptance. Form $x=Sy$ in linear work. The prior part of $\Psi(x)$, the linear term and the full proposal density cost $O(g)$. Comparing logarithms with an independent uniform $U$ reduces to comparing a threshold containing $\log U$ to $\sum B_{ij}(\Delta_{ij}(x))$. Conditional on $x$ the random term has a density bounded by one.

Taylor expand the cell function through degree five. For its pure powers use the exact derivative sums over incident edges computed in setup. For each mixed term use (5) with $l<d'$ at refinement $d'$. The approximation error is bounded on every input by
$$
  E_{d'}(x)=
   \frac{32 C_6}{720\,a^3 g}M_6(x)+
   \tau^{d'}\sum_{r=2}^5\sum_{e=1}^{r-1}
      \frac{\binom re}{r!} C_{r,e,r-e} J_e(x)J_{r-e}(x).                 \tag{13}
$$
Indeed $|u-v|^6\le32(|u|^6+|v|^6)$, and (6) bounds each mixed coefficient error. All bounds and one additional series term cost $O_K(g)$ operations. Each term uses a fixed number of products of two sums over the separate families. There is no loop over all cells during a refinement.

Under the normalized proposal $E\mathcal B(x)=O(1)$ because $B$ has bounded trace, $x=Sy$, the coordinates of $y$ are independent with bounded variances and $\|E y\|^2=O(1)$ by (12). The second moments of $M_e(x)$ for fixed $e$ are bounded by the $\ell^{2e}$ operator bound for $S$ and Jensen. Thus $E E_{d'}(x)=O(1/g+\tau^{d'})$.

Start at $d'=0$. Resolve the comparison if the threshold is outside the error interval. Otherwise take one more term. Stop refining at the first deterministic $d_*$ with $\tau^{d_*}\le1/g$. If still unresolved, compute the exact $g^2$-cell likelihood. A refinement can be reached only on failure of the preceding test. Its probability is bounded by twice that preceding expected error, since the uniform log threshold has bounded density. No independence of successive decisions is needed. The expected number of terms is therefore
$$
 O\left(1+\sum_{d'=0}^{d_*-1}(1/g+\tau^{d'})\right)=O_K(1),
$$
and the chance of full evaluation is $O_K(1/g)$. Thus the attempt costs $O(g)$ on average. Repeat independently until acceptance. First-step conditioning divides the expected cost by the success probability even if the cost of an attempt depends on success. The output $c+RSy$ is an exact posterior draw including the null direction. Fresh restarts give independent outputs.

All required sums $D$, the gradient at $c$ and the pure derivative sums use one $O(g^2)$ pass over model cells with $O(g)$ storage **after** the margins are known. They do not need the response array itself. The tree and its traversal order need at most $O(g\log g)$ preprocessing.

## 9. Finding a center from the data

Assume every generating logit has magnitude at most $K_0$, a fixed number. Choose the mean-zero representative $\theta^0$ of the true effects. Two effects in one family differ by at most $2K_0$ since they share opponents. Thus $\|\theta^0\|_\infty\le2K_0$. Choose $K\ge 2K_0+2$. The prior is unchanged by our choice of representative for the *generating* logits.

With probability tending to one, $H=\|\nabla V(\theta^0)\|_\infty=O(\sqrt{g\log g})$ by bounded independent cell sums and a union bound. The posterior mode $\theta^*$ is unique because the prior contributes $I$ to the Hessian. It has mean zero. To show it stays in the box, vary the right side of the equation $\nabla V(\theta(t))=(1-t)\nabla V(\theta^0)$ continuously from $t=0$ to 1. A strictly convex coercive objective after subtracting the specified linear functional gives each solution. The inverse gradient is 1-Lipschitz by strong convexity. All these points have mean zero.

Until a first exit from the box, the displacement $b=\theta(t)-\theta^0$ satisfies $(I+\mathcal L)b=-t\nabla V(\theta^0)$ for a complete bipartite Laplacian with averaged weights between $a$ and $1/4$. Thus
$$
 \|b\|_2\le\sqrt{2g} H/(1+ga),\qquad
 |b_i|\le[H+\sqrt g\,\|b\|_2/4]/(1+ga).
$$
The second bound tends to zero, excluding exit. This proves an interior mode on the high-probability event.

To find a center without an exact nonlinear solve, start at zero and use projected gradient descent onto the mean-zero box, with step $(1+g/2)^{-1}$. On this box and the mean-zero subspace all averaged Hessians have eigenvalues in $[1+ga,1+g/2]$. Thus the exact step followed by nonexpansive projection contracts Euclidean distances by at most $1-2a$. The projection subtracts a common scalar and clips to the box. Sorting the $4g$ breakpoints and solving on the appropriate linear segment takes $O(g\log g)$ work.

Use (5) with power one for the probabilities in the gradient, truncating at the first $D_*$ with $2g\tau^{2D_*}/(1-\tau^2)\le g^{-2}$. The factor 2 bounds $(1+s_i)(1-s_{g+j})/2$. Computing sums of opposite-family factors costs $O_K(g\log g)$ per iteration. The gradient error in $\ell^\infty$ is at most $g^{-2}$. Hence the perturbation to a step in Euclidean norm is at most $\sqrt{2g}g^{-2}/(1+g/2)$.

Take enough iterations that $K\sqrt{2g}(1-2a)^t\le g^{-2}$. This costs $O_K(g\log^2 g)$ in all. On the high-probability event the final distance to the true mode is at most $g^{-2}+\sqrt{2g}g^{-2}/[2a(1+g/2)]$. The exact gradient at this point has Euclidean norm tending to zero by the Hessian upper bound. Check (1) with $H_0=1$, and the two finite tests of Section 6, using the exact cell pass. Conditional on the checks passing the algorithm is valid regardless of how the data were generated. No assumption about a known true array or a posterior oracle is needed.

## 10. Scope and remaining questions

* The result extends the signed cubic and tail analysis of the [clustered construction](../exact-review/README.md) to continuously varying bounded levels, for complete observed arrays. It keeps the order of work and allows persistent effects. Its positive acceptance constant can be far smaller. The [first-order numerical certificate](../envelope/README.md#7-a-finite-comparison) is for a different proposal on a much narrower class.
* Known positive prior variances, full observations and a fixed bound on fitted levels do substantial work here. The proof does not give a dimension-independent bound when the true effects are iid unbounded normals. Nor does it cover an arbitrary sparse and irregular observation graph or unknown variance components.
* Costs are conditional on passing the checks. A prior rejection fallback is exact in finite dimension, but can have exponential average cost over rare data sets. The [counterexample](../exact-review/README.md#14-a-counterexample-to-an-unconditional-reading) rules out that shortcut. Truncating the scalar comparisons or accepting by floating-point approximation would change the proof.
* A serious counterexample would be a bounded sequence of passing centers with the mass ratio tending to infinity, or a family on which (6) fails for some vector. The finite work constants using the generous $C_{r,e,f}$ can be enormous, especially as $K$ increases. A practical version needs tighter feature norms, direct bounds on acceptance and stable interval arithmetic. The theorem concerns the exponent of complexity.

**Prior work.** [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) and [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875) are direct model comparisons. The multiscale representation has precedents in [Beylkin, Coifman and Rokhlin](https://amath.colorado.edu/faculty/beylkin/papers/BE-CO-RO-1991.pdf). The all-outcome return rule uses the same idea as [Wilson's read-once perfect simulation](https://arxiv.org/abs/math/9910050).

**Publication judgment.** A leading mathematical statistics candidate jointly with the [exact sampler for clustered designs](../exact-review/README.md), subject to independent review of the dual bound, spectral estimates and cost, plus a priority search. Near-linear algebra for crossed effects, finite-rank analytic expansions, Haar averages and sequential rejection decisions all have substantial precedents. The candidate advance is a uniform combination that yields exact full joint samples in the stated conditional complexity. The [Gaussian transport](../map-review/README.md) allows a different and in some respects broader class, including unbounded random effects and unknown precision. The criteria are complementary.
