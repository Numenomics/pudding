# Exact crossed logistic draws from the margins

Independent review of [the continuous-effects proof](../continuous/README.md) · [Exact arithmetic checks](check.py) · [Saved output](checks.txt)

## Verdict

**The conditional complexity theorem survives review. Pursue for a leading journal as a theory paper.** I found no missing factor of dimension in the tree, inverse, clipping argument or threshold test. There is a severe practical obstruction and a stronger statement worth pursuing.

* With the explicit constants in the draft, even an exactly balanced array has outer acceptance below $\exp(-4\cdot10^{15})$ whenever the finite tests pass. This is an upper bound on actual acceptance for those constants. It rules out a practical claim for that implementation.
* For a fixed positive acceptance rate, a natural class of likelihood tangent envelopes needs $\exp\{(2g-1)\log(g)/2+O(g)\}$ pieces. Both directions are proved below. This gives a direct comparison with a published approach using the same sufficient statistics.
* From the **integer margins alone**, one can include fitting, all setup and the first exact vector in **expected $O(g)$ work**. A grouped fit and a within-group score correction suffice. A single Taylor enclosure on pairs of groups makes the chance of a dense check $O_r(g^{-r})$ for any fixed positive integer $r$. Refinement lowers that probability to $e^{-\Omega(\sqrt g)}$ and bounds every fixed moment of work divided by $g$. Outer rejection itself can remain frequent.
* A polynomial perfect-sampling safeguard gives exactness on every array and the linear bound in expectation over data and randomness under any fixed bound on the true logits. The algorithm need not know that bound. The safeguard adapts the [other review's coupling](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes). I give the simpler, slower version needed here in full.

Sections 1–3 audit and quantify the supplied result. Sections 4–6 give the stronger construction. These are mathematical operation counts with potentially prohibitive constants, including in the strengthened result.

## 1. Audit of the supplied argument

### Coordinates and notation

Each independently observed binary cell has logit $\theta_i-\theta_{g+j}$. Write $X_{ij}=e_i-e_{g+j}$ for a design column vector, $X$ for the matrix of their transposes, $m=X^\top Y$ for signed margins, $A(t)=\log(1+e^t)$, $p=A'$, $w=A''$. Use the exact independent standard normal prior and set
$$
 V(\theta)=\tfrac12\|\theta\|^2-m^\top\theta+\sum_{ij} A(X_{ij}^\top\theta).
$$
All norms without subscripts are Euclidean. Set $n={\bf1}/\sqrt{2g}$, $P=I-nn^\top$, $c\perp n$, $\|c\|_\infty\le K$, $\|\nabla V(c)\|_\infty\le H$. Write $a=w(2K)>0$, $q_{ij}=c_i-c_{g+j}$ and let $W$ have off-diagonal blocks $w(q_{ij})$ and its transpose, zero diagonal blocks. Initially $D=\operatorname{diag}(W{\bf1})$ and $h_i=D_{ii}/g$. Put
$$
 u=D^{1/2}n/\|D^{1/2}n\|,\quad R=P D^{-1/2}+nu^\top,\quad
 M=R^\top \nabla^2V(c)R .
$$
Then $Ru=n$ and $R$ is invertible, since on $u^\perp$ its kernel would have to lie in the span of $D^{1/2}n$. It sends this complement onto $n^\perp$. Write $\Delta_{ij}(z)=z_i/\sqrt{g h_i}-z_{g+j}/\sqrt{g h_{g+j}}=X_{ij}^\top Rz$. The prior contributes $G+uu^\top$ with $G=D^{-1/2}P D^{-1/2}$. The edge contribution is $I-T$ with $T=D^{-1/2}WD^{-1/2}$. The unweighted Laplacian has eigenvalues $0,g,2g$ with multiplicities $1,2g-2,1$. For $z\perp u$ the edge energy is at least
$$
 ga\inf_t\|D^{-1/2}z-t{\bf1}\|^2
 \ \ge\ 4a\inf_t\|z-tD^{1/2}{\bf1}\|^2=4a\|z\|^2.
$$
Also $Mu=u$, giving $M\succeq dI$, $d=4a$. Only $R$ needs to be applied. Drawing all $2g$ coordinates and transforming is valid even when the proposal mixes the null direction with others. The two constant Jacobians cancel in the rejection ratio in proposal coordinates. They matter when comparing masses across different transformations in §2.

### Sorted averages and bilinear error

At dyadic depth $l$ in $[-K,K]$ average each family separately within each nonempty interval to obtain the orthogonal projection $P_l$. Take $P_{-1}=0$, $Q_l=P_l-P_{l-1}$, $L=\min\{l\ge0:4^l\ge g\}$ and
$$
 B=\sum_{l=0}^L (3/8)^l Q_l+g^{-1}(I-P_L),\qquad J(y)^2=y^\top By.
$$
This is a partition by **value**. Splitting sorted ranks into equal counts would lose the interval-diameter estimate. Nested orthogonal projections give $\|B\|\le1$, $B\succeq I/(4g)$ and $\operatorname{tr}B\le 2\sum_{l\ge0}(3/4)^l+2=10$. For a spectral multiplier with coefficients $v_l,v_*$ on these spaces its matrix equals
$$
 v_* I+(v_L-v_*)P_L+\sum_{l<L}(v_l-v_{l+1})P_l.
$$
For $B$ and $(I+\Lambda B)^{-1}$ the sum of absolute coefficients is at most three, even when $v_*$ interrupts monotonicity. This works for every $\ell^q$ by averaging. A single upward sum and downward accumulation visit $O(2^L+g)$ locations. A path per coordinate at every application would cost an extra logarithm.

For $f$ on one family, bounded by $U$ with Lipschitz constant $V_1$, take $b_i=f(c_i)/\sqrt g$ there and zero elsewhere. The parent oscillations bound $\|Q_l b\|$ by $2K V_1 2^{1-l}$ for $l>0$, and $\|(I-P_L)b\|\le 2K V_1 2^{-L}$. Consequently
$$
 \|B^{-1/2}b\|^2\le U^2+4K^2 V_1^2\left[\sum_{l\ge1}4^{1-l}(8/3)^l+g4^{-L}\right]
 \le U^2+36K^2 V_1^2 .
$$
This proves $|b^\top y|\le(U+6KV_1)J(y)$ without occupancy assumptions. The two numerical ratios need slack. Replacing $3/8$ by $1/2$ gives trace growing as $\log g$ on equally spaced centers with $g=4^L$. Replacing it by $1/4$ makes the squared dual norm of the linear function grow as $\log g$ there. Each split has a fixed fraction of the parent diameter as the distance between child and parent means. These are adverse controls for the proposed proof.

There is also a direct counterexample to equal-count splitting. Set $g=4^L$, split the sorted family into leaves of size $m=2^L$, and place a single jump from $-1$ to $1$ halfway through the first leaf. Take the other family's values with opposite signs for a centered array and let $f(x)=(1+x)/2$ on the first family. The squared residual of $f/\sqrt g$ on that leaf is $m/(4g)$. Its contribution to the squared dual norm is $m/4$, diverging despite a fixed Lipschitz bound. Splitting the value interval as in the draft resolves the jump at the first split.

For completeness let $M_e(x)=\sum_i|x_i|^e/g$, $J_1=J$ and $J_e=M_e$ for $e\ge2$. Write $A^{(r)}=\sum_b p_{rb}p^b$ and $C_r=\sum_b|p_{rb}|$, obtained by repeatedly applying $p(1-p)\partial_p$ to $p$. With $s_i=\tanh(c_i/2)$, $\tau=\tanh(K/2)$, the identity
$$
 p(q_{ij})=\frac{(1+s_i)(1-s_{g+j})}{2(1-s_i s_{g+j})}
$$
gives the claimed negative-binomial expansion. The $l$th factor $(1\pm s)^b(s/\tau)^l h^{-e/2}$ has bound $2^b a^{-e/2}$ and Lipschitz constant at most that bound times $b/4+l/(2\tau)+e/(2a)$. Here $h$ is the average weight against the other family, so $|h'|\le1$. For exponent one apply the preceding dual norm. For exponent $e\ge2$ use $g^{1-e/2}\le1$ and absolute moments. The two families together cost a factor $(1+l)^2$, absorbed by
$$
 (1+l)^2 {l+b-1\choose b-1}\le b(b+1){l+b+1\choose b+1}.
$$
Retaining terms $l<k$ leaves a mixed sum of powers $e,f$ bounded by $C_{r,e,f}\tau^k J_e(y)J_f(z)$ since $\tau^{2l}\le\tau^k\tau^l$ on the tail. This verifies the actual coefficients in [§4 of the draft](../continuous/README.md#4-controlling-analytic-interactions-with-the-tree), including $k=0$.

### Inversion and the global comparison

Write $E=M-I$. The mixed bound at order two controls $T$. The vector $u_i=\sqrt{h_i}/\sqrt{\sum h_i}$ satisfies the one-family rule on both families with $U,V_1\le 1/a$ after multiplying by $\sqrt g$. Finally $\|G\|\le1/(ga)$. These give $|y^\top E z|\le C J(y)J(z)$ with the proposed $C$, so $\|Ey\|\le C J(y)$. The exact identity
$$
 M^{-1}=I-E+E M^{-1} E
$$
implies $M^{-1}\preceq I+(C+C^2/d)B$. For $\Lambda=1+C+C^2/d$, $S=I+\Lambda B$, $b_0=\Lambda/(1+\Lambda)^2$, we have
$$
 I-S^{-1}M^{-1}S^{-1}\succeq \Lambda S^{-1}BS^{-1}\succeq b_0B,
 \qquad 0\le\log\det S\le10\Lambda .
$$
Only $S$ and $B$ must commute. No small norm or Neumann series is required.

If $|E_{ij}|\le A_0/g$, then $\|(M^{-1}-I)t\|_\infty\le A_0\sqrt{2/g}\|t\|/d$. Converting both sides to $\ell^q$, $2\le q\le\infty$, gives $2A_0/d$ as an operator bound on the difference. Here $A_0=2/a$ suffices by adding $T$, $uu^\top$ and $G$ entrywise. For $z=M^{-1}S^{-1}b$,
$$
 \|z\|_q\le C_z\|b\|_q,\qquad
 \|z-b\|\le C_D J(b),\qquad
 C_z=5(1+2A_0/d),\quad C_D=\Lambda+C/d.
$$
For the second bound use $J(S^{-1}b)\le J(b)$ and $\|B b\|\le J(b)$. The inverse is used only for analysis.

Let $B_q(t)=A(q+t)-A(q)-p(q)t$ and $\Psi(x)=\|Rx\|^2/2+\sum B_{q_{ij}}(\Delta_{ij}(x))$. For $p=p(q)$, $w=p(1-p)$, $B_q^*(wv)$ is the Bernoulli relative entropy at $p+wv$ relative to $p$. The first two nonzero Taylor coefficients in $v$ are $w/2,-A'''(q)/6$. There is a useful **uniform improvement** for $|v|\le1/2$. At each intermediate probability $r$ the fourth-order remainder coefficient is at most
$$
 \frac{w^4}{12}\big(r^{-3}+(1-r)^{-3}\big)
 \le \frac23 w\big[(1-p)^3+p^3\big]=\frac23 w(1-3w)\le\frac1{18}.
$$
This can replace $2/a^3$ independently of $K$.

Set $t_0=g^{1/12}$ and clip $y$ componentwise to $b$ at this level. Require $2C_z t_0/\sqrt{ga}\le1/2$. Use the prior tangent at $Rz$ and the conjugate tests at $w_{ij}\Delta_{ij}(z)$. The entire linear term is $(Mz)^\top Sy=b^\top y$. Thus for **every** $y$,
$$
 -\Psi(Sy)\le-b^\top y+\tfrac12\|b\|^2-\tfrac12 b_0 J(b)^2+
 F_3(z)+ C_0 \sum\Delta_{ij}(z)^4,
 \quad F_3(x)=-\tfrac16\sum A'''(q_{ij})\Delta_{ij}(x)^3 .
$$
Only the dual argument is small. A Taylor expansion in the unbounded primal argument at this step would leave an uncontrolled tail.

The fourth sum is at most $8a^{-2}C_z^4 M_4(b)$. Differentiate the cubic. Each partial derivative in absolute value is at most $C_3 a^{-3/2}(|x_i|^2+M_2(x))/\sqrt g$. The Euclidean norm is at most $3 C_3 a^{-3/2}\sqrt{M_4(x)}$ by $M_2^2\le2M_4$. Integrating from $b$ to $z$ costs at most $3C_3 a^{-3/2} C_z^2 C_D J(b)\sqrt{M_4(b)}$. Each mixed cubic has coefficient $1/2$ in absolute value before the derivative factor, so $M_2\le\sqrt{2M_4}$ gives the claimed two additional constants. The pure terms are $\sum\kappa_i b_i^3/\sqrt g$ where
$$
 \kappa_i=-\epsilon_i\sum_{ij\ {\rm incident\ to}\ i} A'''(q_{ij})/(6g h_i^{3/2})
$$
and $\epsilon_i=1$ on rows, $-1$ on columns, with each incidence sum over its own row or column. Young's inequality costs the square of the combined mixed constant divided by $2b_0$ times $M_4$. This proves (10) of the draft with its stated $C_*$. The opposite signs in $\kappa_i$ and retaining the signed cubic both matter. An absolute cubic repeated on order $g$ coordinates with nonvanishing coefficient would cost order $\sqrt g$ in log mass.

### Sampling, comparison, and finding a center

Let $\ell=-SR^\top\nabla V(c)$. Its sup norm is $O(g^{-1/2})$ since the gradient sums to zero. The target in $y$ coordinates is $f=(2\pi)^{-g}\exp(\ell^\top y-\Psi(Sy))$. Use the scalar factors
$$
 Q_i(t)=\phi(t)\exp\left[\ell_i t+\tfrac12(t-b(t))^2+
 \kappa_i b(t)^3/\sqrt g+C_* b(t)^4/g\right],
$$
where $\phi$ is the standard normal density and $b(t)$ clips at $t_0$. These dominate jointly because $-b^\top y+\|b\|^2/2=-\|y\|^2/2+\|y-b\|^2/2$. The tails are exactly exponential with rates $t_0\mp\ell_i$. The central shifted Gaussian envelope may overlap them. The Gaussian label must be discarded outside the central interval, redrawing **the label too**. The resulting accepted subdensity is proportional to $Q_i$.

On the box the correction to the Gaussian log density is uniformly $o(1)$ and its first-order odd part integrates to zero. Fixed Gaussian moments bound the mean even term and squared correction by $O(1/g)$. Tail moments of any fixed order are $O(\operatorname{poly}(g)e^{-\Omega(g^{1/6})})$ by direct exponential integration. Thus each mass is $1+O(1/g)$, each coordinate mean $O(g^{-1/2})$, and fixed moments bounded. The scalar proposal mass is bounded, so the scalar rejection cost is bounded in expectation. For standard normal $Z$, Jensen gives
$$
 \log \int f\ge E[\|Z\|^2/2+\ell^\top Z-\Psi(SZ)]\ge -O(1).
$$
Indeed the quadratic term is $\operatorname{tr}(I-SMS)/2$, bounded by $\operatorname{tr}B=O(1)$ and the operator bounds. The odd terms vanish and $E\sum\Delta_{ij}(SZ)^4=O(1)$ from $g^2$ individual Gaussian variances $O(1/g)$. This proves uniform positive outer acceptance for fixed constants.

For the comparison $x=Sy$, the pure Taylor powers through five cost $O(g)$ given the incident sums. The mixed products need a fixed number of one-family sums per series term. The sixth-order remainder is at most $32 C_6 M_6(x)/(720 a^3 g)$ by summing $|u-v|^6\le32(|u|^6+|v|^6)$. Under the product law, $E J(x)^2=O(1)$ by independence, bounded variances, the trace and the mean vector norm. Also $E M_e(x)^2\le2 E M_{2e}(x)=O(1)$ by the $\ell^{2e}$ bound on $S$. The interval radius thus has mean $O(1/g+\tau^k)$. Given $y$, a fresh $\log U$ has density at most one. Reaching the next refinement requires the preceding interval to cover the threshold. This **unconditional** probability is at most twice the preceding mean radius. Conditioning on earlier failures could invalidate the density bound. Summing to the first $\tau^k\le1/g$ costs $O_K(1)$ terms in expectation. A final $O(g^2)$ evaluation with probability $O_K(1/g)$ and all scalar retries give $O(g)$ expected work per attempt. Fresh attempts cost their mean work divided by their success probability by first-step conditioning. No independence of cost and success is required.

With raw cells read once, the draft uses a separate $O(g^2)$ model pass at $c$ after fitting. This recomputes probabilities from the fitted effects. Only margins are stored. The dyadic assignment and box projection cost at most $O(g\log g)$ each. On the mean-zero box the Hessian spectrum lies in $[1+ga,1+g/2]$. Step size $1/(1+g/2)$ contracts distances by at most $1-2a$ before nonexpansive projection. The probability series with $O_K(\log g)$ terms gives gradient error at most $g^{-2}$ per entry. Over $O_K(\log g)$ iterations the Euclidean perturbation is at most $\sqrt{2g}g^{-2}/[2a(1+g/2)]$. The stated $O_K(g\log^2g)$ cost and gradient certificate follow when the mode is interior. The continuation argument establishing interiority is given in §4 below, including a stronger probability bound. Choosing a mean-zero representative of the generating logits leaves the data distribution unchanged. The Gaussian prior itself is not translation invariant.

## 2. A finite obstruction on balanced data

Use even $g$, the binary checkerboard, $m_i=g/2$ on rows and $-g/2$ on columns, and $c=0$. All $\ell_i,\kappa_i$ vanish. In this section use **the explicit choices in the reviewed draft**, $d=4a$, $C_z=5(1+4/(ad))$, $C_0=2/a^3$, $C_*\ge8 C_0 a^{-2} C_z^4$, $K\ge1$. Since $1/a=(e^K+e^{-K})^2>9$,
$$
 C_z>410,\qquad
 C_*>16\cdot9^5\cdot410^4=26\,697\,337\,806\,240\,000 .
$$
The dual test implies $g^{5/12}\ge 4C_z/\sqrt a>4920$, hence $g>720\,000\,000$. With $N$ standard normal, $t_0\ge1$ gives $E b(N)^4\ge\Pr(1\le|N|\le2)\ge2\phi(2)>1/12$. Jensen gives the product proposal mass at least $\exp(C_*/6)$.

To upper-bound the **target** in the same units, remove $S$ by change of variables, costing the factor $(\det S)^{-1}\le1$. With $v=(\mathbf1_g,-\mathbf1_g)/\sqrt{2g}$,
$$
 M=nn^\top+(1+4/g)P+vv^\top .
$$
Thus $M\succeq I$. Writing $M^{-1}$ as $\lambda I+(1-\lambda)nn^\top+(\mu-\lambda)vv^\top$, $\lambda=(1+4/g)^{-1}$ and $\mu=(2+4/g)^{-1}$, shows $\|M^{-1}\|_{q\to q}\le2$ for all $q\ge1$. Both rank-one projections are contractions. Reapply the dual inequality **just to estimate this integral**, with $S=I$, clipping at $L'=g^{1/8}$ and $z=M^{-1}b$. Now $|\Delta_{ij}(z)|\le8g^{-3/8}\le1/2$, the cubic is zero and
$$
 \tfrac1{18}\sum\Delta_{ij}(z)^4
 \le \frac{128\cdot16}{18g}\sum b_i^4
 \le \frac{114}{g}\sum b_i^4 .
$$
Thus a scalar upper envelope is $\phi(t)\exp((t-b(t))^2/2+114 b(t)^4/g)$ at this new clip. Its central integral is at most $1+684/g$ since $114/\sqrt g\le1$ and $e^x\le1+2x$ on $[0,1]$. Its two tails sum to at most $2e\phi(L')/L'\le1/g$. For the last bound $g e^{-g^{1/4}/2}$ decreases beyond $2^{28}$ and $2e\,2^{28}e^{-64}<1$. The target mass is at most $e^{1370}$.

Therefore on **every such passing instance** the acceptance obeys
$$
 \Pr(\text{outer accept})\le e^{1370-C_*/6}<\exp(-4\cdot10^{15}).
$$
The conclusion applies to these explicit constants in the draft. It is compatible with a positive lower bound independent of dimension. Even the stronger $C_0$ in §1 leaves other very large terms. A separate [balanced construction](../exact-review/README.md#2-finite-certificate-and-a-tighter-choice) gives a useful finite comparison in that special case.

## 3. Sharp piece count for a competing class

This comparison addresses [Nygren and Nygren's likelihood subgradient method](https://doi.org/10.1198/016214506000000357). Fix a sequence of passing centers with common $K,H$. Let $D_0=2g-1$ and fix $p_0\in(0,1)$. Consider unnormalized rejection envelopes $e^{-W_0}\ge e^{-V}$. Within each slice of fixed $n^\top\theta$, suppose the slice is covered by at most $M_0$ convex regions on each of which $W_0$ is quadratic or affine with Hessian $\preceq I$ in that slice. Boundary ties of measure zero may be assigned using the continuous pieces. The regions may depend on the slice. This includes taking the prior times an exponential of a likelihood tangent on each cell, also after moving a positive semidefinite part of the prior precision into the likelihood and applying invertible affine changes of coordinates. A minimum of global prior-times-tangent bounds has convex active cells. In fact any single globally dominating Gaussian must have precision $\preceq I$ by following rays, since the log likelihood grows at most linearly in magnitude.

**Theorem.** For acceptance at least $p_0$, the minimum piece count in this class satisfies
$$
 \log M_{\min}=\tfrac{D_0}{2}\log g+O_{K,H,p_0}(g).
$$
In particular $C^{2g}$ cells for fixed $C$ yield acceptance at most $\exp(-c g)$ for some $c>0$ and all sufficiently large $g$. This is a geometric statement about envelopes. It gives no general runtime lower bound for implicitly represented pieces, arbitrary Gaussian mixtures or other exact samplers.

**Necessity.** The centered coordinate $v=P\theta$ is independent of the null coordinate. On every slice the posterior density of $v$ is at most $(L_g/(2\pi))^{D_0/2}$, $L_g=1+g/2$, by integrating the global quadratic upper bound for $V$ about its minimizer. Also
$$
 \Pr_\pi(\|v-c\|_\infty\le1)=1-o(1).
$$
Indeed under the proposal in §1, $\|v-c\|_\infty\le 2(1+5\Lambda)\|y\|_\infty/\sqrt{ga}$ and $\Pr(\max_i |y_i|>t_0)=o(1)$ by the tail estimate. Domination and the fixed positive acceptance lower bound transfer this conclusion to the target.

In that box, the gap $G_0=V-W_0\ge0$ on any one convex cell has Hessian at least $g a'I$ on the centered space, $a'=w(2K+2)$. For two points of gap $\le s$, evaluate the strong convexity inequality at their midpoint. Their squared distance is at most $8s/(ga')$. One such point can serve as center of a ball of this radius in distance. The volume bound for the unit ball in $D_0$ dimensions is $(2\pi e/D_0)^{D_0/2}$ by integrating $e^{-D_0\|v\|^2/2}$. Multiplying by the posterior density bound, summing cells and integrating out the null coordinate gives, for $g\ge2$,
$$
 \Pr_\pi(G_0\le s)\le o(1)+ M_0 \left(\frac{8e s}{g a'}\right)^{D_0/2}.
$$
Acceptance is $1/E_\pi e^{G_0}$. For acceptance $\ge p_0$ choose $s=\log(4/p_0)$ and apply Markov's inequality. This forces $M_0\ge (g a'/(8e s))^{D_0/2}/2$ eventually. For $M_0\le C^{2g}$ choose $s=c_1g$ with $c_1>0$ small enough to make the displayed probability $o(1)$. Then $E_\pi e^{G_0}\ge(1-o(1))e^{c_1g}$.

**Sufficiency as an existence statement.** The posterior mode $\theta^*$ is within one in sup norm of $c$ eventually. Apply the continuation estimate in §4 with initial score at most $H$ and box $[-K-1,K+1]$. In centered coordinates $v=\theta-\theta^*$ on $n^\perp$ write the change of potential as $\|v\|^2/2+F(v)$ with $F(0)=0,\nabla F(0)=0$. Then $0\preceq F''\preceq (g/2)I$ and $F''\succeq g a'' I$ on $\|v\|\le1$ for $a''=w(2K+4)$. Choose $\eta>0$ so $e^{-\eta}>p_0$ and let $\delta=2\sqrt{\eta/g}$. A maximal $\delta$-separated net of the ball of fixed radius $R_0>2$ has size at most $(1+2R_0/\delta)^{D_0}$ by disjoint smaller balls. Take the maximum of the affine tangents to $F$ at those points. On the ball the gap is at most $g\delta^2/4=\eta$.

Outside, write $v=r h$ with $\|h\|=1$. The tangent at a net point within $\delta$ of $h$ has value at least $-\eta$ at $h$ and slope along $h$ at least $g a''-g\delta/2\ge g a''/2$. Consequently the exterior envelope mass divided by the target mass is at most
$$
 e^{\eta-g a''(R_0-2)/4}
 \left(\frac{8\sqrt{D_0}}{g a''}\sqrt{\frac{L_g}{2\pi}}\right)^{D_0}.
$$
To see this, keep $e^{-g a''r/4}$ for integration, bound $\|v\|\ge\|v\|_1/\sqrt{D_0}$ in any orthonormal coordinates and lower-bound the target mass by $(2\pi/L_g)^{D_0/2}$. The bracket is bounded independently of $g$. A sufficiently large fixed $R_0$ makes the tail ratio $o(1)$, yielding acceptance $\ge (e^\eta+o(1))^{-1}$. The null coordinate factors out. The construction establishes the piece count without claiming a cheap algorithm for sampling these polyhedral Gaussian pieces.

This exponent has a geometric precedent in [Gaubert, McEneaney and Qu, Theorems 3.1–3.2](https://arxiv.org/pdf/1109.5241), on fixed-dimensional approximation of convex functions. The argument here controls integrated rejection mass with dimension, curvature and concentration changing together. A local quadratic of precision much larger than the prior, stitched to linear tails, escapes the lower bound. That is precisely what the reviewed proposal can exploit.

## 4. Fitting in linear work from integer margins

Here and below use the same ideal operations as the draft, with ordinary random access to arrays by integer indices. No floor on arbitrary reals is needed. The strengthened statement is as follows.

**Theorem.** There is an algorithm returning exact independent full posterior vectors conditional on every binary array. If the observations are independent given fixed generating effects with every logit bounded by any fixed $K_0$, the expected work over data and algorithm randomness from signed margins for $m_{\rm out}$ outputs is
$$
 O_{K_0}\big(g+ m_{\rm out}g\big)
$$
with $O(g)$ working space, streaming outputs. Reading raw binary cells adds $O(g^2)$ once. With probability $1-O_{K_0}(e^{-c g})$ over data for some $c>0$, setup takes $O_{K_0}(g)$ and, conditionally, each draw takes $O_{K_0}(g)$ expected operations. On this set outer acceptance is bounded below and full likelihood checks have probability at most $e^{-\Omega_{K_0}(\sqrt g)}$ per fast attempt. In both the joint and good-data conditional statements, the same work bound holds in each fixed $L^r$, allowing constants to depend on $r$. Use §5.5 for these strongest guarantees. The exponent in the mean work from margins matches writing the vector. The $g^2$ read count is for individual raw cells.

### 4.1 A coarse problem with a cancellation

First use a fixed integer $K\ge3$ and $a=w(2K)$. Group signed integer margins **separately by side**, partitioning each side's possible values starting at zero and moving outward in consecutive blocks of $1+\lfloor a\sqrt g\rfloor$ integers. The histogram and coordinate-to-block map take $O(g)$ work and space by direct addressing. The integer block length can be found by a counting loop. There are $b=O_K(\sqrt g)$ nonempty groups altogether. For each coordinate let $\bar m_i$ be the mean margin of its group. Then $\sum_i\bar m_i=0$ and $|m_i-\bar m_i|\le a\sqrt g$.

Fit the artificial objective $\bar V$ substituting $\bar m$ for $m$. Obtain a group-constant mean-zero vector $t$ in $[-K+1,K-1]^{2g}$ and **check** $\|\nabla\bar V(t)\|_\infty\le1$. This costs $O(b^2+g)$ by evaluating group pairs with multiplicities. Write $D_i^0=\sum_{\rm incident} w(t_{\rm row}-t_{\rm col})$. Define
$$
 \delta_i=\frac{m_i-\bar m_i}{1+D_i^0},\qquad c_i=t_i+\delta_i .
$$
Each group sum of $\delta_i$ is zero and $\|\delta\|_\infty\le g^{-1/2}$, so $c\perp n$, $\|c\|_\infty\le K$. The off-diagonal matrix at $t$ satisfies $W(t)\delta=0$, since each opposite group contributes its sum times a common weight. Thus
$$
 \nabla V(t)+(I+\operatorname{diag} D^0-W(t))\delta=\nabla\bar V(t).
$$
A Taylor remainder on the $g$ incident probabilities gives $\|\nabla V(c)\|_\infty\le1+2C_3$. This is a deterministic sufficient certificate with no exact gradient pass at $c$. Rounding everyone to a common group value without the correction could leave gradient errors of order $\sqrt g$.

### 4.2 Computing and certifying the coarse fit

Apply the projected iterations of §1 on the mean-zero box of radius $K-1$ starting at zero. Store **one real per group**. The Euclidean metric on the expanded vector is the group metric weighted by counts. The projection clips each input after subtracting one common scalar, solving the weighted sum-zero equation by sorting $2b$ breakpoints and scanning the linear segments. In case of a zero plateau any point on it works. Write $\tau=\tanh(K/2)$. The probability expansion in §1 through $k-1$ terms has per-edge remainder at most $2\tau^{2k}/(1-\tau^2)$. Take the first $k$ making $g$ times this bound at most $g^{-2}$. At each term sum opposite group factors with counts, then update both sets of gradient entries. This costs $O_K(b\log g)$ per iteration including projection, using streamed powers. Stop at the first iteration count $j$ with $K\sqrt{2g}(1-2a)^j\le g^{-2}$. Both stopping counts can be found by successive multiplication. Total work is
$$
 O_K\big(g+b\log^2(2g)+b^2\big)=O_K(g).
$$
If the unconstrained minimizer of $\bar V$ is interior, the preceding contraction proof shows the exact gradient check passes eventually. This is the **only** use of interiority for certification. For any data the explicit check settles admission.

### 4.3 Why admission fails exponentially rarely

Choose the mean-zero representative $\theta^0$ of the true effects. Shared opponents imply $\|\theta^0\|_\infty\le2K_0$. Fix an integer $K\ge 2K_0+3$. For any small fixed $\epsilon>0$, except on an event of probability at most $4g e^{-2\epsilon^2 g}$, each centered signed cell sum has magnitude at most $\epsilon g$ by the bounded Bernoulli exponential bound and a union bound. For one Bernoulli the centered log moment generating function and its first derivative vanish at zero and the second derivative is at most $1/4$. Summing and optimizing the exponential bound at $4\epsilon$ gives the stated exponent for one tail. Hence $H'=\|\nabla\bar V(\theta^0)\|_\infty\le2K_0+\epsilon g+a\sqrt g$. No independence between row and column sums is used.

For any mean-zero starting point $v$ and this objective, solve $\nabla\bar V(v(s))=(1-s)\nabla\bar V(v)$ for $0\le s\le1$. Coercivity after any linear tilt, strict convexity and strong monotonicity imply existence, uniqueness and continuity. All solutions have mean zero. While the segment stays inside the box the displacement $b'=v(s)-v$ solves an integrated Hessian equation with weights in $[a,1/4]$. For $H'=\|\nabla\bar V(v)\|_\infty$ it gives
$$
 \|b'\|\le\frac{\sqrt{2g}H'}{1+ga},\qquad
 \|b'\|_\infty\le\frac{H'+\sqrt g\|b'\|/4}{1+ga}
 \le\frac{H'}{ga}\left(1+\frac{\sqrt2}{4a}\right).
$$
The second inequality uses Cauchy–Schwarz on the opposite side of each row equation. At $v=\theta^0$, small enough fixed $\epsilon$ makes the last bound $<1$ for large $g$, excluding a first exit. This proves interiority and the claimed probability rate. The same calculation works with the original margins by omitting the $a\sqrt g$ term, or around a passing center as used in §3.

## 5. A linear setup and a single exact comparison

### 5.1 Quantities that the algorithm actually computes

Write $s=t_i-t_{g+j}$ and $v=\delta_i-\delta_{g+j}$ on an edge. Form the following three **surrogate** coefficients at that edge,
$$
 p^\diamond=p(s)+w(s)v+\tfrac12 A'''(s)v^2,\qquad
 w^\diamond=w(s)+A'''(s)v,\qquad k^\diamond=A'''(s).
$$
Only their sums at each coordinate are needed. For each ordered group pair, opposite sums of $1,\delta_i,\delta_i^2$ give polynomial coefficients in the local $\delta_i$ by expansion. Accumulate coefficients per group then evaluate once per coordinate. This is $O(g+b^2)$, whereas visiting every group from every coordinate could cost $g^{3/2}$. Define $\widehat G=c-m+X^\top p^\diamond$, $\hat h_i=g^{-1}\sum_{\rm incident}w^\diamond$. For $G_c=\nabla V(c)$ and the true $h_i$ at $c$, the bounds $|v|\le2/\sqrt g$ and Taylor's formula give
$$
 \|\widehat G-G_c\|_\infty\le A_p/\sqrt g,\quad
 \|\hat h-h\|_\infty\le A_h/g,\quad
 \sup_{ij}|k^\diamond-A'''(q_{ij})|\le 2C_4/\sqrt g,
 \quad A_p=4C_4/3,\quad A_h=2C_4.
$$
Both gradients sum to zero. Check all $\hat h_i\in[\alpha,\beta]=[a/2,1/2]$. This holds eventually for fixed $K$. Construct $D=g\operatorname{diag}(\hat h)$ and use this $D$ throughout $R,u,\Delta$. Build the dyadic operator on **$t$**. Only $b$ different group paths have to be located and then assigned to coordinates, in $O(b\log(2g)+g)$ operations. No arbitrary-real sorting of $g$ inputs is needed.

### 5.2 Proof with the true, uncomputed Hessian

Use $M=R^\top\nabla^2 V(c)R$, still the exact transformed Hessian. The difference from §1 is
$$
 M-I=\operatorname{diag}(h_i/\hat h_i-1)-T+uu^\top+G,\qquad
 T=D^{-1/2}W(c)D^{-1/2},\quad G=D^{-1/2}P D^{-1/2}.
$$
The null decomposition still holds because the **entire** edge Laplacian kills constants. The lower bound becomes $d=\min(1,a/\beta)$ by the same minimization. Below are explicit constants, to ensure the fast method needs no uncomputed oracle.

For a function with bound $U$ and Lipschitz constant $V_1$, the dual estimate with values at $c_i$ and tree at $t_i$ becomes $(U+L_1V_1)J(y)$ with $L_1=6K+2$. Indeed the vector of differences divided by $\sqrt g$ has Euclidean norm at most $V_1/\sqrt g$ per family and $\|y\|\le2\sqrt g J(y)$. For the scaled functional define
$$
 D_1(U,V_1)=\alpha^{-1/2}(U+L_1 V_1)
       +\alpha^{-3/2}(L_1 C_3/2 + A_h)U .
$$
Then on one family
$$
 \left|\sum_i f(c_i)y_i/\sqrt{g\hat h_i}\right|\le D_1(U,V_1)J(y).
$$
First multiply $f$ by the exact $h(\cdot)^{-1/2}$, with $|h'|\le C_3$, and then pay $A_h/(2\alpha^{3/2}g)$ for the per-entry multiplier error. The same Euclidean estimate bounds this extra term.

Let $F(x)$ denote the sum over the column family of $w(x-c_j)y_j/\sqrt{g\hat h_j}$, where $j$ here ranges over full column indices. Its supremum and derivative are bounded respectively by $D_1(C_2,C_3)J(y)$ and $D_1(C_3,C_4)J(y)$. Apply $D_1$ again on the row family. This bounds the two off-diagonal terms of $T$ by
$$
 C_T=2D_1\big(D_1(C_2,C_3),D_1(C_3,C_4)\big)
$$
times the product of the two vector energies $J(y)J(z)$. No analyticity is needed for this part. Since $(Tu)_i=(h_i/\hat h_i)u_i$,
$$
 |u^\top y|\le(C_T+2A_h/\alpha)J(y).
$$
Use $J(u)\le1$ and the residual diagonal bound. Thus valid choices for the bilinear constant and entrywise constant of §1 are
$$
 \begin{split}
 C&=C_T+(C_T+2A_h/\alpha)^2+4(A_h+1)/\alpha,\\
 A_0&=(A_h+C_2+\beta+1)/\alpha .
 \end{split}
$$
In the second line use $|u_i u_j|\le\beta/(2g\alpha)$. For the mixed cubic use $D_1(C_3,C_4)$ on its linear side and $M_2/\alpha$ on the squared side. The two coefficients $1/2$ and $M_2\le\sqrt{2M_4}$ give combined constant $\sqrt2 D_1(C_3,C_4)/\alpha$.

Construct $\Lambda,S,b_0,C_z,C_D$ from §1 with these $C,d,A_0$. In the global bound use $\alpha$ in place of $a$, check $2C_z t_0/\sqrt{g\alpha}\le1/2$ and take
$$
 C_*=\frac{8C_z^4}{18\alpha^2}
   +\frac{\big(3 C_3\alpha^{-3/2} C_z^2 C_D+\sqrt2 D_1(C_3,C_4)/\alpha\big)^2}{2b_0}.
$$
This repeats the dual proof at the **true** cell probabilities. Only $D$ and the easily applied $S$ have changed. Replacing the true Hessian in the dual identity by its approximation without the residual diagonal would leave an uncancelled term linear in unbounded $y$.

### 5.3 Paying for the linear and cubic errors

Compute $\hat\ell=-S R^\top\widehat G$ and $\hat\kappa_i=-\epsilon_i\sum_{\rm incident} k^\diamond/(6g\hat h_i^{3/2})$. The corresponding exact coefficients $\ell,\kappa$ use $G_c,A'''(q_{ij})$ with **the same scaling** $\hat h$. Since the gradient errors sum to zero,
$$
 \|\hat\ell-\ell\|_\infty\le A_\ell/g,\qquad
 \|\hat\kappa-\kappa\|_\infty\le A_\kappa/\sqrt g,\quad
 A_\ell=(1+5\Lambda)A_p/\sqrt\alpha,\quad
 A_\kappa=C_4/(3\alpha^{3/2}).
$$
Use the scalar factors of §1 with hatted coefficients and add to each log factor
$$
 \big(A_\ell |t|+A_\kappa |b(t)|^3\big)/g .
$$
The first term must use the **unclipped** coordinate. This is a global majorant. Require
$$
 \max_i\Big\{|\hat\ell_i|t_0+|\hat\kappa_i|t_0^3/\sqrt g+
 (C_*t_0^4+A_\ell t_0+A_\kappa t_0^3)/g\Big\}\le1,\qquad
 \|\hat\ell\|_\infty+A_\ell/g\le t_0/2.
$$
Both tests pass eventually for fixed $K$. An unshifted Gaussian label of mass $e$ suffices inside, with the two exact exponential tail labels of rates $t_0\mp\hat\ell_i-A_\ell/g$. The total trial mass is uniformly bounded and acceptance is uniformly positive for each scalar on any passing data, since the central mass is at least $e^{-1}\Pr(|N|\le1)$. For fixed $K$, the added even corrections cost $O(1/g)$ in each mass by Gaussian moments. The estimates in §1 and the same Jensen argument at the exact Hessian therefore prove positive outer acceptance uniformly in passing data for that $K$.

### 5.4 One polynomial enclosure

Use $x=Sy$, $d_i=x_i/\sqrt{g\hat h_i}$ and write $u_i=\delta_i+d_i$ **in this paragraph only**. In the exact log target difference the prior and signed-margin terms are linear-work expressions. The remaining nonlinear difference is
$$
 \sum_{ij}\{A(t_i-t_{g+j}+u_i-u_{g+j})-A(t_i-t_{g+j}+\delta_i-\delta_{g+j})\}.
$$
For any fixed positive integer $r$, Taylor expand both terms for each pair at the same group difference through degree $k-1$, $k=2r+4$. Use sums of coordinate powers up to $k$ in each group and the binomial theorem. For instance, for groups $I,J$ the degree-$l$ difference power summed over their cells equals
$$
 \sum_{h=0}^l(-1)^{l-h}{l\choose h}
 \left(\sum_{i\in I}u_i^h\right)\left(\sum_{j\in J}u_j^{l-h}\right).
$$
A valid deterministic interval radius for the resulting whole difference is
$$
 E_k=\frac{2^{k-1} C_k g}{k!}\sum_i\big(|u_i|^k+|\delta_i|^k\big).
$$
This bound holds on unbounded proposals, since $C_k$ is global. Use the actual computable log proposal and the **exact prior and data linear terms**, with no surrogates in the threshold. Compare using a fresh $\log U$, going to exact cell evaluation only when the interval is inconclusive. The factor $(2\pi)^{-g}$ cancels. All work before that branch is $O_r(g+b^2)$. From the fixed moments and $\ell^k$ operator bound on $S$, $E\sum_i |x_i|^k=O_{K,r}(g)$. Therefore $E E_k=O_{K,r}(g^{2-k/2})=O_{K,r}(g^{-r})$, and ambiguity has probability at most twice this quantity. This argument also gives bounded normalized work moments of any preselected fixed integer order $r$ on the fast path, since the extra cost divided by $g$ is $O(g)$ on an event of probability $O(g^{-r})$, scalar retries have geometric tails, and outer retries have geometric tails. For the latter apply Minkowski to the cost of attempt $j$ times its reach indicator, which is independent of that attempt.

For $r=1$ the degree is five. The proof uses the same $O(\sqrt g)$ groups for fit, surrogate coefficients and the likelihood decision. It does not replace the continuously varying posterior by a model with grouped effects.

### 5.5 One method for all fixed moments

For a stronger result use the same uniform throughout. Try $k=6,12,24,\dots$ as long as $k^2\le g$ and $kb\le g$. Stop as soon as the threshold lies outside the interval. Use the full likelihood if no admissible stage decides. These constraints are only computational caps, so exactness also holds when the first stage is skipped. At fixed $K$, $b=O_K(\sqrt g)$ implies the last admissible $k_*$ is $\Theta_K(\sqrt g)$ for all sufficiently large $g$.

At each stage build binomial and derivative coefficient tables through $k$ in $O(k^2)$ operations by their recurrences. Form coordinate moments in $O(kg)$ work, evaluate all derivative polynomials for each pair by Horner's rule and sum all the mixed powers in $O(k^2 b^2)$ work. Stream over pairs. Storage is $O(g+kb+k^2)=O(g)$, independent of $K$. Doubling bounds the total comparison work by $O(g^2)$ even on exceptional data, including the final branch. For any fixed integer $r\ge1$ choose a fixed stage $k\ge2r+4$. Work through it is $O_{K,r}(g)$ and the probability of reaching a later computation is $O_{K,r}(g^{-r})$ by §5.4. This uses the probability of ambiguity at that specified stage tested against the original uniform, without conditioning on reaching it. The remaining worst-case $O(g^2)$ therefore has $r$th moment $O_{K,r}(g^r)$. This proves all fixed moment bounds with the **same algorithm**.

For the rarer full branch let $H_*=\sqrt{g\alpha}/[16(1+5\Lambda)]$. At fixed $K$, $H_*\ge 2t_0$ eventually. Using the exponential rates in §5.3 and a union bound,
$$
 \Pr(\|y\|_\infty> H_*)=O_K(g e^{-t_0 H_*/4}) .
$$
On the complementary event and for $g\ge256$, $\max(\|\delta\|_\infty,\|u\|_\infty)\le1/8$ in the notation of §5.4. The recurrence for $A^{(k)}$ gives $C_k\le 2^{k-1}(k-1)!$, since differentiating a degree-$j$ polynomial and multiplying by $p(1-p)$ costs at most $2j$ in coefficient sum. Thus $E_{k_*}\le g^2 2^{-k_*}/k_*$ by direct substitution. The final ambiguity probability is at most twice this radius on that event, conditional on the proposal. Adding the displayed tail probability proves the stated $e^{-\Omega_K(\sqrt g)}$ bound.

## 6. Removing the unknown bound and charging exceptional data

### 6.1 A deliberately slow perfect sampler

This streamlined version of the [all-outcome safeguard](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes) uses a very fine grid and direct sums. Its role is solely to give a uniform polynomial bound for a rare branch. It does not need fast polynomial arithmetic or exact CDF inverses. Put $N=g+32$, $\xi=N^{-8}$ and $h_0=N^{-9}$.

A single site's conditional log density up to a constant is
$$
 L_b(z)=-z^2/2+kz-\sum_{j=1}^g A(z-b_j),
$$
where $b$ denotes opposite-side neighbors, $k$ counts successes for rows and failures for sign-reversed columns. The mode is in $[-g,g]$, $1\le-L_b''\le1+g/4\le N$. Put $f=e^{L_b}$ with integral $Z$. On $[-2N,2N]$ use intervals of width $\Delta=N^{-24}$ and constant lower and upper densities equal to the left endpoint value times $e^{\mp3N\Delta}$. The derivative of the log density is bounded by $3N$ there. Outside use zero below and exponential tails above starting at the true boundary heights, with rate $N$ by concavity and the endpoint scores. Call these bounds $l,u$ and their integrals $L,D$.

With $f_{\max}$ the mode height, $Z\ge f_{\max}/N$ by integrating over distance $1/N$ on each side. Each boundary height is at most $f_{\max}\exp(-N^2/2)$. Inside the interval, $l\ge e^{-6N\Delta}f$, $u\le e^{6N\Delta}f$. Hence
$$
 1-L/D \le 12N\Delta+2e^{-N^2/2}\le N^{-20}.
$$
The last inequality follows for $N\ge33$ by monotonicity of $N^{20}e^{-N^2/2}$ and direct evaluation at 33.

Use two independent uniforms $U,V$. For $V\le L/D$ return the $U$-quantile of $l/L$, located exactly by cumulative masses and linear interpolation. Otherwise propose from $(u-l)/(D-L)$ by interval or exponential-tail masses and keep with probability $(f-l)/(u-l)$ at the proposal. On rejection restart the scalar trial with fresh uniforms. The accepted subdensity is $f/D$, and the mean trial count is at most $D/L$. The grid can be swept twice with constant extra storage. There are $4N^{25}$ intervals, each height costs $O(g)$, giving $O(N^{26})$ expected work per scalar.

Let $Q_b$ denote the true conditional quantile. On the common event $\xi\le U\le1-\xi$, $V\le1-\xi$, the first lower branch is forced, and its output is within $h_0$ of $Q_b(U)$. Indeed the CDF discrepancy is at most $1-L/Z\le N^{-20}$. For the normalized true density, the tail beyond any point on the outward side of the mode is at most twice the density there by the curvature lower bound and a half-Gaussian integral. Thus the density at quantile $v$ is at least $\min(v,1-v)/2$, yielding displacement at most $4N^{-20}/\xi\le h_0$. This simultaneous event is independent of the neighbors.

The exact quantiles satisfy
$$
 |Q_b(U)-Q_{b'}(U)|\le \min\{g,\rho\|b-b'\|_\infty\},\qquad \rho=g/(g+4).
$$
For $a_0=\|b-b'\|_\infty$ the difference $L_{b'}'(z+\rho a_0)-L_b'(z)$ is at most $-\rho a_0+g(1-\rho)a_0/4=0$. Shifting by $g$ also gives a nonpositive difference, regardless of neighbor values. Integrating a decreasing density ratio shows the shifted law is stochastically smaller. Interchange $b,b'$ for the other direction.

Run an actual chain from any input and a reference chain from zero using shared first uniforms per site, independently across sites and updates. A sweep updates all rows then all columns. On the common events for $1+N^2$ sweeps the two states are uniformly within
$$
 (g+2h_0)e^{-N}+2Nh_0\le r_0=N^{-4}.
$$
After the first sweep use the $g$ bound and thereafter the recursion $D_{\rm new}\le\rho D_{\rm opposite}+2h_0$, with $1/(1-\rho)\le N$. Each side has at least $N^2$ more contractions. This inequality holds for $N\ge33$ by evaluating the decreasing exponential term after multiplying by $N^4$.

Complete the block by updating the rows again. When opposite neighbors are within $r_0$, draw each reference row from its true conditional. Use that proposal $z$ for the actual row with probability $\exp(L_b(z)-L_{b_{\rm ref}}(z)-g r_0)$. The log difference has magnitude at most $g r_0$ since $|A'|\le1$. On rejection draw a fresh actual conditional. The accepted subdensity is proportional to the desired density, so this is an exact actual update. If the distance test fails, draw the actual conditional directly. Finally update columns conditionally on the new rows, using identical seeds for identical inputs.

Flag a block only if all the common events held and all $g$ first final row-test uniforms were at most $e^{-2g r_0}$. Failure probability is bounded by
$$
 6g(1+N^2)\xi+2g^2 r_0<1/2.
$$
The flag depends on fresh seeds only. On the flag the final rows agree and so do the columns. For every starting state the flagged subkernel equals $p_f\nu$ with a common distribution $\nu$ and $p_f\ge1/2$. The full block is a posterior-invariant Gibbs kernel, say $p_f\nu+(1-p_f)R_f$. Thus $\pi=\sum_{j\ge0}p_f(1-p_f)^j\nu R_f^j$. Run independent blocks until the first flag, continue from its output and return the input to the **second** flagged block. The displayed series proves exactness. This is the read-once principle of [Wilson](https://arxiv.org/abs/math/9910050). Stopping at the first flagged output would in general give $\nu$. Each block uses $O(N^3)$ scalar calls including both chains, and at most four blocks are needed on average. Summing the uniform conditional cost over block reach probabilities gives $O(N^{29})$ expected operations and $O(g)$ live storage. This very loose polynomial suffices.

### 6.2 A universal schedule

Try integer $K=3,4,\dots$ in order until the checks in §§4–5 pass. Cap **deterministic setup work** across these tries at $g^2$ operations from margins, then use the safeguard if unsuccessful. Code all recurrences by successive multiplication, use streamed powers and discard failed fits. There are at most $2g$ occupied groups and the pair loops need no table of pairs. For any fixed $K$ the setup is linear eventually. The cap therefore never interrupts the fixed finite prefix needed on the good event of §4.3 for sufficiently large $g$.

Given a passing setup, for each output allow up to $g$ **complete** independent rejection attempts. If all reject, take a fresh perfect draw by §6.1. Canceling an attempt based on its elapsed random work could bias the answer. Here success on the $j$th attempt gives the correct law for each $j$ and so does the fallback. Different outputs use independent randomness conditional on the shared deterministic setup. All arrays have polynomial conditional mean work because each scalar procedure has uniformly bounded mean attempts on passing data, $b\le2g$, and even a full comparison costs $O(g^2)$.

On the good event the selected $K$ is one of finitely many fixed integers bounded in terms of $K_0$, so acceptance is at least some $p_*>0$ uniformly for large $g$. The safeguard conditional on such data is invoked with probability at most $e^{-p_*g}$ per output. On the complement, of probability $O(e^{-c g})$, charge the full polynomial setup and sampling bounds. Both contributions are negligible in expectation. This proves §4's theorem also for sequences of output counts, by linearity of expectation over the shared data.

For the moment statement, the scalar grid trial count has a uniform geometric tail, so each fallback block costs $O_r(N^{29})$ in $L^r$ by the triangle inequality. The probability of reaching block $j$ is bounded by the probability of at most one success in $j-1$ fair trials. Its $r$th root is summable. Condition on the history before a block to apply the uniform cost bound, then use the triangle inequality over blocks. Thus the whole fallback has the same polynomial $L^r$ bound. On good data the independent fallback cost is multiplied in $L^r$ by at most $e^{-p_*g/r}$, and the sum of fast attempts has $L^r$ norm $O_{K_0,r}(g)$ by the geometric reach argument of §5.4. On exceptional data at most $g$ fast attempts and the fallback have polynomial conditional $L^r$ cost. The exceptional set contributes another exponentially small multiplier after taking the $r$th root. Finally sum over outputs by the triangle inequality. These constants can make the crossover dimension extremely large.

## 7. Priority, scope and recommendation

I checked primary mathematical and computational statistics sources under crossed logistic effects, Rasch and paired-comparison models, direct and perfect Bayesian simulation, likelihood subgradients, high-dimensional rejection, multiscale operators and convex approximation. The evidence supports a narrow priority claim. An unsuccessful search cannot establish novelty.

* **Direct published rival.** [Nygren and Nygren, JASA 2006](https://www.jstor.org/stable/27590791) give logit posterior rejection envelopes. [Nygren's implementation, §§5–7](https://cran.r-project.org/web/packages/glmbayes/vignettes/Chapter-A05.html) details the affine transformations, movement of prior precision into the log likelihood, rectangular regions and one or three tangents per dimension. For a partition using such prior-times-tangent pieces, §3 gives exponential loss even for three choices along every axis. This conclusion requires the stated precision and cell conditions. It does not cover arbitrary adaptations using local posterior curvature. [Møller and Nicholls](https://www.maphysto.dk/publications/MPS-RR/1999/25.pdf) give earlier perfect-simulation work with a logistic example. Priority for exact logistic simulation in general is untenable.
* **Closest model and scaling.** [Haberman](https://www.ets.org/research/policy_research_reports/publications/report/2004/hytm.html) treats joint and conditional Rasch estimation. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) give scalable penalized quasi-likelihood for crossed logistic effects. [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875) give scalable crossed and nested sampling methods. [Ceriani, Pandolfi and Zanella](https://arxiv.org/abs/2410.08939) obtain unbiased posterior estimators via couplings, with meeting-time analysis for Gaussian targets. The relevant distinctions here are a full independent exact vector, complete-array sufficient statistics, and an operation count including fitting from those margins. Many competing methods apply to broader designs.
* **Other exactness guarantees.** [Chan's 2026 preprint](https://arxiv.org/abs/2608.21619) gives independent exact smoothing draws for scalar state-space models with controlled growth of envelope error. [Chen, Chewi, Rakhlin and Zhang](https://arxiv.org/abs/2608.05022) exactly simulate diffusion transitions and give log-concave sampling guarantees to prescribed divergence accuracy. [Cornish et al.](https://proceedings.mlr.press/v97/cornish19a.html) use control variates and exact-invariant Markov transitions to reduce likelihood work. Exact simulation of a transition, unbiased estimation and exact sampling from a stationary posterior are distinct claims.
* **Mathematical ingredients.** [Beylkin, Coifman and Rokhlin](https://amath.colorado.edu/faculty/beylkin/papers/BE-CO-RO-1991.pdf) develop multiscale operator representations. [Greengard and Strain](https://doi.org/10.1137/0912004) use local expansions to accelerate kernel sums. The dyadic averages, kernel aggregation, convex duality and read-once simulation each have predecessors. The specific combination of a bounded-trace majorant, global signed-cubic domination, a grouped fit retaining individual scores and an exact low-cost comparison is the stronger candidate.

**Scope.** The proof here uses a complete square binary array, prior precision one and bounded true logits for its average complexity result. The conditional statement in §1 is deterministic. The accelerated fit uses direct addressing of integer margins. A comparison-only model without integer array access would require a separate grouping argument. Real arithmetic includes exp, log, square roots, standard constants, comparisons and independent continuous draws. Nothing here certifies rounded arithmetic, finite-bit complexity, unknown variance components, arbitrary masks, or uniform constants as $K$ grows. The separate [Gaussian-generating extension](../continuous/gaussian.md) is outside this audit.

**Usefulness and publication.** Pursue for a leading journal if framed around exact independent sampling in optimal output order from margins, the sharp tangent-envelope comparison, and the difference between conditional and unconditional work. The piece lower bound and the linear setup extension are additional results of this review and merit independent checking. For software, §2 is decisive against using the draft's displayed constants. The single most useful next proof would be a finite, nonvacuous lower acceptance certificate on a sequence of genuinely nonconstant fitted effects with an increasing number of distinct levels. It should include the proposal's normalization cost. The present theorem alone cannot establish practical superiority.

## 8. Reproduction

Run in this directory with standard Python 3 and assertions enabled.

    python3 -B check.py > checks.txt

The [checker](check.py) uses integers and exact fractions. It audits finite identities and inequalities independently of the parent checker. The [saved output](checks.txt) records the cases. For the grouped fixture, four circulant blocks of side $2^{17}$ define a binary array of side $262\,144$. The two diagonal blocks have off-diagonal row degrees $26\,214$ and $104\,858$, with a diagonal entry added in half their rows. Each cross block has degree $65\,536$. Both margin vectors have four totals, paired into groups of width two at $K=3$. The supplied group centers are $\pm\log 2$ with reversed column signs. Multiplicities allow checking the score cancellation and degree-five, seven and nine comparisons without materializing the array. This fixture tests the algebra and coarse score certificate. It makes no claim that the conservative dual admission tests already pass at this size. No simulation, fit to random data or numerical quadrature is involved. These checks complement the analytic proofs. They cannot establish asymptotic statements by extrapolation.

