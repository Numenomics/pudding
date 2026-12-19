# Referee report on [#17](https://github.com/Numenomics/papers/issues/17) · Sampling weighted graph precisions

**Verdict — pursue for a specialist venue.** I would lead with independent simulation for **every fixed positive real determinant power in expected quadratic time, including setup**. This includes a single field, where the proposed tree expansion needs an extra determinant. The key is to simulate a rejection decision by looking at a random number of rows of a matrix function. Each row comparison takes an expected constant number of dense matrix–vector products in the stated regime. An alternative for even field counts retains the original near-unit acceptance and removes its mandatory cubic setup.

The dense regime has a serious statistical qualification. I derive an independent product approximation with **joint** total variation error $O(n^{-1/2})$. That makes exact correction a narrower selling point. On one real elevation grid the new sampler beats a Cholesky implementation of the same rejection law at the largest size and loses at smaller sizes. A separate example shows how badly the real-power proposal can fail on a practically motivated discrete model. I would drop a stand-alone paper on the counting recurrence.

[Independent implementation](sampler.py) · [audit](check.py) · [audit output](checks.txt) · [benchmarks](study.py) · [times](times.csv) · [approximation test](approximation.csv) · [selector example](binary.py) · [selector results](binary.csv)

## Scope and provenance

I reviewed the [issue text](../../../tensor-cuts/explorations/ISSUES.md), [earlier sequential proposal](../../../tensor-cuts/explorations/tree-sampler/README.md) and [two-tree calculation](../../../tensor-cuts/explorations/no-monte-carlo/README.md). My code imports none of their implementations.

On a simple complete graph with $n$ vertices, let $Q(x)$ be a grounded Laplacian with edge conductances $x_e$. Write $\tau(x)=\det Q(x)$, $m=\binom n2$, $D=n-1$ and

$$
P_s(dx)=Z_s^{-1}\tau(x)^s \prod_e {\rm Ga}(dx_e;\alpha_e,\beta_e),
\qquad \mu_e=\alpha_e/\beta_e.
$$

Rates include half the sum of squared observed differences, after any known scale adjustment. With $2s$ independent, fully observed, centered grounded Gaussian fields, multiply $Z_s$ by $(2\pi)^{-sD}\prod_e(\beta_e^{\rm prior}/\beta_e)^{\alpha_e}$ for the data density. An arbitrary positive $s$ defines a mathematical tilt. The observation count must be integral to give this field interpretation. A missing-data likelihood generally has an extra determinant ratio.

Assume $c\le\mu_e\le C$ after **one common rescaling** of all conductances, $\alpha_e\ge a>0$, and fixed $s,c,C,a$. The scale cancels from the sampling problem by homogeneity. Work counts real arithmetic, elementary functions and standard random variates at unit cost. The constants can deteriorate sharply with $s$, $C/c$ and $1/a$. All exactness claims concern that model. The code uses floating point with failure exceptions, without directed rounding. No generic claim for sparse graphs, correlated priors or increasing numbers of fields follows.

## 1. A direct sampler for arbitrary powers

### The proposal and two nonnegative losses

Use the **ungrounded** adjacency matrix $W=W(x)$, diagonal degree matrix $D_x$, degree vector $d$, volume $v=\sum_i d_i$, $u_i=\sqrt{d_i/v}$ and

$$
B=D_x^{-1/2} W D_x^{-1/2}-uu^\top,\qquad
F(d)=\sum_i\log d_i-\log v .
$$

By the cofactor identity applied to the normalized Laplacian, $\tau(x)=e^{F(d)}\det(I-B)$. Indeed its null vector is $u$, and its $i$th principal cofactor is both $u_i^2\det(I-B)$ and $\tau(x)/\prod_{j\ne i}d_j$. Since $\mathrm{tr}\,B=-1$,

$$
\log\tau(x)=F(d)+1-T(B),\qquad
T(B)=\mathrm{tr}\,[-\log(I-B)-B]\ge0.
$$

This is the finite normalized determinant behind [Lyons's return-probability expansion](https://arxiv.org/abs/math/0212165). The $+1$ comes from removing the stationary eigenvalue.

At $d^0=d(\mu)$, write $v_0=\sum_i d_i^0$, $a_{ij}^0=1/d_i^0+1/d_j^0-2/v_0$. The tangent to $F$ is an upper bound because its negative Hessian is $\operatorname{diag}(1/d_i^2)-\mathbf1\mathbf1^\top/v^2\succeq0$ by Cauchy–Schwarz. If needed scale $d^0$ up by $\max(1,2s\max_e a_e^0/\beta_e)$ and recompute $a^0$ and $v_0$. This scaling is inactive at sufficiently large $n$. Generate independent $X_e\sim{\rm Ga}(\alpha_e,\beta_e-sa_e^0)$, denoting this proposal by $q$. Accept with probability

$$
A(X)=e^{-s[J(X)+T(B)]},\qquad
J=\sum_i g(d_i/d_i^0)-g(v/v_0),\qquad g(t)=t-1-\log t .
$$

Here $J\ge0$ is the tangent loss. The joint density of a proposed vector and success is the desired unnormalized density divided by

$$
U_s=\exp\{s[F(d^0)+1-D]\}\prod_e\left(\frac{\beta_e}{\beta_e-sa_e^0}\right)^{\alpha_e}.
$$

Thus $\Pr(\text{accept})=Z_s/U_s$. This also supplies an unbiased evidence estimate from the average of a **fixed** number of attempt indicators times $U_s$. A reciprocal stopping-time estimate need not be unbiased.

### The spectral decision without a log determinant

First test $J$ with an exponential clock of rate $s$. On passing, a new clock is independent by memorylessness. Obtain any certified $\|B\|_2\le\rho<1$ as below. Define

$$
r(z)=\int_0^1\frac{t}{1-tz}\,dt
=\frac{-\log(1-z)-z}{z^2},\quad r(0)=1/2,\qquad
l=r(-1),\quad h=r(\rho).
$$

The function is increasing. Put $b_i=B e_i$, $p_i=\|b_i\|^2$, $M=\sum p_i=\|B\|_F^2$, and $z_i=b_i/\sqrt{p_i}$ for $p_i>0$. Then

$$
T=\sum_i p_i z_i^\top r(B)z_i,\qquad lM\le T\le hM.
$$

1. Test the factor $e^{-slM}$ with the residual clock. If $M=0$, accept.
2. Draw $N\sim{\rm Pois}(sM(h-l))$. At each of these points sample $i$ with probability $p_i/M$ and a fresh $H$ uniformly on $[l,h]$.
3. Reject at the first $H<z_i^\top r(B)z_i$. If none hits, accept.

If all points are examined, the mean number of hits is $s(T-lM)$. Poisson thinning gives the missing factor exactly, following the general principle in [Beskos et al., Poisson estimator](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/DiffusionEst/BeskosRobertswDisc.pdf#page=14). The specific ingredient here is a **bounded, positive** score for the nonstationary logarithm, together with a way to decide a hit without evaluating that score.

Start with $z=z_i$. At iteration $j=0,1,\ldots$ compute $w=Bz$ and add $\|z\|^2/(2j+2)+z^\top w/(2j+3)$ to a running sum. The omitted part is between zero and $h\|w\|^2$. Compare $H$ with this interval, continuing with $z=w$ only when unresolved. To verify the bound, expand the integral for $r$ through degree $2j+1$. The remainder at scalar $\lambda$ is $\lambda^{2j+2}\int_0^1 t^{2j+3}/(1-t\lambda)\,dt$. Apply the spectral theorem. After $j+1$ products the interval length is at most $h\rho^{2j+2}$. A uniform threshold therefore requires $O(1)$ products when $\rho$ is bounded away from one. Conditioning on earlier indecision is unnecessary because the continuation event lies in the corresponding deterministic interval.

### Why the cost includes setup

For $P=D_x^{-1}W$, use a threshold $t/n$ and compute

$$
\delta(t)=2\min_i\sum_j \min(P_{ij},t/n)-t.
$$

Any two rows overlap by at least $\delta(t)$, since $\min(a,b)\ge\min(a,r)+\min(b,r)-r$. So $P$ contracts the oscillation of a real vector by a factor at most $1-\delta(t)$. Apply this to its real nonconstant eigenvectors to bound $\|B\|_2$. Try $t=.5,.08,t_*$, accepting a certificate when $\delta\ge t_*/4$. The Frobenius norm can further tighten the bound. If certification fails use a grounded Cholesky comparison **on that proposal**. Discarding it would change the law.

Take $\eta=\exp(-1-\log(8)/a)$ and $t_*=\eta c/(8 C)$. Under $q$, $\Pr(X_e<\eta c)\le(e\eta)^a\le1/8$ by the Gamma Laplace transform. Each mean is at most $2C$, and the Gamma mgfs are uniformly bounded in a fixed neighborhood of zero. Independence along each row and Chernoff bounds imply that except on a set of probability $O(n e^{-c' n})$, every row has at least $3n/4$ entries above $\eta c$ and degree at most $4Cn$. Thus $\delta(t_*)\ge t_*/2$. On this event $M\le O(n^{-2})\sum_e X_e^2$ by the lower degree bound, and always $M\le n$. Hence $E_q M=O(1)$. The expected number of matrix–vector products is bounded, and the cubic fallback costs $o(1)$ in expectation. Building the proposal, degrees, certificate, row masses and any matrix–vector product costs $O(n^2)$.

Finally $\sum_i E_q(d_i/d_i^0-1)^2=O(1)$ by independence and the $O(1/n)$ relative shift in each mean. On the high-probability event the ratios lie in a fixed compact subinterval of $(0,\infty)$, so there $J$ is bounded by a constant times that sum of squares before expectation. Also $T\le hM$. Markov's inequality yields a fixed positive probability of $J+T=O(1)$, hence $\inf_n E_q A>0$ for large $n$. Restarting costs **$O(n^2)$ expected work and $O(n^2)$ memory from the first draw**. Producing the requested $m$ distinct coordinates already costs $\Omega(n^2)$.

The same outer test works for a split $s=k+f$ by tilting rates only by $fa^0$ and sampling the $k$ factor with those rates using Section 3. Given the resulting ordered trees, the Gamma shapes increase by counts $0\le j_e\le k$ with $\sum_e j_e=kD$. Replace $C$ in $t_*$ by $C(1+k/a)$ for the row bound. The sum of additional degree shifts is $O(n)$, hence the squared normalized shifts still sum to $O(1)$. Conditional on any path the preceding cost and acceptance argument survives. Direct sampling with the full $s$ is simpler but can have a much worse constant.

## 2. Why a product approximation is a serious rival

Let $h_e=\mu_e b_e^\top Q(\mu)^{-1}b_e$ be the inclusion probability at the untilted means, with $b_e$ now the grounded incidence vector, and put $V=\sum_e h_e^2/\alpha_e$. Under the same dense assumptions I obtain

$$
\log Z_s=s\log\tau(\mu)+\tfrac12s(s-1)V+O(n^{-1}),\qquad
\chi^2(P_s\Vert q)=O(n^{-1}),\qquad
\|P_s-q\|_{\rm TV}=O(n^{-1/2}).
$$

In $V$ one may replace $h_e$ with $c_e=\mu_e a_e^0$ at the same asymptotic accuracy. This gives a quadratic approximation to the **normalized ratio** $Z_s/\tau(\mu)^s$. Evaluating $\tau(\mu)$ for an unstructured graph still costs a determinant in that formula. This expansion supplies no finite-$n$ certified error bar.

**Proof.** The leverage bracket in Section 3 gives $h_e=O(1/n)$ and $h_e-c_e=O(n^{-2})$. Write $v_e=\sqrt{\mu_e}Q(\mu)^{-1/2}b_e$, $P_e=v_ev_e^\top$, $\sum P_e=I$, $t_e=X_e/\mu_e-1$ and $H=\sum t_e P_e$. Under $q$, $E t_e=O(n^{-1})$, $\mathrm{Var}(t_e)=1/\alpha_e+O(n^{-1})$ and fourth moments are uniformly bounded. With $T_0=F(d^0)+1-\log\tau(\mu)$ and $R=\sum(c_e-h_e)t_e$, the exact loss is

$$
J+T=T_0+\mathrm{tr}\,[H-\log(I+H)]+R .
$$

Here and for the rest of the expansion take $n$ sufficiently large that the degree anchor is unscaled. We have $T_0=O(1)$ by the deterministic degree and row-overlap bounds at $\mu$, and $E R^2=O(n^{-2})$. The following moment details control the singularity of the logarithm.

* Set $M_0=E H$, $Y=H-M_0$. Then $\|M_0\|=O(n^{-1})$. With $K_{ef}=(v_e^\top v_f)^2$, we have $\sum_f K_{ef}=h_e$, $\sum K_{ef}=D$ and $\max K_{ef}=O(n^{-2})$. Thus $E\,\mathrm{tr}\,Y^2=V+O(n^{-1})$, and expanding the centered quadratic form gives $\mathrm{Var}(\mathrm{tr}\,Y^2)\le C_1\sum K_{ef}^2=O(n^{-1})$. The deterministic addition $\mathrm{tr}\,M_0^2=O(n^{-1})$ and mixed term with variance bounded by $C_2\|M_0\|^2\sum h_e^2$ give the same estimates for $H$.
* $|E\,\mathrm{tr}\,Y^3|\le C_3\sum h_e^3=O(n^{-1})$ since only repeated indices survive. In the fourth moment, the two-pair contractions are bounded by $h_e h_f K_{ef}$ or $K_{ef}^2$, and the all-equal contraction by $h_e^4$. Summing gives $E\,\mathrm{tr}\,Y^4=O(n^{-1})$. Adding $M_0$ preserves both orders, by cyclicity and $\|M_0\|E\,\mathrm{tr}\,Y^2$ for the cubic and the Schatten 4-norm triangle inequality for the fourth.
* Restrict to $\|H\|\le1/2$ and $\mathrm{tr}\,H^2\le K$ with fixed $K>\sup V+1$. The excluded probability is $O(n^{-1})$ by the fourth moment and Chebyshev. On the retained set the trace loss is $\mathrm{tr}\,H^2/2-\mathrm{tr}\,H^3/3+O(\mathrm{tr}\,H^4)$. Omitting the bad set changes $E\,\mathrm{tr}\,H^2$ by $O(n^{-1})$ using its variance bound and Cauchy–Schwarz. For the cubic use $|\mathrm{tr}\,H^3|\le\sqrt{\mathrm{tr}\,H^2\,\mathrm{tr}\,H^4}$ on the excluded set. The same inequality bounds its retained second moment by $K E\,\mathrm{tr}\,H^4$. The fourth-order remainder is bounded there.
* Consequently the loss minus $T_0+V/2$, multiplied by the retained-set indicator, has mean and second moment $O(n^{-1})$. Taylor-expand $e^{-s x}$ between the two nonnegative losses, with bounded derivatives, and use $0\le A\le1$ on the excluded set. This gives $E_q A=e^{-s(T_0+V/2)}+O(n^{-1})$ and $\mathrm{Var}_q A=O(n^{-1})$. Since $dP_s/dq=A/E_q A$, the divergence and TV bounds follow. Finally $\sum c_e=D$ and $\log U_s=s(F(d^0)+1)+s^2V/2+O(n^{-1})$ by the scalar Gamma mgf expansion. Combine with $\log E_q A$.

For homogeneous means and shape $\alpha$, $h_e=2/n$, $V=2(n-1)/(n\alpha)$ and $T_0\to0$, so acceptance tends to $e^{-s/\alpha}$. A proposal that is close in TV can still have low rejection efficiency. This distinguishes the price of an envelope from the difficulty of approximate inference.

[Independent importance experiment](approximation.csv) on homogeneous exponential edges, with full determinants and $q$-distributed proposals. Columns below report the sample mean of $A$, the plug-in estimate $\tfrac12\operatorname{mean}|A/\bar A-1|$ and the relative importance sample size $\bar A^2/\overline{A^2}$. These diagnostics use the true weights and are **estimates**, especially unstable in the smallest high-power case.

| $n$ | $s$ | Proposals | Mean acceptance probability | TV estimate | Relative ESS |
|---:|---:|---:|---:|---:|---:|
| 16 | 4 | 6,000 | $1.13\,10^{-6}$ | .922 | .003 |
| 64 | 4 | 2,400 | .00265 | .312 | .566 |
| 512 | 4 | 256 | .0143 | .0559 | .9815 |
| 512 | 0.5 | 256 | .6064 | .0054 | .9998 |

The uncorrected product needs only the independent Gamma draw. Exact importance weights in this experiment cost a determinant. The stronger TV statement is useful precisely because it concerns the unweighted product. When $s$ grows with $n$ the proof gives no uniform guarantee.

## 3. Refereeing and improving the sequential generator

### What survives review

For integer $k=s$, expanding the matrix-tree polynomial produces ordered paths of $k$ trees with mass $\prod_e(\alpha_e)_{j_e}/\beta_e^{j_e}$ and independent conditional shapes $\alpha_e+j_e$. The original backward tilt, acceptance identity, second-moment bound and complete-graph complexity survive my audit. The same mass argument works for a full-row-rank real design by Cauchy–Binet, adding squared basis determinants to the base law. The graph walk cost and the following local leverage bracket use extra graph structure.

For clarity, let $w_k=\mu$, $w_{\ell-1}=w_\ell\exp(t_\ell)$ elementwise. At each stage draw from the tree law with weights $\widehat w=w_\ell(1+j/\alpha)$ after a test with probability

$$
A_\ell=\frac{\tau(\widehat w)}{\tau(w_\ell)}e^{-t_\ell^\top j}.
$$

Counts are taken **before** the tree. Each earlier edge occurrence is charged once in every subsequent tilt, so the extra factors cancel identically. Accepted mass per attempt equals path mass divided by $\prod_\ell\tau(w_\ell)$ for any deterministic choice making every $A_\ell\le1$.

The original $t=h/\alpha$ uses $\log\det(I+B')\le\mathrm{tr}\,B'$ for the whitened positive increment $B'$. Ignoring rejection, the next-edge probability is bounded by $h_e(1+j_e/\alpha_e)$ by inverse monotonicity. Conditional negative correlation via the [Burton–Pemantle determinant](https://arxiv.org/abs/math/0404048) ensures the same product bound for two distinct indicators. Expanding $(j_e+I_e)(j_f+I_f)$ propagates $E j_e j_f\le m_e m_f$ for $e\ne f$ with $m'_e=(1+h_e/\alpha_e)m_e+h_e$. Squaring one count similarly gives the issue's $s'_e=(1+2h_e/\alpha_e)s_e+(2h_e+h_e/\alpha_e)m_e+h_e$. The diagonal and off-diagonal sums of $K$ from Section 2 are $h_e^2$ and $h_e(1-h_e)$. Using $2xy\le x^2+y^2$ on the off-diagonal part bounds $E\,\mathrm{tr}(B'^2)/2$ by the stated gap increment. Jensen over a **full proposal path**, not over surviving prefixes, then proves the stated evidence interval.

### Discrete tilt and quadratic setup

Hadamard applied in edge space improves the admissible tilt. Given any upper bounds $u_e\ge h_e$ at $w_\ell$,

$$
\frac{\tau(\widehat w)}{\tau(w_\ell)}
\le\prod_e(1+h_e j_e/\alpha_e)
\le\prod_e(1+u_e/\alpha_e)^{j_e}.
$$

The first step uses $\det(I+VV^\top)=\det(I+V^\top V)$ for columns $\sqrt{j_e/\alpha_e}\,v_e$. The second uses integer counts. Choose $t_e=\log(1+u_e/\alpha_e)$. At fixed $w$ the exact-diagonal choice $u=h$ always improves the single-step envelope. Across changed backward sequences monotonicity would require extra proof. For $k=2$ only one stage changes, so the global envelope improves too.

To skip all mandatory inversions, let $W$ now contain stage weights $w$, $d_i$ their degrees, $L=D_w-W$, $b=e_i-e_j$ ungrounded and $\gamma=n\min w$. Define

$$
l_e=w_e(1/d_i+1/d_j-2w_e/(d_i d_j)),\quad
r_i^2=\sum_j W_{ij}^2/d_i^2-1/n,\quad
u_e=\min\{1,l_e+w_e(r_i+r_j)^2/\gamma\}.
$$

Then $l_e\le h_e\le u_e$. Indeed $y=D_w^{-1}b$ has residual $b-Ly=Wy$ of sum zero. Completing the square gives $b^\top L^+ b=2b^\top y-y^\top Ly+(Wy)^\top L^+(Wy)$. The first two terms give $l_e/w_e$. The residual is a difference of two normalized columns each within $r_i$ or $r_j$ of the uniform vector. Use $L\succeq\gamma I$ on the zero-sum subspace. This is related to [von Luxburg, Radl and Hein's inverse-degree resistance estimates](https://www.jmlr.org/papers/volume15/vonluxburg14a/vonluxburg14a.pdf). The explicit residual matters because an uncontrolled approximation could bias rejection.

With $z_e=w_e j_e/\alpha_e$, $b_i'=\sum_{e\ni i} z_e$, the modified fast screen is

$$
\log A_\ell\ge
\sum_e j_e(l_e/\alpha_e-t_e)
-\frac{\sum_i(b_i')^2+2\sum_e z_e^2}{2\gamma^2}.
$$

This follows from $\log(1+x)\ge x-x^2/2$ and the squared Frobenius norm of the **ungrounded** increment Laplacian. If the screen is inconclusive, factor both matrices using the same uniform, caching the base factor's log determinant. The first tree needs no test or factorization.

For fixed $k$, stage weights stay between constants since $u_e\le1$. Thus $u_e=O(n^{-1})$, $u_e-l_e=O(n^{-2})$, and the first term in absolute value is $O(1/n)$ since $\sum j_e=O(n)$. The count recursions give $E j_e^2=O(1/n)$ and $E j_e j_f=O(1/n^2)$ for distinct edges. The numerator of the second term has expectation $O(n)$ by counting $O(n^2)$ edges and $O(n^3)$ incident pairs. Rejection and fallback both have probability $O(1/n)$. Expected cubic work is quadratic. With [Wilson walks](https://www.cs.cmu.edu/~15859n/RelatedWork/RandomTrees-Wilson.pdf), an $O(n^2)$ transition table and $O(n\log n)$ expected walk steps at $O(\log n)$ per neighbor search suffice, by the hit probability $\Omega(u/n)$ for a tree of size $u$. This yields **$O(Sn^2)$ expected cost for $S\ge1$ independent vectors**. Evaluating the original deterministic evidence bound still requires deterministic base log determinants.

A useful extension for acceptance alone is $-\log\Pr(\text{success})=O((k^2+k^3)/n)$ for $k=O(n^{1/3})$. While $w\le2C$ we have $u=O(1/n)$ uniformly, so $k$ multiplicative updates stay below $2C$ for large $n$ by induction. At step $\ell$ the count bounds are $O(\ell/n)$ for the first two moments and $O(\ell^2/n^2)$ for distinct products. Apply the screen and Jensen over full paths and sum. This does **not** make $k$ walks cost a constant, and the bound can be loose.

The [enumeration](checks.txt) on an irregular $K_4$ at $k=3$ highlights the trade. Exact success probabilities were .38979 for #17, .72711 for the discrete tilt with exact $h$, and .21631 with the local bracket. The last scheme has cheaper setup, with no universal acceptance advantage.

### Sparse control and a complementary construction

A bridge has fixed multiplicity $k$ and is removed analytically. Even a **bridgeless** cycle defeats both primal tilts for $k=3$. Switch to the complement polynomial

$$
\tau(x)=\left(\prod_e x_e\right)\tau^*(1/x),\qquad
\tau^*(w)=\sum_T\prod_{e\notin T}w_e .
$$

Write $r=m-n+1$. The first factor to power $k$ moves every shape to $\alpha_e+k$. With $j_e$ previous **omissions**, the next inverse moment ratio is $\widehat w_e=\beta_e/(\alpha_e+k-1-j_e)$ and the base $w_e=\beta_e/(\alpha_e+k-1)$. Let $p_e$ be the base probability of omission in a primal tree weighted by $1/w$. The complement of a projection determinant is again a projection determinant, so

$$
1\le\frac{\tau^*(\widehat w)}{\tau^*(w)}
\le \prod_e[1+p_e j_e/(\alpha_e+k-1-j_e)]
\le \exp\big(\|p\|_\infty r(\ell-1)/a\big).
$$

Divide that ratio by the last exponential for the continuation probability, then sample a tree with weights $1/\widehat w$. At success draw independent Gamma shapes $\alpha_e+k-j_e$. Cancellation as before gives the exact law. Success is at least $\exp[-\|p\|_\infty r\binom{k}{2}/a]$. Even replacing $\|p\|_\infty$ by one gives a size-independent bound for fixed excess. A rank-$r$ representation is obtained by reducing the grounded incidence matrix in a tree basis to $[I\, C]$ and taking $[-C^\top\, I]$. Complementary maximal minors agree in absolute value, so the low-rank Gram determinant evaluates $\tau^*$. A weighted orthonormal basis and successive projection updates sample omissions in $O(mr^2)$ operations for $r>0$, with a fundamental cycle matrix constructible in $O(mr)$ by traversing the $r$ paths. The original Cauchy–Binet argument justifies each update by conditioning on the selected column. Only the analytic cycle result was tested. A general sparse implementation remains to be built.

For a cycle at unit shapes and rates put $p=1/n$, $h=1-p$ and $z=(1-p)(1-2p)/27+3p(1-p)/18+p^2/6$. The three terms account respectively for all distinct, exactly two equal and all equal omissions. Thus $Z_3=n^3\,6^n z$. The old, discrete and complementary success probabilities are respectively $6^n z e^{-3(n-1)h}$, $6^n z/(1+h)^{3(n-1)}$ and $27z e^{-3p}$. At $n=64$ these are **$3.81\,10^{-33}$, $1.35\,10^{-8}$ and .9770**. At $n=8$ the audit also sums the 512 omission triples explicitly. The dual remedy does little for a sparse grid with $r=\Theta(n)$.

## 4. A correction to the two-type integration route

For four fields one can square the tree polynomial after centering each edge. Independence leaves just the matched subsets,

$$
E\tau(X)^2=\sum_{F\ {\rm forest}}\tau(G/F;\mu)^2\prod_{e\in F}\mathrm{Var}(X_e).
$$

This is fundamentally an overlap calculation. [Dong and Ge](https://arxiv.org/abs/2103.05294) give the prescribed-forest count in the complete bipartite case, [the multipartite extension](https://doi.org/10.1002/jgt.22954) covers further such counts, and [Bóna, Burghart and Wagner](https://arxiv.org/abs/2501.18570) analyze tree intersections including the classical Poisson limit. [Durfee et al.](https://arxiv.org/abs/1705.00985) use overlap and leverage calculations for determinant-preserving sparsification. General squared principal-minor sums face [hardness results](https://arxiv.org/abs/2111.14148), which do not imply hardness for this structured graph problem.

One can remove the signed cancellation noted in the earlier recurrence and reduce its formal arithmetic cost. Take group sizes $A,B$, class means $a,b,c>0$ and variances $u,v,w>0$ in order AA, AB, BB. Set $d=Aa+Bb$, $e=Ab+Bc$, $H=Ad+Be$ and $s_{pq}=pd+qe$ for a component containing $p,q$ vertices. The old contracted tree weight has factor $1+\sum_C(ac-b^2)pq/(b s_{pq})$. To verify it, let $X$ have rows $(p,q)$, $W$ be the two-by-two matrix of class means, and $s=X(d,e)^\top$. The contracted Laplacian is $\operatorname{diag}(s)-XWX^\top$. Adding $ss^\top/H$ gives determinant $H\tau(G/F)$ and reduces the update to rank at most one since $W-(d,e)^\top(d,e)/H$ kills $(A,B)^\top$. The determinant lemma gives the tree weight $b\prod_C s_C/(de)$ times the stated factor.

Distribute the one as $\sum_C s_C/H$. Each component now contributes the **nonnegative** quantity

$$
h_{pq}=\frac{s_{pq}}H+\frac{(ac-b^2)pq}{b s_{pq}}=
\frac{d^2p^2+e^2q^2+pq(abA^2+2acAB+bcB^2+acH/b)}
     {H s_{pq}} .
$$

This works even for $ac<b^2$. Define bivariate series, excluding $(0,0)$,

$$
G_j=\sum_{p,q}\frac{x^p y^q}{p!q!}
\frac{v(pu+qv)^{p-1}(pv+qw)^{q-1}s_{pq}^2}{d^{2p}e^{2q}}h_{pq}^j .
$$

The first three factors in the numerator before $s_{pq}^2$ count the internal tree by the same contraction identity on singleton components. When one class is absent the expression reduces to the usual one-class tree weight. By the labelled set construction the squared factor marks one component twice or an ordered pair of distinct components. Therefore

$$
\frac{Z_2}{\tau(\mu)^2}=A! B!\,[x^A y^B]\,e^{G_0}(G_2+G_1^2).
$$

The previous recurrence uses $O(A^2B^2)$ operations. Formal Newton doubling in **total degree**, truncating also modulo $(x^{A+1},y^{B+1})$, gives $\widetilde O((A+1)(B+1))$ arithmetic with padded bivariate convolutions. Specifically update $E\gets E(1+G_0-\log E)$ from $E=1$. Compute the log by applying the Euler operator $x\partial_x+y\partial_y$ to $E$, multiplying by the Newton reciprocal of $E$, then dividing each nonconstant coefficient by total degree. Each step doubles the correct order. This adapts [standard fast series methods](https://arxiv.org/abs/0911.3110). The claim concerns a field of characteristic zero supporting fast multiplication. It says nothing about bit growth or floating-point FFT conditioning. Only the small direct series calculation ran. Two $K_5$ cases including $ac-b^2=-15.96875$ matched 15,625 pairs each to relative error below $3\cdot10^{-16}$. Continuous observations usually destroy exact type symmetry.

## 5. End-to-end evidence and practical limitations

### A fully observed field and a strong same-proposal comparison

I used R's [Maunga Whau elevation grid](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/volcano.html) at strides 6, 3 and 2 along each axis. Subtract the last height and divide by 25. Take an exponential prior with mean $(.25+\exp(-d_{ij}/20))/n$ in original grid-cell distances. This is a declared **computational stress test** with a single real field. A complete graph with a nonzero long-distance floor and independent edge priors is a modeling choice. It does not establish that learning all these terrain interactions is scientifically useful.

Median single-thread **process seconds per run**, three independent seeds, including setup, table construction, all restarts, linear solves and returned Gamma vectors. Every method sees the same shape and rate arrays. Generating data, reading R, common sufficient statistics and the radial validation are excluded. `full` uses the same $J$ screen and a Cholesky test of $T$. `screen` also compares $T$ against $lM$ and, for $M<1$, $r(\sqrt M)M$ before factoring. `tangent` is the usual log-determinant tangent at $\mu$, with a positivity repair if needed. `optimized` iterates $y_e=(\alpha_e+s h_e(y))/\beta_e$ to tolerance $10^{-10}$ or 100 steps, charging every solve. These two tangents also generate independent outputs. The Poisson and Cholesky degree methods have identical mathematical acceptance probabilities.

| Sites | Edges | Draws/run | Poisson | Full | Screen | Tangent | Optimized |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 165 | 13,530 | 80 | .138 | .105 | .106 | .109 | .131 |
| 609 | 185,136 | 25 | .601 | .601 | .535 | .717 | .834 |
| 1,364 | 929,566 | 12 | 1.006 | 1.385 | 1.396 | 1.740 | 2.651 |

At the largest size the Poisson runs used **63 attempts, 21 matrix–vector products and zero factorizations for 36 accepted draws**. Full Cholesky used 59 attempts and 45 factorizations. Poisson run totals ranged from .960 to 1.444 s. The crossover is suggestive and noisy. It does not establish general superiority. At 165 sites Cholesky won. The three seeds share the data, and no timing-selected hyperparameters enter the algorithms.

For a second comparison I simulated heterogeneous prior means log-uniform on $[e^{-0.6},e^{0.6}]$, latent Gamma conductances and Gaussian fields on those graphs. All tree methods use the same weighted Wilson code. I skipped the original's unnecessary first-stage factorization and cache the local method's denominator on the first inconclusive comparison. The following are medians, with total accepted/attempted paths pooled over seeds in parentheses.

| Sites, fields, shape | Draws/run | Original | Exact diagonal | Local bracket |
|---|---:|---:|---:|---:|
| 64, 8, .5 | 10 | .146 (30/295) | .087 (30/144) | .081 (30/128) |
| 128, 8, 1 | 24 | .134 (72/102) | .124 (72/87) | .144 (72/92) |
| 256, 8, 1 | 18 | .266 (54/70) | .258 (54/64) | .232 (54/60) |
| 600, 4, 2 | 8 | .216 (24/24) | .225 (24/24) | .201 (24/24) |

At 128 sites the unsplit tangent took 3.008 s. Comparing only to that method would exaggerate the contribution. For nine fields on 160 sites the old integer generator plus optimized fractional tangent took .255 s for 16 draws, the local/Poisson split .254 s, and the local/screen split .240 s. For five fields on 400 sites the direct Poisson method took .201 s for 12 draws versus .310 s for the local/Poisson split. The best constants depend on the regime. [Every per-seed result](times.csv) retains setup, factors, solves, walks, Poisson points actually tested, matrix–vector products and fallback counts. No budget failures occurred.

### Published application and a falsifying rival

[Kim and Gao, equations 18–22](https://jmlr.org/papers/volume21/19-123/19-123.pdf#page=8) face exactly a **half-power** determinant in a conditional selector update. Given a field, noise scale one, selector prior $\eta$ and two precisions $1,R$, the strong-edge log odds before the determinant are $b_e=\operatorname{logit}\eta-(R-1)(y_i-y_j)^2/2$. Their variational update on a complete graph adds $\log(R)/n$ from a Jensen lower bound. The present degree tangent instead adds $(R-1)a_e^0/2$ and applies an exact correction. Here $d^0$ uses the pre-determinant Bernoulli means. Bounded positive precisions permit the same direct algorithm, since the proposal is just an exponential tilt of the local measures. For fixed $R$, degree concentration, row overlap and finite second moments suffice in the quadratic proof. This solves a **conditional update**. Joint sampling of field, scale and selectors requires further work.

A better rival in a high-contrast, few-strong-edge example comes from Hadamard at the all-weak graph. Each selected edge contributes at most $1+2(R-1)/n$ multiplicatively to the determinant by the same edge-space inequality as Section 3. Thus add $\frac12\log(1+2(R-1)/n)$ to each log odds. The exact correction is a determinant ratio on the selected subset, cheap when few edges are strong.

I enumerated all 32,768 selector configurations on six fixed elevations $(100,155,167,172,114,94)$ from the grid, centered at 94 and divided by 25, with $\eta=.1$. The degree and Hadamard TV columns concern uncorrected product proposals. The Jensen column measures the published variational update. Both acceptance probabilities come from exact finite sums in double precision.

| $R$ | Jensen TV | Degree TV | Hadamard TV | Degree acceptance | Hadamard acceptance |
|---:|---:|---:|---:|---:|---:|
| 2 | .0091 | .0058 | .00068 | .944 | .99927 |
| 16 | .1001 | .3465 | .00124 | .431 | .99874 |
| 64 | .1050 | .9734 | .000006 | .000128 | .999994 |
| 256 | .0050 | .999996 | $<10^{-12}$ | $2.03\,10^{-34}$ | ≈1 |

I generated 8,000 corrected selector vectors at each of $R=2,8,16$. All strong-edge counts agreed with enumeration within one estimated standard error. For $R=64,256$ I used enumeration alone. [Results](binary.csv) rule out an application-wide preference for the degree method. The discrete Hadamard alternative is especially attractive when the field rules out nearly every strong edge. On dense active subsets it can have a loose exponential envelope.

## 6. Referee decision

* **Correctness.** The original argument works within its assumptions. The two independent advances are the spectral rejection test for all $s>0$ and the local leverage bracket for integer powers. I would ask a second referee to check the uniform moment expansion and the behavior of rare failures in certified arithmetic. The low-rank complementary sampler and fast series algorithm have proofs here and small special-case checks, without general production implementations.
* **Priority.** Treat the matrix-tree expansion, overlaps, transfer currents and tree samplers as established. The [OpenAI forest manuscript](https://github.com/openai/math/blob/main/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/build/sections/response.tex#L38-L138) uses the negative square and inclusion minors that motivate the earlier work. No infinite-graph IID theorem is needed. [Janson's spanning tree counts](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/numbers-of-spanning-trees-hamilton-cycles-and-perfect-matchings-in-a-random-graph/09FDBF0DCE75F834AEBD831B156753D5) give important precedent for lognormal behavior in random graphs. They do not on their own establish this heterogeneous Gamma posterior comparison. [Lyne et al.](https://arxiv.org/abs/1306.4032) discuss stochastic log determinant exponentiation in Gaussian fields, allowing signed estimates. [Ellam et al.](https://arxiv.org/abs/1709.03312) use a Gaussian auxiliary variable and MCMC. The proposed distinction is a bounded rejection **decision**, its expected cost from a cold start and an explicit full-law approximation for this model. I found no direct match in the papers checked. Priority remains open after this limited search.
* **Usefulness.** The real-field experiment establishes feasibility, and Kim–Gao gives a genuine conditional inference problem. Neither demonstrates a scientifically valuable reduction in posterior uncertainty for a dense network with one or a few readings. [Laplacian precision estimation](https://proceedings.mlr.press/v151/pavez22a.html) is a real problem, but a point estimator has a different target. Fixed field count and a uniformly dense precision are important constraints. Exact independent draws could serve as reference calculations for testing approximations or as conditional updates. Flexible heavy-tailed local priors, sparse grids, many fields, numerical certification and cost against mature posterior software remain open.
* **Publication fit.** Pursue for a specialist venue such as *Statistics and Computing* or *Journal of Computational and Graphical Statistics*. Lead with how the exact decision works and when it is worth paying for. Keep counting as background. The evidence so far does not justify a general-purpose performance claim or a leading-journal recommendation.

**Decisive falsifier.** On any positive complete input, one row comparison that provably disagrees with the eigendecomposition away from numerical tolerance, or a proposed local leverage upper bound below the true leverage, breaks exactness. A sequence with common fixed $s,c,C,a$ and unbounded $n\,\chi^2(P_s\Vert q)$ would disprove the approximation theorem. The adverse selector sequence increases contrast and thus tests a different claim.

**Single strongest next study.** Run a preregistered, equal-CPU conditional inference comparison on a real replicated spatial data set with measured noise and held-out fields. Compare the degree sampler, screened Cholesky, the discrete Hadamard alternative where applicable and the uncorrected product on posterior predictions for the same specified model. Require a prediction or tail probability for which the correction materially matters **and** establishes a repeatable cost advantage. Failure would make this primarily a specialized sampling theorem.

## 7. Reproduction

From this directory, the fast audit uses no network, R or previous study code. It took about 2.1 s here. It recomputes 4,096 ordered paths per law, probes 474 spectral decisions within $10^{-7}$ of an independent eigendecomposition, forces the bottleneck fallback, tests 4,000 draws each at powers $.5$ and $2.5$ against two orders of triangle product quadrature, checks the cycle and two-type formulas and audits saved rows. The target density's homogeneity also makes $\sum_e\beta_e X_e$ Gamma with shape $\sum_e\alpha_e+sD$ and rate one. That is a useful scale check, but cannot detect a wrong tree law by itself.

```bash
python3 -B check.py
```

Full reproduction used Python 3.14.10, NumPy 2.5.5, SciPy 1.17.0 and base R with `Rscript` for `datasets::volcano`. Run sequentially. The sampler fixes numerical-library thread counts to one before imports. Peak resident memory of the timing run was about 185 MiB on this host. Timing and final floating-point digits vary by machine.

```bash
python3 -B study.py times > times.csv
python3 -B study.py approximate > approximation.csv
python3 -B binary.py > binary.csv
python3 -B check.py > checks.txt
```

The analytic constructions have no iteration caps. The reference code raises on exhausted budgets or a comparison still undecided after 10,000 products. It never returns a failed proposal. Exact numerical simulation with interval rounding and random-bit accounting would require a separate implementation.
