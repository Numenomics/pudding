# How often can a sparse Gaussian proposal reuse a parent?

**Decision — pursue for a specialist venue.** I would decline a leading general-statistics submission in its present form. The three claims in [the draft](../../experiments/memory/proof.md) survive my checks under the stated fixed-graph and iid assumptions. I get a stronger result. At the critical spike, the full leading constant on a given graph depends on its distribution of outdegrees. Reusing the same parent about $\sqrt{n(b+1/2)}$ times starts to cost a nonvanishing amount if enough edges are affected. A few exceptionally popular parents are harmless if they account for a vanishing share of the edge budget.

**The practical objection is severe.** One shared random bit gives **96.7883%** population importance ESS at the second-moment threshold, independently of dimension, with no parent coordinates in either component. I prove this constant is asymptotically best among all two-component product mixtures. The paper's restrictions exclude that bit. A deterministic allocation of draws to the two proposals also works with mixture weights. The useful claim concerns the expressive cost of one fixed conditional factorization. It gives no general lower bound on computer memory, sampling time, or the accuracy of estimating a particular integral.

[Independent solver](stars.py) · [76 fits](results.csv) · [Audit](check.py) · [Saved check](checks.txt) · [Subject's moving-average argument](../../experiments/memory/moving.md)

## A control that reverses the sampling recommendation

Write $w=\mathbf1/\sqrt n$ and $P=N(0,I+\beta ww^\top)$. At $\beta=1$ draw a fair sign, then independent coordinates with means all equal to that sign divided by $\sqrt n$ and unit variances. More generally let the mean vector be $\pm m w$, $m>0$. Orthogonal coordinates cancel in $p/q$. On $z=w^\top x$ the target is $N(0,2)$ and the proposal has density $\phi(z)e^{-m^2/2}\cosh(mz)$. Thus

$$
E_q W^2=\frac{e^{m^2/2}}{2\sqrt{2\pi}}\int_{\mathbb R}\frac{dz}{\cosh(mz)}
=\frac{\pi e^{m^2/2}}{2m\sqrt{2\pi}} .
$$

The minimum **within this family** is at $m=1$. The ESS fraction is $\sqrt{8/(\pi e)}$. The fourth moment is infinite, yet the weight law is independent of $n$, so every diverging iid pilot is consistent by the ordinary law of large numbers. In contrast each component alone has infinite second moment. For $\beta>1$ fixed, this particular mixture also has infinite second moment because a positive quadratic term eventually beats the linear tail correction. It gives no finite rejection envelope at $\beta=1$.

The draw needs one shared bit and $n$ normals. The weight requires a sum of the coordinates, which the target already needs. With equal deterministic allocations one uses the same marginal denominator, as in [Veach and Guibas, §3, balance heuristic](https://lightfield.stanford.edu/papers/combine/). The draws in that version have different laws. Symmetry gives identical laws for their weights. The two-component calculation uses the same known $w,\beta$ as the draft. If a continuous shared draw is allowed, adding $\sqrt\beta\,w Z$ to independent standard noise samples $P$ exactly. The fixed-graph result and both escapes should appear together.

## What one bit buys, even against arbitrary product densities

**A matching converse.** For the critical flat spike, allow any mixture of at most two products with arbitrary weights and arbitrary scalar densities depending on $n$. Even allow independence only across blocks of $o(n)$ coordinates, with arbitrary densities within blocks and a different partition in each component. Then

$$
\lim_{n\to\infty}\ \sup_q e^{-D_2(P\Vert q)}
=\sqrt{\frac{8}{\pi e}} .
\tag{A}
$$

The supremum uses a prescribed maximum block size $B_n=o(n)$, with $B_n\ge1$. The upper construction for the divergence is exact at every $n$. The converse is asymptotic. Here $U=w$, so every block has $\|U_B\|_F\le\sqrt{B_n/n}$. Structure connecting more than $B_n$ variables within a mixture component falls outside this converse.

### Reduction from high-dimensional block products to a location mixture

Fix a rank $p$, component count $K$, order $1<a<\infty$, $\ell=a/(a-1)$, positive definite $p\times p$ covariance $C$, and matrices $U=U_n$ with $p$ orthonormal columns. Let the target have law $P_n=N(0,I+U(C-I)U^\top)$. For every allowed partition of each mixture component assume $\max_B\|U_B\|_F\le\rho_n\to0$, where $U_B$ consists of the rows in a block. Allow at least one such partition for each component. Let $Q_n$ range over mixtures of at most $K$ products over those partitions, with arbitrary densities within blocks. The right side in the following identity uses arbitrary probability weights and shifts in $\mathbb R^p$ and can be infinite.

$$
\lim_n\inf_{Q_n} D_a(P_n\Vert Q_n)=
\inf_{\pi_j,z_j} D_a\left(N(0,C)\ \Big\Vert
\sum_{j=1}^K\pi_j N(z_j,I_p)\right).
\tag{B}
$$

For the easy direction take $N(Uz_j,I_n)$ components. Orthogonal coordinates cancel exactly. For the other direction take arbitrary proposals and pass to a subsequence realizing their lower limit. Pass to further subsequences so every weight and every component affinity $\int\sqrt{q_j\phi_n}$ to $\Phi_n=N(0,I_n)$ converges. Under $\Phi_n$ the likelihood ratio of $P_n$ depends only on $U^\top X$ and has a fixed integrable law. Hence every $\Phi_n$-negligible sequence is $P_n$-negligible.

For each component whose affinity goes to zero exclude the set where $q_j\ge\phi_n$. Its $\Phi_n$ probability and the component probability of its complement are both bounded by the affinity. Write $A_n$ for the union of excluded sets. Then $P_n(A_n)\to0$ and all such components give vanishing probability to $A_n^c$.

In any remaining component use its own partition. Put $\eta_B=\|\sqrt{q_{j,B}}-\sqrt{\phi_B}\|_2$ and $l_B=\|U_B\|_F$. Product affinity $\prod_B(1-\eta_B^2/2)$ stays bounded below, so $\sum_B\eta_B^2=O(1)$. Also $\sum_B l_B^2=p$ and $\max l_B\le\rho_n$. Clip $U_B^\top X_B$ radially to length at most $R_n l_B$, with $R_n=\rho_n^{-1/4}$, and call the result $Y_B$. A zero block contributes zero. The statistic $S_j=\sum_B Y_B$ differs from $U^\top X$ by $o_P(1)$ under $\Phi_n$ and therefore under $P_n$. Indeed the clipped errors are independent and centered under $\Phi_n$, and their total second moment is $O(\sum l_B^2/R_n^2)$ by the Gaussian fourth moment.

Under component $j$ the clipped blocks are independent. In any unit direction write $Y$ for the corresponding scalar projection in a block. By Cauchy applied to the difference of the densities factored through their square roots,

$$
\begin{aligned}
\sum_B |E_jY^2-E_\Phi Y^2|
&\le 2R_n^2\sum_B l_B^2\eta_B=O(R_n^2\rho_n)=o(1),\\
\sum_B |E_jY| &\le
\Big(\sum_B\eta_B^2\Big)^{1/2}
\Big(2\sum_B(E_jY^2+E_\Phi Y^2)\Big)^{1/2}=O(1).
\end{aligned}
$$

The sum of squared means is $o(1)$ because each absolute mean is at most $R_n\rho_n$. Thus the total covariance tends to $I_p$ and the mean vector is bounded. Extract subsequences so each mean tends to some $z_j$. The centered summands have norm at most $2R_n\rho_n\to0$. The triangular-array CLT gives $S_j\Rightarrow N(z_j,I_p)$ under that component. No moment assumption on the original proposal is needed.

A single test must handle **different partitions**. For a bounded nonnegative continuous $h$ use $H_n=\mathbf1_{A_n^c}\min_j h(S_j)$ over remaining components. If all were excluded, any positive constant on $A_n^c$ gives an arbitrarily large lower bound by sending that constant to infinity after $n$. The power-divergence inequality

$$
e^{(a-1)D_a(P_n\Vert Q_n)}
\ge aE_{P_n}H_n-(a-1)E_{Q_n}H_n^{a/(a-1)}
$$

is pointwise Young duality. Under the target the minimum converges in expectation to $E_{N(0,C)}h$. In each remaining component use $H_n\le h(S_j)$ and its CLT. The discarded components cost $o(1)$ for fixed $h$. This bounds the lower limit by the dual functional for the remaining Gaussian submixture. Giving missing probability to an arbitrary unit-covariance Gaussian can only weaken the lower bound. Now take the supremum over $h$, using bounded truncations of the continuous optimal density ratio raised to $a-1$. This proves (B), including infinite limiting costs.

In particular for $C=\ell I_p$ at the critical order, the limiting integral is a constant times

$$
\int_{\mathbb R^p}\left[\sum_j\pi_j e^{z_j^\top y-\|z_j\|^2/2}\right]^{1-a}dy .
$$

It is finite precisely when zero is **interior** to the convex hull of the positive-weight shifts. An interior ball gives exponential decay in every direction. A separating direction gives an infinite cylinder of fixed positive cross-section on which the integrand is bounded below. Thus the minimum number of components is **$p+1$** for bounded cost at $p$ equally critical delocalized spikes. A simplex suffices. If $C$ has even one eigenvalue above $\ell$, no fixed number of components keeps the cost bounded, by projection onto that coordinate and quadratic tail growth. This last result is about divergence to infinity, without a rate.

### Solving the asymmetric two-component problem

At $p=1,C=2,a=2$ finiteness forces shifts $A,-B$ with $A,B>0$. Give the first weight $w_0$ and put $x=B/(A+B)$. Integration after substituting the ratio of the two exponential terms, using $\int_0^\infty t^{x-1}/(1+t)\,dt=\pi/\sin(\pi x)$, gives

$$
E_qW^2=\frac{\pi}{2\sqrt{2\pi}}\,
\frac{e^{AB/2}\,w_0^{-x}(1-w_0)^{-(1-x)}}{(A+B)\sin(\pi x)} .
$$

At fixed $x$, minimize first in weight to get $w_0=x$, then in scale to get $AB=1$. The ratio to the symmetric cost is

$$
\frac{\sqrt{x(1-x)}\,e^{H(x)}}{\sin(\pi x)}\ \ge\ 1,\qquad
H(x)=-x\log x-(1-x)\log(1-x).
$$

Indeed $H(x)\ge\log(4\sqrt{x(1-x)})$ by differentiating the difference on $(0,1/2)$ and using $\log z\le(z-1/z)/2$ for $z\ge1$. Also $\sin(\pi x)\le4x(1-x)$, since $\sin(\pi y/4)\ge y/\sqrt2$ by concavity for $y=|1-2x|\le1$. Equality requires $x=1/2$. This proves (A). There is no finite-$n$ optimality claim for this mixture over all product factors.

## An independent dual proof for arbitrary normalized conditionals

Take $a>1$ finite, $s=a-1$, $\ell=a/s$, general $\Sigma\succ0$ and $P=N(0,\Sigma)$. In a fixed DAG let $J_i$ be the earlier parents. For any positive definite covariance $V$, write $T=N(0,V)$ and $v_i(V)=\operatorname{Var}_T(X_i\mid X_{J_i})$. For a proposal $q=\prod q_i$ of finite cost put $T_q\propto p^a q^{-s}$. Direct cancellation of log densities gives the **exact** gap

$$
D_a(P\Vert q)-L(V)
=\frac1s D_{\rm KL}(T\Vert T_q)
+\sum_i E_T D_{\rm KL}(T_{i\mid J_i}\Vert q_i),
$$

$$
2sL(V)=\log|V|-a\log|\Sigma|+s\sum_i\log v_i(V)
+a(n-\operatorname{tr}\Sigma^{-1}V).
$$

For integrability, the positive log of $q_i/T_{i\mid J_i}$ is bounded in expectation by one. Finite $D_a$ controls the opposite tail of the sum via the exponential moment with respect to $T$, including the Gaussian density change. Equivalently first use the KL chain of inequalities for extended expectations. A proposal vanishing on a set of positive Lebesgue measure has infinite cost.

Each $v_i$ is the minimum over regression coefficients of a positive linear form in $V$. Hence $L$ is strictly concave by the log determinant. The trace penalty wins at infinity since $v_i\le V_{ii}$, and the log determinant tends to minus infinity at a bounded singular boundary. Its unique maximum is interior. If $A$ stacks the minimizing row residuals divided by their standard deviations, differentiation of the quadratic minima gives

$$
\nabla_V\sum_i\log v_i=A^\top A,\qquad
V^{-1}=a\Sigma^{-1}-s A^\top A .
$$

Consequently $q=\prod_i T_{i\mid J_i}$ has tilt exactly $T$ and both gaps vanish. This proves attainment and uniqueness up to null sets even against nonlinear competitors, without optimizing over sparse factors first. At infinity, use a feasible small scaled identity factor for a uniform bound, pass to a subsequence of bounded Gaussian factors, and use $\log|aI-sR^\top R|\le n\log a$ for $R=A\Sigma^{1/2}$. The determinant stays positive and the limiting factor satisfies $\|R\|\le1$. Monotonicity in $a$ proves attainment. This last step agrees with the draft and makes no uniqueness assertion at infinity.

## A sharper critical window for a prescribed graph

Fix $a,u$, let $b=o(n)$ be the indegree cap, $d=b+1/2$, $r=\sqrt{n/d}$ and $\beta=1/s+u/r$. For column $j$ write

$$
m_j=\#\{i:j\in J_i\}+\tfrac12,\quad h_j=\frac{m_j}{dr},
\qquad \mu[g]=\frac1{nd}\sum_j m_j g(h_j).
$$

Then $\mu[1]\le1$. Include the half diagonal even for isolated nodes. Define

$$
f_t(h)=\frac{1}{1+th/\ell},\qquad
\Psi(t)=\log t+1-a\log\ell+\frac{s u t-t^2\mu[f_t]}{\ell}.
$$

Let $t_n$ maximize $\Psi$ over $t>0$. It is the unique zero of

$$
\ell/t+s u-t\,\mu[f_t+f_t^2]=0 .
$$

Indeed $t^2/(1+kt)$ has second derivative $2/(1+kt)^3$. The derivative of $\Psi$ is positive near zero uniformly and tends to $su/\ell-r$ for fixed sufficiently large $n$. The latter uses $\mu[1/h]=r$.

**Claim.** Along every sequence with bounded $t_n$, the infimum over all normalized conditional densities on that particular graph is

$$
D_a^*(G)=\frac{\log r+\Psi(t_n)}{2s}+o(1).
\tag{1}
$$

If $t_n\to\infty$ the centered cost $D_a^*(G)-(\log r)/(2s)$ diverges. I claim no equivalent for that divergent excess in general. The following proof uses a lower and upper construction with matching constants. All small errors in those constructions are uniform on compact positive $t$ intervals.

### Lower bound that includes hubs

Write $f_j=f_t(h_j)$, $v_j=f_j/\sqrt n$, $\delta=tr/n$ where $tr$ means $t$ times $r$. Let $M$ have unit entries on the diagonal, all allowed edges and their reflections, and zeros elsewhere. Choose

$$
D=\frac{\delta}{\ell}\operatorname{diag}(f)M\operatorname{diag}(f),
\qquad V=I-D+tr\,vv^\top .
$$

The lower triangular part of the weighted mask has row sums $O(d)$ and column sums $O(dr)$ since $m_j f_j=O(dr)$. Thus $\|D\|_{\rm op}=O(r^{-1/2})$, and $V$ is eventually positive definite. Also $n^{-1}\sum(1-f_i)=O(1/r)$ because $1-f_i\le th_i/\ell$. For any sum over edges of $f_i^2 f_j^2$ with $i$ the child, replacing $f_i^2$ by one costs $O(nd/r)$ by the row bound. The same holds for a half-weighted diagonal. In particular

$$
\operatorname{tr}D^2=2(t/\ell)^2\mu[f_t^2]+o(1),\qquad
\log|V|=-\operatorname{tr}D-(t/\ell)^2\mu[f_t^2]+\log(tr)+o(1).
$$

For the second identity expand $\log|I-D|$ with error $O(\|D\|_{\rm op}\operatorname{tr}D^2)$ and use the determinant lemma with $v^\top(I-D)^{-1}v=1+o(1)$.

Every parent submatrix differs from the identity by $O(b\delta)=O(1/r)$ in norm. On each allowed edge $V_{ij}=\delta f_i f_j/a$, and $V_{ii}=1+\delta f_i^2/a$. The Schur complement subtracts $(\delta f_i/a)^2\sum_{j\in J_i}f_j^2$ up to relative $O(1/r)$. Expanding its logarithm adds the diagonal square with half weight. The sum of the omitted terms is $O(n d\delta^2/r+n\delta^3)=o(1)$. Hence

$$
\sum_i\log v_i(V)=tr\,\|v\|^2-\operatorname{tr}D-(t/a)^2\mu[f_t^2]+o(1).
$$

Here $v_i(V)$ is a conditional variance, distinct from the vector entry $v_i$. Set $\gamma=a\beta/(1+\beta)=1+su/(\ell r)+O(r^{-2})$. Then

$$
a(n-\operatorname{tr}\Sigma^{-1}V)
=a(\operatorname{tr}D-tr\,\|v\|^2)+\gamma(1+tr\,(w^\top v)^2)+o(1).
$$

In $2sL(V)$ the remaining loss from tilting away from the constant vector is
$tr(\|v\|^2-(w^\top v)^2)=(t^3/\ell^2)\mu[h f_t^2]+o(1)$.
This follows by averaging $(1-f_i)^2$ and subtracting the squared mean deficit. Using $f_t^2(1+th/\ell)=f_t$ gives

$$
2sL(V)=\log r+\Psi(t)+o(1).
$$

This lower bound applies directly to **every** $q$. If $t_n\to\infty$, concavity of $\Psi-\log t$ gives $\Psi(y)\ge\Psi(1)+\log y-(y-1)/t_n$ for each fixed $1<y<t_n$. Take the lower limit then let $y$ grow. This handles the divergent case without a uniform expansion at large $t$.

### Matching construction and the cost of parent reuse

For bounded $t=t_n$ choose $A=I-E$ with $E_{ij}=\delta f_j/a$ on edges, $E_{jj}=\delta f_j/(2a)$ and zero elsewhere. The same row and column estimates yield $\|E\|_{\rm op}=O(r^{-1/2})$, $\|E\|_F=O(1)$ and $\|Ew\|=O(1/r)$. Exactly,

$$
r w^\top Ew=(t/a)\mu[f_t],\qquad
r\|E^\top w\|^2=(t/a)^2\mu[h f_t^2].
$$

For $H=aI-sA^\top A$, the determinant condition is $H\succ0$ and $1-\gamma w^\top H^{-1}w>0$. Expand the inverse through the square of $H-I$. The higher terms on $w$ cost $O(\|H-I\|_{\rm op}\|(H-I)w\|^2)=o(1/r)$, since $(H-I)w=sE^\top w+O(1/r)$. Thus

$$
r(1-\gamma w^\top H^{-1}w)=
\frac{2t}{\ell}\mu[f_t]-\frac{t^2}{\ell^2}\mu[h f_t^2]-\frac{su}{\ell}+o(1)
=\frac1t+o(1).
$$

The second term is the hub penalty omitted by a naive uniform slope. The last equality uses the scalar optimum. This proves feasibility. The identity-target cost is $a\|E+E^\top\|_F^2/4+o(1)=t^2\mu[f_t^2]/(2a)+o(1)$ by the log determinant expansion. The rank-one change of target adds

$$
-\frac{a\log(1+\beta)+\log(1-\gamma w^\top H^{-1}w)}{2s}.
$$

Combining terms and using the scalar equation again gives (1).

### What this says about the draft

The smallest possible profile replaces $\mu[f_t]$ by one. Recent-parent graphs attain this because $\mu[1]\to1$ and $\max h_j\to0$. Writing $t_0=ac$ in the resulting scalar equation gives $c(2\ell c-u)=1/s^2$ and exactly the constant in the draft. In particular at $a=2,u=0$, $t_0=1$, $c=1/2$ and optimal ESS is asymptotic to $2e^{-1/4}/\sqrt r$. The lower bound evaluated at $t_0$ also proves a criterion for **which** graphs attain this value to additive $o(1)$ in divergence:

$$
\mu[1]\to1\quad\text{and}\quad
\mu[\mathbf1_{\{h\ge\epsilon\}}]\to0\ \text{for every fixed }\epsilon>0 .
$$

Necessity follows from $1-\mu[f_{t_0}]\to0$. For sufficiency, both averages in the scalar equation converge to one at each fixed $t$, bracketing its zero around $t_0$. An outdegree cap alone would lose this distinction. The original discarded-column argument also checks out. Its two operator estimates use the triangular mask *before* symmetrization, and the diagonal contributes once at weight $1/2$. Bounding $\|E^\top w\|$ by $O(1)$ alone would have lost the constant.

Away from the window, the draft's rowwise KL and norm argument works. In particular the groupwise dominating covariance contains $w$ in its inflated subspace, even with a shorter final group. I found no sharpening of the supercritical $\Theta(n/(b+1))$ to an exact leading constant.

## The pilot law survives, with a weaker sample condition

Let $a=2$, $t_n\to t\in(0,\infty)$ and $D_2(P\Vert q)-D_2^*(G)=o(1)$ for the **given** graph. Write $W=p/q$, $e=1/E_qW^2$ and $\hat e=\bar W^2/\overline{W^2}$. For any positive integer sequence of iid pilot sizes with $\log M/r\to\tau\in[0,\infty]$,

$$
\frac{e}{\hat e}\ \xrightarrow{P}\ \Pr\{\chi_1^2\le 2\tau/t\}.
\tag{2}
$$

This includes bounded $M$ at $\tau=0$. For globally optimal graphs, $2/t=4c-u$. For graphs with a positive share of edges on hubs, that substitution generally fails.

To see why nonlinear proposals obey (2), take $T=N(0,V)$ from the lower bound. The exact gap and (1) imply $D_{\rm KL}(T\Vert T_q)=o(1)$. Hence the laws are close in total variation and $\log(dT_q/dT)=o_P(1)$ under both. The covariance $\Sigma^{-1/2}V\Sigma^{-1/2}$ consists of $I$ plus an operator-bounded perturbation of bounded Frobenius norm and a rank-one term with eigenvalue asymptotic to $tr/2$. Its smallest eigenvalue is bounded away from zero. By interlacing or a rank-one Frobenius approximation, the sum of squared deviations of the other eigenvalues from one stays bounded. Under $T$,

$$
2\log(dT/dP)=\sum_j[(\lambda_j-1)Z_j^2-\log\lambda_j]
$$

for those eigenvalues and independent standard normals. The bulk has bounded mean and variance. Since $\log(dT_q/dq)=2\log(dT_q/dP)+D_2(P\Vert q)$, its ratio to $r$ under $T_q$ converges in law to $(t/2)\chi_1^2$.

Now $L=dT_q/dq=eW^2$. The sample mean of $L$ below $Me^{-\sqrt r}$ has variance at most $e^{-\sqrt r}$, the expected intervening mass up to $Me^{\sqrt r}$ vanishes, and the chance of any larger observation is at most $e^{-\sqrt r}$. This proves the claimed limit for $\bar L$. If $M/\sqrt r\to\infty$ the first moment follows as in the draft.

**Removing the size assumption.** On subsequences with $M/\sqrt r\to0$, $\hat e\ge1/M$ deterministically and $Me\to0$. On subsequences with $M/\sqrt r$ bounded above and separated from zero, truncate $W$ at $M$. The variance of its truncated mean is at most $T_q(W\le M)/(eM)=o(1)$ since $\log(eM^2)/r\to0$. The lost expectation on $M<W\le M e^{\sqrt r}$ is bounded by the corresponding vanishing $T_q$ mass divided by $eM$. Above that interval it is at most $e^{-\sqrt r}/(eM)$. Thus $\bar W\to1$ here as well. These cases exhaust subsequences.

### A more informative rate for a short Gaussian pilot

For a centered near-optimal **Gaussian** proposal in the global class, $M\to\infty$, $\log M=o(r)$, I get

$$
\hat e\sqrt{\log M}\ \xrightarrow{P}\ \sqrt\pi\, e^{-c^2}.
$$

Indeed $L=\nu^{-1/2}\exp((1-1/\nu)Z^2/2)L_B$ in proposal principal coordinates, where $\nu\sim 2r/(4c-u)$ and the independent bulk factor has unit expectation and uniformly bounded second moment. For the latter, the bounded residual spectral cost keeps eigenvalues in a compact interval and equality in the draft's quadratic lower bound forces every other eigenvalue to approach one uniformly. Otherwise a term bounded away from zero would remain outside a sufficiently small Taylor neighborhood, strictly increasing the optimum. Their total squared deviations are bounded. For each bulk tilt variance $v$, the second moment factor is $[v(2-v)]^{-1/2}$, so the product stays bounded. Also $E_q W^{3/2}$ stays bounded by the analogous Gaussian moment formula, hence $\bar W\to1$ by truncation.

Truncate at $|Z|\le\sqrt{2\log M}$. By the normal tail bound the chance any draw is lost tends to zero. The truncated $\sqrt\nu L$ has mean asymptotic to $2\sqrt{\log M/\pi}$ by integrating $e^{-z^2/(2\nu)}$ on that interval. The variance of its sample mean is $O(\sqrt{\log M})$ since the leading exponential is bounded by $M$ there and $E L_B^2$ is bounded. Dividing by $\sqrt{\log M}$ gives concentration. Substitute the global ESS equivalent. This relative rate does **not** follow for arbitrary nonlinear near-minimizers from total variation alone. The absolute limit in (2) does.

### Finite pilot check without an exponential simulation

In [check.py](check.py) take the optimal product at $\beta=1,n=2^{59}$, so $r=2^{30}$ and $M=\lceil\exp(r/2)\rceil$. The script evaluates a probability bound, with no simulation at this size. Writing its variance as $1+x$, the tilt variances in proposal units are $\nu=1/x$ and $v=1/(1+2x)$ repeated $n-1$ times. Under $T_q$ subtract $(\nu-1)Z^2/2$ from $\log L$. The independent remainder has mean $((n-1)(v-1-\log v)-\log\nu)/2$ and variance $(n-1)(v-1)^2/2$. Chebyshev with radius 1024 and the exact normal CDF bound the $T_q$ masses below $\log M\pm32$ using $r/2\le\log M\le r/2+1$.

The lower truncated sample mean is within $10^{-4}$ of its mean except with probability at most $10^8 e^{-32}$. Markov bounds the chance the middle contributes over $0.001$ by the CDF bracket width divided by $0.001$. The upper interval has encounter probability at most $e^{-32}$. The first empirical moment is within $10^{-5}$ except with probability below $10^{-25}$. With outward slack on the reported figures, this gives **$0.6825<e/\hat e<0.6839$ with probability above 0.997**. The limiting prediction is 0.682689. The numerical evaluations use ordinary floating point for the final CDF, without directed rounding. This addresses a nonzero interior $\tau$ that modest pilots at growing $r$ do not test.

## Independent finite optimization

[stars.py](stars.py) uses a disjoint union of $g$ identical groups of $b$ roots and $L$ leaves. Roots in a group form a complete ordered clique and every leaf in that group sees precisely those roots. Root contrasts have standard normal proposal law. The normalized root and leaf sums have proposal precision

$$
K=\begin{pmatrix}x&k\\ k&y\end{pmatrix},
$$

and leaf contrasts have precision $y$. This is an allowed graph because the conditional leaf precision is $yI$. For $H=aI-sK$, $z=(\sqrt b,\sqrt L)^\top/\sqrt{b+L}$ and $J=H-\gamma zz^\top$, the grand pair has tilt precision $J$, the other $g-1$ pairs have $H$, and the $g(L-1)$ leaf contrasts have $H_{22}$. The exact objective follows by taking the weighted log determinants of these two-by-two matrices and scalars. A damped Newton solve in $x,k,y$ uses their first and second derivatives. This reduction never uses the proposed asymptotic formula for initialization, fitting or stopping.

To guard against an incorrect symmetry restriction, the script certifies the resulting fit against **all** graph proposals. Put $U=(J^{-1}+(g-1)H^{-1})/g$. Within a group the conditional variance of each leaf under the tilt is $v=(U_{22}-U_{12}^2/U_{11}+(L-1)/H_{22})/L$. The product of successive root conditional variances is $U_{11}$. By the exact gap formula the gap above a universal lower bound is

$$
\frac g2\left\{\operatorname{tr}(KU)+(L-1)y/H_{22}-(1+L)
-\log|K|-(L-1)\log y-\log U_{11}-L\log v\right\}.
$$

The maximal absolute numerical gap in [results.csv](results.csv) was $3.02\times10^{-26}$ or less. Sub-roundoff negative values are retained. For $g=1$ the audit also uses a separate exact reduction. Condition on all roots. The leaf target, after subtracting its known conditional mean, is the product problem with spike $\beta'=\beta L/(n+\beta b)$. Its optimum is independent of root values, so optimizing the root density recovers the true root marginal. For $a=2$ the optimal leaf variance $1+x$ solves $2Lx^2+[L-(L+1)\beta']x-\beta'=0$. The four costs agree within $10^{-22}$ nats.

### Results and adverse controls

For each $g$ below, the six second-moment tests use $b=1,7$ and $L=dg$ times $1,4,16$. These load a positive fraction of the edge budget onto parents with $h$ approaching $1,2,4$. The last column compares the predicted coefficient $t_n/2$ of the chi-square pilot law with the finite coefficient $(\nu_{\max}-1)/(2r)$ from the grand pair.

| Groups | Largest absolute error in $D_2^*(G)$ | Largest absolute error in pilot coefficient |
|---:|---:|---:|
| 16 | 0.01188 | 0.06407 |
| 256 | 0.000757 | 0.00410 |
| 4,096 | 0.0000474 | 0.000257 |
| 65,536 | 0.00000296 | 0.0000161 |

At $g=65{,}536,b=7,L=7{,}864{,}320$, the optimized $D_2$ is 6.156147 against the global asymptotic expression 5.795178. This graph has about **69.7% of the globally predicted ESS**. Its pilot coefficient is 1.26414 against 0.5 for the global optimum. Interpreting the draft's sharp constant as attainable on every saturated graph would be false. The graph-specific proposal gives 6.156147 and a naive uniform slope gives 7.149211.

The additional cases use $(a,u)=(1.5,-1),(4,1)$, followed by four single-group controls. The worst error over all orders at $g=65{,}536$ was 0.000210 nats. At $g=16$ it was **0.754** nats. The higher-order near-boundary approximation can be poor at moderate size. The proposal columns omit root regressions, which are asymptotically negligible in the growing multi-group grid. Both use a common leaf diagonal $1-t/(2adr)$ and slope magnitude in the residual matrix $t f/(adr)$. The discounted proposal uses graph-specific $t$ and $f=(1+tL/(\ell dr))^{-1}$. The adverse control uses global $t_0$ and $f=1$. The naive proposal was infeasible in 27 of 76 cases, the discounted one in zero. These controls test sensitivity to reusing coefficients on the wrong graph. The exact fit on the very same graph is the strongest comparator.

**Falsifier.** At fixed $b=7,L=120g,a=2,u=0$, a limiting discrepancy in the cost or pilot coefficient as $g$ grows would refute (1) or its spectral consequence. Simply dropping the outdegree penalty predicts the wrong nonzero constant on this sequence. The checks reject that answer, an incorrect conditional single-group solution, a failed optimizer and materially changed saved cells.

### Reproduction and charges

From this directory, the fast audit is `python3 -B check.py`. Full regeneration is `python3 -B stars.py` followed by the audit. Both use Python's standard library only. The solver uses 54 decimal digits, with 17 significant digits saved, and no BLAS, dense $n$-vectors, sampling seeds or subject imports. The saved grid required 444 accepted Newton steps and 592 total objective calls including initialization and rejected steps, plus two comparator evaluations and one tilt certificate per instance. Both profiles use scalar bracketing and 90 bisection steps. End-to-end grid generation including setup, profile fitting, failures and CSV output took about 0.3 CPU seconds on this host. These are symmetry-reduced calculations at large mathematical dimensions. They measure no general speedup and do not simulate that many coordinates. The audit independently checks the one-bit integral and three asymmetric choices by midpoint quadrature, including unequal weights and unequal shift magnitudes.

## Moving average and prior art

I checked the moving-average argument independently at the sensitive points. For a row at lag $m$, minimizing squared off-diagonals for fixed leading coefficient $x$ costs $x^2/D$ by Cauchy, with $D=\sum_{j=1}^m\theta^{-2j}$. Hence the exact KL minimum is $(n-m)\log(1+1/D)/2$. The quadratic finite-order correction weights the diagonal twice and replaces $D$ by $D+1/2$ with the draft's factor $a$. The projected gradient error bound uses the operator norm of the **constructed** factor only. This avoids an unjustified smallness assumption on the unknown minimizer.

For rejection, in $H=I-(R+R^\top)/2$ the off-diagonal entries $-R_{ij}/2$ are counted twice. Summing the polynomial identities over $i>m$ indeed yields $n-m$ if the leading $m\times m$ block is suppressed. Banded Cholesky then only needs the largest eigenvalue of a block of length $m+1$. The proposed polynomial's real-part identity is the autocorrelation expansion of a squared modulus, and the norm inflation is second order in $1/\lambda$ up to polynomial factors. I found no sign, factor-of-two, or boundary error. The infinity equivalent needs **both** $m\to\infty$ and $m=o(n)$ at fixed $0<\theta<1$. The integers 8 and 17 concern previous *outputs* with the specified initial condition. Storing one previous innovation exactly solves the generative problem. A stationary initialization or $\theta\to1$ needs its own argument.

The closest sources I found delimit priority as follows.

* [Barthe and Wolff, Theorem 1.4](https://arxiv.org/pdf/1805.02455#page=5), [published in Memoirs of the AMS](https://doi.org/10.1090/memo/1359), already gives the product or independent-block Gaussian minimizer at finite order. Take $m_+=0$, coordinate projections, exponents $1-a$ and $Q(x)=a x^\top\Sigma^{-1}x/2$. The positive-index condition is then equality. Conditional densities on overlapping sets are normalized separately for each parent value. Substitution as jointly integrable factors in that theorem is invalid. The product case must be credited.
* [Lapidoth and Pfister, Lemma 8, Eq. 131](https://arxiv.org/pdf/1607.02330#page=17) gives the tilted variational identity for two finite-alphabet factors. [Margossian, Pillaud-Vivien and Saul, Proposition 8, Eq. 54](https://jmlr.org/papers/volume26/24-0878/24-0878.pdf#page=16) gives the diagonal Gaussian fixed point including orders above one. The diagonal score equation and the idea of a tilted dual are established. [Schäfer, Katzfuss and Owhadi](https://epubs.siam.org/doi/10.1137/20M1336254) treat sparse inverse Cholesky optimization for KL. The conditional extension and the graph-specific critical profile are the plausible contributions.
* [Chatterjee and Diaconis, Theorem 1.1 and proof](https://arxiv.org/pdf/1511.01437#page=3) bound the sample requirement through the target-law log ratio. The truncation device is routine here. The critical **nonconcentrated** ratio law under the second-moment tilt, including stability for nonlinear near-optima, is more specific. Population weight ESS should not be sold as a universal precision guarantee for integrals, a distinction also developed by [Elvira, Martino and Robert](https://doi.org/10.1111/insr.12500).
* [Grivel, Diversi and Merchan](https://doi.org/10.1016/j.dsp.2021.103089) compare Gaussian stationary ARMA laws via divergence rates. [Fikioris](https://www.sciencedirect.com/science/article/pii/S0024379518302350) studies the relevant Kac–Murdock–Szegő spectrum. The changing-bandwidth optimum against general conditionals and the finite-section rejection converse go beyond directly evaluating two specified stationary models.
* [Ma, Wu and Yang, Eq. 1](https://arxiv.org/pdf/2404.08913#page=2) approximate Gaussian location mixtures by finite ones. Their divergence puts the finite approximation in the first argument. Here it is the denominator of the importance weight. Their approximation rates cannot by themselves give (A) or (B). [Li and El Gamal](https://isl.stanford.edu/~abbas/papers/Distributed%20Simulation%20of%20Continuous%20Random%20Variables.pdf) study common randomness for distributed simulation. The result above fixes the number of mixture components and measures approximation by forward Rényi divergence. These are close conceptual precedents. I found no exact antecedent for (B) in this search.
* Within the project, the [radon product-envelope converse](../../../tensor-cuts/explorations/scale-rejection/README.md) is the nearest methodological link. The [folded-sign history experiment](../../../tensor-cuts/explorations/parity/README.md) is an analogy about representing memory. Neither supplies the present proof. I found no essential formal-math ingredient from the named labs.

## Journal judgment and remaining risk

**Correctness.** No refutation of the restricted theorems. The alternate covariance dual and matching degree-weighted bounds are arguments, while the 76 fitted cases and numerical CDF evaluation are checks. Neither the numerics nor the literature search establishes priority.

**Priority.** The product result, the tilted optimization template, importance truncation and the spectral family all have substantial precedents. I did not locate the full directed conditional minimization plus the degree-sensitive sharp transition. A specialist referee should check conditional variants of inverse Brascamp–Lieb and Gaussian approximation before accepting a firstness claim.

**Usefulness.** The theorem separates a critical membership question for a proposal family from an ordinary sampler design question. The one-bit counterexample and the exact one-innovation MA generator make it hard to motivate either toy problem as a practically difficult sampling task. The pilot law is most useful as a warning when the factorization is externally imposed. The rates above assume iid draws and fixed graphs, without data-dependent parent selection or adaptive reuse of the pilot. The rate of the divergent excess when $t_n$ grows and the short-pilot relative equivalent for nonlinear proposals remain open here.

**Fit and single next proof.** Pursue for a specialist venue in applied probability or information theory. I would lead with the outdegree criterion and what one bit buys. The strongest next proof is to resolve (A) for a mixture of two **arbitrary sparse directed graphs** of indegree $b=o(n)$, with no small-block requirement. A component spanning a positive fraction of the variables, even a single large star, removes the independence needed for the block CLT above. That is the unresolved link between the two theorems. A sharp solution there would justify reassessing the target journal.
