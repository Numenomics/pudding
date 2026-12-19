# Can a nonlinear conditional sampler beat every sparse Gaussian?

The claims here are research proposals. [Tests and qualifications](README.md) · [A different memory law for moving averages](moving.md).

## Gaussian reduction for a fixed dependency graph

Let $P=N(0,\Sigma)$ on $\mathbb R^n$ be nonsingular. Fix a coordinate order and sets $J_i\subset\{1,\ldots,i-1\}$. Permit arbitrary normalized conditional densities
$$
q(x)=\prod_i q_i(x_i\mid x_{J_i}).
$$
They need not be Gaussian, centered, smooth, or stationary. The graph is fixed before sampling. Costs exclude a hidden common draw or running summary unless it is among the permitted parents. Let $D_a$ be the order-$a$ Rényi divergence of $P$ **from** the proposal, $a>1$. Thus $e^{-D_2}$ is the population importance ESS fraction and $e^{-D_\infty}$ the optimal exact rejection acceptance from a fixed proposal returning its proposed point unchanged. The two optimization problems can select different proposals.

**Claim.** For any such graph and any $1<a\le\infty$ the minimum over conditional densities is attained by a centered Gaussian. Let $B$ be the lower Cholesky factor of $\Sigma$, let $A$ be lower triangular with positive diagonal and nonzeros confined to the diagonal and allowed parents, and set $R=AB$. The Gaussian proposal has density $|\det A|\,\phi_n(Ax)$. The precision is $A^\top A$. For finite $a$ minimize
$$
F_a(R)=-\log\det R-\frac{\log\det(aI-(a-1)R^\top R)}{2(a-1)} .
$$
Require $\|R\|_{\rm op}^2<a/(a-1)$. For infinity minimize $-\log\det R$ under $\|R\|_{\rm op}\le1$. A nonzero mean for the target can be subtracted first.

**Proof.** Gaussian integration gives the finite formula, with infinite cost outside its open constraint. A sufficiently small positive multiple of $I$ for $A$ is feasible. The feasible set is bounded at fixed $a$, and the objective diverges at its boundary. The log determinant term is convex by matrix concavity of $aI-(a-1)R^\top R$ and monotonicity and concavity of log determinant. Its second variation in $R$ is at least $\|\dot R\|_F^2/a$, so the minimizer is unique. Call its density $q_*$. The normalized tilted law
$$
T\propto p^a q_*^{1-a}
$$
is Gaussian with covariance $B(aI-(a-1)R^\top R)^{-1}B^\top$. Differentiation at the interior minimum gives $E_T\nabla\log q_*=0$. Each row has free slope and positive noise scale as a smooth reparameterization of its row of $A$. The score equations give the least squares regression and residual variance of that coordinate under $T$. Since $T$ is Gaussian these are its **true conditional laws given the respective parents**.

For any competitor $q$, Jensen and conditional KL give
$$
D_a(P\|q)-D_a(P\|q_*)=
\frac1{a-1}\log E_T[(q_*/q)^{a-1}]
\ge\sum_i E_T D_{\rm KL}(T_{i|J_i}\|q_i)\ge0 .
$$
These are conditional cross-entropies. The Gaussian $T$ need not obey the proposal graph. Infinite costs or zero proposal densities cannot improve the bound. For finite cost the positive part of each log ratio in the reverse direction has finite expectation by normalization and $\log^+v\le v$.

For infinity, finite-order Gaussian minima are bounded above by a finite feasible infinity cost. Along $a\to\infty$, take a converging subsequence of optimizers, using the norm bound. Their determinants stay bounded away from zero since $\log\det(aI-(a-1)R^\top R)\le n\log a$. The limit is feasible at infinity and $-\log\det R_{\rm lim}$ is at most the liminf along this subsequence. Every density's infinity cost dominates all the finite minima. Gaussian dominance at infinity is exactly the norm constraint, with maximum density ratio at the origin. This proves the claim without requiring a nonsingular optimizing tilt at infinity.

**Computable certificate.** For any nonsingular trial Gaussian $T$ with covariance $B S B^\top$, conditional variances $w_i=\mathrm{Var}_T(X_i\mid X_{J_i})$,
$$
\inf_q D_a(P\|q)\ge
\frac12\left(\sum_i\log w_i-\log|\Sigma|\right)+
\frac{\log|S|+a(n-\mathrm{tr}S)}{2(a-1)} .
$$
This follows by applying Jensen with trial measure $T$ to $\int p^a q^{1-a}$, then minimizing the conditional cross-entropies. At infinity the second term becomes $(n-\mathrm{tr}S)/2$ for fixed $S$. Optimize the common scale of $S$ by normalizing its trace to $n$ at infinity. Grouped coordinates use conditional log determinants in place of scalar logs. Fixed additional conditioning variables can be treated one value at a time. The numerical references in [gaussian.py](gaussian.py) use dense algebra, so their role is to test optimality and rule out impossible sparsity patterns.

## A phase transition over all graphs of bounded indegree

Take $w=\mathbf1/\sqrt n$ and $\Sigma=I+\beta ww^\top$ with $\beta>0$. This is an exchangeable Gaussian residual plus one shared Gaussian intercept. Let $b=b_n=o(n)$ be the largest allowed number of earlier **coordinates** per node, $d=b+1/2$, $r=\sqrt{n/d}$. Write $D_a^*$ for the infimum over all such fixed graphs and all their densities. Permutations are allowed. Each finite $n$ has finitely many graphs, so a Gaussian optimizer exists. Let $\ell=a/(a-1)$ for a fixed finite $a>1$, and put
$$
f_a(x)=-\tfrac12\log x-\tfrac1{2(a-1)}\log(a-(a-1)x).
$$
The spectrum $\lambda_i$ of $C=\Sigma^{1/2}A^\top A\Sigma^{1/2}$ gives $D_a=\sum f_a(\lambda_i)$ for a Gaussian. The function is nonnegative, vanishes only at one and has second derivative $a/2$ there.

* If $\beta<1/(a-1)$ is fixed, $D_a^*\to f_a(1+\beta)$.
* If $\beta>1/(a-1)$ is fixed, $D_a^*=\Theta(n/(b+1))$. At order infinity, this holds for every fixed $\beta>0$.
* For $\beta=1/(a-1)+u/r$ with fixed real $u$, the proposed sharp transition is
$$
D_a^*=\frac{\log r}{2(a-1)}
+\min_{2\ell c>u}\left\{\frac a2c^2-\frac12\log\ell
-\frac{\log((a-1)(2\ell c-u))}{2(a-1)}\right\}+o(1).
$$
At $a=2$ this gives
$$
\sup_q \mathrm{ESS}_{\rm pop}(P,q)\sim r^{-1/2}\sqrt{2(4c-u)}e^{-c^2},
\qquad c=\frac{u+\sqrt{u^2+16}}{8}.
$$
At the transition itself the best possible ESS is asymptotic to $2e^{-1/4}((b+1/2)/n)^{1/4}$. This includes graphs with arbitrary hubs and nonlinear conditional densities.

### Preliminary estimates

Write $E=I-A$. For all feasible Gaussians
$$
D_a\ge D_1\ge \tfrac12\|E\|_F^2-\tfrac12\log(1+\beta),\qquad
\|Ew\|\le\sqrt{(b+1)/n}\,\|E\|_F .
$$
The first follows by expanding the Gaussian KL and using $A_{ii}-1-\log A_{ii}\ge0$. The second follows by Cauchy on each row. Also $\lambda_1\ge(1+\beta)\|Aw\|^2$ for the largest eigenvalue. Below threshold the identity is feasible at bounded cost, so for any competitive Gaussian $\|Ew\|\to0$. Use monotonicity of $f_a$ above one to obtain the matching lower bound. Above threshold feasibility forces $\|Ew\|\ge1-\sqrt{\ell/(1+\beta)}$ with $\ell=1$ at infinity. For the upper bound split into contiguous groups of size at most $b+1$. Inflate the variance in each group's constant direction to $1+\beta$, independently across groups, leaving the perpendicular directions untouched. This covariance dominates $\Sigma$ and its rejection cost is $(\lceil n/(b+1)\rceil-1)\log(1+\beta)/2$.

### Construction inside the transition

Let $L_b$ have ones in the first $b$ strict subdiagonals, and set
$$
E=\frac c{rd}\left(\frac I2+L_b\right).
$$
Then $\|E\|_{\rm op}\le c/r$, $w^\top Ew=c/r+O(r^{-3})$ and $\|E+E^\top\|_F^2=2c^2+o(1)$ from counting entries. The unique large eigenvalue has
$$
\lambda_1=\ell-(2\ell c-u)/r+O(r^{-2}).
$$
Indeed the unperturbed gap tends to $\ell-1>0$, the Rayleigh quotient on $w$ has the displayed expansion, and the off-diagonal block across $w$ and its orthogonal complement has norm $O(r^{-1})$. Schur complementation therefore changes the eigenvalue only at second order. The other eigenvalues are $1+O(r^{-1})$ with squared deviations summing to $2c^2+o(1)$. To see this, expand $C-I=\beta ww^\top-E-E^\top+o_F(1)$. Terms containing $E^\top E$ have Frobenius norm $O(1/r)$, and the terms multiplying $E$ by the rank-one projector have rank at most two and norm $O(1/r)$. Subtract the squared contribution from the large eigenvalue. Taylor expansion gives the upper formula.

### Converse, including hub graphs

Consider a Gaussian no worse than the upper bound plus a fixed constant. By the preliminary bound and the eigenvalue constraint,
$$
\ell-\lambda_1\le C_a(1+\|E\|_F)/r.
$$
Here and below constants may depend on $u$. In addition to $D_1$, every eigenvalue contributes the nonnegative gap
$$
f_a(x)-f_1(x)=
\frac{-\log(1-(a-1)(x-1))-(a-1)(x-1)}{2(a-1)}
$$
where $f_1(x)=(x-1-\log x)/2$. Applying it just to $\lambda_1$ shows
$$
D_a-\frac{\log r}{2(a-1)}\ge \tfrac12\|E\|_F^2-C_a\log(1+\|E\|_F)-C'_a.
$$
Thus $\|E\|_F=O(1)$, $\|Ew\|=O(1/r)$, and $\ell-\lambda_1$ is of order $1/r$ since the upper cost also bounds $f_a(\lambda_1)$. Set $c_n=r w^\top Ew$. This is bounded and $\ell-\lambda_1\le(2\ell c_n-u)/r+O(r^{-2})$. The sum of $f_a$ over all other eigenvalues is bounded. Since $0\prec C\prec\ell I$, $\|(\ell I-C)w\|^2\le\ell w^\top(\ell I-C)w=O(1/r)$. It follows that $\|(A^\top A-I)w\|=O(r^{-1/2})$ and $\|E^\top w\|=O(r^{-1/2})$.

The point of the following mask is to control the cost of the smaller eigenvalues even if a few coordinates are parents almost everywhere. Drop columns of the allowed triangular mask (including the diagonal) with more than $d r^{3/2}$ allowed entries. There are $O(n r^{-3/2})$ such columns. Their contribution to $w^\top Ew$ is bounded by $\|E^\top w\|\,O(r^{-3/4})=o(r^{-1})$. Form a symmetric matrix $M$ by assigning $1/2$ to each retained location and its reflection, counting a diagonal entry only once. Then
$$
\|M\|_F^2\le nd/2,\qquad
\|M\|_{\rm op}=O(d r^{3/4})=o(\sqrt{nd}),
$$
by the row and column sums of the retained triangular mask. Moreover
$$
\langle M,E+E^\top\rangle=(c_n+o(1))\sqrt{nd}.
$$
The nuclear norms of $E^\top E$ and $C-A^\top A$ are bounded, the latter by bounded spectral norm and rank at most two. So $\langle M,I-C\rangle$ has the same asymptotic formula. The largest eigenvalue and any remaining eigenvalues farther than fixed $\epsilon$ from one contribute only $o(\sqrt{nd})$ by the operator bound on $M$. Indeed there are boundedly many such eigenvalues for fixed $\epsilon$. By Frobenius Cauchy, the eigenvalues within $\epsilon$ of one satisfy
$$
\sum_{|\lambda_i-1|\le\epsilon}(\lambda_i-1)^2\ \ge\ 2c_n^2-o(1).
$$
Apply the Taylor lower bound on this set, pass to convergent subsequences of $c_n$ and then let $\epsilon$ tend to zero. Retaining the top term gives the displayed minimization. Its unique minimizer solves $c(2\ell c-u)=1/(a-1)^2$. Equality to $o(1)$ in the optimum forces $c_n\to c$ and $r(\ell-\lambda_1)\to 2\ell c-u$. No other eigenvalue can approach either endpoint at bounded residual cost.

## Why a very long pilot can still report too much ESS

At the second-moment threshold, take the indicated Gaussian construction, an exact optimum, or any proposal with $D_2-D_2^*=o(1)$ in the same graph class. Draw $M$ iid samples from $q$, write $W=p/q$, and define $\hat e=\bar W^2/\overline{W^2}$ and $e=1/E_q W^2$. If $M/\sqrt r\to\infty$ and $\log M/r\to\tau\in[0,\infty]$, the proposed limit is
$$
e/\hat e\ \longrightarrow\ \Pr\{\chi_1^2\le(4c-u)\tau\}
\quad\text{in probability}.
$$

For a Gaussian optimum let $T=p^2/(q E_qW^2)$. In proposal-whitened principal coordinates its variances are $\nu_i=\lambda_i/(2-\lambda_i)$ and the proposal variances are one. Under $T$,
$$
\log(dT/dq)=\tfrac12\sum_i[(\nu_i-1)Z_i^2-\log\nu_i],\qquad Z_i\ \text{iid standard normal}.
$$
The leading variance is asymptotic to $2r/(4c-u)$. All other variances stay in a compact positive interval with bounded sum of squared deviations from one. Their total contribution is $O_P(1)$ by its mean and variance. Thus the log density ratio divided by $r$ converges in law to $\chi_1^2/(4c-u)$.

For an arbitrary asymptotically optimal competitor $q$, use its own graph's Gaussian optimum $q_*$ and the corresponding tilt $T_*$. With $U=\log(q_*/q)$ we have $0\le E_{T_*}U\le\log E_{T_*}e^U=o(1)$. Thus $E_{T_*}(e^U-1-U)=o(1)$, $U\to0$ in probability and $e^U\to1$ in mean absolute difference under $T_*$. The new tilt has density relative to $T_*$ equal to $e^U/E_{T_*}e^U$. This gives the same log-ratio limit by total variation and the change of log-ratio $2U-\log E_{T_*}e^U$.

Finally let $L=dT/dq$. The part of the empirical average of $L$ below $M e^{-\sqrt r}$ has variance at most $e^{-\sqrt r}$. With probability at least $1-e^{-\sqrt r}$ there is no sample above $M e^{\sqrt r}$. The expected intervening mass tends to zero by continuity of the limiting distribution. The empirical second moment divided by the population second moment therefore has the stated limit. The first empirical moment converges to one by $E_qW^2=O(\sqrt r)$ and the condition on $M$. This truncation argument is closely related to [Chatterjee and Diaconis](https://arxiv.org/abs/1511.01437). The proposed new content is the transition law for the optimal sparse conditional approximation.
