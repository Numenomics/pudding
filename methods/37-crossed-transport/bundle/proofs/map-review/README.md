# One fitted map for crossed logistic effects and their two variances

**Referee verdict.** I find the clipped map, both directions of the KL bound, the fixed-order iteration and the fixed-replication Gaussian obstruction in [replication](../replication/README.md) correct. The argument needs an actual bound on polynomial moments under the posterior. Convergence of the score in distribution alone would leave a gap. The cited small-ball inequality does supply the bound. I give an independent derivation below, including the unbounded-effects case. This review concerns Theorems A, B at fixed replication, D and the higher-order construction. It does not certify the separate growing-batch optimization in Theorem C.

**The strongest extension here is a joint posterior result.** Allow both random-effect variances to be unknown, with an arbitrary prior on a fixed compact rectangle of positive precisions. Fit once at unit precision. A two-dimensional weight and a translation of the input to the *same* clipped map suffice. With one binary observation per cell on a complete $g$ by $g$ array, the sum of the two KL divergences for **all effects and both variances jointly** is $O(1/g)$ with probability tending to one. This includes independent unbounded Gaussian true effects. For each fixed $k$, more expensive corrections give $O(g^{-k})$. Section 1 gives the rule. Sections 2–5 prove it.

**The strongest negative result.** Even if the candidates have different Gaussian laws and arbitrary dependence, a fixed number of them cannot supply one unchanged draw with vanishing TV under persistent skew. At constant true probability $3/4$ and one trial per cell the limiting error of the best two-candidate rule exceeds **0.07006** even with this freedom, and **0.0783** under independence. Section 6 derives both sharp limits for known precisions and lower bounds after mixing. These are limits, with no numerical guarantee at a specified finite $g$.

[Exact certificate](check.py) · [Transcript](checks.txt) · [Underlying model and bound](../design-kl/README.md) · [First map and fixed-pool theorem](../replication/README.md)

**Why one fit can work.** Each effect appears in $g$ cells. Over a bounded range of precisions the change in prior pulls many effects by small amounts, which can add up to a substantial shift of the vector. Translate the input Gaussian to account for that shift. The remaining change in the log density has two leading contributions, from the average map displacement and from the prior quadratic. Both are almost constant over draws at a given precision. Keeping their values in the precision weights is what controls the joint error.

Throughout, precision means inverse variance, $D(P\Vert Q)=E_P\log(dP/dQ)$ is Kullback–Leibler divergence, and total variation (TV) is the largest absolute probability difference over events. The notation $T_\#\gamma$ means the distribution of $T(Z)$ for $Z\sim\gamma$. All probability bounds on the approximation concern the observed-data posterior. Statements holding with probability tending to one refer to repeated generation of data, including the true effects when random.

## 1. The joint rule

Use independent binomial observations given the effects, fixed trial count $b\ge1$ per cell, zero offset and logit $\alpha_i+\beta_j$. Conditional on $(\lambda_a,\lambda_b)=\lambda$, use independent centered normal priors with these two precisions. Let $\pi$ be any probability measure supported on $[\lambda_-,\lambda_+]^2$ with $0<\lambda_-<\lambda_+<\infty$. The bounds are uniform over this class of mixing measures, including point masses. No consistency or concentration of the fitted hyperposterior is required.

For the data-generating effects assume either uniformly bounded true logits, or two independent families of iid centered normals of fixed positive finite variances, possibly different between families. The prior need not put positive mass near the generating values. The accuracy statement is about approximating the specified posterior conditional on the observations.

### Integrate one coordinate exactly

Flip the sign of the second family, so the design vectors are $x_{ij}=e_i-e_{g+j}$. Put
$$
 n=(\mathbf1,\mathbf1)/\sqrt{2g},\qquad \rho=(\mathbf1,-\mathbf1)/\sqrt{2g},
 \qquad E=n^\perp .
$$
Write the flipped vector as $\theta+qn$, $\theta\in E$. The likelihood ignores $q$. On $E$, let $P_a,P_b$ project onto the two within-family contrast spaces and $P_c=\rho\rho^\top$. After integrating $q$, the prior precision on $E$ and its determinant are
$$
 C_\lambda=\lambda_a P_a+\lambda_b P_b+\lambda_c P_c,\qquad
 \lambda_c=\frac{2\lambda_a\lambda_b}{\lambda_a+\lambda_b},\qquad
 |C_\lambda|=(\lambda_a\lambda_b)^{g-1}\lambda_c .
$$
Indeed in coordinates $q,\rho^\top\theta$ the original precision has equal diagonal entries $(\lambda_a+\lambda_b)/2$ and off-diagonal $(\lambda_a-\lambda_b)/2$. Completing the square also gives the last step of the sampler,
$$
 q\mid\theta,\lambda\sim N\left(
 -\frac{\lambda_a-\lambda_b}{\lambda_a+\lambda_b}\rho^\top\theta,\
 \frac{2}{\lambda_a+\lambda_b}\right).                                   \tag{1}
$$
This direction has order-one conditional variance for all $g$. Treating the full inverse Hessian as uniformly small would give a false proof.

### Fit once and draw

On $E$ fit the mode $\hat\theta$ and Hessian $H$ using $C=I$, whether or not this precision pair is in the support of $\pi$. All square roots below are symmetric on $E$. Use $z=H^{1/2}(\theta-\hat\theta)$, $\gamma=N(0,I_E)$. Index cells by $i$ temporarily. Define fitted logits $t_i=x_i^\top\hat\theta$, probabilities $p_i=(1+e^{-t_i})^{-1}$ and
$$
 w_i=p_i(1-p_i),\quad h_i=x_i^\top H^{-1}x_i,\quad
 u_i=H^{-1/2}x_i/\sqrt{h_i},\quad
 c_i=b_iw_i h_i,\quad a_i=(2p_i-1)\sqrt{h_i},\quad
 m=\sum_i c_i a_i u_i .
$$
Here $b_i=b$ on the array. For $r=h_i^{-1/2}$ use $l_i(s)=\max(-r,\min(r,s))$ and $d_i(s)=s^2-(|s|-r)_+^2$. The clipped transport of [Theorem A](../replication/README.md#theorem-a) is
$$
 T(z)=z+B(z),\qquad
 B(z)=\tfrac16\sum_i c_i a_i\{d_i(u_i^\top z)+2\}u_i .
$$
Define three quantities from the **change** in precision,
$$
 \Delta=C_\lambda-I,\qquad \ell=H^{-1/2}\Delta\hat\theta,\qquad
 A=H^{-1/2}\Delta H^{-1/2}.
$$
The following three steps define $Q$.

1. Draw $\lambda$ from the law proportional to $\exp\{L(\lambda)\}\pi(d\lambda)$, where
   $$
   \boxed{L(\lambda)=
   \tfrac12\log|C_\lambda|-\tfrac12\hat\theta^\top\Delta\hat\theta
   +\tfrac12\|\ell\|^2-\tfrac12\ell^\top m-\tfrac12\operatorname{tr} A .}      \tag{2}
   $$
2. Independently draw $Y\sim\gamma$ and set $\theta=\hat\theta+H^{-1/2}T(Y-\ell)$.
3. Draw (1), add $qn$ and undo the sign flip. Convert precisions to variances if desired.

**Theorem 1.** With probability tending to one, for a deterministic constant depending on the stated bounds, $b$ and the generating family, the exact joint posterior $P$ satisfies
$$
 \mathcal J(P,Q):=D(P\Vert Q)+D(Q\Vert P)\le C/g.                           \tag{3}
$$
In particular independent repetitions give joint TV at most $\sqrt{Cm_{\rm out}/(2g)}$ for $m_{\rm out}$ outputs. This uses the sum of divergences for one output and does not require the approximation to be unbiased.

**Work.** After a mode fit, dense factorization and inversion take $O(g^3)$ arithmetic and $O(g^2)$ memory. The mode fit can itself require repeated solves. One may use the full unit-prior Hessian, removing its known $nn^\top$ contribution from the inverse. Each leverage needs three inverse entries. Compute the three vectors $H^{-1/2}P_j\hat\theta$, their Gram matrix, their products with $m$, the three energies $\|P_j\hat\theta\|^2$ and traces $\operatorname{tr}(H^{-1}P_j)$ once, for $j=a,b,c$. Then (2) costs $O(1)$ per pair. For a draw use $\xi=H^{-1/2}Y-H^{-1}\Delta\hat\theta$ and add to $\hat\theta+\xi$ the vector
$$
 \tfrac16 H^{-1}\sum_i b_iw_i(2p_i-1)h_i
 \{d_i(x_i^\top\xi/\sqrt{h_i})+2\}x_i .
$$
This costs $O(g^2)$ per vector. At a generated point, evaluating the conditional density needs an extra determinant, in general $O(g^3)$ by dense factorization. The joint density also has the normalizing constant of the two-dimensional weight if an absolute density is needed. Inversion elsewhere can use the contraction below. All counts concern exact real arithmetic.

There is a concrete implementation of step 1 for priors with accessible rectangle probabilities and conditional draws, for example uniform or product truncated gamma priors given scalar distribution and inverse functions. Partition each axis into $g$ equal intervals. On each cell use the value of (2) at a corner plus an upper bound on the oscillation as the log envelope. Choose cells by prior mass times exponentiated envelope, draw from the prior restricted to that cell, and accept with probability equal to the exponential of log weight minus log envelope. Discard zero-mass cells. This is exact for the proposed law. A computable oscillation bound is the sum of side lengths times coordinate derivative bounds. In the stored expression bound each $|\lambda_j-1|$ by the maximum endpoint deviation, $|\partial\lambda_c/\partial\lambda_j|$ by $2$, and each inverse precision by $1/\lambda_-$. Differentiate and sum absolute values termwise. Section 3 gives energies $O(g)$ and all stored Gram, cross and trace terms $O(1)$. Thus the envelope gap is $O(1)$, giving $O(g^2)$ preprocessing, $O(\log g)$ cell search and bounded expected attempts on the stated events. This bound can be large. For a general abstract $\pi$ the result specifies a law, without promising cheap access to that prior.

## 2. A deterministic audit of the clipped map

This section allows arbitrary logistic design rows, fixed offsets $o_i$, binomial counts $b_i>0$ and a positive semidefinite quadratic prior, with a finite stationary point and positive definite Hessian. Work in the model's own mode coordinates, take $t_i=o_i+x_i^\top\hat\theta$ and omit zero rows. Here $P$ denotes the posterior at a single fixed prior, which may be flat. The log density relative to $\gamma$, up to normalization, is
$$
 F(z)=\sum_i c_i f_i(s_i),\quad s_i=u_i^\top z,\quad
 f_i(s)=s^2/2-\frac{\log(1-p_i+p_i e^{\sqrt{h_i}s})-p_i\sqrt{h_i}s}{w_i h_i}.
$$
This follows by stationarity. To keep track of nonuniform leverages use
$$
 L_2=\sum b_i h_i^2,\quad J=\sum b_i h_i^3,\quad
 S=\sum c_i h_i u_i u_i^\top,\quad M=m^\top S m,\quad \delta^2=J+M .
$$
Assume $h_{\max}\le1$ and $L_2\le C_0$. The deterministic conclusion is $\mathcal J(P,T_\#\gamma)\lesssim_{C_0}\delta^2$. It recovers Theorem A since bounded fitted logits give $L_2\lesssim_K\sum c_i h_i$, $J\le h_{\max}L_2$ and $M\le h_{\max}\sum c_i h_i$. The unbounded case needs the more precise estimate.

### Global control

The Hessian implies $\sum c_i u_i u_i^\top\preceq I$. Consequently for every integer $j\ge1$,
$$
 \left\|\sum c_i d_i' u_i^{\otimes j}\right\|_F^2\le\sum c_i(d_i')^2.         \tag{4}
$$
Indeed the matrix with columns $\sqrt{c_i}u_i^{\otimes j}$ is a contraction by tensoring the first frame bound with identities and using $u_i u_i^\top\preceq I$ on the other indices. This proves $\|m\|^2\le\sum c_i h_i$ and $\|S\|_F^2\le J/4$. The derivative
$$
 D(z)=DB(z)=\tfrac13\sum c_i a_i l_i(s_i)u_i u_i^\top
$$
has operator norm at most $1/3$. Thus $y-B(z)$ is a contraction in $z$ for each $y$. Its unique fixed point gives the global inverse of $T$, which is $C^1$ by the inverse function theorem. In particular
$$
 \|T^{-1}y-y\|\le\tfrac32\|B(y)\|,\qquad \operatorname{Lip}(T^{-1})\le3/2.
$$

**Adverse control.** With a flat scalar prior, unit predictor and 36 successes in 48 trials, $p=3/4$, $h=1/9$, $c=1$. The unclipped rule $z+(z^2+2)/36$ folds at $-18$ and omits the half-line below $-161/18$. The posterior has positive density there. Even a very small omitted mass gives $D(P\Vert Q_{\rm raw})=\infty$. Clipping gives outer slopes $5/6$ and $7/6$. This is a genuine distinction between a TV result and a two-direction KL result.

### Why posterior tails are controlled

Only a coarse input $D(\gamma\Vert P)=O(L_2)$ is needed. Here is a short check independent of the sharp constants in [design-kl, equation (3)](../design-kl/README.md#2-a-global-bound-using-only-scalar-row-quantities). The covariance of the $s_i$ is dominated by $\operatorname{diag}(1/c_i)$ by (4). The Gaussian product inequality of Chen, Dafnis and Paouris, Theorem 1(i), with exponents $1/c_i$, gives
$$
 \log E_\gamma e^{F-E_\gamma F}
 \le\sum c_i\{\log E e^{f_i(G)}-E f_i(G)\},\qquad G\sim N(0,1).
$$
For one row put $N=1/(wh)$, $q=1-p$. A change of variable $v=(p/q)e^{\sqrt h G}$ gives the integral $\mathrm B(Np,Nq)/(\sqrt{2\pi h}\,p^{Np}q^{Nq})$. Its logarithm is the sum of the Stirling remainders at $Np,Nq$ minus that at $N$. The positive-real remainder lies between $0$ and $1/(12x)$, so the log integral is at most $h/12$. This also proves propriety. The fourth derivative of $\log(1+e^t)$ is $w(t)(1-6w(t))$. Since $|(\log w)'|\le1$, Taylor through degree three and Gaussian symmetry give $|E f(G)|\le h E[|G|^4e^{|G|}]/24$. The summed bound follows.

For any polynomial $p$ of degree at most $j\ge1$ taking values in a Euclidean space and any fixed $r\ge1$,
$$
 \|p\|_{L^r(P)}\lesssim_{j,r,C_0}\|p\|_{L^2(\gamma)} .                     \tag{5}
$$
In fact $\{\|p\|\le 2\|p\|_{L^2(\gamma)}\}$ has Gaussian probability at least $3/4$. By binary KL its $P$ probability is at least $\eta=\exp[-4(D(\gamma\Vert P)+\log 2)/3]$. Carbery and Wright, Theorem 8, applies to the log-concave posterior with their exponent $q=jr$ and normed-space output. It bounds the left side by $2(Cjr/\eta)^j$ times the Gaussian norm. Zero polynomials are trivial. The same estimate holds for Gaussian inputs.

Call an input admissible when it has form $Y+V$, where $Y$ has either law and the norm of $V$ has bounded moments of each fixed order. Dependence is allowed. Estimate (5) transfers to such inputs by exact Taylor expansion and Hölder, since
$$
 E_\gamma\|\nabla^i p\|_F^2\le (j)_i E_\gamma\|p\|^2.
$$
This follows by Hermite orthogonality, each differentiation summed over coordinates multiplying the squared norm of order $l$ by $l$ and reducing that order by one. It also gives the Gaussian polynomial Poincaré inequality by discarding constants. Below $O_r$ bounds refer to $L^r$ at admissible inputs, for each fixed $r\ge2$, with constants allowed to depend on the input moment bounds. Equation (4) and $|d_i(s)|\le s^2$ give $\|B\|=O_r(1)$. Hence $T^{-1}Y$ for $Y\sim P$ is admissible. The argument does not require a second moment of $dP/d\gamma$.

### The residual calculation

Write $B_0,D_0$ for the unclipped field and derivative, and set
$$
 C_3=\tfrac16\sum c_i a_i s_i^3,\quad
 C_4=\tfrac1{24}\sum c_i(6w_i-1)h_i s_i^4,\qquad U=\nabla C_3=3B_0-m .
$$
The term $+2$ ensures $z^\top B_0-\operatorname{tr}D_0=C_3$. The unnormalized log density of $T^{-1}_\#P$ relative to $\gamma$ is
$$
 W=F(Tz)-z^\top B-\tfrac12\|B\|^2+\log\det(I+D).
$$
I obtain
$$
 R=C_4+U^\top B_0-\tfrac12\|B_0\|^2-\tfrac12\operatorname{tr}D_0^2,\qquad
 W-R=O_r(\delta),\qquad R-E_\gamma R=O_r(\delta).                            \tag{6}
$$
Here are the estimates needed to reproduce (6).

* By (4), $B_0,U,D_0$ have bounded fixed moments and $\nabla C_4=O_r(\sqrt J)$. The mean of $B_0$ is $m/2$. For any $x$, the variance of $x^\top B_0$ is $2/36$ times the squared Frobenius norm of $\sum c_i a_i(x^\top u_i)u_i^{\otimes2}$ by the centered Gaussian square identity. Hence $\operatorname{Cov} B_0\preceq S/18$. For $V=B_0,U$ or $5B_0-m$, this implies $E_\gamma V^\top S V\lesssim J+M$. By (4),
  $$
  E_\gamma\|D_0 V\|^2\le \tfrac19\sum c_i h_i E_\gamma[s_i^2(u_i^\top V)^2]
  \lesssim E_\gamma V^\top S V .
  $$
  The last step is Cauchy–Schwarz and (5) for Gaussian quadratics. Also $\mathcal D:z\mapsto D_0(z)$ satisfies $\mathcal D^*\mathcal D\preceq S/9$ by (4), giving $E_\gamma\|\mathcal D^* D_0(z)\|^2\le\operatorname{tr}S^2/81$. Differentiation gives the short formula $\nabla R=\nabla C_4+D_0(5B_0-m)-\mathcal D^*D_0$. Poincaré and (5) give the last assertion of (6).
* Use $1_{\{|s_i|>1/\sqrt{h_i}\}}\le h_i^{j/2}|s_i|^j$. With $j=1$ in (4), $B-B_0,D-D_0$ are $O_r(\sqrt J)$. In the scalar cancellation use $j=2$ **before summing** to bound $C_3-z^\top B+\operatorname{tr}D$ by $O_r(\sum c_i h_i^{3/2})=O_r(\sqrt J)$. The last step uses Cauchy–Schwarz and $L_2=O(1)$. Multiplying a vector error by $\|z\|$ instead could lose the rate.
* Jensen on each eigenvector of $D$, with weights $c_i(u_i^\top v)^2$ and the remaining weight at zero, gives $\operatorname{tr}|D|^j\le 3^{-j}\sum c_i h_i^{j/2}|s_i|^j$ for $j\ge2$. The log determinant beyond its quadratic term is bounded by a constant times $\operatorname{tr}|D|^3$, hence $O_r(\sqrt J)$. Replacing $D$ by $D_0$ in the quadratic term costs the same by Frobenius Cauchy–Schwarz.
* The absolute fifth derivative of the logistic cumulant is bounded. Taylor at the fitted logits bounds $F-C_3-C_4$ at $Tz$ by $O_r(\sum b_i h_i^{5/2})=O_r(\sqrt J)$. The quartic change is $O_r(\sqrt J)$ by integrating its gradient. The exact cubic change beyond $U^\top B$ is $\tfrac32 B^\top D_0 B+C_3(B)$. In the first term use $D_0 B_0=O_r(\delta)$ and the clipping estimate. In the last use the pointwise simplification
  $$
  6|C_3(v)|\le (v^\top S v)^{1/2}\big\{\sum c_i(u_i^\top v)^4\big\}^{1/2}
  \le (v^\top S v)^{1/2}\|v\|^2 .
  $$
  Equation (5) applied to $S^{1/2}B_0$ and the clipping estimate give $S^{1/2}B=O_r(\delta)$. The other replacements of $B$ by $B_0$ cost $O_r(\sqrt J)$.

For densities $p',q'$ with log ratio equal to $W$ plus a constant, any real $c$ gives
$$
 \mathcal J(p',q')\le \tfrac12\int(p'+q')(W-c)^2 .                         \tag{7}
$$
Indeed integrate $(p'-q')(W-c)$, use Cauchy–Schwarz with weight $p'+q'$, then $2(x-y)^2/(x+y)\le(x-y)\log(x/y)$. Here the moments ensure finiteness. Take $p'=T^{-1}_\#P$, $q'=\gamma$, $c=E_\gamma R$. Invariance under $T$ proves the deterministic claim. As a sign check, Gaussian integration by parts gives $E_\gamma U^\top B_0=E_\gamma C_3^2=E_\gamma(\|B_0\|^2+\operatorname{tr}D_0^2)$. Thus $E_\gamma R=E_\gamma C_4+E_\gamma C_3^2/2$. This potentially order-one term will cancel across precision pairs.

## 3. Complete arrays with unbounded effects

All estimates below hold on events of probability tending to one, uniformly over the entire precision rectangle and the reference pair $(1,1)$. Write $s=g^{-1/2}$. The goal is the rate $s$, without a $g^{o(1)}$ loss in the final norm estimates.

### Mode control

Use a representative of the true flipped effects with coordinates $(\alpha_i^*,-\beta_j^*)$ and let $a_v^*=\exp(-|\theta_v^*|)$ for those coordinates **before** projecting to $E$. In the bounded-logit case use the centered representative, bounded by twice the logit bound by taking row and column means. In the Gaussian case, for any fixed finite list of exponents $t>0$, with probability tending to one
$$
 \max_v|\theta_v^*|\lesssim\sqrt{\log g},\qquad
 \sum_v(a_v^*)^{-t}\lesssim_t g .
$$
Use Gaussian tails and the law of large numbers. The same bounds hold deterministically in the bounded case. Both sums of $a_v^*$ within the families are comparable with $g$. Below abbreviate $a_v^*$ by $d_v$.

At the projection of truth to $E$ the likelihood Hessian $L_*$ is a weighted complete bipartite Laplacian with minimum logistic weight $\kappa\ge g^{-o(1)}$. On $E$, $(I+L_*)^{-1}$ has sup norm $O(1/(\kappa^2 bg))$. Indeed $K=I-L_* /(bg)$ is symmetric stochastic, with diagonal at least $3/4$ and opposite entries at least $\kappa/g$. Every entry of $K^2$ is at least $\kappa^2/g$. Removing the common row of that size gives contraction by $1-2\kappa^2$ on $E$ every two steps. Sum the geometric resolvent with factor $bg/(1+bg)$.

The likelihood gradient has sup norm $O(\sqrt{g\log g})$ by bounded-sum concentration at each vertex and a union bound, conditional on truth. The prior gradient is uniformly $O(\sqrt{\log g})$ since $C_\lambda$ has bounded sup norm. Solve the stationary equation by multiplying the remainder after subtracting $(I+L_*)$ times the increment by $-(I+L_*)^{-1}$. On a sup ball of radius $r$ the remainder has Lipschitz bound $O(1+gr)$, by the bounded third derivative and the prior difference. Taking twice the bound for the image of zero as radius gives $r=g^{-1/2+o(1)}$ and a contraction for large $g$. All operators preserve $E$. Strict convexity gives the unique modes $\hat\theta_\lambda$ and uniform fitted logit errors $g^{-1/2+o(1)}$. No union bound over a continuum of modes was taken.

### Weighted inverse bounds

At all these fits and between them, the edge weights are at least $c d_i d_{g+j}$ since $w(t)\ge e^{-|t|}/4$. For the reference Hessian on $E$ this implies the useful inequality
$$
 x^\top H x\ \gtrsim\ g\sum_v d_v x_v^2,\qquad x\in E.                        \tag{8}
$$
In detail, for the product-weight graph let $A_*,B_*$ be the two weight sums and $\bar x_a,\bar x_b$ the two weighted means. Its energy equals
$$
 B_*\sum_a d_i(x_i-\bar x_a)^2+
 A_*\sum_b d_j(x_j-\bar x_b)^2+
 A_* B_*(\bar x_a-\bar x_b)^2.
$$
This controls $g\sum d_v(x_v-\bar x_a)^2$. Since $\sum x_v=0$, Cauchy–Schwarz gives $(2g\bar x_a)^2\le(\sum d_v^{-1})\sum d_v(x_v-\bar x_a)^2$. Thus the shift by the mean can be removed at constant cost. By the variational formula for the inverse, for any $f\in E$,
$$
 f^\top H^{-1}f\lesssim g^{-1}\sum_v d_v^{-1} f_v^2,\qquad
 h_{ij}\lesssim g^{-1}(d_i^{-1}+d_{g+j}^{-1}).                               \tag{9}
$$
Extend $H^{-1}$ by zero on $n$. The first inequality gives domination by a constant times the compression of $\operatorname{diag}(1/d_v)/g$ to $E$. Taking the trace and the squared Frobenius norm gives $\operatorname{tr}H^{-1}=O(1)$ and $\|H^{-1}\|_F=O(s)$. For the latter use eigenvalue monotonicity and contraction of the compression in Frobenius norm. In particular
$$
 \sum_i b_i h_i^r\lesssim_r g^{2-r}\quad(r\ge 2\ \text{fixed}),\qquad
 h_{\max}\le g^{-1+o(1)},\qquad L_2=O(1),\quad J=O(s^2).
$$
Here and below impose only the finitely many empirical exponential moment bounds needed at each chosen order. The same inequalities hold at each $\lambda$.

One common calculation bounds the two directions that could see the largest leverages. For
$$
 f=H^{1/2}m=\sum_i b_iw_i(2p_i-1)h_i x_i,\qquad\text{or}\qquad
 f=\Delta\hat\theta ,
$$
we have $|f_v|\lesssim d_v^{-1}$. For the first use (9) summed over incident edges. For the second, each contrast or common projection subtracts or adds group averages of bounded absolute size, while $|\hat\theta_v|\lesssim 1+|\theta_v^*|$. Equations (8)–(9) give $\|H^{-1/2}f\|=O(1)$ and, for $z_f=H^{-1}f$, $\sum d_v z_{fv}^2\lesssim g^{-1}$. Thus $\|z_f\|_1=O(1)$. In the full matrix $I+L$ the diagonal is $\gtrsim gd_v$ and off-diagonal entries are bounded. The coordinate equations, valid since $f,z_f\in E$, give $|z_{fv}|\lesssim g^{-1}d_v^{-2}$. It follows that
$$
 (H^{-1/2}f)^\top S(H^{-1/2}f)
 =\sum_i b_i w_i h_i(x_i^\top z_f)^2\lesssim g^{-1}.                          \tag{10}
$$
For example the edge sum is bounded by $C g^{-3}\sum_{ij}(d_i^{-5}+d_{g+j}^{-5})$. Hence $M=O(s^2)$, proving the unbounded-effects map rate at the reference. Also
$$
 \|\ell\|=O(1),\quad \ell^\top S\ell=O(s^2),\quad
 |\operatorname{tr} A|=O(1),\quad \|A\|_F=O(s).                              \tag{11}
$$
For the last use $-\|\Delta\|_{\rm op}H^{-1}\preceq A\preceq\|\Delta\|_{\rm op}H^{-1}$ or expand $A$ as the sum of the three scaled positive semidefinite compressions $H^{-1/2}P_jH^{-1/2}$. Each compression is dominated by $H^{-1}$. Taking $f=P_j\hat\theta$ in the same argument gives the stored coefficient bounds used after (3).

### Common polynomial moments

Let $P_\lambda$ denote the exact conditional law expressed in **reference** $z$ coordinates. For the joint theorem we need (5) uniformly for $P_\lambda$. To see this, write $H_\lambda$ for the Hessian at its own mode. All Hessians on the segment between the two modes are comparable with $H$ in quadratic form since the logit changes tend uniformly to zero, $|(\log w)'|\le1$ and the prior eigenvalues stay bounded above and below. Integrating the coefficient gradient at precision $\lambda$ from $\hat\theta$ to $\hat\theta_\lambda$ therefore yields
$$
 \|H^{1/2}(\hat\theta_\lambda-\hat\theta)\|\lesssim \|\ell\|=O(1).
$$
Moreover $\|H^{-1/2}H_\lambda H^{-1/2}-I\|_F=O(1)$. Its prior term is $A$. For the likelihood term apply (4) with coefficients $w(t_{i,\lambda})/w_i-1$, bounded by a constant times $|x_i^\top(\hat\theta_\lambda-\hat\theta)|$. The weighted squared sum is bounded by the squared mode displacement just obtained.

Consequently the Gaussian at the new mode, in reference coordinates, is a shift of bounded norm plus a linear transformation of $\gamma$ whose covariance and inverse covariance have bounded operator norms and whose covariance differs from identity by bounded Frobenius norm. Its positive square root differs from identity by bounded Frobenius norm too. Coupling with the same standard normal gives an admissible perturbation under $\gamma$ by (5) for Gaussian linear maps. First apply (5) to the polynomial expressed in the new mode coordinates under its own posterior, then use this coupling for the resulting Gaussian norm. This proves (5) in reference coordinates uniformly under $P_\lambda$. The Taylor argument extends it to admissible perturbations of $P_\lambda$. In particular $T^{-1}_\#P_\lambda$ and $N(-\ell,I)$ are admissible. All preceding polynomial estimates and (6) hold under both laws.

## 4. Proof of the joint KL bound

The log density relative to $\pi(d\lambda)\gamma(dz)$ in reference mode coordinates, up to a single global additive constant, is
$$
 \tfrac12\log|C_\lambda|-\tfrac12\hat\theta^\top\Delta\hat\theta
 + F(z)-\ell^\top z-\tfrac12 z^\top A z .
$$
Use the change of variables $z=T(x)$, $x=y-\ell$, with reference measure $\pi(d\lambda)\gamma(dy)$. The Gaussian translation gives $+\|\ell\|^2/2$ after combining with $-\ell^\top x$. Subtract (2). The unnormalized log ratio of the two **joint** laws in $(\lambda,y)$ is therefore
$$
 W(x)-\ell^\top(B(x)-m/2)
 -\tfrac12\{(x+B(x))^\top A(x+B(x))-\operatorname{tr}A\}.                    \tag{12}
$$
Under either pulled-back law, conditional on any $\lambda$, this equals $E_\gamma R+O_r(s)$. The first term follows by (6) and (10). For the second, the centered polynomial $\ell^\top(B_0-m/2)$ has Gaussian variance at most $\ell^\top S\ell/18$, so use (5), (11) and the clipping estimate. For the third, the centered quadratic on a Gaussian input has variance $2\|A\|_F^2$. Its argument $x+B(x)$ is admissible, so (5) again applies. The common constant $E_\gamma R$ has no dependence on $\lambda$.

Now apply (7) **once to the joint distributions** with $c=E_\gamma R$. The conditional moment bounds hold for any two mixing laws on the rectangle. Both joint densities can be taken relative to $\pi\times\gamma$, including atomic priors. Restoring (1) costs zero in either KL direction by factorization. This proves (3), including the outer law by marginalization. No ambiguity about an unknown normalizing constant remains.

A useful corollary for evidence follows by integrating conditionally. If $Z_\lambda$ is the likelihood integrated against the normalized prior at $\lambda$, then uniformly on the rectangle
$$
 \log Z_\lambda=\text{constant independent of }\lambda+L(\lambda)+O(s).
$$
Indeed, for each $\lambda$ the log integral of the exponential of (12) under $\gamma(dy)$ equals its Gaussian expectation plus the reverse conditional KL, which is $O(s^2)$ by (7). Its expectation is $E_\gamma R+O(s)$. The term $-\ell^\top m/2$ accounts for the change in prior score evaluated against the leading posterior mean correction. It need not vanish for remote precision choices. The direct joint proof avoids relying on the absolute size of the ordinary Laplace evidence error.

## 5. Higher orders, including unknown precisions

**Theorem 2.** For any fixed integer $k\ge2$ in Theorem 1 there is an explicit proposal $Q_k$ with $\mathcal J(P,Q_k)=O_k(g^{-k})$ on the same kind of high probability events. It uses $1+\lceil\log_2 k\rceil$ invertible conditional maps and a scalar correction to (2). For the bounded-logit deterministic assumptions of Theorem A the corresponding known-precision result holds with $s=\sqrt{h_{\max}}$ and bound $O_k(s^{2k})$.

Here are details of the extension of [the order-doubling argument](../replication/README.md#5-higher-orders-are-possible-at-a-cost). In both versions
$$
 \delta=O(s),\qquad \sum b_i h_i^{2+t/2}=O_t(s^t)\quad(0\le t\le 2k).
$$
For the array use (9), for the bounded version use $L_2=O(1)$. The array assertion would lose powers of $g^{o(1)}$ if only maximum leverage were used.

Let $F_{k+3}$ be the Taylor polynomial through degree $k+3$. For fixed $\lambda$, let $W_1(y)$ be (12), $x=y-\ell$. In the deterministic case use $\ell=0,A=0$. Define
$$
\begin{aligned}
 P_1(y)={}& F_{k+3}(x+B_0(x))-C_3(x)-\tfrac12\|B_0(x)\|^2
   +\sum_{j=2}^{k+1}\frac{(-1)^{j+1}}j\operatorname{tr}D_0(x)^j \\
 &-\ell^\top(B_0(x)-m/2)
 -\tfrac12\{(x+B_0(x))^\top A(x+B_0(x))-\operatorname{tr}A\}.
\end{aligned}
$$
This polynomial satisfies $W_1-P_1=O_r(s^k)$ on admissible inputs and $\|P_1^\circ\|_{L^2(\gamma)}=O(s)$, where $p^\circ=p-E_\gamma p$ in variable $y$. For the first assertion the absolute Taylor remainder and the trace beyond order $k+1$ cost $O_r(\sum b_i h_i^{2+k/2})$. All fixed positive derivatives of the logistic cumulant are bounded by differentiating the logistic polynomial recurrence. Use clipping indicator power $k+1$ for the scalar cancellation. For the vector and matrix errors use power $k$ inside (4), costing the square root of $O_r(\sum b_i h_i^{2+k})$. The trace replacements telescope with bounded Frobenius moments. The gradients of the homogeneous terms of $F_{k+3}$ of degree $j\ge3$ have squared norm at most $C_j\sum c_i h_i^{j-2}|u_i^\top z|^{2j-2}$ by (4), since derivatives of order at least two at the fit are $w_i$ times bounded polynomials in $p_i$. Integrate along the interpolation of the two arguments. For the precision quadratic, $\|Ax\|$ has bounded fixed moments by (5) and (11), so the same replacement is valid. The second assertion now follows from (6) and (12).

Suppose the current pulled-back log ratio $W_j$ has a polynomial $P_j$ of bounded degree with the same $O_r(s^k)$ error at admissible inputs and centered Gaussian norm $O(s^d)$, $d\ge1$. Decompose $P_j^\circ=\sum_{l\ge1}p_l$ by Hermite order, and let
$$
 u=\sum_{l\ge1}\nabla p_l/l .
$$
Then $y^\top u-\operatorname{div}u=P_j^\circ$ since $y^\top\nabla-\Delta_y$ acts on order $l$ by $l$. The Laplacian here acts on $y$. The field and all its derivatives are $O_r(s^d)$ in Frobenius norm by (5) and Hermite differentiation.

To ensure global invertibility put $E_u=\sum_{i=0}^{\deg u}\|\nabla^i u\|_F^2$, $a=1/2000$. Use $\chi=1$ for $E_u\le a$, $\chi=0$ for $E_u\ge2a$, and $\chi=1-3t^2+2t^3$ for $t=(E_u-a)/a$ in between. Set $v=\chi u$, using zero for an identically zero field. Since $\|\nabla E_u\|\le2E_u$ and the scalar cutoff derivative is bounded by $3/(2a)$,
$$
 \|Dv\|_F\le7\sqrt{E_u}\,1_{\{E_u\le2a\}}\le 7\sqrt{2a}<1/3 .
$$
The map $y\mapsto y+v(y)$ is globally invertible by the same contraction. Its inverse displaces points by at most $\sqrt{2a}$. The cutoff event $E_u>a$ has probability $O(s^M)$ at every fixed power $M$ by moment bounds. A dimension-dependent trace estimate is unnecessary because
$$
 y^\top v-\operatorname{div}v=\chi P_j^\circ-\nabla\chi^\top u .
$$

Precompose by this map. The next residual is $W_j(y+v)-y^\top v-\|v\|^2/2+\log\det(I+Dv)$. Use
$$
 P_{j+1}=P_j(y+u)-P_j^\circ(y)-\tfrac12\|u\|^2
   +\sum_{l=2}^k\frac{(-1)^{l+1}}l\operatorname{tr}[(Du)^l].
$$
The old error is evaluated at an admissible perturbation. Removing the cutoff in the polynomial composition, divergence identity and trace powers costs $O_r(s^k)$ by Hölder on the cutoff event, subtracting constants before comparing polynomial evaluations. Although $Dv$ need not be symmetric, its operator norm is below one and the trace series has remainder bounded by $C_k\|Dv\|_F^{k+1}$. This follows by integrating the inverse-matrix series along $I+tDv$ and bounding $|\operatorname{tr}(Dv)^l|\le\|Dv\|_F^2\|Dv\|_{\rm op}^{l-2}$ for $l\ge2$. The new approximation error stays $O_r(s^k)$. The difference $P_j(y+u)-P_j(y)$ is $O_r(s^{2d})$ by integrating its gradient against $u$. All other nonconstant contributions start at that order. Hence the centered order doubles.

After $\lceil\log_2 k\rceil$ precompositions take $c_k(\lambda)=E_\gamma P_{\rm final}$. Use $L+c_k$ as the outer log weight. Relative to this weight the final residual is $O_r(s^k)$ under both conditional laws by (5) and the bounded movements of the additional inverses. Apply (7) with zero center to the joint laws. This proves Theorem 2. The conditional maps are invertible at each $\lambda$, which suffices by disintegration even for discrete priors.

For fixed $k$ all polynomial manipulations and Gaussian moments require at most $g^{O_k(1)}$ operations by dense expansion. In particular $c_k$ is a polynomial of bounded degree in the three precision coefficients since the cutoffs are absent from $P_j$. After substituting the harmonic precision it belongs to a fixed finite-dimensional space of rational functions with no poles on the rectangle. It is uniformly $O_k(1)$ there by the initial mean bound and the successive $O_r(s^{2d})$ changes. Consequently its derivatives are uniformly bounded on that rectangle by equivalence of norms on this space. One may collect coefficients over the fixed common denominator before bounding derivatives for the envelope in Section 1. There is no useful cost bound uniform in $k$. I would present this as an existence and accuracy result.

## 6. The obstruction, even with dependent Gaussian candidates

Keep $b$ fixed and use the reference coordinates from Section 1. Define the symmetric tensor and its centered third-order Gaussian polynomial
$$
 K_3=\sum c_i a_i u_i^{\otimes3},\qquad
 U_3=\tfrac16\sum c_i a_i(s_i^3-3s_i),\qquad v_g^2=\|K_3\|_F^2/6 .
$$
Suppose $v_g\to v>0$, allowing subsequences. For any fixed number $N$ of candidates, each marginal may be a different data-dependent Gaussian, fixed before the draws. A rule chooses one unmodified candidate using the whole list and any randomization. Allow full knowledge of the target. For a fixed precision pair the sharp limiting infima of TV are
$$
\begin{array}{ll}
 \text{independent candidates} &\displaystyle
 D_N(v)=\sup_x\{\Phi(x)^N-\Phi(x-v)\},\\[3pt]
 \text{arbitrary coupling of Gaussian marginals} &\displaystyle
 C_N(v)=\sup_x\{\bar\Phi(x-v)-N\bar\Phi(x)\}
 =\bar\Phi(t-v)-N\bar\Phi(t),\quad t=v/2+\log(N)/v .
\end{array}                                                                \tag{13}
$$
Here $\Phi$ and $\bar\Phi$ are the standard normal CDF and upper tail. The second line permits dependence far beyond joint Gaussianity. Both values are strictly positive. For arbitrary precision mixing, the same expressions are **lower bounds** for approximating the effect marginal, and hence for any joint procedure whose effect candidates have those Gaussian marginals. I do not claim attainment for a general hyperposterior. A random choice of Gaussian averaged out before comparison can give a non-Gaussian marginal and is outside this premise.

### The nonzero variance

For bounded logits with nonvanishing true mean square, the tensor norm stays bounded away from zero. Indeed undoing whitening gives $\sum b w_i(2p_i-1)x_i^{\otimes3}$. Its diagonal vector $d$ satisfies $d^\top\hat\theta=\sum b w_i(2p_i-1)t_i\gtrsim b\sum t_i^2$ since each nonzero design entry is $\pm1$. Also $\|\hat\theta\|^2\le\sum t_i^2/g$ on $E$ by the complete graph spectrum. Consequently $\|K_3\|_F^2\ge\|d\|^2/\|H\|_{\rm op}^3\gtrsim\sum t_i^2/(b g^2)$. Uniform mode consistency transfers the lower bound. The upper bound follows from (4). This proves the persistent-skew hypothesis by subsequences, including for varying bounded truth.

For independent Gaussian true effects $A_*,B_*$ of the two types in the **unflipped** convention, put
$$
 d_a(x)=E w(x+B_*),\qquad f_a(x)=E[w(x+B_*)\tanh((x+B_*)/2)]
$$
and interchange the families for $d_b,f_b$. Then in probability
$$
 v_g^2\ \longrightarrow\
 \frac1{6b}\left(E\frac{f_a(A_*)^2}{d_a(A_*)^3}
                  +E\frac{f_b(B_*)^2}{d_b(B_*)^3}\right)>0 .                 \tag{14}
$$
This recovers [Theorem D](../replication/README.md#6-unbounded-gaussian-effects-on-a-complete-array) for unit variances.

For a proof use the full reference Hessian $H_{\rm full}=D+K$ with $D$ diagonal and $K$ off-diagonal. For any edge vectors $x_i,x_j$,
$$
 x_i^\top H_{\rm full}^{-1}x_j=x_i^\top D^{-1}x_j+O(g^{-2+o(1)}).
$$
Expand the inverse as $D^{-1}-D^{-1}KD^{-1}+D^{-1}KH_{\rm full}^{-1}KD^{-1}$. The middle contribution has the stated bound by sparsity of the two edge vectors and bounded entries of $K$. Each $KD^{-1}x_i$ has norm $O(g^{-1/2+o(1)})$ and component along $n$ equal to $n^\top D^{-1}x_i=O(g^{-3/2+o(1)})$, because $Kn=(I-D)n$. On $E$ the inverse norm is $O(g^{-1+o(1)})$ by (8). This proves the expansion including the null direction.

In $\|K_3\|_F^2$ the edge inner products enter cubed with coefficients $b w_i(2p_i-1)$ per edge. Disjoint ordered pairs contribute $O(g^{-2+o(1)})$ in total, equal pairs $O(g^{-1+o(1)})$, and replacing the inner products for the $O(g^3)$ distinct incident pairs costs $O(g^{-1+o(1)})$. Shared endpoints always have matching signs. Thus
$$
 6v_g^2=\sum_{v=1}^{2g}
 \frac{(\sum_{i\ni v} b w_i(2p_i-1))^2}{(1+\sum_{i\ni v} b w_i)^3}+o(1).
$$
Each incident average of $w$ or $w(2p-1)$ differs from its conditional expectation at the true effect by $g^{-1/2+o(1)}$ uniformly. Use bounded derivatives and mode consistency, then condition on that vertex, apply bounded-sum concentration over the opposite family, and take a union bound. Since $d_a(x),d_b(x)\gtrsim e^{-|x|}$, substitution costs $o(1)$ after summing. The law of large numbers applies by $f^2/d^3\le1/d$. Positivity follows because $e^x f_a(x)\to E e^{-B_*}>0$ as $x\to\infty$ by dominated convergence and the Gaussian has positive right-tail mass. The other term has the same property. When all true probabilities are a common $p$, the same vertex calculation gives $v^2=(2p-1)^2/(3bp(1-p))$.

### Tilt and uniformity

Under $\gamma$, $E U_3^2=v_g^2$ by Wick orthogonality and $C_3=U_3+m^\top z/2$. Every proper matrix flattening of $K_3$ has operator norm at most $\max|a_i|=o(1)$ by factoring through the two contraction matrices in (4). For each precision, write $b_\lambda=m/2-\ell$. Up to a constant the log density of $P_\lambda$ relative to $\gamma$ is
$$
 U_3+b_\lambda^\top z+e_\lambda(z),\qquad
 e_\lambda=F-C_3-E_\gamma C_4-\tfrac12(z^\top A z-\operatorname{tr}A).
$$
The error is $O_r(s)$ under both laws by (5), the quartic gradient estimate, the absolute fifth-order remainder and (11). The vector $b_\lambda$ has bounded norm.

Along any subsequence with $\|b_\lambda\|^2\to a^2$, $(U_3,b_\lambda^\top z)$ under $\gamma$ tends to independent centered normals with variances $v^2,a^2$. To check the moment proof, expand products of Wick polynomials by pairing indices between distinct factors, obtained by multiplying the generating functions $e^{t^\top z-\|t\|^2/2}$ and taking expectations. In a connected component of at least three factors, a vertex touching two neighbors must be cubic. Contract it first with one neighbor over all shared indices. This costs a vanishing proper flattening norm times a bounded Frobenius norm. Merging along the remaining edges costs bounded factors by Cauchy–Schwarz. Only two-vertex pairs of equal orders survive. These are the Gaussian moments, which determine the limit.

Let $X$ be the displayed log density before normalization. Exponential tilting is justified because $E_{P_\lambda}|X|^2=O(1)$ by the uniform polynomial transfer. In fact $\log E_\gamma e^X\le E_{P_\lambda}X=O(1)$ by nonnegativity of KL. Hence $E_\gamma e^X1_{\{X>t\}}\le C/t^2$. This gives both normalization convergence and
$$
 U_3/v\Rightarrow N(v,1)\quad\text{under }P_\lambda .
$$
The same limit holds uniformly over $\lambda$ by the subsequence proof and therefore under every hyperposterior on the rectangle. This is the step needed to retain a lower bound after mixing.

### What Gaussian competitors can do

For each of the finitely many candidate laws, pass to a common subsequence along which its affinity with $\gamma$ either tends to zero or stays bounded below. In the first case there are sets of $\gamma$ mass tending to one and candidate mass tending to zero, since the overlap is bounded by affinity. Intersect these sets for all such candidates. The target still assigns probability tending to one by the uniform integrability above and the lower bound on $E_\gamma e^X$ from Jensen. This also discards singular candidates. All comparisons can be made on $E$ by projection.

For a remaining $G=N(\mu,\Sigma)$ the affinity by completing squares is
$$
 e^{-\mu^\top(I+\Sigma)^{-1}\mu/4}
 \prod_j\left(\frac{2\sqrt{\lambda_j(\Sigma)}}{1+\lambda_j(\Sigma)}\right)^{1/2}.
$$
A positive lower bound keeps all eigenvalues in a fixed compact subset of $(0,\infty)$ and gives $\|\mu\|+\|\Sigma-I\|_F+\|\Sigma^{1/2}-I\|_F=O(1)$ by the quadratic minimum of the negative log factor. Couple by $z\mapsto\mu+\Sigma^{1/2}z$. In the third Wick term, telescope the three linear factors one at a time. The changed factor has bounded Frobenius norm against a vanishing flattening. For the lower orders the generating function adds the factor $\exp(t^\top\mu+t^\top(\Sigma-I)t/2)$. Each term contracts at least one $\mu$ or $\Sigma-I$ first against a proper flattening. Remaining factors have bounded norms, using operator norm on free indices. Thus the coupled difference in $U_3$ is $o_{L^2}(1)$. Every remaining marginal has $U_3/v\Rightarrow N(0,1)$.

Intersect the event $U_3/v>x$ with the common high-probability set just constructed. Its target probability tends to $\bar\Phi(x-v)$. The pool can hit it with probability at most $1-\Phi(x)^N+o(1)$ under independence, or $N\bar\Phi(x)+o(1)$ in general. These bounds hold even if some candidates were discarded. Subtract and optimize. In the second case the derivative vanishes at $t$ in (13), and the ratio of shifted to standard normal densities exceeds $N$ above $t$, proving strict positivity. This proves uniform lower bounds by subsequences. No selector can move a candidate.

### Attainment for a fixed precision

Take $G_o=N(b_\lambda,I)$ on $E$ in reference coordinates. Add the exact Gaussian null conditional (1) when constructing full candidates. Each full marginal remains Gaussian. Under $G_o$, the error $e_\lambda$ tends to zero by (5) and admissibility. The preceding tilt and coupling show
$$
 dP_\lambda/dG_o\ \Rightarrow\ \exp(vZ-v^2/2)\quad\text{under }G_o,\qquad
 Z\sim N(0,1).
$$
Indeed the normalizer of $e^X$ tends along subsequences to $\exp((v^2+a^2)/2)$ and the Gaussian translation contributes $\exp(\|b_\lambda\|^2/2)$. The ratios have mean one, equal to the limiting mean, hence are uniformly integrable.

For iid candidates from an atomless $G$, the optimal error is $\sup_B\{P(B)-1+(1-G(B))^N\}$. On a finite partition make a network with one source edge of capacity equal to each list probability, unbounded edges from lists to their members, and member-to-sink capacities given by target masses. A cut with label set $B$ on the sink side has minimum capacity $P(B^c)+\Pr(\text{list hits }B)$. Match that much by maximum flow and send any leftover lists to arbitrary members. The hit bound proves optimality. For general $P\ll G$ bin the likelihood ratio, approximating it in $L^1(G)$ by conditional means. Selecting by labels returns the conditional $G$ within each bin. This gives the formula by approximation. At any fixed $G$ mass, a top likelihood-ratio set maximizes the target mass. Uniform integrability and almost everywhere convergence of quantiles to those of the continuous lognormal limit give $L^1$ convergence of quantiles, hence uniform convergence of their top integrals. The limiting top set of mass $\bar\Phi(x)$ has target probability $\bar\Phi(x-v)$. This proves the first equality in (13).

For freely coupled candidates with common marginal $G$, any selectable law $R$ satisfies $R\le NG$. Conversely take any such probability $R$, draw one designated point from $R$ and $N-1$ from $(NG-R)/(N-1)$, then randomly permute. A selector given just the list can sample the conditional distribution of the designated index. Each marginal is $G$. For $N=1$ use $R=G$. The closest dominated law is obtained by taking $\min(dP/dG,N)$ and filling the missing mass within the remaining capacity. Thus the optimal error is $E_G(dP/dG-N)_+$. Under $G_o$ this converges to $E(e^{vZ-v^2/2}-N)_+$, exactly the second line of (13). This construction establishes an infimum with oracle knowledge. It is not proposed as a way to generate the required coupling cheaply.

**Exact lower certificate.** At $p=3/4,b=1$, $v=2/3$. Taking $x=4/3$ gives $2\Phi(4/3)-1-\Phi(2/3)>0.07006$ even with coupling, and $\Phi(4/3)^2-\Phi(2/3)>0.0783$ for independent candidates. The rational check uses $\pi/4=\arctan(1/2)+\arctan(1/3)$ and integrates the signed Taylor bounds for $e^{-t^2/2}$. These are lower bounds at a single test threshold. The suprema in (13) may be larger.

### When the mixed effect marginal has the same sharp limits

Suppose the data-generating effects are Gaussian as above and their true precision pair $\lambda^*$ belongs to the support of a **fixed** $\pi$. Then both limits (13) also hold for the full marginal law of the effects after integrating out $\lambda$. This argument for sharpness uses the support condition. The joint approximation in Theorems 1–2 does not.

Indeed (2) divided by $g$ converges uniformly in probability, up to additive constants, to
$$
 \tfrac12\{\log\lambda_a+\log\lambda_b
 -\lambda_a/\lambda_a^*-\lambda_b/\lambda_b^*\}.
$$
The two sample contrast energies divided by $g$ converge to the generating variances by uniform mode consistency and the law of large numbers. The common energy divided by $g$ tends to zero by the same argument. The remaining terms are uniformly $O(1)$ before division by $g$, apart from the displayed determinant terms. The limit has a unique maximum at $\lambda^*$. A sufficiently small neighborhood of that point has positive prior mass and a strict limiting advantage over the complement of any prescribed neighborhood. Thus the proposed mixing law concentrates, and so does the exact one by (3).

On $E$, $\mathrm{TV}(P_\lambda,P_{\lambda^*})\lesssim\|\lambda-\lambda^*\|$ uniformly on the high probability events. Subtract the two log densities in reference coordinates. After removing constants their difference is a linear form and a centered quadratic with Gaussian norms $O(\|\lambda-\lambda^*\|)$ by the three stored directions and the smooth harmonic precision. Apply (5), (7) and Pinsker. To restore $q$, first change the $E$ marginal and then compare (1) at the common $E$ input from $P_{\lambda^*}$. The extra TV is bounded by
$$
 C\|\lambda-\lambda^*\|\,\big(1+E_{P_{\lambda^*}}|\rho^\top\theta|\big)
$$
by the one-dimensional Gaussian KL formula. The bracket is tight under the data law, since its expectation is one plus the prior absolute first moment of that normalized contrast at truth, by iterated expectation. Integrating over the concentrating precision posterior gives $o_{\Pr}(1)$ TV from the known-precision full effect posterior. Taking infima over a common candidate class changes the optimal errors by at most this TV. This proves sharpness for the mixed effect marginal in this case.

## 7. Priority and decision

I checked the following primary sources. Identifiers and theorem or section numbers are given in text to keep every document link relative.

* **Polynomial transports.** Alexander Katsevich and Anya Katsevich, *High-dimensional Laplace asymptotics up to the concentration threshold*, arXiv 2602.23151v2, Theorem 8.3 and equations (8.19)–(8.22), give Gaussian transformations of arbitrary fixed order. The posterior result was added in v2. Their first map evaluates a quadratic at a trace-shifted input. Its first-order TV theorem gives $C R^4d^2/\lambda$ under their derivative and scale conditions. Even inserting $\lambda$ equal to the cell count would leave $d^2/\lambda$ of constant size here. That substitution is only a scale comparison, since their normalized derivative assumptions require a separate check. I would concede priority for the basic quadratic and trace correction and for higher-order polynomial sampling. The scalar fold shows why clipping matters for reverse absolute continuity. The specific claims to defend are global inversion, the leverage rate for both KL directions and the uniform joint result.
* **Earlier integral and Gaussian results.** Shun and McCullagh, *Laplace Approximation of High Dimensional Integrals*, JRSS B 57 (1995), 749–760, and Ogden, *On the error in Laplace approximations of high-dimensional integrals*, arXiv 1808.06341, study high-dimensional integrals. A relative normalizing error and the TV of a full normalized posterior answer different questions. Katsevich and Rigollet, *On the Approximation Accuracy of Gaussian Variational Inference*, arXiv 2301.02168, already exploit Gaussian Hermite cancellations. I would make no general priority claim for the removal of linear and quadratic components.
* **Joint latent Gaussian inference.** Rue, Martino and Chopin, JRSS B 71 (2009), 319–392, §3, already approximate hyperposteriors and integrate over them. Grilli and Innocenti, arXiv 1607.05981, apply INLA to crossed logistic effects. Chiuchiolo, van Niekerk and Rue, arXiv 2112.02861, develop joint inference and skew-adjusted sampling from a mixture. Dutta, van Niekerk and Rue, arXiv 2502.19083, use skewed marginals with a Gaussian copula. Lai, Margossian and Sheldon, arXiv 2605.20345v2, correct integrated Laplace errors by importance sampling and study increasing the number of samples. These are serious alternatives to any claim of introducing joint inference or corrected evidence. The distinction here is the one-fit analytic weight (2) and the proof for the complete growing-dimensional law, including a continuous mixing measure and its error.
* **Other skew corrections.** Pozza, Durante and Szabó, *Skew-symmetric approximations of posterior distributions*, arXiv 2409.14167, Algorithm 1, use a draw or its reflection. With a fixed Gaussian base these are two Gaussian marginals, and (13) applies even if the reflection center differs from the base mean. Peiretti and Kasprzak, arXiv 2612.12017, also analyze a hyperbolic refinement. A changed envelope or a draw with non-Gaussian marginals requires its own analysis. The Gaussian obstruction only concerns the specified candidate laws.
* **Selection.** Block and Polyanskiy, PMLR 195 (2023), Lemmas 28 and 31, give the likelihood-ratio cap and the corresponding excess-mass obstruction. Khisti et al., ICLR 2025, arXiv 2410.18234, Theorem 1, and Hu et al., arXiv 2502.18779v2, equation (10) and §3.3, give finite selection and coupling formulas. The finite event optimization and the cap are prior tools. The point of Section 6 is their sharp evaluation after optimizing over arbitrary Gaussian marginals in this posterior sequence.
* **Proof inputs.** Chen, Dafnis and Paouris, arXiv 1306.2410, Theorem 1(i), allow singular joint Gaussian covariance. Carbery and Wright, *Distributional and $L^q$ norm inequalities for polynomials over convex bodies in $\mathbb R^n$*, Math. Res. Lett. 8 (2001), 233–248, Theorem 8 on p. 244, state the normed-space small-ball bound used here. The positive-real Stirling remainder follows from NIST DLMF §5.11(ii).

**Correctness and scope.** I found no counterexample to the stated fixed-replication results. The limiting variance formula (14) for unequal family variances and the conditional estimates behind (12) separate the jobs of complete observation, small leverages and known versus unknown scales. The mixing extension needs a compact precision range. An untruncated prior approaching zero or infinity, an intercept with a separate prior, incomplete arrays at fixed replication and a growing iteration order are outside the joint proof. The result gives no useful finite numerical KL constant or rounding-error guarantee. Internal competitors include the [exact rejection construction for weak signals](../moment-design/README.md). Its scope and random budget differ, and a speed advantage for this transport has not been demonstrated.

**Priority and publication.** Pursue for a **leading journal** as a focused paper on the separation at fixed replication and the one-fit joint remedy. *Bernoulli* is a plausible first target. An *Annals of Statistics* submission would be more compelling with a wider design theorem. The quadratic map or the selection cap in isolation would support at most a specialist paper given the direct precedents above. The search did not establish exclusive priority for the combination. Independent scrutiny should concentrate on (9)–(12), especially the uniform transfer between fitted modes. The most useful next proof is to replace complete observation by explicit graph conditions giving the weighted inverse and precision-direction estimates at the needed rate. An array within the stated assumptions on which the uniform log evidence difference from (2), after removing an additive constant, exceeds every multiple of $g^{-1/2}$ with nonvanishing probability would falsify the joint derivation.

## 8. Reproduction

Run `python3 -B -W error check.py` in this directory and compare stdout with [checks.txt](checks.txt). The standard-library [checker](check.py) uses rational arithmetic. It checks the scalar fold and slopes, the null-coordinate square completion and determinant, a nonseparable two-variable Gaussian polynomial calculation including the volume contribution, the precision tilt signs, a quartic Stein inversion, and the cutoff inequality. It also checks a three-label example with different free-coupling and iid optima and rational bounds on the normal probabilities in Section 6. The polynomial expectations use exact monomial moments. The certificate checks finite identities and inequalities only. The asymptotic statements rest on the proofs above. No simulation, fit, empirical tuning or extrapolation is used.

