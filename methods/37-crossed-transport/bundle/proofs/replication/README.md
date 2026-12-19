# Fixed replication in crossed logistic regression

**Independent referee report on [design-kl, §§6–8](../design-kl/README.md#6-typical-binary-arrays-and-the-limit-of-one-spare).** I find the asymptotic claims correct with the stated restriction to a single fixed Gaussian per comparison. The restriction matters. Here are three stronger conclusions.

* On a complete array with **one trial per cell**, a globally invertible correction to one Gaussian draw has KL in **each direction** of order at most $1/g$. This holds both for bounded true logits and for [unbounded iid Gaussian effects on a complete array](#6-unbounded-gaussian-effects-on-a-complete-array). Independent corrected draws give joint TV tending to zero for every $m=o(g)$. A higher-order construction is available under bounded logits.
* The best possible one-output TV from $N$ unchanged iid Gaussian candidates has a sharp limit. At true success probability $3/4$ everywhere and one trial per cell, **two candidates still leave TV above 0.07** asymptotically. This allows knowledge of the normalized posterior and optimization of the Gaussian.
* The reported one-spare curve is optimal for its chosen Laplace pool. Optimizing over all deterministic Gaussians gives the same function of a different standard deviation. For fair data the variance constant changes from $41/3$ to $5/3$. Thus the transition scale survives and the leading error can change substantially.

The results concern the complete vector of effects with known prior precision. Data can determine the proposal. Bounds are conditional on the fitted design, hence hold with probability tending to one under the corresponding design assumptions. A selector returns distinct candidate indices and may randomize. An independent random fit averaged over before measuring TV is a different optimization.

[Exact checks](check.py) · [Output](checks.txt) · [Original theorem statements](../design-kl/README.md#8-heterogeneous-effects-and-a-sharp-failure-at-fixed-replication)

## 1. A correction with global control

Write $\gamma=N(0,I)$ in mode and Hessian coordinates, $P$ for the posterior, and $dP/d\gamma\propto e^F$. For design row $x_i$, fitted probability $p_i$, $w_i=p_i(1-p_i)$ and trial count $b_i$, put
$$
 h_i=x_i^\top H^{-1}x_i,\quad u_i=H^{-1/2}x_i/\sqrt{h_i},\quad
 c_i=b_iw_i h_i,\quad s_i=u_i^\top z,\quad a_i=(2p_i-1)\sqrt{h_i}.
$$
Omit zero rows. The design has $\sum c_i u_i u_i^\top\preceq I$. Use the assumptions of the original logistic model and a fitted logit bound $|t_i|\le K$. Write
$$
 \epsilon=\max_i\sqrt{h_i}\le1,\qquad L=\sum_i c_i h_i\le L_0<\infty .
$$
All constants below can depend on $K,L_0$. These conditions are deterministic. For crossed arrays in §8 put $q=b\Delta$ with $\Delta=g$ in the complete case. Then $\epsilon^2=O(1/q)$ and $L=O(g/q)$, so the conditions apply for $q\gtrsim g$.

### Theorem A

Set $r_i=h_i^{-1/2}$, $l_i(s)=\max(-r_i,\min(s,r_i))$ and $b_i^\dagger(s)=2\int_0^s l_i(v)\,dv$. Thus $b_i^\dagger$ is the square with linear continuation. Use
$$
 B(z)=\frac16\sum_i c_i a_i\{b_i^\dagger(s_i)+2\}u_i,\qquad
 T(z)=z+B(z),\qquad Q=T_\#\gamma .
$$
Then $T$ is a global $C^1$ diffeomorphism and
$$
 \boxed{D(Q\Vert P)+D(P\Vert Q)\ \le C(K,L_0)\,h_{\max}\sum_i c_i h_i.}       \tag{A}
$$
In particular this is $O(g/q^2)$, or $O(1/(gb^2))$ for complete arrays. Constants here are theoretical, without a calibrated numerical bound. Pinsker and additivity give joint TV $O(\sqrt{mg}/q)$. In the persistent-skew setting of §8.2 this contrasts with the positive lower bound even for one selected Gaussian output. The changed draw escapes the candidate constraint.

**Why this map.** Write $C_3=\sum c_i a_i s_i^3/6$. With the square left intact, let $B_0$ denote the vector field and $D_0$ its derivative. In this section $B_0$ is a vector, distinct from the original paper's scalar KL bound. Then
$$
 z^\top B_0(z)-\operatorname{tr}D_0(z)=C_3(z).
$$
The $+2$ cancels a trace from changing volume. The quadratic and trace corrections are close to [A. Katsevich and A. Katsevich, equations (8.19)–(8.22)](https://arxiv.org/pdf/2602.23151#page=33). They apply the quadratic to a shifted input. Here both terms use the original input, and clipping guarantees a positive Jacobian everywhere. Their Theorem 8.3 is a major antecedent for arbitrary-order maps. Its first-order TV bound scales as $R^4d^2/\lambda$ under its derivative assumptions. Even setting $\lambda$ equal to the observation count would leave $d^2/\lambda$ of constant order here. The result to compare is the leverage bound in both KL directions.

### 1.1 Control of polynomial moments under the posterior

I use the original (3) as an input only to conclude $D(\gamma\Vert P)\le B_* = O(L_0)$. Its Gaussian inequality comes from [Chen, Dafnis and Paouris, Theorem 1(i)](https://arxiv.org/pdf/1306.2410#page=2). For any polynomial $f$ of degree at most $j\ge1$ with scalar, vector or tensor values and fixed $p\ge1$,
$$
 \|f\|_{L^p(P)}\le C_{j,p,B_*}\|f\|_{L^2(\gamma)} .                         \tag{B}
$$
Indeed $E=\{\|f\|\le 2\|f\|_{L^2(\gamma)}\}$ has $\gamma(E)\ge3/4$. The binary KL inequality gives $P(E)\ge\eta=\exp[-4(B_*+\log 2)/3]$. Now use log-concavity of $P$ and [Carbery and Wright, Theorem 8, p. 244](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0003/MRL-2001-0008-0003-a001.pdf#page=12) with their $q=jp$. This gives the constant $2(Cjp/\eta)^j$. The zero polynomial is immediate. The same estimate holds under $\gamma$. This use of a small-ball inequality avoids any assumption about a positive moment of the likelihood ratio above order one.

In fact (B) holds at **any** input $Z=Y+V$ with $Y$ distributed as $P$ or $\gamma$ and $\|V\|_{L^p}\lesssim_p 1$ for each fixed moment order $p$, with constants also depending on those bounds. Here and below a subscript on a norm denotes a moment, and the bounds are ordinary deterministic bounds. Dependence is allowed. Taylor expand the polynomial exactly around $Y$ and use Hölder and (B) on each derivative. In Frobenius norm
$$
 E_\gamma\|\nabla^i f\|_F^2\le (j)_i E_\gamma\|f\|^2
$$
with the falling factorial. Differentiating Hermite polynomials multiplies the squared norm of degree $k$ by $(k)_i$ after summing indices. The same calculation gives $\operatorname{Var}_\gamma f\le E_\gamma\|\nabla f\|^2$ for scalar polynomials.

Call these inputs $Z$ admissible. For any positive integer $k$,
$$
 \left\|\sum_i c_i d_i u_i^{\otimes k}\right\|_F^2\le\sum_i c_i d_i^2          \tag{C}
$$
by $\sum c_i(u_i u_i^\top)^{\otimes k}\preceq I$. Consequently $\|B(Z)\|_{L^p}=O(\sqrt L)$, using $|b_i^\dagger(s)|\le s^2$, (B) and Minkowski on the squared norm. Moreover
$$
 D(z)=DB(z)=\tfrac13\sum_i c_i a_i l_i(s_i)u_i u_i^\top,\qquad
 \|D(z)\|_{\rm op}\le1/3 .
$$
The inverse exists by the contraction $z=y-B(z)$ and is $3/2$-Lipschitz. In particular $\|T^{-1}(y)-y\|\le(3/2)\|B(y)\|$. Both $\gamma$ and the law of $T^{-1}(Y)$ for $Y\sim P$ are thus admissible inputs. This last assertion controls the global tails needed in the KL argument.

### 1.2 The transformed log density

Ignoring a constant, the log density of $T^{-1}_\#P$ relative to $\gamma$ is
$$
 W(z)=F(Tz)-z^\top B(z)-\tfrac12\|B(z)\|^2+\log\det(I+D(z)).
$$
Write $C_4=\sum c_i(6w_i-1)h_i s_i^4/24$ and $A=\nabla C_3$. I claim that at admissible inputs, for every fixed $p\ge2$,
$$
 \begin{split}
 R&=C_4+A^\top B_0-\tfrac12\|B_0\|^2-\tfrac12\operatorname{tr}D_0^2,\\
 \|W-R\|_{L^p}&\lesssim_p \epsilon\sqrt L,\qquad
 \|R-E_\gamma R\|_{L^2(\gamma)}\lesssim \epsilon\sqrt L .                    \tag{D}
 \end{split}
$$

Here are details of the error estimates. All vector and matrix moment bounds use Euclidean or Frobenius norms unless specified.

1. For the unclipped polynomials $A,B_0,D_0$, (C) gives Gaussian $L^2$ bounds $O(\sqrt L)$. Also
   $$
   \|\nabla C_4\|_{L^2(\gamma)}+\|D_0 A\|_{L^2(\gamma)}
              +\|D_0 B_0\|_{L^2(\gamma)}\lesssim \epsilon\sqrt L .
   $$
   For the first term use $\sum c_i h_i^2\le\epsilon^2L$. For $U=A,B_0$ bound $E\|D_0 U\|^2$ by $\epsilon^2\sum c_i E[s_i^2(u_i^\top U)^2]/9$. For each summand Cauchy–Schwarz and (B) for the Gaussian quadratic $u_i^\top U$ cost a constant times $E(u_i^\top U)^2$. Sum by the frame inequality. All these estimates transfer by (B). Further, the linear map $z\mapsto D_0(z)$ has operator norm into Frobenius space at most $\epsilon/3$ by (C). Thus $\|\nabla\operatorname{tr}D_0^2\|\le(2\epsilon/3)\|D_0\|_F$. Since $\nabla^2 C_3=3D_0$, the gradient of $R$ has Gaussian $L^2$ norm $O(\epsilon\sqrt L)$. Gaussian polynomial variance control proves the second bound.

2. Outside $|s_i|\le r_i$ charge the indicator to $h_i^{k/2}|s_i|^k$ for any fixed $k\ge1$. By (C), $\|B-B_0\|_{L^p}+\|D-D_0\|_{L^p}\lesssim_{p,k}\epsilon^k\sqrt L$. For the scalar cancellation use the row expression directly. Both $|s_i(b_i^\dagger(s_i)-s_i^2)|$ and $|l_i(s_i)-s_i|$ vanish inside, so $|C_3-z^\top B+\operatorname{tr}D|$ has $L^p$ norm $O(\sum c_i h_i^{3/2})=O(\epsilon L)$ by taking $k=2$. This avoids a factor $\|z\|$.

3. Each eigenvector $v$ gives a convex combination for $v^\top Dv$ with weights $c_i(u_i^\top v)^2$, adding missing weight at zero. Jensen and summation over the eigenbasis give
   $$
    \operatorname{tr}|D|^k\le 3^{-k}\sum_i c_i h_i^{k/2}|s_i|^k,\qquad k\ge2.
   $$
   The log determinant through the quadratic term costs at most a constant times $\operatorname{tr}|D|^3$ in remainder, hence $O_{L^p}(\epsilon L)$. Replacing $D$ in the quadratic term by $D_0$ costs at most the same by step 2.

4. Globally $|F-C_3-C_4|\le C_K\sum c_i h_i^{3/2}|s_i|^5$ by the bounded fifth derivative and fitted $w_i$ bounded below. At $Tz$ this is $O_{L^p}(\epsilon L)$ since $Tz$ is admissible. The quartic change is bounded in $L^p$ by $O(\epsilon L)$ by integrating its gradient along $z+tB(z)$ and applying step 1. For the cubic the exact terms after $C_3+A^\top B$ are $3B^\top D_0 B/2+C_3(B)$. The first is $O_{L^p}(\epsilon L)$ by steps 1–2 and Hölder. For the second, $|C_3(B)|\le\epsilon\|B\|^3/6$ by the frame inequality. Substituting $B_0$ in the remaining products costs $O_{L^p}(\epsilon L)$. This proves (D).

By (B) and (D), $W-E_\gamma R$ has second moment $O(\epsilon^2 L)$ under both densities $p',q'$ of $T^{-1}_\#P,\gamma$. For any constant $c$, the sum $J$ of their two KL divergences satisfies
$$
 J=\int(p'-q')(W-c)
 \le\left(\int(p'+q')(W-c)^2\right)^{1/2}(J/2)^{1/2}.
$$
Indeed $(x-y)\log(x/y)\ge 2(x-y)^2/(x+y)$ by integration or differentiation. All expectations exist by the moment bounds. Take $c=E_\gamma R$ and use invariance under the bijection to prove (A).

**Cost and use.** After a mode fit, an inverse and a factorization of $H$ cost $O(g^3)$ time and $O(g^2)$ storage for a dense implementation. Each leverage takes three distinct inverse entries. Generate $\xi\sim N(0,H^{-1})$ and return
$$
 \hat\theta+\xi+\tfrac16 H^{-1}\sum_i b_i w_i(2p_i-1)h_i
 \{b_i^\dagger(x_i^\top\xi/\sqrt{h_i})+2\}x_i .
$$
Two nonzeros per row give $O(g^2)$ work per draw. No target evaluation is needed for iid output. For exact proposal scores at generated draws retain $\xi$. With $d_i=c_i a_i l_i(s_i)/(3h_i)$ the extra log determinant is $\log\det(H+\sum d_i x_i x_i^\top)-\log\det H$, a fresh $O(g^3)$ factorization. At an arbitrary point inversion is iterative with error decreasing by at least a factor of three each step. These are arithmetic counts, without a claim about elapsed time or rounding error.

For a fixed $m$, projected deletion with these scores has TV $O(g/q^2)$ by the original (2) and the second moment in (D). More generally it has TV $o(\sqrt{mg}/q)$ for $m=o(q/\sqrt g)$ by the zero-limit argument below, since the scores divided by $\sqrt g/q$ have bounded fourth moments. This comparison uses an upper scale, without assuming the corrected score has a matching variance lower bound.

## 2. Exactly how far a fixed Gaussian pool falls short

Return to the notation of [the original (10)–(13)](../design-kl/README.md#62-variance-and-the-gaussian-limit-of-the-score). Put $X=F-E_\gamma F$ and separate the Gaussian linear and quadratic terms from the others,
$$
 A_g=\tfrac12 I_1(v_3)+\tfrac12 I_2(M_4),\qquad
 U_g=\tfrac16 I_3(T_3)+\tfrac1{12}I_4(T_4),\qquad
 \tau^2=E_\gamma U_g^2=H_3/6+H_4/6 .
$$
Here $I_j$ denotes the Wick polynomial, with variance $j!$ times squared Frobenius norm. $A_g+U_g$ is the centering of $C_3+C_4$. In particular $\tau\asymp\rho$ by (13). In §§2–3 allow §8.3's graphs with $q\gtrsim\sqrt g$ and $\rho=O(1)$. The complete case is included. This part does **not** require $L=O(1)$.

### Two facts about the likelihood

1. $X=A_g+U_g+o_{L^p(\gamma)}(\tau)$ and $\|X\|_{L^p(\gamma)}+\|X\|_{L^p(P)}\lesssim_p\tau$ for each fixed $p\ge2$ (constants may depend on $p$). To see this, expand $F$ through degree six. Each degree $j=5,6$ has centered Gaussian norm $O(\sqrt g/q^{(j-2)/2})$ by (C) applied to its gradient and the polynomial variance inequality. This is $o(\tau)$ since $\tau\gtrsim\sqrt g/q$. Transfer the centered polynomials by (B), available since the original (3) and (13) give $D(\gamma\Vert P)=O(\tau^2)$. The absolute seventh-order remainder has norm $O(g/q^{5/2})=o(\tau)$ under both laws by (B) on each projection. This also handles centering. Consequently
   $$
   D(\gamma\Vert P)=\tfrac12 E_\gamma X^2+O(\tau^3)\quad(\tau\to0).             \tag{E}
   $$
   Use $|e^x-1-x-x^2/2|\le C|x|^3(1+e^x)$ and $E_\gamma e^X=e^{D(\gamma\Vert P)}$. When $\tau$ stays bounded, $e^X$ is uniformly integrable under $\gamma$ since $E_\gamma[e^X1_{X>M}]=e^{D(\gamma\Vert P)}P(X>M)\lesssim M^{-2}$. Weak convergence alone would not have justified exponential tilting.

2. Suppose every proper flattening of the tensors in $U_g/\tau$ has operator norm $o(1)$. This holds in §6, for persistent signal with $\rho=O(1)$ in §8, and whenever $\tau$ stays bounded away from zero here. Then $U_g/\tau\Rightarrow N(0,1)$ under $\gamma$. Moreover, for every centered Gaussian polynomial $B_g$ of degree at most two with bounded Gaussian $L^2$ norm and every fixed integer $k\ge0$,
   $$
    E_\gamma[B_g(U_g/\tau)^k]\to0.                                             \tag{F}
   $$
   In the Wick expansion any connected diagram of size at least three has a vertex with at least two neighbors. For (F) one such vertex must come from $U_g$ unless the only branching vertex is $B_g$. In the latter case one neighbor would require at least three parallel edges to $B_g$, impossible. Contract the branching $U_g$ vertex first with one neighbor over all shared indices. Its proper flattening times the neighbor's Frobenius norm is $o(1)$. Merge remaining vertices by Cauchy–Schwarz. No two-vertex component can pair $B_g$ with $U_g$. The same proof without $B_g$ gives the normal moments. In particular (F) holds with any fixed continuous function of polynomial growth in place of the power. For example approximate in $L^2$ of the limiting Gaussian by polynomials and pass each squared error to the limit by the moment bounds. Normal polynomial density follows by analyticity of the Laplace transform of an orthogonal function times the Gaussian density.

### Theorem B

Along any subsequence with $\tau\to v>0$, the infimum of one-output TV over all choices of a Gaussian $G$ and all selectors from $N$ iid draws of $G$, for fixed $N\ge1$, converges to
$$
 \boxed{\Delta_N(v)=\sup_{x\in\mathbb R}\{\Phi(x)^N-\Phi(x-v)\}>0.}           \tag{G}
$$
This strengthens §8.2 and also covers the critical incomplete-graph case with $\rho\asymp1$. The optimizing Gaussian to first order is explicit,
$$
 \frac{dG_o}{d\gamma}\propto e^{A_g},\qquad
 \Sigma_o=(I-M_4)^{-1},\quad \mu_o=\Sigma_o v_3/2.                           \tag{H}
$$
The optimal selector for this statement is allowed full distributional knowledge.

**Change of measure.** Pass to a further subsequence where $\operatorname{Var}_\gamma A_g\to a^2$. The quadratic part has vanishing variance when $g/q^2\to0$ and always has vanishing operator norm $O(1/q)$. The pairing proof gives joint convergence of $(A_g,U_g)$ under $\gamma$ to independent normals of variances $a^2,v^2$ including $a=0$. The exponential integrability argument above gives $D(\gamma\Vert P)\to(a^2+v^2)/2$ and $U_g/v\Rightarrow N(v,1)$ under $P$ by tilting. For $G_o$ one may tilt by $A_g$ alone. Indeed for any fixed $t$, Gaussian integration gives
$$
 \log E_\gamma e^{tA_g}
 =-\tfrac12\{\log\det(I-tM_4)+t\operatorname{tr}M_4\}
   +\tfrac{t^2}{8}v_3^\top(I-tM_4)^{-1}v_3=O_t(\tau^2).
$$
Thus $U_g/v\Rightarrow N(0,1)$ under $G_o$, and $\log(dP/dG_o)=U_g-v^2/2+o_{G_o}(1)$ by Cauchy–Schwarz on the remainder. The likelihood ratios under $G_o$ converge in distribution to $e^{vZ-v^2/2}$, $Z\sim N(0,1)$. Convergence of their means to the limit mean one gives uniform integrability.

**Lower bound for all Gaussian choices.** If the affinity of $G$ to $\gamma$ goes to zero, an event of $\gamma$-mass tending to one has $G$-mass tending to zero. The same event has $P$-mass tending to one by the uniform integrability just proved for $dP/d\gamma$. The pool error tends to one. Otherwise pass to a subsequence with affinity bounded below. Singular proposals can be excluded. For $G=N(\mu,\Sigma)$ the exact affinity is
$$
 \exp[-\mu^\top(I+\Sigma)^{-1}\mu/4]\,
 \prod_j(2\sqrt{\lambda_j}/(1+\lambda_j))^{1/2}
$$
with $\lambda_j$ the eigenvalues of $\Sigma$. Thus its spectrum lies in a fixed compact subset of $(0,\infty)$ and $\|\mu\|+\|\Sigma-I\|_F=O(1)$ by the quadratic minimum of each negative log factor. The same holds for $\|\Sigma^{1/2}-I\|_F$.

Couple $z$ with $\mu+\Sigma^{1/2}z$. In each Wick polynomial of order three or four, the top tensor changes by $o(1)$ in Frobenius norm, by telescoping one changed factor against a proper flattening. For the other degrees use the generating function
$$
 e^{t^\top(\mu+\Sigma^{1/2}z)-\|t\|^2/2}
 =e^{t^\top\mu+t^\top(\Sigma-I)t/2}
 e^{(\Sigma^{1/2}t)^\top z-\|\Sigma^{1/2}t\|^2/2}.
$$
Each term contracts indices against copies of $\mu$ and $\Sigma-I$. Contract one such copy first, costing $o(1)$ since its order is strictly less than the tensor order. Remaining factors have bounded norms, using operator norm on free indices. This includes the scalar contractions. Hence the coupled $U_g$ difference is $o_{L^2}(1)$ and $U_g/v\Rightarrow N(0,1)$ also under $G$. On the event $U_g/v>x$ the selector can achieve probability at most $1-\Phi(x)^N+o(1)$. Subtract from the limit under $P$ to obtain (G). It is positive because $\bar\Phi(x-v)\ge e^{vx-v^2/2}\bar\Phi(x)$ while $1-\Phi(x)^N\le N\bar\Phi(x)$. Subsequence extraction yields the bound uniformly over the proposals.

**Attainment in the limit.** For $P\ll G$ the optimal error is
$$
 \sup_E\{P(E)-1+(1-G(E))^N\}.                                                \tag{I}
$$
On finite alphabets this is the complement of the membership coupling formula in [Hu et al., §3, (10)](https://arxiv.org/pdf/2502.18779#page=4), with the selection interpretation in [Khisti et al., Theorem 1](https://arxiv.org/pdf/2410.18234#page=4). For a direct proof, send the probability mass of each possible list to its member labels, each label having sink capacity $P$ of that label. A cut leaving label set $E$ on the sink side costs $P(E^c)$ plus the probability of hitting $E$. Match this maximum flow and assign all leftover lists arbitrarily to a member. For general densities use finite partitions approximating $dP/dG$ by its conditional means in $L^1(G)$, for instance by truncation and binning. Selecting by labels alone returns the conditional $G$ inside each label, so this approximation costs vanishing TV and every partition cut is an event in (I). The reverse bound is the hit probability itself.

At fixed $G_o$-mass $u$, the most powerful event takes the top $u$ fraction of the likelihood ratio, splitting ties since $G_o$ is atomless. Its probability under $P$ is the integral of the upper quantile over $[0,u]$. These integrals converge uniformly in $u$ by almost everywhere quantile convergence and uniform integrability. For the limiting lognormal ratio take $u=1-\Phi(x)$ to get $1-\Phi(x-v)$. This proves the matching upper bound and eliminates the nuisance variance $a^2$.

**An explicit adverse case.** For constant true logits $\operatorname{logit}(p)$, fixed $b$, $p\ne1/2$, and the zero-offset fit,
$$
 v^2=\frac{(2p-1)^2}{3bp(1-p)} .
$$
Indeed at the true weights the common leverage is asymptotic to $2/(gbw)$ and the squared norm of $\sum c_i u_i^{\otimes3}$ is asymptotic to $g$ by the ordered incident pairs. Replacing true weights by fitted ones is harmless. Uniform logit consistency gives relative Hessian error $o(1)$ by congruence. First keep the true whitening and replace the coefficients $b w_i(2p_i-1)$ of $x_i^{\otimes3}$. Inequality (C) costs $o(1)$ in Frobenius norm since $\sum c_i h_i=O(1)$. Then change whitening on every index, with all singular values $1+o(1)$. The quartic vanishes. For $p=3/4,b=1$, $v=2/3$, so $\Delta_1=2\Phi(1/3)-1$ and $\Delta_2\ge\Phi(3/2)^2-\Phi(5/6)>7/100$. The checker proves the last inequality by rational series bounds.

## 3. Optimizing the transition over Gaussian proposals

### Theorem C

Assume $\tau\to0$, $m\to\infty$ and the vanishing normalized flattenings in §2, fact 2. Let $s=\sqrt m\,\tau$. Denote the minimum errors (infima) over a single chosen Gaussian by $R_{\rm raw}$ for iid output and $R_{\rm sel}$ for arbitrary selection from $m+1$ iid proposals. If $s\to0$ and $m\tau\to\lambda\in[0,\infty]$, then
$$
 \frac{R_{\rm raw}}{s/\sqrt{2\pi}}\to1,\qquad
 \frac{R_{\rm sel}}{s/\sqrt{2\pi}}\to f(\lambda),\qquad
 f(\lambda)=
 \begin{cases}
 0&\lambda=0,\\
 \sqrt{\operatorname{Var}((Z-z)_+)}&0<\lambda<\infty,\quad E(z-Z)_+=1/\lambda,\\
 1&\lambda=\infty,
 \end{cases}                                                               \tag{J}
$$
where $Z\sim N(0,1)$. Both upper bounds use (H), with projected deletion for the second. In the fair model $\tau^2\sim5/(3gb^2)$, whereas the fixed Laplace proposal has $\sigma^2\sim41/(3gb^2)$. In the original normalization the optimal one-spare curve is therefore $\sqrt{5/41}\,f(\lambda_0\sqrt{5/41})$ when $m\sigma\to\lambda_0$. An optimized Gaussian matters even after the gain in order from selection disappears.

### 3.1 The fixed-proposal proof and the upper bound

Here is my check of [§6.3](../design-kl/README.md#63-proof-of-the-transition). Under a fixed proposal let $Y$ be its centered log score, with standard deviation $\delta$, $D=O(\delta^2)$, $Y/\delta\Rightarrow Z$ with uniformly integrable squares. For $n=m+1$ choose $a$ by $E(a-Y)_+=1/n$ and put $H=(Y-a)_+$, $W=(a-Y)_+$, $r=\sum W_i-1$. Superscript $\circ$ denotes centering. The signed target density $1+\sum_{j=1}^m Y_j$ has half-$L^1$ error at most $mD$ by positivity of $e^x-1-x$. The signed deletion masses $W_i-r/n$ produce the density $1-\sum_{j=1}^m W_j^\circ$ after averaging over the deleted point and shuffling. Hence the remaining cost is $\tfrac12 E|\sum H_j^\circ|$, up to $mD$ and the error in using empirical projection.

Write $\hat a$ for the empirical root. In all cases $E r^2\le n\delta^2$ by the independent-copy variance identity. Here are the details that govern the small error scale $\sqrt m\,\delta$.

* At $m\delta\to\infty$, $a/\delta\to-\infty$ and $\operatorname{Var}W=o(\delta^2)$. All changes from $W_i$ to the actual masses have the same sign, so their total absolute deviation from the signed rule is bounded by $2|r|$.
* At $m\delta\to0$, both thresholds divided by $\delta$ diverge positively, the empirical one in probability by Markov at each fixed test threshold. The fraction $b'$ above the smaller threshold tends to zero by truncation. Where both rules are active the change has magnitude $|\hat a-a|$, maximal among all indices. Thus, after dividing absolute changes by $|r|$ when nonzero, every common active mass is at least $1/n$. The TV from uniform is at most $b'$, giving total error at most $2E[b'|r|]=o(\sqrt m\,\delta)$. This case only needs uniform integrability of $(Y/\delta)^2$ and remains valid for bounded $m$ or a deterministic upper scale in place of $\delta$.
* At an interior limit both standardized thresholds tend to $z$ by testing on either side, with the empirical variance of the standardized average tending to zero. Set $I_i=1_{\{Y_i\le a\}}$, $p_a=EI_i\to\Phi(z)>0$. Use auxiliary masses $W_i-rI_i/(np_a)$. The change to the signed output density is precisely the constant $-E[W^\circ I]/p_a=O(\delta)$, since the deleted point is independent of every survivor. To bound the discrepancy from the actual rule, the difference quotients of $(t-Y_i)_+$ between the two roots are between their endpoint indicators. Their average absolute difference from $I_i$ tends to zero in probability by the continuity of $\Phi$ and concentration of empirical counts at fixed endpoints. Normalizing the quotients by their sum and comparing to $I_i/(np_a)$ therefore costs $o_{\Pr}(1)$ in summed absolute deviation, bounded by $1+1/p_a$. Multiply by $|r|$ and apply Cauchy–Schwarz. If $r=0$ the mass discrepancy is zero.

The triangular-array CLT for the centered marks gives (J)'s upper curve with $\delta$ in place of $\tau$ when $\sqrt m\,\delta\to0$. Indeed $H^\circ/\delta$ has limiting variance $f^2$ by uniform integrability, and is negligible in $L^2$ at zero. The same argument for $Y$ gives the raw constant.

For (H), $D(G_o\Vert\gamma)=O(\tau^2)$ by its Gaussian parameters, and $\|dG_o/d\gamma-1\|_{L^2(\gamma)}=O(\tau)$ by the log moment formula. Thus $D(G_o\Vert P)=D(G_o\Vert\gamma)+D(\gamma\Vert P)-E_{G_o}X=O(\tau^2)$. Its centered score is $U_g$ plus $o_{L^2(G_o)}(\tau)$ after centering, by §2 fact 1 and Hölder. Its standard deviation is asymptotic to $\tau$ and the normal limit follows by TV convergence to $\gamma$ for the input law. This proves the upper claims.

### 3.2 Matching lower bound with a Gaussian chosen by the competitor

**Localization.** Take any competitor with error $O(s)$, restricting to $\lambda>0$ for the selection lower bound. If $\eta=\mathrm{TV}(P,G)$, choose an event with target excess $\eta$ and mix the indicator equally with a fair coin. Write $q_0,p_0$ for the resulting probabilities in $[1/4,3/4]$. The gap is $\eta/2$. Apply independent hidden coins to the entire pool, so the returned count is bounded by the pool count. At threshold $\lfloor mq_0\rfloor+1$ the raw binomial tail gap is at least $c\min(\sqrt m\,\eta,1)$, by integrating its derivative on the first $\min(\eta/2,1/\sqrt m)$ of the interval. The derivative is $m$ times a binomial point mass bounded below by $c/\sqrt m$ there by Stirling. One extra point changes the tail by $O(1/\sqrt m)$. It follows that $\eta=O(\tau+1/m)=O(\tau)$ for selection, and $\eta=O(\tau)$ for raw output with no spare term. Hence $\mathrm{TV}(\gamma,G)=O(\tau)$.

In fact $\|\mu\|+\|\Sigma-I\|_F=O(\tau)$ for these competitors. The affinity formula first gives $o(1)$ for this sum, say $d'$. The Gaussian formula gives $D(\gamma\Vert G)=O((d')^2)$ and $B_g=(\log(dG/d\gamma))^\circ$ has Gaussian $L^2$ norm comparable to $d'$ by its linear and quadratic terms. Its $L^1$ norm is comparable too by (B) for $\gamma$ and interpolation. The one-point signed approximation gives $\mathrm{TV}(\gamma,G)\ge E_\gamma|B_g|/2-O((d')^2)$, as required.

**Test on the original Gaussian coordinates.** Set $Y=U_g$ under $\gamma$, $\delta=\tau$ and form $a,H,W$ as in §3.1. Test the increasing event $\mathcal A_j=\{\sum_{i=1}^j H_i>m E_\gamma H\}$ with one common cutoff. Let $V_j=\gamma^j(\mathcal A_j)$. Under $P^m$ the event probability equals
$$
 V_m+E_{\gamma^m}\left[1_{\mathcal A_m}\sum_{i=1}^m U_{g,i}\right]+o(s).
$$
Under $G^n$ the full-pool probability equals $V_n+o(s)$. To justify both equalities, signed linearization costs $O(m\tau^2)=o(s)$, and the centered remainder in §2 costs $o(s)$ by independence. For either $A_g/\tau$ or $B_g/\tau$, covariance with $H^\circ/\tau$ tends to zero by (F), using the limiting hinge for finite positive $\lambda$ and $U_g/\tau$ at infinity. Along subsequences of converging variances the bivariate CLT for the two centered sums scaled by $\sqrt j\,\tau$ gives independent limits, possibly degenerate for the nuisance term. Fourth moments are bounded after standardization by $\tau$, and the mark limit has positive variance. The standardized cutoff for $j=n$ differs from zero by $E H/(\sqrt n\,\tau)$, which need not vanish for $\lambda=\infty$. Pass to any converging subsequence of cutoffs on the extended line. Independence and uniform integrability still give a zero limiting nuisance expectation, also for an infinite cutoff. This handles an arbitrary choice of mean and covariance.

Put $w=nW$. Because $wH=0$, $Ew=1$ and $U_g=H^\circ+(1-w)/n$, the displayed expectation equals
$$
 \tfrac12 E\left|\sum_{i=1}^m H_i^\circ\right|+(m/n)(V_m-V_{m-1}).
$$
An output event implies the full-pool event. Moreover $V_{m+1}-2V_m+V_{m-1}=E[1_{\mathcal A_n}(1-w_1)(1-w_2)]$. Averaging over unordered pairs costs at most $\operatorname{Var}(w)/\sqrt{\binom n2}=O(m\tau^2)$ by orthogonality even for pairs sharing one index. The extra $1/n$ discrepancy is $o(s)$ since $m\tau$ is bounded below. Subtraction proves the lower half of (J). With $Y$ the entire centered log score and no nuisance terms this also verifies the original fixed-pool lower bound. For raw output use $\sum U_{g,i}>0$ on $m$ draws for both laws. Orthogonality or the same bivariate CLT removes the nuisance terms and gives the raw constant for every $\lambda$.

### 3.3 Where the small-error formula ends

For completeness, if $s\to s_0\in(0,\infty)$ under the same $\tau\to0$ hypotheses, both optimized errors tend to $2\Phi(s_0/2)-1$. To check the upper bound, the centered score at $G_o$ has variance $\sim\tau^2$ and third absolute moment $O(\tau^3)$ under both $P$ and $G_o$ by §2 and (B). The proof of (E) applies there. Its iid log likelihood ratio converges under $G_o^m$ to $N(-s_0^2/2,s_0^2)$ by the CLT. Integrate the bounded continuous function $(1-e^x)_+$ for raw TV. Ignoring one spare suffices for the upper bound.

For the converse an error bounded away from one still forces $\eta=O(1/\sqrt m)=O(\tau)$. Otherwise a midpoint threshold for the two thinned counts separates with probability tending to one by Chebyshev. Thus the same Gaussian localization applies. Under $P$, $EU_g=\tau^2+o(\tau^2)$ and $\operatorname{Var}U_g\sim\tau^2$ by expanding $e^X$ through the linear term, using orthogonality and the two-law moment bounds in §2. Explicitly the mean remainder is bounded by $C E_\gamma |U_g|X^2(1+e^X)=O(\tau^3)$, and the second moment changes by $O(\tau^3)$. Under $G$, $EU_g=O(\tau^3)$ and $\operatorname{Var}U_g\sim\tau^2$ by the same calculation with the Gaussian log ratio and its centered linear and quadratic polynomial. All needed fixed moments transfer to $G$ by its bounded Gaussian likelihood-ratio second moment. Test $\sum U_g>s_0^2/2$. The full-pool sum under $G$ tends to $N(0,s_0^2)$ and the target sum to $N(s_0^2,s_0^2)$. Deleting one point changes the sum by $o_{\Pr}(1)$ uniformly, since $n E_G U_g^4=O(m\tau^4)\to0$. This gives the matching difference of normal tails.

If $s\to\infty$ both errors tend to one. The one-point lower bound $\mathrm{TV}(P,G)\gtrsim\tau$ follows by applying the original (7) at four outputs and product coupling. The midpoint thinned count now separates uniformly. These conclusions concern a single spare.

## 4. Audit of the design arguments

**Fair observations, §§6.1–6.2.** I recover both constants. Let $s_d$ be the unwhitened score. Row sums are independent within one family and column sums within the other. The fourth-moment bound gives relative variance $O(1/g)$ for each family sum of squares. Their dependence does not affect the simultaneous bounds. The common component has expected squared norm $bg/2$, and the opposite component vanishes. The inverse at zero on the identified subspace is the contrast multiplier $a=(1+bg/4)^{-1}$ plus a common rank-one change bounded by $a$ in sup norm. On the stated ball of radius $r$ the nonlinear update has Lipschitz constant at most $abgr^2$ and size at most $abgr^3/3$. Thus the mode differs from the linear solution by $O(\sqrt g\,r^3)=o(1)$ in Euclidean norm. This gives mode squared norm $8/b+o(1)$ and negligible common component.

The two Gram statistics controlling the odd powers are $\|t\|^2\sim8g/b$ and $\|X_d^\top t\|^2\sim8g^2/b$. The signed ordered distinct incident sum subtracts exactly $2\|t\|^2$ from the latter. The disjoint contribution weighted by cubed correlations is $O(\log^3 g)$ before the common scaling. For the linear term keep the common direction or use the frame estimate, since a uniform correlation error cannot simply be summed over disjoint pairs. In fact $v_3\sim(h_0/2)H^{-1/2}(H_0-I)\hat\theta$ in relative norm error by (C), $h_0=8/(gb)$. The vector after $h_0/2$ has squared norm $\sim2g$. For the even terms the leading ordered incident counts give $2g$ and $g/2$ for the weighted squared and fourth-power correlations. Hence
$$
 gb^2(\|v_3\|^2/4,\|M_4\|_F^2/2,H_3/6,H_4/6)\longrightarrow(8,4,4/3,1/3).
$$
The original bound in (3) has scaled limit $5(32)/24+128/48=28/3$. The *actual* scaled reverse KL tends to $41/6$ by (E). The nontrivial flattenings divided by $\tau$ vanish by the fitted sup bound. The four-draw lower constant at multiples of four follows from $H_4\sim2/(gb^2)$ including the factor $1/4$ in (7). No conclusion follows from that formula for $m$ as large as $g$ without a further argument such as §3.3 here.

**Failures, §7.** At all successes the scalar mode equation gives $t\sim\log N$ and $h=(1+tp)^{-1}$. The cubic divided by $\sqrt h$ tends to $Z^3/6$. The global Taylor envelope follows from $|(\log w)'|\le1$ and has finite Gaussian moments. The lower KL coefficient from Fatou is $15/72=5/24$, equal to the upper coefficient. The scalar rotation has leading absolute moment $\sqrt h(E|Z|)^3$ since the signed cubic contrast is $6BCD$. The factor four loss in passing to a single draw by product coupling is harmless here. The resulting affinity loss is at least a constant times $h$ **for every conditional Gaussian**, so iterated conditioning works also for arbitrary covariance. This verifies the response-blind obstruction. Theorem A assumes bounded fitted logits and does not apply to this example.

There is a useful sharpening for [the paired tight-frame family](../../review/29/README.md#3-a-different-separation-on-paired-logistic-designs). With that family's $p$ slopes, $d=p+1$, $N=20MKp$ and $h=3N/40$, the original upper coefficient is
$$
 \frac5{24}\frac25\frac3{16}\frac14\frac19(40/3)^2=\frac{25}{324}.
$$
Summing the antipodal rows gives exactly $C_3=z_1\|z\|^2/(12\sqrt h)$. Here $\epsilon^2=O(1/p)$ and $L=O(1)$. In Gaussian $L^2$, $C_3-dz_1/(12\sqrt h)=O(p^{-1/2})$ by chi-square moments. The centered quartic is also $O(p^{-1/2})$ by the gradient bound in (D). The fifth-order remainder costs $O(p^{-1/2})$ even in absolute norm by §1.2. Transfer these errors to $P$ and the bounded shift $G_s=N(d e_1/(12\sqrt h),I)$ by §1.1. The two-law inequality after (D) now gives
$$
 D(P\Vert G_s)+D(G_s\Vert P)=O(1/p),\qquad
 D(\gamma\Vert P)=\frac{5p^2}{108N}+o(1).
$$
For the second assertion tilt the limiting linear Gaussian along subsequences, using uniform integrability as in §2. This example separates a worst-direction rejection obstruction from approximation in TV. Its skew is almost entirely linear in Gaussian coordinates. In crossed persistent-signal models a nonvanishing cubic remains.

**Heterogeneous effects and missing cells, §8.** Flipping one family makes the unweighted design Gram a Laplacian. The gap and degree assumptions imply $\asymp g\Delta$ edges and minimum degree $\gtrsim\Delta$ by testing a centered coordinate. For the weighted Gram at truth the gap is $\gtrsim q$ since true weights are bounded below. In the complete case the two-step minorization in the original proof is valid, including opposite-side pairs via a diagonal holding step. On an incomplete graph the centered lazy walk contracts in sup norm after $O(\log g)$ steps by the Euclidean gap, giving the inverse bound $O(\log g/q)$. Applying the unweighted inverse to the incidence transpose of the true logits gives an $O(\log g)$ sup bound for the centered representative, and the gap gives squared norm $O(g)$.

The score concentration argument still works separately on the two sides. With the prior included its sup norm is $O(\sqrt{q\log g})$ and squared Euclidean norm $O(gq)$ with high probability. The resulting fixed-point ball has radius $O((\log g)^{3/2}/\sqrt q)$ and Lipschitz factor $O((\log g)^{5/2}/\sqrt q)=o(1)$. The fitted weights stay bounded below. The integrated Hessian therefore gives mean square fitted-logit error $O(1/q)$. The important comparison is $A_f+1/q\asymp A_*+1/q$, obtained by the triangle inequality in *both* directions.

In the original unflipped coordinates the cubic tensor after undoing whitening has diagonal vector $v$ with $v^\top\hat\theta\gtrsim b\|t\|^2$. The gap gives $\|\hat\theta\|\lesssim\|t\|/\sqrt\Delta$, so dividing $\|v\|^2$ by $O(q^3)$ yields $H_3\gtrsim gA_f/q$, trivially also at $t=0$. For small $A_f$ the fourth-order diagonal **sum** is of order $gq$ because the two diagonal contributions of an edge cancel the factor $1/2$ in $a_{4i}$. Dividing its square by $2g\,O(q^4)$ gives $H_4\gtrsim g/q^2$. For larger $A_f$ the cubic suffices. The upper bounds follow from (C) and $h_i\asymp1/q$. This validates (13), including its use in (G). In the explicit triple graph the largest nonconstant singular value is $(s-1)^2$, hence the gap is indeed $2s^2-s$.

The original restricted comparisons survive all these checks. In particular (11) needs its stated normal limit. A few concentrated nonzero effects can preclude the normalized flattening argument even with bounded logits. The original small-$\rho$ order claim only uses bounded polynomial moments and a negligible remainder. I found no reason to extend the normal profile to all such sparse signals.

## 5. Higher orders are possible, at a cost

Here is a constructive extension of Theorem A. For any **fixed** integer $k\ge2$ under its assumptions there is a composition of $1+\lceil\log_2 k\rceil$ globally invertible maps whose proposal $Q_k$ satisfies
$$
 D(P\Vert Q_k)+D(Q_k\Vert P)=O_{k,K,L_0}(\epsilon^{2k}).                     \tag{K}
$$
This gives $O(g^{-k})$ in the complete fixed-replication example. The extra maps require high-degree polynomial operations. I would lead with the single inexpensive draw in §1.

**Step 1. Approximate the first residual by a polynomial.** Let $F_{\le k+3}$ be the Taylor polynomial through degree $k+3$ at zero. Use the explicit polynomial
$$
 P_1(z)=F_{\le k+3}(z+B_0)-C_3(z)-\tfrac12\|B_0\|^2
       +\sum_{\ell=2}^{k+1}\frac{(-1)^{\ell+1}}{\ell}\operatorname{tr}(D_0^\ell).
$$
For every admissible input, $\|W-P_1\|_{L^p}\lesssim_p\epsilon^k$ for every fixed moment order $p\ge2$. Here and in this section constants may depend on $k,K,L_0$ and the input bounds. Indeed the scalar remainder in $F$ costs $C\sum c_i h_i^{(k+2)/2}\le C L\epsilon^k$ after taking moments, as logistic derivatives of every fixed positive order are bounded. The determinant remainder costs the same by the eigenvector estimate for $\operatorname{tr}|D|^{k+2}$. Replace $B,D$ by $B_0,D_0$ using step 2 of §1.2 with arbitrarily high powers. For the linear cancellation take the indicator power $k+1$ before summing over rows. For each trace power $\ell\ge2$, telescope and bound the trace by the product of Frobenius norms. For the composition with $F_{\le k+3}$, every degree $j\ge3$ has gradient bounded in all fixed moments along the interpolation, since (C) bounds its squared norm by $C\sum c_i h_i^{j-2}|s_i|^{2j-2}$ at the interpolated input. This proves the claimed approximation. By (D), $\|P_1^\circ\|_{L^2(\gamma)}=O(\epsilon)$.

**Step 2. Double the order of the centered polynomial.** Suppose the current log residual $W_j$ has a polynomial approximation $P_j$ with the preceding $O(\epsilon^k)$ accuracy at admissible inputs, and $\|P_j^\circ\|_{L^2(\gamma)}=O(\epsilon^r)$ with $r\ge1$. All degrees are bounded in terms of $k$ at each step. Write the nonconstant Hermite components of $P_j$ as $p_\ell$ and set
$$
 u=\sum_{\ell\ge1}\nabla p_\ell/\ell .
$$
Then $z^\top u-\operatorname{div}u=P_j^\circ$, since $z^\top\nabla-\Delta$ acts by $\ell$ on order $\ell$. By Hermite differentiation and (B), $u$ and every derivative have Frobenius $L^p$ norm $O(\epsilon^r)$ at admissible inputs.

For a global inverse use $E(z)=\sum_{i=0}^{\deg u}\|\nabla^i u(z)\|_F^2$, setting the map to the identity for zero $u$. Let $\chi$ be one up to $a$ and zero beyond $2a$, interpolating by $1-3t^2+2t^3$ for $t=(E-a)/a\in[0,1]$. Choose $a=1/2000$. Put $v=\chi(E)u$ and $S(z)=z+v(z)$. Since $\|\nabla E\|\le2E$ by Cauchy–Schwarz and $|\chi'|\le 3/(2a)$,
$$
 \|Dv\|_F\le 7\sqrt{2a}<1/3 .
$$
This is again a global diffeomorphism. The event $E>a$ has probability $O(\epsilon^M)$ for every fixed $M$ by arbitrarily high moments. In particular even the linear change can be replaced without a dimension factor, using
$$
 z^\top v-\operatorname{div}v=\chi(E)P_j^\circ-\nabla[\chi(E)]^\top u .
$$

Precompose the current map by $S$. Its new log residual is
$W_j(z+v)-z^\top v-\|v\|^2/2+\log\det(I+Dv)$. Approximate it by
$$
 P_{j+1}=P_j(z+u)-P_j^\circ(z)-\tfrac12\|u\|^2
         +\sum_{\ell=2}^{k}\frac{(-1)^{\ell+1}}{\ell}\operatorname{tr}[(Du)^\ell].
$$
The old error estimate holds at $z+v$, which is admissible. Removing the cutoff in the polynomial, divergence identity and trace powers costs $O(\epsilon^k)$ by Hölder on $E>a$ and the fixed moment bounds. For the composition use centered polynomials so constants cancel. The determinant expansion has remainder $O(\|Dv\|_F^{k+1})$ even for nonsymmetric derivatives, by the trace series and the operator bound. Its moment norm is $O(\epsilon^{r(k+1)})$ since pointwise $\|Dv\|_F\le7\sqrt E$. Thus the approximation error is preserved. Meanwhile $P_j(z+u)-P_j(z)$ is $O_{L^2(\gamma)}(\epsilon^{2r})$ by integrating its gradient against $u$, and all the remaining nonconstant terms have at least this order. The new centered order has doubled.

After $\lceil\log_2 k\rceil$ such steps the centered polynomial has norm $O(\epsilon^k)$. The final inverse at $Y\sim P$ still gives an admissible input because every extra inverse moves a point by at most $\sqrt{2a}$. The two-law inequality proves (K). This argument only uses a fixed number of moments at each fixed order. It gives no uniform control as $k$ grows. Dense polynomial construction, Hermite conversion and contraction can all use $d^{O_k(1)}$ arithmetic and storage, by direct monomial expansion for fixed $k$. The exponents can be prohibitive.

## 6. Unbounded Gaussian effects on a complete array

The bounded-logit hypothesis of the original §§6–8 excludes an important case. Take independent standard Gaussian true effects $\alpha_i^*,\beta_j^*$, independent binomial observations given them with zero offset, fixed $b\ge1$ and the matching independent standard Gaussian priors. Here $A(t)=\log(1+e^t)$, $w(t)=A''(t)$ and $r(t)=2A'(t)-1$. For independent standard normals $Z,Z'$ set
$$
 d(x)=E w(x+Z'),\qquad f(x)=E[w(x+Z')r(x+Z')].
$$

**Theorem D.** With probability tending to one the same correction as in §1 satisfies
$$
 D(Q\Vert P)+D(P\Vert Q)\le C_b/g.
$$
The infimum one-output TV in Theorem B converges in probability to $\Delta_N(v)$ with
$$
 v^2=\frac1{3b}\,E\frac{f(Z)^2}{d(Z)^3}>0.                                  \tag{L}
$$
This time there is no deterministic uniform bound on the true or fitted logits. The fixed precision and the complete design matter.

### 6.1 A deterministic refinement of (A)

Keep $\epsilon\le1$ and replace the bound on $K,L$ by
$$
 L'=\sum_i b_i h_i^2\le C,\quad J'=\sum_i b_i h_i^3,\quad
 m_0=\sum_i c_i a_i u_i,\quad M'=\sum_i c_i h_i (u_i^\top m_0)^2 .
$$
Then the sum of KL divergences in (A) is $O_C(J'+M')$. Here $L\le L'/4$, so (B) still applies by (3), whose bound uses no fitted-logit restriction. The following details account for every appearance of $\epsilon\sqrt L$ in (D).

* The scalar fifth-order remainder now costs $O(\sum b_i h_i^{5/2})=O(\sqrt{L'J'})$ by the absolute fifth derivative bound in the original coordinates. The trace cubic and scalar clipping costs are bounded by the same sum. For clipping differences in Frobenius or vector norm use (C) and $1_{|s_i|>r_i}\le\sqrt{h_i}|s_i|$, costing $O(\sqrt{\sum c_i h_i^2})=O(\sqrt{J'})$. The quartic gradient also has this last bound.
* Define $\mathcal D:z\mapsto D_0(z)$ and $S=\sum c_i h_i u_i u_i^\top$. Then $\mathcal D^*\mathcal D\preceq S/9$ by (C), and $\operatorname{tr}S^2\le\sum c_i h_i^2$ again by (C). Consequently $\|\nabla\operatorname{tr}D_0^2\|_{L^2(\gamma)}^2=4\operatorname{tr}[(\mathcal D^*\mathcal D)^2]=O(J')$.
* For $U=\nabla C_3$ or $B_0$, the Gaussian mean is $m_0/2$ and $\operatorname{Cov}_\gamma U\preceq C S$. Indeed for the centered squares, the variance in a direction $x$ is at most a constant times $\|\sum c_i a_i(x^\top u_i)u_i^{\otimes2}\|_F^2$ by Wick orthogonality. Thus
  $$
  \sum c_i h_i E_\gamma(u_i^\top U)^2=E_\gamma U^\top S U\lesssim J'+M'.
  $$
  In the estimate of $D_0 U$ retain $a_i^2\le h_i$ inside the sum. This proves $\|D_0U\|_{L^2(\gamma)}=O(\sqrt{J'+M'})$. For the last cubic in §1.2, let $l_i'=\|u_i^\top B_0\|_{L^2(\gamma)}$. At admissible inputs (B) bounds $\|C_3(B_0)\|_{L^p}$ by a constant times
  $$
   \sum c_i\sqrt{h_i}(l_i')^3
   \le(\sum c_i h_i(l_i')^2)^{1/2}(\sum c_i(l_i')^4)^{1/2}
   \lesssim\sqrt{J'+M'} .
  $$
  The second factor is bounded since $\sup_i l_i'=O(1)$ and $\sum c_i(l_i')^2\le E_\gamma\|B_0\|^2$. Replacing $B_0$ here by $B$ costs $O(\sqrt{J'})$ using the clipping bound and $|C_3(x)-C_3(y)|\le C\|x-y\|(\|x\|+\|y\|)^2$ from the frame.

All remaining factors in §1.2 are bounded in fixed moments, giving the refinement by the same two-law inequality. This also supplies a checkable alternative to the maximum leverage criterion.

### 6.2 Mode and inverse bounds

Work on events of probability tending to one on which the maximum absolute true effect is $O(\sqrt{\log g})$ and the empirical means of $e^{k|\alpha_i^*|}$ and $e^{k|\beta_j^*|}$ are bounded for $1\le k\le 8$. Gaussian tails and the law of large numbers suffice. In particular the minimum true weight is $g^{-o(1)}$. Conditional score concentration and the complete-graph sup inverse from the original §8.1, with this minimum in place of a constant, give a fixed-point radius $g^{-1/2+o(1)}$ and a contraction factor $g^{-1/2+o(1)}$. Indeed the sup inverse is $g^{-1+o(1)}$, the centered prior representative costs $O(\sqrt{\log g})$ in the score and the nonlinear Lipschitz bound in a ball of radius $r$ is $O(gr)$. The fitted logits are therefore uniformly within $g^{-1/2+o(1)}$ of truth.

Put $a_i'=e^{-|\alpha_i^*|}$, $b_j'=e^{-|\beta_j^*|}$, $A'_*=\sum a_i'$, $B'_*=\sum b_j'$, both sums $\asymp g$. The fitted edge weights dominate $c a_i'b_j'$ since $w(t)\ge e^{-|t|}/4$. After flipping the second family, the energy at $z=(x,y)$ for the product-weight graph is
$$
 B'_*\sum a_i'(x_i-\bar x)^2 + A'_*\sum b_j'(y_j-\bar y)^2
 + A'_* B'_*(\bar x-\bar y)^2 ,
$$
where bars are the respective weighted means. Splitting $x_i-y_j$ at the two means and using the variational characterization $h_{ij}=\sup_z (x_i-y_j)^2/(z^\top H z)$ yields
$$
 h_{ij}\lesssim g^{-1}[(a_i')^{-1}+(b_j')^{-1}] .
$$
It follows that $L'=O(1)$, $J'=O(1/g)$ and $\epsilon^2=g^{-1+o(1)}$ (the upper bound suffices).

To bound $M'$, use the signed edge vectors $x_e$ in the flipped coordinates. Let
$$
 d_0=\sum_e b w_e r(t_e)h_e x_e,\qquad z_0=H^{-1}d_0 .
$$
Then $m_0=H^{-1/2}d_0$ and $z_0^\top H z_0=\|m_0\|^2\le L$. The product-weight energy implies $\sum_v a_v(z_{0v}-c_0)^2=O(1/g)$ with $a_v$ the corresponding $a_i'$ or $b_j'$ and $c_0$ the first weighted mean. By Cauchy–Schwarz $\sum_v|z_{0v}-c_0|=O(1)$, and $\sum_v z_{0v}=0$ gives $\|z_0\|_1=O(1)$. The leverage bound gives $|d_{0v}|=O(a_v^{-1})$. The diagonal of $H$ is $\gtrsim ga_v$ and its off-diagonal entries are bounded. The coordinate equation thus yields $|z_{0v}|\lesssim g^{-1}a_v^{-2}$. Consequently
$$
 M'=\sum_e b w_e h_e (x_e^\top z_0)^2=O(1/g)
$$
by the empirical moment bounds. This proves the claimed KL rate.

### 6.3 The limiting cubic variance

Write $H=D+K$ with $D$ diagonal and $K$ the off-diagonal part in flipped coordinates. Uniformly for any two signed edges,
$$
 x_e^\top H^{-1}x_{e'}=x_e^\top D^{-1}x_{e'}+O(g^{-2+o(1)}).
$$
Indeed use $H^{-1}=D^{-1}-D^{-1}KD^{-1}+D^{-1}KH^{-1}KD^{-1}$. The middle term has the asserted size since edges have two entries. In the last term each $KD^{-1}x_e$ has norm $O(g^{-1/2+o(1)})$ and projection onto the normalized constant vector $n$ of size $O(g^{-3/2+o(1)})$, because $Kn=(I-D)n$ and $n^\top x_e=0$. On $n^\perp$ the inverse norm is $g^{-1+o(1)}$ by the minimum-weight comparison. This handles the prior-controlled null direction explicitly.

Now square the cubic tensor in original edge coordinates. The inner products above enter cubed with coefficients $b w_e r(t_e)$ on each edge. Disjoint pairs contribute $O(g^{-2+o(1)})$ in total, equal pairs $O(g^{-1+o(1)})$, and replacing the inverse by its diagonal approximation on the $O(g^3)$ incident pairs costs $O(g^{-1+o(1)})$. Thus
$$
 H_3=\sum_{v=1}^{2g}
 \frac{\{\sum_{e\ni v} b w_e r(t_e)\}^2}{(1+\sum_{e\ni v} b w_e)^3}+o(1).
$$
Each fitted incident average of $w$ or $wr$ is uniformly within $g^{-1/2+o(1)}$ of $d$ or $f$ evaluated at that vertex's true effect. This follows by the mode bound, bounded derivatives and a conditional bounded-sum tail bound for every vertex followed by a union bound. $d(x)\ge c e^{-|x|}$, so substitution in the ratios of averages costs $o(1)$ after summing. The law of large numbers applies since $f^2/d^3\le1/d$. The resulting $H_3/6$ converges to (L). Positivity follows by dominated convergence as $x\to+\infty$, since $e^x f(x)\to E e^{-Z'}>0$. Also $H_4=O(1/g)$ by (C).

Finally the proof of (G) applies here directly. The tensors and linear term have bounded norms by $L$, all proper flattenings vanish by $\epsilon\to0$, and $X-A_g-U_g=o_{L^2(\gamma)}(1)$ by the absolute fifth-order estimate in §6.1. The same estimate under $P$ and (B) give the needed uniform integrability of $e^X$. No assumption of a nonrandom lower bound for all the weights enters this extension.

## 7. Assessment and reproduction

**Correctness.** The original §§6–8 survive the audit. The distinction between optimizing selection at a given proposal and optimizing the Gaussian itself is essential. Theorem B turns an existence obstruction into an exact limit. Theorems A and C give concrete choices of proposal for different goals. Theorem D extends the separation to iid Gaussian effects, using the complete array to control even levels with saturated probabilities.

**Priority and usefulness.** [Katsevich and Katsevich](https://arxiv.org/abs/2602.23151) already construct arbitrary-order Gaussian transformations. [Pozza, Durante and Szabó](https://academic.oup.com/jrsssb/article/88/4/1181/8425622) give an important sign correction. A rule returning either $Z$ or $-Z$ from a centered Gaussian still gives each event at most twice its Gaussian probability, so it faces the upper-tail obstruction in §2 even though (G)'s iid constant need not apply to a dependent pair. [Hu et al.](https://arxiv.org/abs/2502.18779) already have the finite membership formula. The contributions worth an independent priority check are the leverage-based, two-direction KL proof with global inversion, the exact Gaussian-pool limit and the optimal transition after removing both Gaussian score components. The one-spare upper proof is an audit of the supplied argument. I do not claim priority for its threshold method, for polynomial transport generally or for the event formula.

**Publication judgment — pursue for a leading journal** as a focused mathematical statistics paper on the separation and its constructive resolution, with *Bernoulli* or *Annals of Statistics* plausible targets depending on independent proof and priority review. I would rate the original application alone a specialist paper. The strongest new comparison is one corrected draw versus any fixed Gaussian pool at $b=1$. The most important practical caveat is that variance components are known. Plugging in estimated scales does not control joint posterior error for unknown scales. Also, the theoretical KL constant may be large, exact score evaluation involves a new factorization, and (K) is expensive. No speed advantage is established. The next proof I would prioritize is a joint posterior guarantee with both variances unknown, including the error of the outer mixing law. A sequence with bounded fitted logits, $\epsilon\to0$, bounded $L$, and $D(Q\Vert P)/(\epsilon^2L)\to\infty$ would falsify (A).

**Reproduction.** Run `python3 -B -W error check.py` here and compare with [checks.txt](checks.txt). The checker uses rational arithmetic. A seven-node identity integrates a nonseparable cubic squared and the second correction exactly against a bivariate Gaussian, including an adverse calculation omitting the trace shift. Exhaustive finite sums verify the signed event and pair identities with nonzero second difference. Alternating arctangent and signed exponential Taylor bounds enclose the normal probabilities in (G). It also checks the scaled fair-data variance split. No trials, simulation, fitted numerical model, or asymptotic extrapolation enter the evidence. The checks test selected algebraic steps. The limiting statements depend on the written proofs.
