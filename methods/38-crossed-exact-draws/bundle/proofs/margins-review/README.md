# Exact crossed logistic draws and the cost of tangent envelopes

[Review under examination](../continuous-review/README.md) · [Base proof](../continuous/README.md) · [Exact checks](check.py) · [Output](checks.txt)

## Referee verdict

**The results in §§2–6 survive. Pursue for a leading journal as a theory paper.** From integer margins, setup and the first full exact vector together take linear expected work on a precisely describable set of arrays. The expectation extends over all data under the stated bounded-logit sampling law. Exactness holds for every array. A worst-case linear time bound over arrays, a floating-point implementation and a practical speedup would all go beyond the proof.

I get three additional results.

1. **Observable hypothesis.** A positive uniform slack in bipartite cut inequalities suffices for the conditional linear bound in every fixed work moment. It characterizes existence of uniformly bounded modes, asymptotically. It survives the artificial grouping step exactly. Slack $\eta$ forces effect range $O(\eta^{-1/2})$, and binary arrays require this order. The cut test takes linear work at a specified slack. The geometry also gives a qualitative characterization for asymmetric rectangular margins and compactly supported base measures.
2. **Piece count to constant factors.** Put $d=2g-1$ and fix required acceptance $p_0\in(0,1)$. For the tangent class of the review, even with more general pieces described below,
   $$
   M_{\min}\asymp \sqrt d\left(\frac{d}{2\log(1/p_0)}\right)^{d/2}.
   \tag{1}
   $$
   Thus $\log M_{\min}=g\log(g/\log(1/p_0))+O(1)$. The proof controls integrated exponential loss, including tails, with dimension growing. It gives no runtime lower bound for manipulating pieces implicitly.
3. **Less widening.** A square-root covariance expansion and the actual quadratic slack remove the factor $1/b_0$ and the growing displacement constant from the quartic correction. The original numerical obstruction remains valid for the original choices. The change does not establish practical acceptance.

Sections 1–4 audit the sampler and give the changes. Section 5 proves (1) independently of sampler correctness. All constants in a uniform assertion may depend on fixed bounds and, as appropriate, the moment order or $p_0$.

## 1. Which margins permit a bounded fit?

### 1.1 Model and cuts

For a complete $g\times g$ binary array let $R_i,C_j$ be the two sets of totals, $m=(R,-C)$ and $X_{ij}=e_i-e_{g+j}$. Use independent standard normal priors, $A(t)=\log(1+e^t)$, $p=A'$, $w=p'$. The posterior potential is
$$
 V(\theta)=\|\theta\|^2/2-m^\top\theta+\sum_{ij} A(X_{ij}^\top\theta).
$$
All norms without subscripts are Euclidean. With $n=\mathbf1/\sqrt{2g}$ and $P=I-nn^\top$, the common shift $n^\top\theta$ is an independent standard normal. The unique mode is centered. Only $m$ is required.

For this section allow an $a\times b$ rectangle with equal total margins. For a vertex set $S=I\cup J$ of rows and columns write
$$
 D_+=|I|(b-|J|),\qquad D_-=(a-|I|)|J|,\qquad D=D_++D_-.
$$
Say that margins have slack $\eta\in(0,1/2]$ if every cut satisfies
$$
 D_+-m(S)\ \ge\ \eta D,\qquad m(S)=\sum_{i\in I}R_i-\sum_{j\in J}C_j . \tag{2}
$$
The complement supplies the other side. Any table in $[\eta,1-\eta]$ realizing these margins implies (2). Conversely, the signed margins of all such real tables form a compact convex set whose support in direction $\theta$ is $\sum_e[(q_e)_+-\eta|q_e|]$ with $q_e=X_e^\top\theta$, since each entry can be optimized separately. The level-set argument below proves that $m^\top\theta$ never exceeds this support. Separation gives membership. Averaging margins within any groups on either side preserves (2), since it averages permutations of a vector satisfying linear inequalities. In particular no integral table for the averaged margins is required.

On a square with integer margins, sort row totals down and column totals up by counting. If $R^+_k,C^-_l$ are the respective prefix sums, the largest violation at fixed $k=|I|$ is
$$
 R^+_k-(1-\eta)kg+
 \max_{0\le l\le g}\{[\eta g+(1-2\eta)k]l-C^-_l\}.
$$
The maximizing prefix takes all column totals at most the bracketed threshold. One pointer suffices for all $k$ since the threshold is nondecreasing. This is an $O(g)$ deterministic check at specified $\eta$, including the two histograms. The sampler need not run it.

### 1.2 A sharp range bound

**Theorem.** Under (2) both the centered likelihood minimizer and the posterior mode have coordinate range at most $C/\sqrt\eta$ for a universal constant, with arbitrary rectangular aspect ratio. The same holds with any fixed nonnegative multiple of the identity as prior precision.

To see existence without a prior, integrate the cut inequality over upper level sets of $\theta$. Equal total margins remove the constant shift. With $q_e=X_e^\top\theta$ this gives
$$
 \sum_e(q_e)_+-m^\top\theta\ \ge\ \eta\sum_e |q_e|.
$$
The last sum is a norm on the centered space, and $A(q)\ge q_+$. Coercivity and strictly positive edge weights give existence and uniqueness there. The score equation with precision $\lambda$ reads $m=\lambda\theta+\sum_e X_e p(q_e)$, also for $\lambda=0$ since both sides are centered.

Put mass $1/(2a)$ on each row and $1/(2b)$ on each column, denoting the resulting probability by $\mu$. At a threshold $t$ other than an effect value let $S=\{\theta>t\}$ and $h=\mu(S)$. When $0<h\le1/2$, the two fractions $r=|I|/a$, $s=|J|/b$ give $D/(ab)=r+s-2rs\ge h$. The sum of the **unweighted** centered effects over any upper set is nonnegative. Thus the prior can only reduce the left side of (2) relative to its fitted Bernoulli value. Each crossing edge contributes at most $\exp(-|\theta_i-\theta_j|)$ to that value. Define
$$
 U(t)=\int_{\theta>t} e^{t-\theta}\,d\mu,\qquad
 L(t)=\int_{\theta<t} e^{\theta-t}\,d\mu .
$$
Allowing same-side pairs as well gives
$$
 \eta h\le 4 U(t)L(t),\qquad U(t)\le h . \tag{3}
$$
The factor four converts a row-column pair mass to $1/(ab)$. This step needs no symmetry between margins.

Take $t$ from a weighted median to the maximum. Ignore endpoints and empty intervals. On a layer $s_0/2<h\le s_0$, $s_0=2^{-j}$ with $j\ge1$, let $t_*$ be its left endpoint. The union of the upper sets on this layer has mass at most $s_0$, so $\int_{\rm layer} U\,dt\le s_0$ by integrating each exponential. For $L$, points above $t_*$ likewise contribute at most $s_0$ to its integral. The rest contribute pointwise at most $e^{t_*-t}$. Beyond the first $\log(1/s_0)$ units of this layer the integral of $L$ is therefore at most $2s_0$. Cauchy–Schwarz and (3) bound the layer length by
$$
 \log(1/s_0)+4\sqrt{s_0/\eta}.
$$
Sum only over $s_0>\eta/8$. The remaining interval $0<h\le\eta/8$ has $L\ge\eta/4$ by (3), while $L\le\eta/8+e^{t_*-t}$ there with its own left endpoint. Its length is at most $\log(8/\eta)$. The sum is $O(\log^2(8/\eta)+1/\sqrt\eta)=O(1/\sqrt\eta)$. The lower half follows by exchanging the two families and negating their effects and signed margins, which reverses edge orientation and preserves the same edge probabilities. Equivalently, use lower sets and the complementary cut, for which the prior has the same favorable sign. This proves the theorem.

**Converse.** If the unpenalized fit has range $B$, its table gives slack $p(-B)$. For centered $c$ with range $B$ and $\|\nabla V(c)\|_\infty\le H$, the difference between $m$ and the signed probability margins at $c$ has zero sum and entries bounded by $B+H$. In the square case its sum on $S$ is at most $(B+H)\min(|S|,2g-|S|)$ in absolute value. Since $D\ge(g/2)\min(|S|,2g-|S|)$, slack is at least $p(-B)-2(B+H)/g$. Thus along square arrays with $g\to\infty$, common positive slack, bounded centered posterior modes, bounded centered likelihood fits, and existence of uniformly bounded approximate centers with uniformly bounded score are equivalent after discarding a finite prefix. This equivalence concerns the admission regime. Other samplers might cost linear work outside it.

### 1.3 Sharpness, an adverse control and a wider interpretation

Take even $k\ge2$ levels on each side, each repeated $h_0$ times, and assign on both sides
$\theta_l=(l-(k+1)/2)\log 2$, $1\le l\le k$. Choose $h_0$ a multiple of all $1+2^j$ for $0\le j<k$. The block $(l,r)$ probability $2^l/(2^l+2^r)$ times $h_0$ is an integer. A circulant binary block with that row and column degree realizes its margins. The centered likelihood fit is exactly the specified vector.

Every cut has slack at least $1/(12k^2)$. In the graph joining row and column blocks at the same or adjacent levels, each crossing pair of individual vertices contributes at least $1/3$ to $D_+-m(S)$. A block with inclusion fraction in $[1/4,3/4]$ has at least $h_0^2/4$ crossings to the opposite block at the same level. Otherwise a mostly-in and a mostly-out block, if both exist, give adjacent opposite types somewhere by connectedness, with at least $9h_0^2/16$ crossings. Use $D\le k^2h_0^2$. If every block is mostly out, the same-level crossings alone number at least $3h_0|S|/4$, and $D\le kh_0|S|$. The mostly-in case follows by counting the complement's crossings. Conversely the cut above the central gap has deficit at most $2h_0^2\sum_{j\ge1}j2^{-j}=4h_0^2$ and $D=k^2h_0^2/2$. This gives the matching range order. For each fixed $k$ let $h_0$ be sufficiently large. The posterior fit is within one of this vector by the continuation estimate in §2 below with initial score at most $k$. Taking such multiples for growing $k$ proves sharpness with the prior too.

A counterexample to testing the individual totals alone has two equal halves on each side, opposite off-diagonal blocks all ones and all zeros respectively, and regular half-filled diagonal blocks. All totals lie in $[g/4,3g/4]$, yet taking the first half on both sides gives zero deficit when the upper-right block is full. No common bounded center certificate exists along that sequence.

For a nondegenerate base probability with compact support of endpoints 0 and 1, use $A(t)=\log\int e^{tx}\,d\nu(x)$. The same cut criterion characterizes uniformly bounded **likelihood** potentials on arbitrary rectangles. Indeed for any $\epsilon>0$, positive mass near both endpoints gives $A(t)\ge t_+-\epsilon|t|-C_\epsilon$, proving coercivity with $\epsilon<\eta$. The tilted means tend to the endpoints by exponential tilting. For $v\ge0$ both $1-A'(v)$ and $A'(-v)$ are at most $\eta/2+C_{\nu,\eta}e^{-v}$ by choosing a sufficiently large cutoff. Subtract the $\eta D/2$ contribution in (2), then apply (3) with $\eta/(2C_{\nu,\eta})$ in place of $\eta$. Bounded potentials imply slack by the fitted table. Affine rescaling covers other finite endpoints. The sharp $\eta^{-1/2}$ dependence above uses Bernoulli tails. This paragraph concerns fitting only.

[Lyu and Mukherjee, Theorems 1.7 and 1.24 and §2.7](https://arxiv.org/pdf/2407.14942) connect bounded potentials with tame tables, prove a symmetric Erdős–Gallai criterion, and raise the asymmetric question. Equation (2) gives an asymmetric characterization in terms of normalized two-sided cuts. This does not identify a prescribed bound on each potential with a specified slack. The inequality system itself is the familiar capacity test for a table constrained to $[\eta,1-\eta]$. What needs proof here is uniform control of the particular fitted table, including the worst Bernoulli dependence on slack.

## 2. Linear setup, including fitting

Use the square model and an ideal real RAM with arithmetic, comparisons, square roots, exp, log, independent continuous uniforms and normals, and direct array access by integer index. A unit of work can write one coordinate. Fix a trial integer $K\ge3$, $a=w(2K)>0$. In the remainder of the report $a$ no longer denotes the number of rows. Let $C_j$ bound $|A^{(j)}|$ globally, for example the coefficient one-norm of the polynomial obtained by starting with $p$ and iterating $p(1-p)\partial_p$. In particular $C_j\le2^{j-1}(j-1)!$.

**Grouping.** Partition possible unsigned totals on each side into consecutive blocks of $1+\lfloor a\sqrt g\rfloor$ integers and retain signs in computations. A counting loop finds the length. Histograms with a block lookup for every integer, followed by one scatter of labels, take $O(g)$ work and space. The number of occupied groups $b$ is $O_K(\sqrt g)$ with $b\le2g$ always. Replace $m$ by its group means $\bar m$, which preserve the signed total zero. Every coordinate changes by at most $a\sqrt g$. Use the corresponding objective $\bar V$.

**Uniformity.** The range theorem applies to $\bar m$ at exactly the input slack. A single fixed $K=K(\eta)$ puts the coarse unconstrained mode strictly inside the centered box of radius $K-1$ on *every* such array, regardless of how the grouping varies with $g,K,m$. Permutation symmetry and uniqueness make the mode group constant.

For comparison, the [review's continuation argument](../continuous-review/README.md#43-why-admission-fails-exponentially-rarely) also works. For a centered $v$, follow $\nabla \bar V(v_s)=(1-s)\nabla\bar V(v)$ from $s=0$ to 1. Strong convexity and coercivity under every linear tilt give continuous centered solutions. Until exit from a convex box with edge weights at least $a$, the displacement $z$ solves an integrated Hessian equation. The complete bipartite Laplacian has eigenvalues $0,g,2g$ with multiplicities $1,2g-2,1$. For $H=\|\nabla\bar V(v)\|_\infty$ the spectral bound and then a single coordinate equation yield
$$
 \|z\|\le\sqrt{2g}H/(1+ga),\qquad
 \|z\|_\infty\le (H+\sqrt g\|z\|/4)/(1+ga).
$$
A strict bound smaller than the initial distance to the boundary precludes exit. This works unchanged for $V$ and justifies the sharpness example. The score need only be at most a sufficiently small fixed multiple of $g$ in a box with a fixed interior buffer.

**Iteration.** Starting at zero, take projected steps of size $1/(1+g/2)$ on the centered box of radius $K-1$. The integrated Hessian on the centered space lies in $[1+ga,1+g/2]$. Thus the step contracts by at most $1-2a$ before nonexpansive projection. The expanded Euclidean norm gives the group norm weighted by counts. Projection subtracts a common scalar before clipping, found by sorting the $2b$ breakpoints and scanning the weighted sum to zero. A plateau causes no ambiguity in the vector.

Writing $s_i=\tanh(t_i/2)$ and $\tau=\tanh(K/2)$, one probability at the current iterate $t$ is
$$
 p(t_i-t_j)=(1+s_i)(1-s_j)\sum_{l\ge0}(s_i s_j)^l/2 .
$$
Here and below $j$ in a difference denotes the full column index. Truncate after $k$ terms with $2g\tau^{2k}/(1-\tau^2)\le g^{-2}$. The gradient error has sup norm at most $g^{-2}$. Each term uses two weighted sums and $O(b)$ operations by updating powers. After $j_0$ steps with $K\sqrt{2g}(1-2a)^{j_0}\le g^{-2}$, the distance to the interior mode is at most
$$
 g^{-2}+\frac{\sqrt{2g}\,g^{-2}}{2a(1+g/2)} .
$$
The exact gradient norm tends to zero by the Hessian upper bound. Find both counts by multiplication. Check $\|\nabla\bar V(t)\|_\infty\le1$ with exact group pairs, also computing the incident weight sums $D_i^0$. The total work $O_K(g+b\log^2(2g)+b^2)=O_K(g)$ is uniform. Failure on other inputs is handled in §4.

**Correction and surrogates.** Set $\delta_i=(m_i-\bar m_i)/(1+D_i^0)$, $c=t+\delta$. The corrections sum to zero in each group and have magnitude at most $g^{-1/2}$. Hence $c$ is centered in the box of radius $K$. With $W$ the symmetric off-diagonal matrix of incident weights, $W(t)\delta=0$, so
$$
 \nabla V(t)+\nabla^2V(t)\delta=\nabla\bar V(t),\qquad
 \|\nabla V(c)\|_\infty\le 1+2C_3 .
$$
This uses the exact diagonal including the prior. Dropping the correction leaves the within-group score variation.

At $s=t_i-t_j$, $v=\delta_i-\delta_j$, use the surrogates
$$
 p^\diamond=p(s)+w(s)v+A'''(s)v^2/2,\quad
 w^\diamond=w(s)+A'''(s)v,\quad k^\diamond=A'''(s).
$$
The sums of $1,\delta,\delta^2$ on the opposite group give polynomial coefficients in the local correction. Accumulate per group and evaluate once per coordinate. This costs $O(g+b^2)$. Let $\widehat G$ be the resulting gradient and $\hat h_i$ the incident mean surrogate weight. Write $h_i$ for the true mean weight at $c$, $q_{ij}=c_i-c_j$. Taylor remainders give
$$
 \|\widehat G-\nabla V(c)\|_\infty\le A_p/\sqrt g,\quad
 \|\hat h-h\|_\infty\le A_h/g,\quad
 |k^\diamond-A'''(q_{ij})|\le 2C_4/\sqrt g,
 \quad A_p=4C_4/3,\quad A_h=2C_4.
$$
Both gradients sum to zero. Require $\alpha=a/2\le\hat h_i\le\beta=1/2$, eventually automatic for fixed $K$.

## 3. Global domination and a smaller correction

### 3.1 Geometry and the inverse

Let $D=g\,\mathrm{diag}(\hat h)$, $u=D^{1/2}n/\|D^{1/2}n\|$, $R=P D^{-1/2}+nu^\top$. Then $Ru=n$ and $R$ maps $u^\perp$ bijectively to $n^\perp$. Write $\Delta_{ij}(x)=X_{ij}^\top Rx=x_i/\sqrt{g\hat h_i}-x_j/\sqrt{g\hat h_j}$. For the **true** Hessian,
$$
 M=R^\top\nabla^2V(c)R=I+E,\qquad
 E=\mathrm{diag}(h/\hat h-1)-T+uu^\top+D^{-1/2}PD^{-1/2},
 \qquad T=D^{-1/2}W(c)D^{-1/2}.
$$
The entire edge Laplacian kills constants, hence $Mu=u$. On $u^\perp$ the edge energy is at least $ga\inf_t\|D^{-1/2}x-t\mathbf1\|^2\ge(a/\beta)\|x\|^2$. Thus $M\succeq d_0 I$, $d_0=\min(1,a/\beta)$.

Let $P_l$ average separately on each side in dyadic intervals of $[-K,K]$ at depth $l$ according to **$t$**. With $P_{-1}=0$ and $L$ the least integer with $4^L\ge g$ put
$$
 B=\sum_{l=0}^L (3/8)^l(P_l-P_{l-1})+g^{-1}(I-P_L),\qquad J(y)=\|B^{1/2}y\|.
$$
Nested projections imply $I/(4g)\preceq B\preceq I$ and $\operatorname{tr} B\le 2\sum_l(3/4)^l+2=10$. Any monotone nonnegative function of these eigenvalues with maximum $v$ gives operator norm at most $3v$ on every $\ell^q$, $1\le q\le\infty$. Expand in $P_l,I$, telescope the changes and allow one final jump at the residual. Each average is contractive. Locate the $b$ group paths once in $O(b\log(2g))$, attach the coordinates in $O(g)$, and use one upward sum and one downward accumulation per application. The whole tree has $O(\sqrt g)$ nodes.

Here are details verifying the constants in [§5.2 of the review](../continuous-review/README.md#52-proof-with-the-true-uncomputed-hessian). For a function bounded by $U$ with Lipschitz constant $V_1$, the squared dual norm of $f(t_i)/\sqrt g$ on one family is at most $U^2+36K^2 V_1^2$. At depth $l>0$ the Euclidean detail is at most $2KV_1 2^{1-l}$ by parent oscillation. The residual is at most $2KV_1 2^{-L}$. Use $\sum_{l\ge1}4^{1-l}(8/3)^l=8$. Moving to $c_i$ costs at most $2V_1$ in dual norm since $\|B^{-1/2}\|\le2\sqrt g$. Multiply first by the exact $h^{-1/2}$, using $|h'|\le C_3$, then pay the pointwise error $A_h/(2g\alpha^{3/2})$. Consequently
$$
 \left|\sum_i f(c_i)y_i/\sqrt{g\hat h_i}\right|\le D_1(U,V_1)J(y),\quad
 D_1(U,V_1)=\alpha^{-1/2}(U+L_1V_1)+\alpha^{-3/2}(L_1 C_3/2+A_h)U,\qquad L_1=6K+2 .
$$
Apply this twice to $w(c_i-c_j)$, bounding the intermediate function and its derivative. Both halves of $T$ together cost $C_T=2D_1(D_1(C_2,C_3),D_1(C_3,C_4))$ in bilinear norm relative to $J$. Since $Tu=(h/\hat h)u$ and $J(u)\le1$, $|u^\top y|\le(C_T+2A_h/\alpha)J(y)$. The diagonal residual and prior then give
$$
 |y^\top E z|\le C J(y)J(z),\quad |E_{ij}|\le A_0/g,\qquad
 C=C_T+(C_T+2A_h/\alpha)^2+4(A_h+1)/\alpha,\quad
 A_0=(A_h+C_2+\beta+1)/\alpha .
$$
In particular $\|Ey\|\le C J(y)$ and
$$
 M^{-1}=I-E+EM^{-1}E\preceq I+(\Lambda-1)B,\qquad \Lambda=1+C+C^2/d_0 .
$$
Also $\|(M^{-1}-I)t'\|_\infty\le A_0\sqrt{2/g}\|t'\|/d_0$ by applying $E$ to $M^{-1}t'$. Conversion gives $\|M^{-1}\|_{q\to q}\le 1+2A_0/d_0$ for $q\ge2$.

### 3.2 Use the available quadratic slack

The review takes $S=I+\Lambda B$. For $b'$ any clipped vector, $z=M^{-1}S^{-1}b'$ and
$$
 Q=\|b'\|^2-{b'}^\top S^{-1}M^{-1}S^{-1}b',
$$
it has $Q\ge b_0 J(b')^2$, $b_0=\Lambda/(1+\Lambda)^2$, by congruence with $S^{-1}$. Its bound $\|z-b'\|\le(\Lambda+C/d_0)J(b')$ follows by splitting at $S^{-1}b'$. These steps need no commutation of $B$ and $M$.

Instead take
$$
 S=(I+2\Lambda B)^{1/2},\qquad v=S^{-1}b'.
$$
The same tree applies the square root exactly by spectral coefficients. Each eigenvalue of $S$ is at most its old value. We have $\log\det S\le\Lambda\operatorname{tr}B$ and $\|S\|_{q\to q}\le L_S=3\sqrt{1+2\Lambda}$. Directly,
$$
 Q\ge\Lambda J(v)^2,\quad
 J(b')^2\le (2+1/\Lambda)Q,\quad
 \|z-b'\|\le A_D\sqrt Q,\qquad A_D=\sqrt2+1/\sqrt{d_0}.
 \tag{4}
$$
Indeed $(S-I)^2\preceq2\Lambda B$ and $\|M^{-1}v-v\|\le(C/d_0)J(v)\le\sqrt{Q/d_0}$. Also $\|z\|_q\le C_z\|b'\|_q$ for $q\ge2$ with $C_z=3(1+2A_0/d_0)$. Neither $z$ nor $Q$ is computed.

Define $B_q(t)=A(q+t)-A(q)-p(q)t$ and $\Psi(x)=\|Rx\|^2/2+\sum B_{q_{ij}}(\Delta_{ij}(x))$. For $w=p(1-p)$, $B_q^*(wv)$ is the relative entropy of Bernoulli $p+wv$ against Bernoulli $p=p(q)$. A sharper universal estimate for $|v|\le1/2$ is
$$
 B_q^*(wv)\le wv^2/2-A'''(q)v^3/6+v^4/72 . \tag{5}
$$
Expand $(1+x)\log(1+x)$ at $(1-p)v$ and $-pv$ with weights $p,1-p$. For orders $j\ge2$ the coefficients before substitution are $(-1)^j/[j(j-1)]$. From order four the absolute remainder divided by $v^4$ is at most
$w[(1-p)^3+p^3]\sum_{j\ge4}2^{4-j}/[j(j-1)]\le w(1-3w)/6\le1/72$.
The review's $1/18$ is valid as well.

Clip $y$ at $\pm T_0$ to $b'$ and require $2 C_z T_0/\sqrt{g\alpha}\le1/2$. Apply the quadratic prior tangent at $Rz$ and the conjugate tests with $v=\Delta_{ij}(z)$. The linear part is exactly $(Mz)^\top Sy={b'}^\top y$ for unbounded $y$. This is where swapping the inverses or dropping the residual diagonal would break the proof. With $M_r(x)=g^{-1}\sum_i|x_i|^r$ and $F_3(x)=-\sum A'''(q_{ij})\Delta_{ij}(x)^3/6$, we get
$$
 -\Psi(Sy)\le-\|y\|^2/2+\|y-b'\|^2/2-Q/2+F_3(z)
      +8 C_z^4 M_4(b')/(72\alpha^2).
$$
The last estimate uses $|u-v|^4\le8(u^4+v^4)$. Each cubic partial derivative is bounded by $C_3\alpha^{-3/2}(|x_i|^2+M_2(x))/\sqrt g$. Its gradient norm is at most $3C_3\alpha^{-3/2}\sqrt{M_4(x)}$ since $M_2^2\le2M_4$. Integrate along $[b',z]$ using (4). In $F_3(b')$ apply $D_1(C_3,C_4)$ on the linear side of each mixed term and $M_2/\alpha$ on the squared side. Each coefficient is $1/2$ in absolute value. The pure terms have coefficients
$$
 \kappa_i=-\epsilon_i\sum_{e\ni i} A'''(q_e)/(6g\hat h_i^{3/2}),\qquad
 \epsilon_i=1\ \text{on rows},\quad -1\ \text{on columns}.
$$
Young's inequality against $-Q/2$ leaves $\sum_i\kappa_i{b'_i}^3/\sqrt g+C_* M_4(b')$ with
$$
 C_*=\frac{8C_z^4}{72\alpha^2}+
 \frac12\left(3C_3\alpha^{-3/2}C_z^2 A_D+
 \frac{\sqrt{2(2+1/\Lambda)}D_1(C_3,C_4)}{\alpha}\right)^2 .
 \tag{6}
$$
In the original proof the same calculation with $J(b')$ instead of $\sqrt Q$ gives exactly its larger second term, dividing the square by $2b_0$. Equation (6) eliminates its growth with $\Lambda$ at fixed remaining inputs. Other constants can still be very large.

### 3.3 Linear and cubic errors, clipping and generation

The target density in $y$ coordinates, up to normalization, is $f=(2\pi)^{-g}\exp(\ell^\top y-\Psi(Sy))$, $\ell=-SR^\top\nabla V(c)$. The output is $c+RSy$ and the constant Jacobian cancels. Compute $\hat\ell,\hat\kappa$ using $\widehat G,k^\diamond$ and the **same** $R,S,\hat h$ as the exact quantities. Centering of the score errors implies
$$
 \|\ell-\hat\ell\|_\infty\le A_\ell/g,\quad
 \|\kappa-\hat\kappa\|_\infty\le A_\kappa/\sqrt g,\quad
 A_\ell=L_S A_p/\sqrt\alpha,\quad A_\kappa=C_4/(3\alpha^{3/2}).
$$
For scalar clip $b(t)$ at $T_0$ let
$$
 D_i(t)=\hat\ell_i t+\hat\kappa_i b(t)^3/\sqrt g+
   (C_* b(t)^4+A_\ell |t|+A_\kappa |b(t)|^3)/g,\qquad
 q_i(t)=\phi(t)\exp((t-b(t))^2/2+D_i(t)).
$$
Then $f\le\prod q_i$. The linear error must be charged on $|t|$ itself. Charging the clip would leave an arbitrarily large unpaid term for any nonzero error along a matching tail. The true exponent at the comparison uses exact prior and signed margins.

The reviewed choice $T_0=g^{1/12}$ and its two finite tests are sufficient. In the box $|D_i|\le1$, so one can use a standard normal label of mass $e$. Here is an alternative with stronger tails. Choose a fixed $\rho>0$ per $K$ so that
$$
 2 C_z\rho/\sqrt\alpha\le1/2,\qquad
 [C_3/(6\alpha^{3/2})+A_\kappa]\rho+C_*\rho^2\le1/8.
$$
This takes a fixed number of operations by imposing separate upper bounds on the two summands. Use $T_0=\rho\sqrt g$ and check $T_0\ge1$ and $\|\hat\ell\|_\infty+A_\ell/g\le1/2$. These pass eventually for fixed $K$ since $\|\widehat G\|_\infty=O(1)$. Now $|D_i(t)|\le 1/2+t^2/4$ in the box, by $L|t|\le2L^2+t^2/8$ for $L\le1/2$. Use a centered variance-two Gaussian label of mass $\sqrt{2e}$. Outside, the two exact exponential labels have boundary heights $q_i(\pm T_0)$ and rates $T_0\mp\hat\ell_i-A_\ell/g\ge T_0/2$. These rates also apply to the old tests. Label probabilities are proportional to masses. Tail labels always succeed. A Gaussian label outside the interval fails, and inside it succeeds with the ratio to that Gaussian envelope. Restart from label selection on every failure.

On either schedule the total trial mass is uniformly bounded on passing inputs, even for growing trial $K$, and the target scalar mass on $[-1,1]$ is bounded below by an absolute positive constant. Scalar trial counts therefore have uniform geometric tails. At fixed $K$ the mass is $1+O(1/g)$, means are $O(g^{-1/2})$ and every fixed moment is bounded. Indeed in the box the first-order odd terms integrate to zero, the even terms have mean $O(1/g)$, and the error after linearization is at most $D_i^2 e^{|D_i|}/2$. Multiplying by $\phi$ leaves integrable Gaussian decay with polynomial factors having coefficients $O(1/g)$ in this last bound. The two tails cost at most a polynomial times $e^{-T_0^2/4}$, also for fixed moments.

For a standard normal vector $Z$, Jensen gives
$$
 \log\int f\ge E[\|Z\|^2/2+\ell^\top Z-\Psi(SZ)]\ge -O_K(1).
$$
The odd terms vanish. The quadratic term is $\operatorname{tr}(I-SMS)/2$, bounded because $|\operatorname{tr}E|\le C\operatorname{tr} B$ and $S^2-I$ is positive with bounded trace for fixed $K$. The fourth remainder has bounded expectation by $g^2$ Gaussian fourth moments of edge increments with variance $O_K(1/g)$. Hence the ratio to $\prod\int q_i$ is uniformly positive for each fixed $K$. No scalar normalizers are needed in the rejection decision.

### 3.4 Quantitative obstruction in the original proposal

For even $g$, balanced margins and $c=0$, use precisely [the base constants](../continuous/README.md#6-a-global-bound-using-a-dual-center). For $K\ge1$, $a^{-1}>9$, $d_0=4a$, $C_z=5(1+4/(ad_0))>410$, so $C_*>16\cdot9^5\cdot410^4=26\,697\,337\,806\,240\,000$. The dual clipping test requires $g^{5/12}>4920$, hence $g>720\,000\,000$. The proposal has zero linear and cubic coefficients. For a standard normal $N$, $E b(N)^4\ge 2\phi(2)>1/12$ using $1\le|N|\le2$. Jensen gives log proposal mass at least $C_*/6$.

For an independent upper bound on the target integral, remove $S$ at cost $(\det S)^{-1}\le1$. With $v=(\mathbf1_g,-\mathbf1_g)/\sqrt{2g}$, $M=nn^\top+(1+4/g)P+vv^\top\succeq I$. Its inverse is $\lambda I+(1-\lambda)nn^\top+(\mu-\lambda)vv^\top$ with $\lambda=(1+4/g)^{-1}$ and $\mu=(2+4/g)^{-1}$. These projections are contractions in every $\ell^q$, giving inverse norm at most two. Apply (5) with $S=I$, clip $L=g^{1/8}$ and $z=M^{-1}b'$, so $|\Delta_{ij}(z)|\le8g^{-3/8}\le1/2$ and the cubic vanishes. The quartic price is at most $(128\cdot16/72)M_4(b')\le29M_4(b')$. The scalar central integral is at most $1+174/g$ since $29/\sqrt g\le1$ and $e^x\le1+2x$ on $[0,1]$. Both tails together are at most $2e\phi(L)/L\le1/g$, using monotonicity of $g e^{-g^{1/4}/2}$ beyond $2^{28}$ and $2e\,2^{28}e^{-64}<1$. Thus log target mass is at most **350**, improving 1370. Log acceptance is below $350-C_*/6<-4\cdot10^{15}$. This is an upper bound on actual acceptance for the stated original choices. It says nothing comparable about optimized proposals.

## 4. Decision and all-data work

### 4.1 The grouped comparison

Use $x=Sy$ and $u_i=\delta_i+x_i/\sqrt{g\hat h_i}$. The exact nonlinear difference at output and center is
$$
 \sum_{ij}[A(t_i-t_j+u_i-u_j)-A(t_i-t_j+\delta_i-\delta_j)] .
$$
For each group pair Taylor expand both at the group difference through degree $k-1$. The sum of $(u_i-u_j)^l$ on $I\times J$ is
$\sum_{h=0}^l(-1)^{l-h}\binom lh(\sum_I u_i^h)(\sum_J u_j^{l-h})$.
Use the same formula for $\delta$. An absolute radius valid everywhere is
$$
 E_k=\frac{2^{k-1} C_k g}{k!}\sum_i(|u_i|^k+|\delta_i|^k). \tag{7}
$$
This includes both remainders. Compare the exact prior, signed data and proposal terms plus this interval against a fresh $\log U$ of density bounded by one. For each fixed $k$, $E E_k=O_{K,k}(g^{2-k/2})$ by the scalar moments and the $\ell^k$ bound on $S$. Unconditional ambiguity has probability at most $2E E_k$. Degree five suffices for mean work. A surrogate score in the target or conditioning the threshold density on previous ambiguities would invalidate this calculation.

Use the same uniform at all stages $k=6,12,24,\dots$ while $k^2\le g$ and $kb\le g$, resolving any remaining case by exact summation. A stage costs $O(kg+k^2b^2)$ including all binomials and derivative polynomial construction and evaluation. Stream the pairs to use $O(g+kb+k^2)=O(g)$ space. Doubling gives $O(g^2)$ worst comparison work as $(kb)^2\le g^2$. At fixed $K$ the last $k_*$ is $\Theta_K(\sqrt g)$. For any fixed integer $r\ge1$ a fixed stage $k\ge2r+4$ eventually fits, costs $O_{K,r}(g)$ through that stage, and the subsequent $O(g^2)$ cost is reached with probability $O_{K,r}(g^{-r})$. Hence the same algorithm has attempt work $O_{K,r}(g)$ in $L^r$, including scalar retries by the triangle inequality.

With the old clip, the event $\|y\|_\infty>\sqrt{g\alpha}/(16L_S)$ has probability $O_K(g e^{-c_K g^{7/12}})$ from the exponential tails, using a valid $L_S$ for the chosen $S$. Off that event $\max(\|\delta\|_\infty,\|u\|_\infty)\le1/8$ eventually, so $E_{k_*}\le g^2 2^{-k_*}/k_*$ by (7). This verifies the reviewed $e^{-\Omega_K(\sqrt g)}$ frequency of dense comparison. **With the larger clip in §3.3** use instead $\|y\|_\infty\le g^{1/3}$, whose complement costs $O_K(g e^{-c g^{2/3}})$ eventually. Both sup norms are now $O_K(g^{-1/6})$ and (7) is at most $g^2(O_K(g^{-1/6}))^{k_*}/k_*$. This improves the dense comparison probability to $e^{-\Omega_K(\sqrt g\log g)}$ under the same work caps.

### 4.2 Safeguard and independence

I checked [the safeguard](../continuous-review/README.md#61-a-deliberately-slow-perfect-sampler) including its success event. The following supplies the details needed to use its polynomial bound. Set $N=g+32$, $\xi=N^{-8}$, $h_0=N^{-9}$, $r_0=N^{-4}$. Given opposite coordinates $b$, a single conditional has log density
$$
 L_b(z)=-z^2/2+kz-\sum_j A(z-b_j).
$$
Here $k$ counts successes on rows and failures on sign-reversed columns, using $A(-t)=A(t)-t$. Its mode lies in $[-g,g]$, $1\le-L_b''\le N$. For $f=e^{L_b}$ with integral $Z$, use intervals of width $\Delta=N^{-24}$ on $[-2N,2N]$ with lower and upper heights equal to the left height times $e^{\mp3N\Delta}$. The score magnitude is at most $3N$ there. Outside use zero below and exponential tails above of rate $N$ from the boundary heights by concavity. Calling the bounds $l,u$ and their integrals $L,D$, one has
$$
 1-L/D\le12N\Delta+2e^{-N^2/2}\le N^{-20}.
$$
Indeed $Z\ge\max f/N$ by integrating over distance $1/N$ on both sides of the mode, each boundary height is at most $\max f\,e^{-N^2/2}$, and the interior brackets are within factors $e^{\pm 6N\Delta}$ of $f$. The final inequality follows at 33 and by monotonicity after multiplying by $N^{20}$.

Use independent uniforms $U,V$. For $V\le L/D$ return the $U$-quantile of $l/L$ by a second grid pass. Otherwise draw from $(u-l)/(D-L)$ by its piecewise masses and accept with probability $(f-l)/(u-l)$, repeating the whole trial with fresh uniforms on rejection. Accepted subdensity is $f/D$, with uniform geometric trial tails and $O(N^{26})$ operations per trial. Two sweeps of the grid use constant extra storage.

On $\xi\le U\le1-\xi$, $V\le1-\xi$, the result is within $h_0$ of the true conditional quantile $Q_b(U)$ for **all** neighbors. The CDF discrepancy is at most $1-L/Z\le N^{-20}$ by mixture decomposition. On the outward side of the mode the true tail is at most twice the density there by the half-Gaussian integral. Thus at quantile $v$ the density is at least $\min(v,1-v)/2$, giving inverse error at most $4N^{-20}/\xi\le h_0$.

For $\rho_0=g/(g+4)$, the quantile separation under common $U$ is at most $\min(g,\rho_0\|b-b'\|_\infty)$. Indeed $L'_{b'}(z+t)-L'_b(z)\le0$ both for $t=g$ and for $t=\rho_0\|b-b'\|_\infty$ by $p'\le1/4$. The shifted density ratio is decreasing, giving stochastic order in that direction, and reversing inputs gives the other inequality.

Run a chain from the input and another from zero with common first uniforms per update, fresh independent randomness across sites and times. After $1+N^2$ sweeps of all rows then columns, if all common events held, the two states differ in sup norm by at most
$$
 (g+2h_0)e^{-N}+2Nh_0\le r_0 .
$$
Use the $g$ cap in the first sweep then $D_{\rm new}\le\rho_0 D_{\rm opposite}+2h_0$, with $1/(1-\rho_0)\le N$. Finally draw reference rows from their exact conditionals. If the opposite sides are within $r_0$, copy each reference value $z$ with probability $\exp(L_b(z)-L_{\rm ref}(z)-gr_0)$ using fresh uniforms. The difference in logs has magnitude at most $gr_0$. On rejection or if the distance test failed, draw a fresh actual conditional. Conditional on the past the copied subdensity is proportional to the desired density, so the actual transition is exact. Refresh the columns, using identical seeds for identical inputs.

Flag if every common event held and all final row-test uniforms were at most $e^{-2gr_0}$, generating these flags' seeds even if a test is skipped. Flag failure probability is at most $6g(1+N^2)\xi+2g^2r_0<1/2$. The flag depends only on seeds, and on it the final output agrees with the reference for every input. Hence the invariant block kernel has the form $p_f\nu+(1-p_f)R_f$ with a common law $\nu$ on success. Its invariant law is $\sum_{j\ge0}p_f(1-p_f)^j\nu R_f^j$ by iteration. From an arbitrary start return the **input to the second flagged block**, retaining a copy of each block input. The first flag starts the series. Failure conditions can bias the intervening kernels, precisely as represented by $R_f$. This is the [read-once principle of Wilson](https://arxiv.org/abs/math/9910050).

Each block uses $O(N^3)$ scalar calls, so conditional work is $O_r(N^{29})$ in each fixed $L^r$ by the triangle inequality. Block reach probabilities have summable $r$th roots because at most one success has occurred and $p_f\ge1/2$. Applying the uniform conditional bound at each block start proves the same work order overall. Storage is linear.

### 4.3 Charging failures

Try $K=3,4,\dots$ with a **cumulative deterministic setup** cap of $g^2$ operations. Stream coefficients, discard failed fits and use the safeguard if interrupted or unsuccessful. Given a passing setup try up to $g$ complete independent outer attempts per output, then use an independent safeguard if necessary. There is no random elapsed-time truncation of an attempt. Success at each index gives the target law, and the fallback does too. Fresh seeds per output give conditional independence.

On any input, even if $K$ grows, each admitted scalar costs uniformly bounded work in each fixed moment, a comparison costs $O(g^2)$ and setup costs at most $g^2$. Precompute all $K$-dependent constants and tree coefficients at setup. Thus conditional work for one vector including all failures is $O_r((g+32)^{29})$ in $L^r$ on every array. On arrays satisfying (2) with common $\eta$, the finite prefix through $K(\eta)$ costs $O_\eta(g)$ and passes eventually. Acceptance is at least $p_*>0$ uniformly over that finite prefix on passing arrays. The norm of the cost of attempt $j$ multiplied by its reach indicator is at most $C_{\eta,r}g(1-p_*)^{(j-1)/r}$ since reaching it is independent of its own seeds. Their sum is linear. The fresh safeguard contributes at most $O_r((g+32)^{29} e^{-p_*g/r})$. Finite small dimensions can be absorbed in constants.

This gives $O_{\eta,r}((1+m_{\rm out})g)$ in every fixed $L^r$ for streamed outputs, by the triangle inequality. The same holds jointly under **any** data laws with common slack except with superpolynomially small probability. For independent cells with possibly nonadditive means in $[\gamma,1-\gamma]$, the mean margins have slack $\gamma$. For each of the $2g$ signed totals Hoeffding's bound follows from Bernoulli centered log moment generating function curvature at most $1/4$. Except with probability $4g e^{-\gamma^2 g/8}$, all deviations are at most $\gamma g/4$. Their zero sum and the cut size bound in §1.2 give slack $\gamma/2$ simultaneously. This includes the bounded generating logits of the review, with $\gamma=p(-K_0)$. A dependent example is any law on regular half-filled arrays, even deterministic. The computed posterior is always the specified logistic posterior given the array. Reading raw binary cells individually adds $g^2$ once. Writing the first vector costs $\Omega(g)$.

## 5. How many tangent pieces are necessary?

The [review's §3](../continuous-review/README.md#3-sharp-piece-count-for-a-competing-class) correctly obtains $\frac d2\log g+O(g)$ on the log scale. Here is a refinement to (1). Natural logarithms are used. Throughout, the centered mode $\theta^*$ has uniformly bounded range. This follows for the passing centers in that section from §1, or by continuation from their bounded score. No hypothesis on the probability law of the data is needed.

An envelope has unnormalized density $e^{-W}\ge e^{-V}$. On each slice of fixed $n^\top\theta$, allow at most $M$ convex cells on which $W-\|\theta\|^2/2$ is concave. Take finite continuous pieces on cell closures, disregarding boundary ties. Measurability of the envelope is understood. This includes the stated affine and quadratic pieces of slice precision at most $I$. Biasing the prior split by transferring a positive semidefinite part of its precision to the tangent factor is allowed. The upper construction uses only global likelihood tangents. Define the gap $G=V-W\ge0$. Acceptance is $1/E_\pi e^G$. Write $s=\log(1/p_0)>0$ and
$$
 \mathcal M=\sqrt d\left(\frac d{2s}\right)^{d/2}.
$$
I prove $c\mathcal M\le M_{\min}\le C\mathcal M$ eventually. Constants can depend on the bound for the mode and on $s$. This gives the log formula in the verdict since $\frac{d+1}{2}\log d-\frac d2\log(2s)=g\log(g/s)+O_s(1)$.

### 5.1 Coordinates and a coarse bound on the exterior

Use orthonormal coordinates on $n^\perp$ of dimension $d=2g-1$. Write $H$ for the posterior Hessian there at $\theta^*$, $x=H^{1/2}v$ for centered displacement $v=P\theta-\theta^*$, $a_e=H^{-1/2}X_e$ for edge features, $q_e=X_e^\top\theta^*$. Put
$$
 U(x)=V(\theta^*+v)-V(\theta^*)=\tfrac12 x^\top H^{-1}x+F(x),
 \qquad F(x)=\sum_e B_{q_e}(a_e^\top x).
$$
The mode equation cancels all linear terms. The posterior on $x$ has density $e^{-U}/Z$ independent of the null coordinate. Tangents to $F$ restore precisely likelihood tangents after undoing the affine terms. On each cell $G-F$ is convex. In this section $C,c$ denote finite positive constants which can change from line to line.

The Laplacian spectrum and the bounded mode imply
$$
 cd I\preceq H\preceq Cd I,\quad \max_e\|a_e\|\le C/\sqrt d,\quad
 \sum_e a_ea_e^\top\preceq C I,\quad U''(0)=I,\qquad
 0\preceq J(x):=F''(x)\preceq C I .
 \tag{8}
$$
In $\mathcal B_B=\{\|x\|\le B\sqrt d\}$ for any fixed $B$, $J(x)\succeq c_B I$ since all edge logits stay bounded there. Globally $0\le U(x)\le C\|x\|^2$, $\|\nabla U(x)\|\le C\|x\|$. Also
$$
 Z\ge (2\pi)^{d/2} e^{-C}. \tag{9}
$$
Indeed compare with a standard Gaussian by Jensen, expand at zero to third order, cancel the odd term and bound the expected fourth remainder by $C\sum_e\|a_e\|^4=O(1)$.

Take an $\epsilon$-net on the unit sphere of at most $(1+2/\epsilon)^d$ unit vectors by maximal packing. Include the tangents at $\sqrt d$ times these directions, as well as the zero tangent. For every unit $h$, $\nabla F(\sqrt d h)^\top h\ge c_1\sqrt d$. The nearest net point after scaling has directional slope at least $c_1\sqrt d/2$ for $\epsilon$ fixed sufficiently small by (8), and tangent intercept at least $-C d$. Thus their maximum $T$ satisfies $T(x)\ge c\sqrt d\|x\|-Cd$. Outside $\mathcal B_B$ the ratio to $Z$ of the envelope integral, even with any fixed polynomial factor in $\|x\|$, is $O(e^{-c' d})$ for large enough fixed $B$. To check, keep $e^{-c\sqrt d\|x\|/2}\le e^{-c\|x\|_1/2}$ for integration and use $e^{-cBd/4}$ from the rest, absorbing the polynomial into the final quarter. The integral of the product bound is $(4/c)^d$. Apply (9). Fix such a $B$ throughout. This also handles the posterior exterior. There are only $e^{O(d)}$ extra tangents.

For comparison, this argument already validates the older upper bound by adding a constant-mesh net of the whole ball, since $J\preceq CI$. Conversely any cell in the ball has gap bounded below by $c_B\|x-z\|^2/2$ about a constrained minimum $z$ as shown below. Hence
$$
 \Pr_\pi(G\le t)\le O(e^{-c'd})+ C M(C_B t/d)^{d/2}
$$
by (9) and the volume of a ball. Taking $t=c''d$ sufficiently small relative to any fixed exponential budget $M\le C_0^{2g}$ forces acceptance $e^{-\Omega(d)}$. This last assertion does not follow merely by substituting a dimension-dependent $p_0$ in (1).

### 5.2 Posterior moments to additive constant accuracy

Write $X$ for the random whitened displacement in this section and $r(x)=\nabla U(x)-x$. We will use
$$
 E U(X)=d/2+O(1),\qquad E\|X\|^2=d+O(1),\quad
 E(\|X\|^2-d)^2=O(d),\quad
 \sup_{\|l\|\le1} E(l^\top X)^2=O(1).
 \tag{10}
$$
An $o(d)$ approximation of the first two moments would lose the constant-factor conclusion. Here is a direct proof.

In the original centered displacement $v$, integrate by parts with the vector field $P(v_i^3)_i$. Its divergence on the centered space is $3(1-1/(2g))\sum_i v_i^2$. The centered score is $v+\sum_e X_e\bar w_e(v_i-v_j)$ with $\bar w_e$ the weight averaged over the displacement segment. This gives
$$
 3(1-1/(2g))E\|v\|^2
 =E\sum_i v_i^4+E\sum_{e=(i,j)}\bar w_e(v_i-v_j)(v_i^3-v_j^3).
$$
All summands on the right are nonnegative, and $(u-v)(u^3-v^3)\ge(u-v)^4/4$. The left is $O(1)$ by (8) and the exterior bound. Inside the ball $\bar w_e\ge c_B$. Outside, $\sum_e|a_e^\top X|^4\le C\|X\|^4/d$ has exponentially small tail expectation. Thus $E\sum_e|a_e^\top X|^4=O(1)$. For every fixed dimension all integrations by parts here are justified by the Gaussian prior and polynomial growth of the fields and scores.

Taylor's bound and (8) now give $E\|r(X)\|^2=O(1)$, since $r$ is a linear combination of the $a_e$ with coefficients bounded by $C|a_e^\top X|^2$. In particular $E X=-E r(X)$ has bounded norm. For every unit $l$,
$E(l^\top X)^2=1-E[(l^\top X)(l^\top r)]$, so the last bound of (10) follows by Cauchy–Schwarz.

Let $b_e=A'''(q_e)$, $l=\sum_e b_e\|a_e\|^2 a_e$ and $D(x)=\sum_e b_e(a_e^\top x)^2a_e$. Then $\|l\|=O(1)$ and $E\|D(X)\|^2=O(1)$ by (8) and the fourth moments. The signed cubic has bounded **expectation** since
$$
 E\sum_e b_e(a_e^\top X)^3=2l^\top E X-E[D(X)^\top r(X)].
$$
This is integration by parts with field $D$. Expand $X^\top r(X)$ and $U(X)-\|X\|^2/2$ through their signed cubics with coefficients $1/2,1/6$ respectively and fourth-order errors bounded by $C\sum_e|a_e^\top X|^4$. Both expectations are $O(1)$. Now $E X^\top\nabla U(X)=d$ gives the first two claims.

Finally $E(X^\top r)^2=O(d)$ by the ball cutoff, the second moment of $r$ and the exterior bound. For $Y=\|X\|^2-d$, integration by parts with field $Y X$ yields $E Y^2=2E\|X\|^2-E[Y X^\top r]$. Cauchy–Schwarz proves the remaining claim. These estimates also hold for the law conditioned on the ball by the exponential exterior bound.

### 5.3 Volume at the local Hessian

On $\mathcal B_B$,
$$
 |\log\det J(z)-l^\top z|\le C_B. \tag{11}
$$
Indeed $J(0)=I-H^{-1}$ and $\operatorname{tr}H^{-1}=O(1)$. In the trace expansion of $J(z)-J(0)$ the linear term is $l^\top z$ and the remainder is at most $C\sum_e\|a_e\|^2(a_e^\top z)^2=O_B(1)$. The squared Frobenius norm of $J(z)-I$ is also $O_B(1)$. For the varying part write it as the feature matrix with columns $a_e$ times the matrix with rows $[w(q_e+a_e^\top z)-w(q_e)]a_e^\top$. Bound the first in operator norm and the second in Frobenius norm. Apply $|\log t-(t-1)|\le C_B(t-1)^2$ on the spectral interval of $J$.

For a uniform unit vector $\omega$, put $a'_e=J(z)^{-1/2}a_e$ and $T_z(\omega)=\sum_e|{a'_e}^\top\omega|^3$. For fixed $L$ and $\|b\|\le C_B\sqrt d$,
$$
 E_\omega\exp\{L(dT_z(\omega)+|b^\top\omega|)\}\le C_{B,L},
 \qquad T_z(\omega)\le C_B/\sqrt d .
 \tag{12}
$$
For a unit vector $u$, $\sqrt d\,u^\top\omega$ has even moments $d^j(2j-1)!!/[d(d+2)\cdots(d+2j-2)]\le(2j-1)!!$ by factoring a standard Gaussian into radius and direction. Hence all fixed absolute exponential moments are bounded using $e^{|t|}\le2\cosh t$. Write $t_e=|{a'_e}^\top\omega|$. We have $\sum t_e^2\le C_B$ and $\max t_e\le C_B/\sqrt d$. Use Jensen with weights $t_e^2/C_B$ and any remaining weight at zero to bound $e^{LdT_z}$ by $1+C_B^{-1}\sum_e t_e^2 e^{LC_Bd t_e}$. Each summand has expectation $O_{B,L}(\|a'_e\|^2/d)$ by Cauchy–Schwarz and the unit-vector estimates. Sum and use Cauchy–Schwarz once more to include $b$. This proves (12). Using the worst direction alone here can lose $e^{O(\sqrt d)}$.

### 5.4 Lower bound for every allowed partition

Work conditionally on the ball, retaining the null coordinate. Let
$$
 Z_0=\tfrac d2\log(G/s)-U(X)+d/2+A|l^\top X| ,
$$
with $A=1$ sufficient by (11). Set $\log0=-\infty$. I claim that for any $t\le d$,
$$
 \Pr(Z_0\le t\mid X\in\mathcal B_B)\le C(M/\mathcal M)e^t . \tag{13}
$$

Fix a slice and one cell intersected with the ball. Let $z$ minimize the continuous gap on the closure of this intersection. Convexity of $G-F$ and optimality at $z$ give
$$
 G(x)\ge F(x)-F(z)-\nabla F(z)^\top(x-z)\ge c_B\|x-z\|^2/2 .
$$
For the first inequality compare $G(z)$ with $G(z+\epsilon(x-z))$, use convexity on the remainder, divide by $\epsilon$ and pass to zero. This also works for a boundary minimum. On $Z_0\le t$ the gap is bounded by a fixed constant since $U(x)\le C_B d$ and $t\le d$. Write $x-z=rJ(z)^{-1/2}\omega$. Thus $r\le C_{B,s}$, and the Taylor bound for this Bregman divergence gives
$$
 G(x)\ge r^2(1-C_{B,s}T_z(\omega))/2 .
$$
For large $d$ the parenthesis is at least $1/2$. Let $b=J(z)^{-1/2}\nabla U(z)$, of norm $O_B(\sqrt d)$. On this bounded radial interval, $|U(x)-U(z)|\le C(1+|b^\top\omega|)$ and $|l^\top(x-z)|\le C$. Hence every contributing radius satisfies
$$
 r^d\le (2s)^{d/2}\exp\{U(z)-d/2+t-A|l^\top z|
                      +C(1+|b^\top\omega|+d T_z(\omega))\}.
$$
Integrate using the largest allowed radius in each direction and $e^{-U(x)}\le e^{-U(z)+C(1+|b^\top\omega|)}$. The Jacobian factor $(\det J(z))^{-1/2}$ is absorbed by $e^{-A|l^\top z|+C}$ in the sense that their product is bounded, by (11). Equations (9) and (12) then bound the conditional probability per cell by
$$
 C e^t\frac{\operatorname{vol}(B_d)(2s)^{d/2}e^{-d/2}}{(2\pi)^{d/2}}
 \ \le\ C' e^t/\mathcal M .
$$
Here $B_d$ is the Euclidean unit ball and Stirling's formula gives $\operatorname{vol}(B_d)\asymp d^{-1/2}(2\pi e/d)^{d/2}$. The denominator for the posterior restricted to the ball loses at most a factor two. Sum the cells and integrate the null law. This proves (13).

If acceptance is at least $p_0$, $E G\le\log E e^G\le s$. With $P_B=\Pr(X\in\mathcal B_B)$, Jensen gives $E[\log(G/s)\mid\mathcal B_B]\le-\log P_B$. Thus (10) gives $E[Z_0\mid\mathcal B_B]\le C_1$, using $1-P_B=e^{-\Omega(d)}$. The negative tail is integrable by (13). On the other hand, integrating (13) up to $t_0=C_1+1$ gives $E[Z_0\mid\mathcal B_B]\ge t_0-C(M/\mathcal M)e^{t_0}$. This forces $M\ge c\mathcal M$. The offset $-U(X)$ is important. A bound by the maximum posterior density would lose an exponential factor.

### 5.5 Matching upper bound by Gaussian tangents

Retain the exterior tangents. Choose $m=\lceil e^h\mathcal M\rceil$ additional tangent points independently from $N(0,I_d)$ for a fixed positive $h$ to be chosen. This is a probabilistic existence proof for a deterministic finite collection. No simulation is used. Write $G$ for the minimum of all tangent gaps. For $x$ in the ball and a single random point $Y$, write $G_Y(x)=F(x)-F(Y)-\nabla F(Y)^\top(x-Y)$. Uniformly for $0<t\le T$ with any fixed $T$, there are constants $D_T,c_T>0$ such that
$$
 \Pr_Y(G_Y(x)\le t+D_T/d)
 \ \ge\ \frac{c_T}{\sqrt d}\left(\frac{2t}{d}\right)^{d/2}
       \exp\{(d-\|x\|^2)/2-A|l^\top x|\}. \tag{14}
$$
Indeed integrate $Y=x+rJ(x)^{-1/2}\omega$ for $0\le r\le\sqrt{2t}$. A fixed positive fraction of directions have simultaneously $x^\top J(x)^{-1/2}\omega\le0$ and $d T_x(\omega)\le C_B$ by (12), Markov and reflection symmetry. On them the Gaussian density is at least $(2\pi)^{-d/2}e^{-\|x\|^2/2-C_{B,T}}$. Expanding the **reverse** divergence at $x$ gives $G_Y(x)\le r^2/2+C r^3T_x(\omega)$ by Taylor expansion of both value and gradient. The error is at most $D_T/d$. Integrate the ellipsoid sector and use (11) and the lower Stirling bound. This proves (14).

Put
$$
 t_x=s\exp\{(\|x\|^2-d+2A|l^\top x|-2h)/d\}.
$$
Choose $T$ once so $2t_x\le T$ throughout the ball, independently of $h\ge0$. Independence and (14) imply
$$
 \Pr(G(x)>t+D_T/d)\le\exp\{-c_T(t/t_x)^{d/2}\},\qquad 0<t\le T .
$$
Consequently $E_{\rm points} e^{G(x)}\le e^{t_x}+C/d$ with $C$ independent of $h$. To verify, integrate the survival function against $e^u\,du$ starting at $u=t_x+D_T/d$. Up to $u=2t_x+D_T/d$ the extra integral is $O(1/d)$, using $(1+v)^{d/2}\ge1+dv/2$ for $0\le v\le1$. Beyond this point the probability is at most $e^{-c_T2^{d/2}}$, and $G(x)\le F(x)\le C_B d$ by the zero tangent. The initial shift costs $O(1/d)$.

Under the posterior conditioned on the ball the exponent $Y_x=\log(t_x/s)$ has mean at most $(C_2-2h)/d$ and second moment at most $C_3/d+C_4 h^2/d^2$ by (10), with constants independent of $h$. The function $y\mapsto e^{s e^y}$ has bounded second derivative for $y\le\log(T/s)$ and derivative $s e^s$ at zero. Taylor's inequality thus yields
$$
 E_{\rm points} E_\pi e^G
 \le e^s+(C_5-2h s e^s)/d+C_6 h^2/d^2+O(e^{-c'd}) .
$$
Here the exterior contribution uses the **envelope** bound of §5.1. Choose $h$ fixed sufficiently large and then take $d$ large. Some realization has $E_\pi e^G\le e^s$, proving sufficiency. A maximum of affine tangents has convex active cells. The extra exterior count is negligible against $\mathcal M$. This completes (1).

The argument handles fixed $s>0$. It makes no claim of an exact multiplicative limit, uniformity at $p_0\to0,1$, or efficient sampling from a polyhedral partition. It does imply, for example, that $M$ with $(M/\sqrt d)^{2/d}/d\to\lambda\in(0,\infty)$ has optimal acceptance tending to $\exp[-1/(2\lambda)]$, by applying the two fixed-$s$ bounds on either side of $1/(2\lambda)$.

## 6. Priority, falsifiers and recommendation

**Closest sampling comparison.** [Nygren and Nygren, *Likelihood Subgradient Densities*](https://www.jstor.org/stable/27590791) give Bayesian rejection envelopes including logit models. The [author's implementation description, §§3–7](https://cran.r-project.org/web/packages/glmbayes/vignettes/Chapter-A05.html) details the prior transformation and the construction using one or three tangency choices per dimension. For pieces satisfying §5's condition after undoing the transformation, even $3^{2g}$ regions give exponentially small acceptance. The lower bound allows arbitrary placement and convex cell shapes. A global Gaussian dominating the target must have precision at most the prior's by following every ray to infinity, where the likelihood changes at most linearly in the exponent. A locally steeper central quadratic joined to tails escapes the piece hypothesis. A mixture summed across components need not satisfy it either.

**Closest mathematical comparison.** [Gaubert, McEneaney and Qu, Theorems 3.1–3.2](https://arxiv.org/pdf/1109.5241) analyze fixed-dimensional approximation of a smooth semiconvex function on a compact set under integral and uniform errors. [Kostina and Verdú, especially Theorems 37–39](https://arxiv.org/pdf/1102.3944) study Gaussian source coding with finite-blocklength distortion constraints and use randomized geometric constructions. These works motivate comparing volumes and allowing random centers. The additional steps in §5 are simultaneous growth of dimension and curvature, a nonproduct posterior, its variable Bregman divergence, and an exponential moment criterion on the whole space. The factor $\sqrt d$ comes from ball volume. A crude diameter covering loses much more than that factor.

**Margins and cost.** [Barvinok and Hartigan, §2.5](https://sites.lsa.umich.edu/barvinok/wp-content/uploads/sites/1434/2025/05/degree.pdf) define tameness of bipartite margins through the maximum-entropy matrix. [Lyu and Mukherjee](https://arxiv.org/pdf/2407.14942) supply the closest characterization and iterative fitting theory discussed in §1. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) develop fast crossed logistic fitting via penalized quasi-likelihood. [Ceriani, Pandolfi and Zanella](https://arxiv.org/abs/2410.08939) obtain unbiased posterior estimators via coupled blocked Gibbs chains, with coalescence theory for Gaussian targets. The distinction here is an independent full logistic posterior vector, with the input already reduced to integer margins and the first fit charged. Other approaches cover broader designs. The [local perfect-sampling review](../perfect-review/README.md) already discusses using polynomial products and multipoint evaluation to accelerate exact batched sums. Thus a dense loop is an optional terminal computation, and avoiding it alone would be a weak comparison. The cut characterization, sharper piece count and modified slack calculation above are independent derivations. The targeted source check does not establish historical priority.

**Decisive falsifiers.** For the sampler, a fixed-slack sequence on which the fully charged conditional mean divided by $g$ diverges would refute the claim. In particular it would suffice to find an admitted fixed-$K$ sequence with outer success tending to zero. A finite accepted setup and a single point where $f>\prod q_i$ would invalidate that implementation's rejection proof. For (1), a bounded-mode sequence attaining fixed $p_0$ with $o(\mathcal M)$ allowed pieces would contradict (13). A sequence of such modes needing $\omega(\mathcal M)$ pieces would contradict the construction. For (2), a fixed positive slack and diverging fitted range would contradict (3). The saturated two-half construction already falsifies the weaker hypothesis of separated individual totals. An elapsed-time cutoff inside a trial or returning the first flagged output changes the law in general.

**Publication judgment.** Pursue the joint theory for a leading journal. The case rests on exact output-order complexity with setup, a data-only regime, and the sharp restricted comparison. The margin geometry could support a separate specialist contribution if its quantitative priority survives further scrutiny. There is no case here for an implementation-speed claim. The most useful next proof is a finite lower bound on overall acceptance, including normalization and scalar generation, for a family with persistently nonzero effects and an increasing number of fitted levels at realistic sizes. The reviewed constants fail even on balanced data. Equations (4)–(6) alone do not close this gap. Unbounded random effects, unknown variance components, general masks and bit complexity are outside the sampling results here.

## 7. Exact reproduction

In this directory run

    python3 -B check.py

Compare stdout with [checks.txt](checks.txt). The [checker](check.py) is deterministic and uses integers and exact fractions. It enumerates all binary $3\times3$ arrays and cuts, checks grouped scores with independent fixed group labels, and gives a failing control with the correction omitted. For the growing-level family the worst cut at fixed sizes selects sorted prefixes. Between whole blocks the deficit and cut size are separately affine in the two fractional block sizes, so checking the slack inequality at block corners suffices by bilinear interpolation.

A rational 16-coordinate fixture uses $\Lambda=60$, $B$ with eigenvalues $1,1/8$ and $S$ with eigenvalues $11,4$. Schur complements check (4) as matrix inequalities and show that swapping the dual inverses fails. This isolates the algebra without asserting that the small fixture passes the fit and clipping gates. Further checks cover (5), the obstruction and safeguard constants, a two-state example where the first flag has the wrong law, the cubic integration identity's scalar inequality, spherical moments by independent beta integrals and the ball-volume prefactor. The finite certificates test steps in the proofs. No limit statement is inferred from them.
