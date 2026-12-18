# Three squared sums suffice for exact crossed logistic sampling

[Original proposal](../sums/README.md) · [Cost analysis under review](../sums/cost.md) · [Independent integer checker](check.py) · [Certified intervals](checks.txt)

## Verdict

**The original two samplers pass this audit. Pursue the strengthened result for a leading journal as a theory paper.** I found no counterexample to the global quartic inequality, either simulation law, or the claimed acceptance and generation costs. I independently reproduce the three finite comparisons on the sampler side. The original paper by itself looks better suited to a specialist venue given the symmetric examples. Three additions change my assessment.

* Exactly **three** squared additive sums suffice globally for the nonlinear quartic residual, even with asymmetric margins. Three are necessary already at balance for a smooth sum-of-squares upper bound touching the specified linearization. This lower bound concerns one proof strategy.
* On an explicit set of margins with **no imposed symmetry**, the revised proposal below accepts with probability **above 99.132%** at 8,192 coefficients. Per returned vector it needs fewer than **8,276** scalar attempts, **8,307** normal or exponential primitives and **0.00000854** dense evaluations in expectation, counting retries. The set has probability above **99.29%** under fair trials and above **97.92%** under the specified nonzero crossed signal.
* On exactly the same set, any independent scalar product in the designated coordinates has acceptance **below 28.52%**. The proposed acceptance is more than **3.507 times** as large. It also exceeds that of *every* proposal with independent blocks of size at most 64 by a factor above **1.002**. The latter small margin compares two acceptances on the same target by cancelling its unknown normalizer.

These are inequalities, conditional on the observed margins. The algorithm uses exact real arithmetic with Gaussian and uniform primitives, elementary functions and comparisons. A scalar trial includes a finite power-mixture calculation. There is no timing claim. The comparison allows arbitrary distributions inside blocks, but fixes the transformation and requires the proposal itself to be output on acceptance. Shared proposal labels that couple blocks are outside this comparison. The rare correction uses precisely such a label.

## 1. Target and global checks

There is one binary trial at each of the $g^2$ cells with log odds $\theta_i+\theta_{g+j}$ and independent standard normal priors on the $n=2g$ effects. Write $X_{ij}=e_i+e_{g+j}$, stacked as rows of $X$, and put
$$
 B=(I+X^\top X/4)^{-1/2},\quad \theta=Bx,\quad R=XB/2,\quad
 \eta=BX^\top(Y-1/2),\quad Q=N(\eta,I_n).
$$
A Bernoulli log likelihood is $(Y-1/2)X_{ij}^\top\theta-\log 2-\log\cosh(X_{ij}^\top\theta/2)$. Completing the square gives posterior $e^F dQ/Z$, where
$$
 F=\sum_{ij} f((Rx)_{ij}),\quad f(t)=t^2/2-\log\cosh t,\quad Z=E_Q e^F.
$$
For a labeled array its evidence is $2^{-g^2}\det(B)e^{\|\eta\|^2/2}Z$. The eigenvalues of $X^\top X$ on the two contrast spaces, common shift and opposite shift are $g,g,2g,0$. Thus with $A,B$ as family subscripts,
$$
 (Rx)_{ij}=\frac{x_i+x_{g+j}-D(\bar x_A+\bar x_B)}{\sqrt{g+4}},\qquad
 \rho^2=\frac{g+4}{2g+4},\quad D=1-\rho,\quad
 r=\frac{g^2}{(g+4)^2},\quad \lambda=1-2D>0.                 \tag{1}
$$
Applying the linear maps takes linear work. Both families of scores have the same total, so no opposite shift enters $\eta$.

**Polynomial comparisons.** Put $C_j=\sum(Rx)_{ij}^j$, $U=C_4/12$. Write $c_k=4/((2k-1)^2\pi^2)$ in the [cosh product](https://dlmf.nist.gov/4.36.E2). Integrating the finite geometric identity for $1/(1+v)$ over $0\le v\le c_k t^2$ proves alternating polynomial brackets on the whole line. Each retained coefficient is summable. In particular
$$
 0\le U-F\le C_6/45,\qquad
 U-F\ge\frac1{45}\sum_{ij}\frac{(Rx)_{ij}^6}{1+(Rx)_{ij}^2/2}.          \tag{2}
$$
Indeed the per-factor remainder is $\int_0^{c_k t^2}v^2/(1+v)\,dv$, with $c_k\le1/2$. The positive coefficients $d_{2j}=\sum_k c_k^j/j$ include $d_4=1/12,d_6=1/45,d_{10}=31/14175$ by matching the series at zero. Also $d_{14}\le d_{10}/4$. No power series is evaluated at an unbounded input.

**Tail product.** For a clip level $L>\max_i|\eta_i|$, use $\zeta=9L^2/g$ as in the original or the tighter $4(1+D)^2L^2/(g+4)$, requiring $\zeta<1$. Set
$$
 \alpha=\frac{(1+1/g)^4}{3g}\left(1+\frac{2\zeta}{5(1-\zeta)}\right),\quad
 \omega=\alpha L^4,\quad b_8=(e^\omega-1-\omega)/L^8,
$$
$$
 H=\prod h(x_i),\qquad h(x)=1+\alpha x^4+b_8x^8+
 1_{|x|>L}e^{\omega+(|x|-L)^2/2}.
$$
With $b$ the coordinatewise clipping of $x$, $\|Rb\|_\infty^2\le\zeta$ by (1). For $C$ the convex conjugate of $\log\cosh$, $C''(v)=1/(1-v^2)$, $C(0)=C'(0)=0$. Fenchel's inequality and $\|R\|\le1$ give
$$
 F\le\|R(x-b)\|^2/2+\sum [C((Rb)_{ij})-(Rb)_{ij}^2/2].
$$
The series for $C$ bounds each summand by $v^4(1+2\zeta/[5(1-\zeta)])/12$.

Here is a check of the nontrivial fourth-power step from the [earlier review](../envelope-review/README.md). For independent uniform choices $A',B'$ from the clipped families write $a,b'$ for means, $p,q$ for variances, $\ell=(a+b')/\sqrt2$, $u=(a-b')/\sqrt2$. Expand
$4E[(A')^4+(B')^4]-E[(A'-a+B'-b'+\ell)^4]$.
Its constant is $\ell^4+12\ell^2u^2+2u^4$ and the cross term is $-6pq$. If $t,w$ are the third and fourth central moments on side A, its remaining terms are
$$
 3w+(16a-4\ell)t+(24a^2-6\ell^2)p
 \ge 3p^2+(8a^2+32a\ell-22\ell^2)p/3.
$$
Use $w\ge p^2+t^2/p$ by projection and minimize in $t$, taking $p=0$ separately. Add the B terms. The mixed term $(8+16\sqrt2)\ell u(p-q)/3$ is absorbed by $3(p-q)^2+12\ell^2u^2$ and the other coefficients are nonnegative. Replacing $1/\sqrt2$ by $\rho$ adds at most $2^{3/4}(\rho-1/\sqrt2)(E[(A')^4+(B')^4])^{1/4}$ to the fourth norm. Use $\rho-1/\sqrt2\le1/(\sqrt2(g+2))$. This gives
$\sum(Rb)^4\le4(1+1/g)^4\sum b_i^4/g$.
Consequently $F\le\|x-b\|^2/2+\alpha\sum b_i^4\le\log H$, using positivity of the exponential series after factoring out $x^8$ on the box. On sign $\sigma$ the additional tail times the Gaussian is exponential in $|x|-L$ of rate $L-\sigma\eta_i$ and initial height $e^\omega\phi(L-\sigma\eta_i)$, with $\phi$ the standard normal density. If $L\le|\eta_i|$ this construction has infinite mass. The clip test matters.

## 2. Quartic audit and sharp square count

Set $w_i=x_i-D(\bar\eta_A+\bar\eta_B)/2$. For the empirical first three moments of $w$ on the two sides write
$$
 M=a+x_1,\quad J=p+u,\quad e_3+z,\qquad
 N=b+y_1,\quad K=q+v,\quad f_3+t,
$$
where lower-case baselines are $Q$ expectations. Let $W,V$ independently choose a uniform index and its shifted Gaussian on their respective sides. Put $s=x_1+y_1$, $d=x_1-y_1$, $A=a+b$, $P_0=E(W+V)^4$, $T=E(W+V)^3$. Then $P=12U/r$ is the empirical two-side average of $(w_i+w_{g+j}-Ds)^4$. Its affine part in all moment deviations is
$$
 P_{\rm lin}=P_0+\Delta_A E_V(w+V)^4+\Delta_B E_W(W+w)^4-4DTs, \tag{3}
$$
with $\Delta$ denoting empirical average minus its $Q$ expectation. The fourth moments enter only here.

Expanding all monomials, including the mean subtraction, gives
$$
\begin{aligned}
 P-P_{\rm lin}={}&2\lambda s(z+t)-2d(z-t)+6uv-6DsA(u+v)+6Dsd(p-q)\\
 &-6D(1-D)s^2(J+K)+6Ds(M-N)(u-v)+12D^2s^2MN\\
 &-4D^3s^3(A+s)+D^4s^4.                                             \tag{4}
\end{aligned}
$$
The checker's `squares()` starts at the trinomial, including the fourth moments, and checks (3)–(4) by rational coefficient comparison.

For the original inequality (3) in the [proposal](../sums/README.md), subtract the first two mixed terms in (4) from its first two squares. The answer is the same squares with $z,t$ negated. Use $|s(u+v)|\le x_1^2+y_1^2+u^2+v^2$ and $|sd|\le x_1^2+y_1^2$. The final line of (4) is at most $4D^3s^2A^2/(4-D)$ by completion. With $2MN\le J+K$, the remaining mean penalty and mixed difference term are bounded by $3D(u-v)^2/\lambda$ using $(M-N)^2\le2(J+K)$, trivial at zero. Since $D<1/3$, this is absorbed by the negative term in $6uv=3(u^2+v^2)-3(u-v)^2$. Thus the original inequality holds globally.

### A stronger structural result

Write $B_*=(z-t)/2-3D(p-q)s/2$. For every array,
$$
\boxed{P-P_{\rm lin}\le
 \frac{\lambda}{2}[2s+(z+t)/2]^2+\frac12[2d-B_*]^2+
 \frac32[u+v-2DAs]^2.}                                             \tag{5}
$$
This is a new choice of bound. It reduces the number of terms even when $a+b$ and $p-q$ are nonzero. Its slack **equals**
$$
\begin{aligned}
 &\tfrac\lambda2[2s-(z+t)/2]^2+\tfrac12[2d+B_*]^2
 +\tfrac{3\lambda}2(u-v)^2+3D[s(M-N)-(u-v)]^2\\
 &+6D(1-D)s^2(J-M^2+K-N^2)+3D\lambda s^2(M+N)^2\\
 &+D^2s^2[6A^2+4DAs+D(4-D)s^2].
\end{aligned}                                                       \tag{6}
$$
The last bracket is $6(A+Ds/3)^2+D(4-5D/3)s^2$. All other signs follow from empirical variances and $0<D<1/2$. To derive (6), separate $(1-D)(J+K)-2DMN$ into $(1-D)$ times the sum of variances plus $[\lambda(M+N)^2+(M-N)^2]/2$. The latter difference square combines exactly with $6Ds(M-N)(u-v)$. This retains enough of the negative curvature to replace two second-moment squares by one. The checker verifies the full identity.

**Necessity for this class.** At balance take $a=b=e_3=f_3=0$, $p=q=1$. At $g=4096$ realize these empirical moments with a quarter of each family at each of $\pm\sqrt2$ and the other half zero. The first three moment map has rank three per side since varying one observation at each of the three distinct values gives a scaled Vandermonde matrix. The six deviations therefore have a local smooth section. On the three-dimensional subspace $z+t=L_0s$, $z-t=-L_0d$, $u=v$, the quadratic part of (4) is
$$
 [2\lambda L_0-12D(1-D)]s^2+2L_0d^2+6u^2,
$$
positive definite for large $L_0$. An upper bound by fewer than three squares of differentiable functions vanishing at this point would have a nonzero common derivative kernel on this subspace. Along the lifted line the bound would be $o(h^2)$ against a positive multiple of $h^2$. This proves necessity even for smooth nonadditive functions under the contact condition. It gives no lower bound for arbitrary rejection algorithms or for bounds with slack at the contact point.

## 3. Simulation law, mass and work in the original proposal

Write $rP_{\rm lin}/12=c_0+\sum_i A_i$, $A_i\ge0$. Such a choice follows from minimizing $y^4-4DTy$ with minimum $-3|DT|^{4/3}$, then averaging over the partner. Take the zero branch separately if evaluating the power via exp and log. Set
$$
 G=e^{c_0}\prod_i G_i,\quad G_i=1+A_i+A_i^2/2,\qquad
 R_* = \frac r{12}\,\mathcal S+\sum_i A_i^3/6=\sum_l R_l,
$$
where $\mathcal S$ is the original quartic bound or (5), counting one term per square. Differentiating gives $A-A^3/6\le\log(1+A+A^2/2)\le A$ on $A\ge0$. Therefore $b=F-\log G\le R_*$. Use $Z_B=E_Q B$ and $E_B$ for expectation under $B\,dQ/Z_B$ for either product $B=G,H$.

For $b>0$, $1-e^{-b}\le b$ and $1-(1+b)e^{-b}=\int_0^b ve^{-v}dv\le b^2/2$. For $b\le0$, $G$ suffices. With $\beta_l=(E_H R_l^2)^{1/2}$ and $\beta=\sum\beta_l$, the two envelopes and their masses are
$$
\begin{array}{ll}
 M_1=G+HR_*, & Z_1=Z_G+Z_HE_H R_*,\\
 M_2=G(1+R_*)+\tfrac12 H\beta\sum_l R_l^2/\beta_l,
 & Z_2=Z_G(1+E_G R_*)+Z_H\beta^2/2 .
\end{array}
$$
Discard identically zero terms. The cross terms are paid for by
$$
 (\sum b_l)(\sum R_l^2/b_l)-R_*^2
 =\sum_{i<j} b_i b_j(R_i/b_i-R_j/b_j)^2\ge0                         \tag{7}
$$
for any positive weights. Integrating gives the stated masses, with the displayed $\beta_l$ minimizing this part by Cauchy. Simply deleting cross terms fails the elementary test $R_1=R_2=1$.

Choose a summand by its *integrated* mass. For a product law $\mathcal B$ tilted by $S^j$, $S=\sum q_i(X_i)$, $j=2,4$, write $M_j'=E_{\mathcal B} S^j$. Given prefix sum $b'$, the next density against $\mathcal B_i$ is proportional to $P_i(x)=E[(b'+q_i(x)+T_{>i})^j]$. The suffix moments are updated by the triangular binomial convolution
$m'_k=\sum_{h=0}^k\binom kh m_{k-h} E q_i^h$.
Each denominator is the preceding conditional power moment. Multiplication telescopes to $S^j/M_j'$ and zero denominators are null prefixes. A univariate power changes only one marginal. This procedure uses a single generated prefix sum and at most four nonconstant suffix moments per active label.

Conditional on the proposed vector, accept with $e^F/M_k$ using the **whole** chosen envelope, $k=1$ or $2$. The success subdensity is $e^F/Z_k$ against $Q$. Independent restarts and the final $B$ transformation give iid posterior vectors. A failed scalar trial leaves the prefix intact. A failed outer trial discards the whole vector. For any nonnegative cost with finite mean per attempt the cost per return is its mean per attempt divided by $Z/Z_k$, by renewal, including any association between cost and success.

**Scalar details.** In general each standardized branch is a nonnegative polynomial of degree at most 32 against a standard normal or rate-one exponential. Select the branch by its exact tilted integral and retry *within* it with absolute polynomial coefficients. The ratio of the absolute coefficient integral to the actual integral is bounded by equivalence of norms on a fixed-dimensional polynomial space. The power $|z|^k$ on a normal uses a chi radius from $k+1$ normals and a fair sign. The power $v^k$ on an exponential uses $k+1$ exponentials. The tail branch is on $v\ge0$. For a polynomial with nonnegative even coefficients in $x$, the folded Gaussian polynomial $[P(\eta+z)+P(\eta-z)]/2$ has nonnegative even coefficients in $z$. Draw its radius, then choose the sign by the respective values of $P$. The transformed tail polynomial also has nonnegative coefficients. These cases need one trial.

For the original symmetric arrays, take $q_i^\#=2|x|+|x|^3/2$ or $x^2+p$, with $p=1+\overline{\eta^2}$, $d$ active coordinates and $\gamma=g^{-1/2}$. Put $l=(1+\gamma)^{j-1}$, $h=(1+1/\gamma)^{j-1}$. Convexity yields
$$
 P_i(x)\le l E[(b'+T_{>i})^j]+h(q_i^\#(x))^j.
$$
Here redraw from this entire majorant after each rejection. The prefix density against $\mathcal B_{<i}$ is $\int P_i\,d\mathcal B_i/M_j'$. It cancels the local denominator in the mean trials. Applying the same convexity to $S-q_i$ leaves at most
$$
 e_j=(l^2-1)d M_j'+(1+l)h\sum_{i\,\mathrm{active}}E_{\mathcal B}(q_i^\#)^j
$$
excess trials times $M_j'$. If the base costs at most $n+C$ primitives on average, with at most nine per coordinate, the analogous bound is
$M_j'(n+C)+9 e_j+(8+3j)h\sum E(q_i^\#)^j$.
The second component has degree at most $8+3j$ and its nominal base cost is at least one. The univariate exceptions add at most 20 or 32 draws. This justifies the retry and primitive calculations, including the distinction between the two retry rules.

**Rates.** Under the original bounded averaged moments and $\max|\eta_i|=O(\sqrt{\log g})$, take $L=g^{1/4}$. The one-coordinate polynomial perturbations have coefficients $O(g^{-1})$ or smaller and the extra tail moments summed across coordinates are exponentially small in $\sqrt g$. Thus the product masses obey $Z_H=O(1)$ and $\log Z_G=rP_0/12+O(1/g)$ since $\sum E_Q A_i^k=O(g^{1-k})$. Each fixed empirical moment shifts in expectation by $O(1/g)$ under either product. Its centered $L^j$ norm is $O_j(g^{-1/2})$ by expanding even moments, since each surviving index occurs at least twice and each required sum of absolute moments is $O(g)$. Hence the squared labels cost $O(g^{-1})$ in mass, the univariate terms $O(g^{-2})$, and $\beta=O(g^{-1})$. Equations (2) and (4) give $Z\ge\exp(E_Q U-E_Q C_6/45)=\exp(rP_0/12+O(1/g))$. Both rejection rates are $O(1/g)$.

For an even power $k$, convexity in (1) gives
$$
 C_k\le\frac{2^{k-1}(1+D)^k g}{(g+4)^{k/2}}\sum_i |x_i|^k.              \tag{8}
$$
Indeed the absolute coefficient sum before scaling is at most $2(1+D)$ per cell and at most $g(1+D)$ per coordinate over all cells. Compute the global degree-eight and degree-ten brackets in linear work by empirical powers. Since the density of a log uniform is at most one, the chance of needing the dense test is at most the expected width $d_{10} E_G C_{10}=O(g^{-3})$ on the main component. The original proof charges every other label a dense test. With the same uniform throughout, this gives $O(g^{-1})$ dense tests per return and linear expected total work from margins, including fixed-degree setup. Reading the raw data costs $O(g^2)$ once.

## 4. Independent finite reproduction and stronger original certificates

At $g=4096$, the original margins are $2048$ plus the indicated displacements on each side, repeated equally. Their common deviation mean is zero, so $\eta_i=2s_i/\sqrt{g+4}$ for displacement $s_i$. For feasibility, each requested degree is in $[g/4,3g/4]$ with total $g^2/2$ per family. For any $k$ rows the total is at most $\min(3gk/4,g^2/4+gk/4)$. On $g/4\le k\le3g/4$, the sum of column capacities $\sum_j\min(k,c_j)$ is at least $g(g/4+k)/2$ by the chord bound for a concave function. Outside, it is $gk$ or $g^2/2$. This proves all cut inequalities for an integral flow through unit-capacity cells.

Use $L=7$, $A_i=r(x_i^4+6p x_i^2)/(12g)$ and $c_0=-rp^2/2$ with the original squared sums. Here is a stronger certificate **without changing the original proposal**. Since $\log G\le rP_{\rm lin}/12$,
$$
 Z\ge Z_G\exp E_G[F-\log G]\ge
 Z_G\exp E_G[U-C_6/45-c_0-\sum_i A_i].                                \tag{9}
$$

| Displacements | Original $M_2$ floor, reproduced | Stronger floor (9) | Scalar trials below | Primitives below | Dense checks below |
|---|---:|---:|---:|---:|---:|
| Zero | .99818572 | .99871046 | 8,203 | 8,212 | .00039753 |
| $\pm1,\ldots,\pm32$ | .99594955 | .99748728 | 8,214 | 8,230 | .00065586 |
| $\pm2,\pm4,\ldots,\pm64$ | .98063921 | .98977403 | 8,281 | 8,373 | .00242533 |

The last three columns use (9). The [output](checks.txt) includes original costs and the first proposal. I used raw-moment convolutions of independent positive/negative shift pairs in place of cumulants. For the cell moments let $P_i(t)=\sum_{k=0}^6 E X_i^k t^k/k!$ under the relevant base, doing formal arithmetic modulo $t^7$. On one side the series for a uniform selected coordinate minus $D$ times the side mean is
$$
 \prod_i P_i(-Dt/g)\cdot \frac1g\sum_i\frac{P_i((1-D/g)t)}{P_i(-Dt/g)}.
$$
This takes out the selected coordinate before including it with its correct coefficient. Multiply the sides to get the cell moments. For the additional tail, integration by parts gives unsigned moments $m_j=(h_0L^j+jm_{j-1})/\text{rate}$ from its initial height $h_0$. Signed odd moments change sign on the negative tail. The checker performs all arithmetic independently of the original modules. The original implementation uses $4$ times the per-sign, per-side count for bilateral quantities. Its factor $6$ on the first-order second-moment charge counts two equal labels of coefficient $3$. Odd cumulants cancel separately on each side by reflection, including the opposite sign in the second mixed sum. These shortcuts are valid only on the indicated inputs.

## 5. A finite event with high probability

From here on $g=4096$. Define $t_i=(2R_i-g)/\sqrt{g+4}$ on rows with totals $R_i$ and analogously on columns. Write $m$ for the common family average. Require **on each side**
$$
\begin{gathered}
 |m|\le .06,\qquad \max |t_i|\le5.75,\qquad .91\le\overline{t^2}\le1.16,\\
 |\overline{t^3}|\le .26,\quad \overline{t^4}\le4.25,\quad
 \overline{t^6}\le29,\qquad \overline{t^8}\le360.                    \tag{10}
\end{gathered}
$$
This condition is observable in linear time. It does not impose equality of row and column distributions, reflection symmetry, or a zero grand mean.

For the data probability assertion, fix the true row and column effects to $\pm\operatorname{atanh}(d_0)$, half of each sign on each side, with arbitrary permutations. Use $d_0=0$ or $1/128$. Trials are conditionally independent. Their signed means $E(2Y-1)$ are $\pm d_0$ for equal signs and zero otherwise. The positive-side statistic $T_+$ is a sum of $g/2$ fair signs and $g/2$ signs with mean $d_0$, divided by $\sqrt{g+4}$. Negative-side statistics have the reflected law.

The centered log mgf of one sign is at most $u^2/2$ by integrating its tilted variance bound of one. Therefore the loss for the mean constraint is at most $2e^{-.06^2(g+4)/2}$ and for the maximum at most $2n\exp[-(5.75-ET_+)^2(g+4)/(2g)]$. For each $j=2,3,4,6,8$, pair the positive and negative indices **within** a family. Each pair contributes an independent copy of $T_+^j+(-T'_+)^j$ with independent $T'_+$. Center the sum of $g/2$ pairs, divide by $g$, and take its indicated even moment. Use orders $14,10,6,4,4$, respectively. Divide by the corresponding power of the nearest forbidden distance from the mean and multiply by two for the families. Markov's inequality and a union bound suffice. The raw sign moments are one in even degrees and the signed mean in odd degrees. The resulting event probabilities exceed .99296937 and .97926122. No independence between sides and no sampling from the prior on true effects are assumed.

## 6. Revised sampler on (10)

The following changes define a different proposal. Its constants apply only to the construction in §§6–8.

### 6.1 Spend part of the sixth-order error

For any $v\ge0$, $y^6/(1+y^2/2)\ge 2v y^4-v^2(y^2+y^4/2)$ by a square. By (1), $C_2\le[2g/(2g+4)]\sum x_i^2$, using the largest eigenvalue of $R^\top R$. **Correction after review.** The original draft used the within-family eigenvalue $g/(g+4)$. A vector constant across both families violates that bound. The common-shift eigenvalue is larger. The revised coefficient below and all numerical comparisons use it. With $v=10/(g+4)$, set
$$
 \epsilon=12(2v-v^2/2)/45,\qquad \tau=2v^2g/[45(2g+4)],\qquad
 F\le(1-\epsilon)U+\tau\sum_i x_i^2.                                 \tag{11}
$$
The inequality follows from (2) and holds in the far tails as well.

Write $a_0=r/(12g)$, $k=\rho^2-D\rho$. Equation (1) gives $\eta_i=t_i-Dm$, $w_i=x_i-D\rho m$, $E_Qw_i=t_i-(1-\rho^2)m$, $a=b=\rho^2m$. In (3), when the free variable is $x_i$, the opposite Gaussian partner has shifted means $t_j-(1-k)m$. Let $p_i',f_i'$ be the opposite-side averaged second and third moments at that shift. Put
$$
 A_i=(1-\epsilon)a_0[x_i^4+4km x_i^3+6p_i' x_i^2+4(f_i'-DT)x_i+4]+\tau x_i^2,
$$
$$
 L_{\rm lin}=(1-\epsilon)rP_{\rm lin}/12+\tau\sum x_i^2=c_0+\sum A_i.
$$
The equality defines $c_0$ by taking $Q$ expectations. Use $G_i=1+A_i+A_i^2/2$ and $G=e^{c_0}\prod G_i$. Define
$$
 A^+(x)=a_0(1.05x^4+15x^2+8),\quad
 G^+=1+A^++(A^+)^2/2,\quad I(x)=(A^+)^3/6.
$$
Indeed $0\le A_i\le A^+$. To see this let $m_*=.06$, $p_*=2.16$, $a_*=\rho^2 m_*$ and
$$
 f(c)=.26+3m_*\max(c-.91(1-c),1.16(1-c)-c)+(1-c)^2(2+c)m_*^3.
$$
Expansion of the third moment with means $t_i-(1-c)m$ gives this absolute bound. Thus $f_*=f(\rho^2)$ bounds $|e_3|,|f_3|$, and $\ell_*=f(k)+D(2f_*+6a_*p_*)<.63$ bounds $|f_i'-DT|$. Use $1\le p_i'\le p_*$, $4|km x^3|\le.05x^4+80(km)^2x^2$, $4\ell_*|x|\le x^2+4\ell_*^2$ and $\tau/a_0<.01$. For coefficientwise bounds only, set
$$
 A^\#=a_0[x^4+4km_*x^3+(6p_*+.01)x^2+4\ell_*x+4],\qquad
 G^\#=1+A^\#+(A^\#)^2/2 .
$$
Here $G^+$ is a pointwise upper bound and $G^\#$ bounds absolute coefficients of $G_i$.

Use the three squares (5) with their coefficients times $r/12$, **without** the favorable $1-\epsilon$ factor. Write them as $R_l=c_lS_l^2$ with $S_l$ unaveraged, and take $R_i=I(x_i)$ for the remaining labels. Then $F-\log G\le R_*=\sum R_l$ by (11). The new $H$ uses $L=10.5$ and the tighter $\zeta$ in §1.

### 6.2 Split the fourth-power charge

For $0\le b\le5$, $(e^b-1-b)/b^2$ is increasing by the series and $(e^5-6)/25<6$. For $b>5$, $1\le b^2/25$. It follows that
$$
 e^F\le G(1+R_*)+6G R_*^2+H R_*^2/25.                              \tag{12}
$$
For each of the two fourth-power bases use (7) separately, with the positive weights specified below. In every $G$ term involving just one $I(x_i)$ or its square, replace that coordinate's $G_i$ by $G^+$, leaving $e^{c_0}$ intact. This only enlarges the envelope and lets the exceptional coordinate be generated in one trial. All other $G$ factors remain as before. Use the actual integrated masses for label selection and the actual resulting envelope in the final test.

Define $\mathcal B$ to be the normalized product for $B=G$ or $H$. For a univariate label let $D_i=G^+/G_i$ for $G$ and $D_i=1$ for $H$. The weights in (7) are
$$
 b_i=(E_{\mathcal B}D_i I(x_i)^2)^{1/2},\qquad
 b_l=c_l\sqrt{U_{B,4,l}}
$$
for univariate and squared labels respectively. Here $U_{B,j,l}$ bounds $E_{\mathcal B} S_l^j$ as constructed in §7. Thus each fourth-power mass, divided by its product mass and external multiplier, is at most $(\sum b_l)^2$. The alternatives in the checker are the same construction with $(6,1/25)$ or with $(0,1/2)$ in (12). The latter uses the original exponential remainder inequality. All generation laws in §3 still apply. In particular there is no need to evaluate the square of a multivariate polynomial as a sampling density.

## 7. Numerical inequalities for the asymmetric event

This section specifies the deterministic bounding rules in `general()`. Each family is bounded separately by the same constants. An overline here averages over its $g$ indices. All bounds entering the numerical calculation are evaluated as expressions, without decimal rounding of intermediate results.

### 7.1 A common moment calculation

Let $u_j$ upper-bound $\overline{|t|^j}$ by (10), with $u_0=1$, geometric interpolation for odd orders below eight, and $360(5.75)^{j-8}$ above eight. Denote by $Y_j$ the binomial shift of these bounds by .03 and by $N_j$ their convolution with standard Gaussian moments. Thus $Y_j$ bounds the mean of $(|t_i|+.03)^j$, and $N_j$ is computed as if adding a standard normal. Both $|\eta_i|$ and $|E_Qw_i|$ are at most $|t_i|+.03$ and $|x_i-w_i|<.02$. For any polynomial $P$ use $N[P]=\sum P_jN_j$. On the Gaussian parts, integrals of nonnegative even-coefficient polynomials are bounded by $N[P G^+]$ or $N[P(1+\alpha x^4+b_8x^8)]$. For products in $x,w$ with nonnegative coefficients use the common substitution $x=w=|t_i|+.03+Z_0$ before averaging over a standard normal $Z_0$, by expansion.

For $H$, add two tail estimates corresponding to $(h,\pi_h)=(4,1),(5.75,360/4^8)$. The second bounds the fraction with $|t_i|>4$. Set
$$
 r_h=L-h-.02,\quad m_h=2e^\omega\phi(r_h)/r_h,\quad V_h=L+E/r_h,
 \qquad \mathcal T_j=\sum_h\pi_h m_h E V_h^j
$$
with $E$ rate-one exponential. Both signs together have mass at most $m_h$ and absolute moments bounded by the stated exponential moments on that group. Use $V_h+.02$ for $|w|$. All product coordinate normalizers are at least one.

**Centered bounds.** For a nonnegative-coefficient polynomial $q$ dominating the absolute coefficients of a summand apart from its constant, put
$$
 \mathcal C_j(q,P)=
 \overline{E_{Z_0}[(q(y+Z_0)-E q(y+Z_0))^j P(y+Z_0)]},
 \qquad y=|t_i|+.03,
$$
evaluated with $Y_k$ in place of the averaged powers of $y$. This is a valid coefficientwise majorant even though the centered expression has negative terms. Expand in powers of the Gaussian. In a product of centered factors $Z_0^a-E Z_0^a$ and an uncentered Gaussian power, inclusion-exclusion leaves precisely the Gaussian pairings for which each centered group has a pair leading out of that group. All counts are nonnegative, by the Gaussian even moment formula. Thus one may first take absolute values of external coefficients and means, and *then* compute the centered expression. This argument also bounds the variance of $A_i$ via $\mathcal C_2(A^\#,1)$.

For $B=G$ use $\mathcal C_1(q,G^\#-1)$ for the mean shift and $\mathcal C_j(q,G^+)$ for $j=2,4,6$. Even powers of the actual centered summand are nonnegative, so the pointwise replacement by $G^+$ comes before the pairing step. For $H$ use the analogous polynomial part, removing its constant for $j=1$. Add for each tail group
$$
 \pi_h m_h E[(q(V_h+.02)+E q(h+.03+Z_0))^j].
$$
Call the results $d(q),v(q),k_4(q)$ for orders one, two, four. They bound the average absolute shift of the means from $Q$, the average variance under the tilted product and the average fourth moment centered at the original $Q$ means. The statement about the shift uses the centered numerator and the lower bound one on the coordinate normalizers.

All three sums in (5) use $n$ coordinates. Center each summand by its *family* expected empirical mean, with the appropriate sign. For the first two use the common absolute-coefficient bound $q_o(w)=q_1w+w^3/2$, $q_1=2+3D(1.16-.91)/2$ since $|p-q|\le1.16-.91$. For the third use $q_e(w)=w^2+4Da_*w$. The summed coefficients for these two groups are $\rho r/(12g^2)$ and $3r/(24g^2)$. The labels themselves stay separate. Their original $Q$ means sum to zero. Independence, centering at the actual tilted means, and Minkowski now give
$$
 U_{B,2,l}=(nd)^2+nv,\qquad U_{B,4,l}=[nd+(3(nv)^2+16nk_4)^{1/4}]^4, \tag{13}
$$
where $d,v,k_4$ refer to the relevant polynomial and product. Recentring in fourth norm costs at most a factor two.

For univariate fourth-power weights one needs $\sum_i\sqrt{E_{\mathcal B}D_i I_i^2}$. Apply the norm triangle **before averaging across coordinates**. For a monomial $x^j$ in $I$, put
$$
 L_j=\sum_{s=0}^j\binom js Y_{j-s}\sqrt{E Z_0^{2s}} .
$$
Its average norm is at most $L_j+\sum_{k>0}\sqrt{P_k}L_{j+k/2}$ for polynomial part $P=G^+$ or $1+\alpha x^4+b_8x^8$. For $H$ add $\sum_h\pi_h\sqrt{m_h E V_h^{2j}}$. Multiply by the monomial coefficient, sum, and multiply by $n$. The univariate charge in $G(1+R_*)$ is at most $nN[IG^+]$. Together (13) and these bounds give the three mass factors
$$
 m_{G2}<1.001839355,\qquad b_G<.004901471,\qquad b_H<.007445681,
$$
where $m_{G2}$ includes the main product and $b_B$ bounds the sum of weights for (7).

### 7.2 Product masses

Let $p_-=1+.91-(1-\rho^4)m_*^2$ and $P_*=rP_0/12$. The following lower and upper fourth-moment bounds apply on both sides,
$$
 w_-=3+6(p_--1)+(p_--1)^2,\quad
 w_+=4.25+4(.03)(.26)+6(.03)^2(1.16)+(.03)^4+6(1.16)+3.
$$
For the lower bound use Jensen on the squared Gaussian means. For the upper bound expand their shifted fourth moment, using $-4(1-\rho^2)^3m^4\le0$. Thus $P_-\le P_*\le P_+$, where
$$
 P_- = r(2w_-+6p_-^2-8a_*f_*)/12,\qquad
 P_+ = r(2w_++6p_*^2+8a_*f_*)/12 .
$$
For $h_0=D\rho m_*$, the difference between averaged $Q$ fourth moments of $x$ and $w$ is at most $e_4=4h_0 f_*+6h_0^2p_*+4h_0^3a_*+h_0^4$. The polynomial logarithm inequalities give
$$
 \log Z_G\ge (1-\epsilon)P_* -n N[I],\qquad
 \log Z_H\le \alpha\sum E_Q x_i^4+n(b_8N_8+\mathcal T_0).
$$
Keep the shared fourth moments when subtracting. With $t_{2A},t_{2B}$ the empirical second moments of the scores, we have
$pq\ge p_-^2+p_-(t_{2A}+t_{2B}-2\cdot .91)$.
The upper bound $w_+$ can be reduced by $6(1.16-t_{2A})$ on side A and analogously on B. As $6(\alpha g-r/12)>rp_-/2$, the resulting affine bound is maximized at both second moments equal to 1.16. Consequently
$$
\begin{aligned}
 \log(Z_H/Z_G)\le{}&
 2(\alpha g-r/12)w_++2\alpha g e_4
 -r[p_-^2+2p_-(1.16-.91)]/2+8ra_*f_*/12\\
 &+n(b_8N_8+\mathcal T_0+N[I])+\epsilon P_+ <5.837628 .
\end{aligned}
$$

### 7.3 Lower bound for the actual mass

Use $d_j,v_j$ from §7.1 under $G$ for $w^j$. A tangent inequality avoids high mixed powers in the quartic lower bound. Let $\widehat C$ be the empirical two-side average of $(w_i+w_{g+j})^3$. By convexity,
$$
 P-P_{\rm lin}\ge4(zy_1+t x_1)+6uv-4Ds(\widehat C-T).
$$
Independence gives $|E_G\widehat C-T|\le D_T=2d_3+6[p_*d_1+d_2(a_*+d_1)]$. To bound $\operatorname{Cov}_G(s,\widehat C)$ expand $\widehat C$ into the two third moments and $3JN+3KM$. On each side the covariance of two empirical means is their summed coordinate covariance divided by $g^2$. The total absolute bound is $2C/g$, with $C=\sqrt{v_1v_3}+3\sqrt{v_1v_2}(a_*+d_1)+3v_1(p_*+d_2)$. It follows that
$$
 E_G(U-rP_{\rm lin}/12)\ge-L_U,
 \quad L_U=r[8d_1d_3+6d_2^2+4D(2d_1D_T+2C/g)]/12<.000830 .
$$

Write $W_4=w_++N[x^4(G^+-1)]$, $W_6=N[x^6G^+]$ and $W_5=\sqrt{W_4W_6}$. The sixth moment before subtracting $Ds$ is bounded by
$$
 M_6=2W_6+12W_5(a_*+d_1)+30W_4(p_*+d_2)+20(f_*+d_3)^2 .
$$
Set $K=64\mathcal C_6(w,G^+)$ for an averaged sixth moment after recentering. In the sixth power of the centered sum the multiplicities are $6,4+2,3+3,2+2+2$. The middle two patterns cost at most $25n^2K$ by Hölder (coefficients 15 and 10), the last at most $15(nv_1)^3$. Thus
$$
 L_s=2d_1+(nK+25n^2K+15(nv_1)^3)^{1/6}/g,\qquad
 E_G C_6/45\le L_6=\frac r{45(g+4)}(M_6^{1/6}+D L_s)^6<.007152 .
$$
Here $L_s$ bounds $\|s\|_6$ and the last use of Minkowski includes the uniform row and column selections.

Because $A_i\mapsto G_i$ is increasing, $E_G L_{\rm lin}\ge E_Q L_{\rm lin}$. Put $X_2=p_*+N[x^2(G^+-1)]$. We get
$$
 E_G U\ge U_-=P_- - L_U-\tau nX_2/(1-\epsilon).
$$
Combining $\log G\le L_{\rm lin}$ with the lower bracket (2) as in (9) yields
$$
 \frac Z{Z_G}\ge\exp[-(1-\epsilon)L_U-L_6+\epsilon U_- -\tau nX_2]>.99404334.
$$
Let $Z_{\rm prop}$ be the integral of the expanded (12), including the replacements on single-coordinate terms. The final bound is
$$
 \frac{Z_{\rm prop}}{Z_G}\le m_{G2}+6b_G^2+\frac{Z_H}{25Z_G} b_H^2
 \le R_+<1.00274404.
$$
This proves the claimed acceptance. The total probability of any non-main label is at most $1-1/R_+$.

### 7.4 Scalar trials, primitive use and dense tests

Use the generator in §3 with one extra rule. On a Gaussian $G$ coordinate propose with $G^+$ and accept with probability $G_i/G^+$. On a sum label majorize the **whole** scalar conditional polynomial times its base factor, replacing $G_i$ by $G^+$ on the proposal side. Use $\gamma=1/50$, $l=(1+\gamma)^{j-1}$, $h=(1+1/\gamma)^{j-1}$. In the second term of the scalar majorant use the even polynomial $Q_j(x)$ constructed as follows. In $q_o$ or $q_e$ put $w=|x|+.02$ and add $q_1 a_*+f_*/2$ or $p_*+4Da_*^2$ respectively to cover the family centering. Raise to $j$ and replace every odd power $|x|^k$ by $(x^{k-1}+x^{k+1})/2$. This gives $Q_j\ge|q_i|^j$ with nonnegative even coefficients, degree at most $3j$. Draw all branches afresh on each scalar failure. Exceptional univariate labels use the one-trial rule with the modified factor on that coordinate.

Here are full details of the accounting. For a polynomial $P$ with nonnegative even coefficients let $J_G(P)=N[P G^+]$ and $J_H(P)=N[P(1+\alpha x^4+b_8x^8)]+\sum P_i\mathcal T_i$. Take $e$ and $e_*$ bounding the average and maximum **excess over one** in base costs. Write $G^+-1=\sum g_i x^i$ and $H_{\rm poly}-1=\sum h_i x^i$. Define $W=E(G^+(5.77+Z_0)-1)$. The following choices use that all exact coordinate normalizers are at least one.

| Base and count | $e$ | $e_*$ |
|---|---:|---:|
| $G$, trials | $N[G^+-1]$ | $W$ |
| $G$, primitives | $\sum(i+1)g_iN_i$ | $9W$ |
| $H$, trials | $0$ | $0$ |
| $H$, primitives | $\sum i h_i N_i$ | $8$ |

Charge one trial or one primitive per coordinate to the entire proposal mass. For a sum label use $U=U_{B,j,l}$ from (13) and $d'=0$ for trials or $8+3j$ for primitives. The remaining cost times the moment of this label is bounded by
$$
 (l^2-1)nU+l^2 n e U+
 h[l(1+e_*)+1+d']\, n J_B(Q_j).                                     \tag{14}
$$
Indeed, the first part of the scalar envelope costs at most $l(1+e_i)E(S-q_i)^j$ by the prefix cancellation. Bound the last expectation by $l E S^j+h E q_i^j$. The second part costs at most $h(1+d')$ times the tilted integral of $Q_j$, with $G^+$ used in the numerator for the Gaussian base. Subtract the nominal $n E S^j$ before applying (13). This proves (14) with all coefficients nonnegative. For the main and univariate labels the base excess is at most $ne$ times their masses, with at most $8+6j$ additional primitives on the affected coordinate for a univariate label.

**Dense decisions on every label.** Compute the linear-work brackets through degrees 12 and 14, reusing one uniform. Their width is at most $(d_{10}/4)C_{14}$. To apply (8), write $T=\sum |X_i|^{14}$, $m_{14}=nJ_B(x^{14})$. For an active sum label,
$$
 E_{\mathcal B}[S^j T]
 \le 2^{2j-2}U m_{14}+(2^{2j-2}+2^{j-1})nJ_B(Q_j x^{14}).              \tag{15}
$$
Split $S=(S-q_i)+q_i$, use $(s+t)^j\le2^{j-1}(|s|^j+|t|^j)$, separate $X_i$ from $S-q_i$, and bound the latter moment by splitting again. The product of expectations of $Q_j$ and $|X_i|^{14}$ is at most their joint expectation by monotonicity in $|X_i|$.

For a univariate label add at most
$$
 \max\{(5.77+\sqrt{45})^{14},\ (L+38/(L-5.77))^{14}\}
$$
to $m_{14}$. A chi radius with at most 33 degrees of freedom has fourteenth norm at most $\sqrt{33+12}$ by the product of alternate integers. A tail power of degree at most 24 has a gamma shape at most 25 and fourteenth norm at most $25+13$ before scaling. These statements also hold for the respective mixtures.

For the $G$ second powers multiply (14) and (15) by $c_l$. For each fourth-power base multiply by $c_l/\sqrt{U_{B,4,l}}$ and then by its summed weight bound $b_B$. Add main and exceptional terms with their own masses and the same outer multipliers as in (12), using $Z_H/Z_G$ on the $H$ part. For dense work also multiply by the coefficient from (8) times $d_{10}/4$. For trial and primitive counts add $nR_+$ to the excess. Finally divide by the lower bound for $Z/Z_G$. The [intervals](checks.txt) give 8275.427, 8306.822 and .00000854 as strict upper bounds. Uniform variates, degree-bounded polynomial arithmetic, setup and transforms are separate. At most three uniforms per scalar trial suffice for a joint branch/power choice, sign and rejection test in addition to the stated normal or exponential primitives. Label selection and the final decision need two more per outer attempt. All setup, including suffix moment lists for all sum labels if saved, takes linear work and memory from the margins.

## 8. Independent-block comparison on the same event

This is an extension of the [packet coupling](../sums/blocks.md) to unequal empirical laws. It uses no conclusion about symmetric arrays. For a partition with maximum block size $b\in\{1,16,32,64\}$ (a smaller maximum is allowed), an accepted proposal with probability $a_P$ must dominate $a_P e^F dQ/Z$. If $W\ll Q$ has all block marginals equal to those of $Q$, taking logarithms and averaging gives
$$
 a_P\le Z\exp(-E_W F).                                                \tag{16}
$$
Indeed the absolutely continuous block densities relative to their $Q$ marginals each integrate to at most one, so their expected logs are nonpositive. The singular part is on a union of null cylinders. For positive acceptance the sum of logs is bounded below by $\log(a_P/Z)$ as $F\ge0$, and each positive part is integrable. Zero acceptance is immediate.

Sort the $t_i$ separately on each side and split into consecutive packets of $b$. Assign signs $\sigma_i=-1$ to the lower half and $+1$ to the upper. No packet straddles the boundary. Give coordinates colors $1,\ldots,b$ distinct within blocks and packets. To see existence, use a bipartite graph on blocks and packets with one edge per coordinate. Pad with vertices and edges to a regular bipartite multigraph of degree $b$, and repeatedly remove perfect matchings, which exist by the neighbor count in a regular bipartite graph.

For independent standard normals $Z_c$ per color set $x_i=\eta_i+\sigma_i Z_{c(i)}$. Each block has its correct Gaussian product marginal. First replace the noise by $\sqrt{1-\epsilon^2}\sigma_i Z_{c(i)}+\epsilon G_i$ for iid additional normals, apply (16) with the lower polynomial in (2), and then take $\epsilon\downarrow0$ by moment continuity. In the limit each color has balanced signs per side, so the common mean correction is deterministic. Put $h_i=t_i-(1-\rho^2)m$. A cell numerator has mean $h_i+h_{g+j}$ and variance two except on a color match, where it is $2+2\sigma_i\sigma_{g+j}$. Matches have fraction $1/b$ and their conditional marginal indices are uniform.

For each color write $D_{A,c}$ for the average of $\sigma_i h_i$ among its row indices, and similarly for B. Expanding the conditional fourth moment, the gain in $E_W U$ over $P_*$ equals
$$
 \frac r b\left[1+2\,\overline{D_{A,c}D_{B,c}}\right].               \tag{17}
$$
The terms linear in sign products with only one coordinate squared vanish by sign balance. Each side's color mean is the empirical mean absolute deviation of $t$ from a median $z$, including ties. It exceeds .38. In fact interpolation gives $E|t-z|\ge(E(t-z)^2)^{3/2}/(E(t-z)^4)^{1/2}$ under the empirical law. For $h=|z|$ the polynomial
$$
 (.91-.12h+h^2)^3-.38^2(4.25+1.04h+6.96h^2+.24h^3+h^4)
$$
is positive. The checker absorbs each negative odd coefficient using $h^j\le(u h^{j-1}+h^{j+1}/u)/2$ with $u=.45,1,1$ for $j=1,3,5$. Each side's color range is at most $s_b=11.5b/g$, since every color visits each packet once and the packet ranges sum to at most 11.5. Take $s_1=0$. By the variance bound for bounded variables, the mean product in (17) is at least $.38^2-s_b^2/4$.

For the sixth moment put $H_j=\sum_{k=0}^j\binom jk(.03)^{j-k}u_k$, $h_3=f_*+3a_*$. For an independent uniform pair the second, fourth and sixth moments of its mean are bounded by
$$
 B_2=2(1.16)+2a_*^2,\quad B_4=2H_4+8a_* h_3+6(1.16)^2,\quad
 B_6=2H_6+12a_*H_5+30(1.16)H_4+20h_3^2 .
$$
Take the smaller of the two bounds
$$
 B_6+60B_4+720B_2+960,\qquad
 B_6+30B_4+180B_2+120+[30(16H_4)+540(4\cdot1.16)+840]/b .
$$
The first uses noise variance four everywhere. The second pays the increase from two to four only on matches, using $(x+y)^{2k}\le2^{2k-1}(x^{2k}+y^{2k})$ on that event. Call the minimum $B_{6,b}$.

Finally $\log E_Q G_i\le E_Q A_i+\operatorname{Var}_Q(A_i)/2$, by $1+u+u^2/2\le e^u$ for $u\ge0$. Thus
$$
 \log Z_G\le P_*-\epsilon P_-+\tau n p_* + n\mathcal C_2(A^\#,1)/2.
$$
With $\Delta_b=r[(1+2(.38^2-s_b^2/4))/b-B_{6,b}/(45(g+4))]+\epsilon P_- -\tau n p_*-n\mathcal C_2(A^\#,1)/2$, (16) gives both $a_P\le R_+e^{-\Delta_b}$ and $Z/Z_{\rm prop}\ge a_P e^{\Delta_b}/R_+$. The common unknown $Z$ cancels in the latter.

| Maximum block | Acceptance below | Revised acceptance divided by competitor above, for positive acceptance |
|---:|---:|---:|
| 1 | .285135 | 3.5071 |
| 16 | .940738 | 1.0629 |
| 32 | .978471 | 1.0220 |
| 64 | .997996 | 1.0020 |

At size 64 the separate upper and lower bounds overlap. The ratio comparison is stronger because the numerator and denominator share the same target mass.

## 9. Priority, limitations and falsifiers

[Nygren and Nygren, JASA 2006](https://www.jstor.org/stable/27590791) already construct likelihood-subgradient mixtures for Bayesian accept–reject sampling and explicitly discuss the logit model. Their normal-model guarantee depends exponentially on dimension. [Cui and Dolgov, §3 and Remark 5](https://link.springer.com/article/10.1007/s10208-021-09537-5) already develop squared tensor-train conditionals and explicitly allow scalar rejection. In fact across any cut the power of a running sum has separation rank at most $j+1$ by the binomial theorem. The suffix calculation is a special case of that structure. [Chan's 2026 preprint](https://arxiv.org/abs/2608.21619) obtains independent exact high-dimensional rejection draws with explicit acceptance control in scalar Gaussian state dynamics via transition twisting. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) address the crossed logistic model with scalable penalized quasi-likelihood estimation. [Lapidoth and Pfister](https://arxiv.org/abs/1607.02330) supply direct context for Rényi optimization over products. These are precedents for the ingredients and goals. I did not identify this three-square identity, the rare-mixture guarantee or the same-event separation in these sources. The targeted check cannot establish worldwide priority.

The strongest internal rival is the [higher-order polynomial sampler](../envelope-review/README.md), which has a better balanced certificate than the unchanged original sampler reviewed in §4 and can improve the rejection order. The case for the present result rests on a smaller conditional state and finite bounds for typical *asymmetric* data, including comparison against arbitrary fixed partitions. The upper and lower theorems concern acceptance per vector attempt. The comparison leaves total running times and alternative coordinate systems open. No claim concerns persistent signals, missing cells, an unknown prior variance, or average runtime including data outside (10).

**Decisive falsifiers.** A violation of (6) on a realizable array, a label whose integrated conditional factors fail to telescope, or one array satisfying (10) with $Z_{\rm prop}/Z_G>1.00274404$ would break the corresponding theorem. The singular coupling itself cannot be used directly in an almost-everywhere density inequality. The smoothing step in §8 is essential. As an adverse case, taking the original third example and replacing $M_2$ with $M_1$ drops the *certified floor* to .77860977. Also, a clip level at or below an absolute Gaussian shift invalidates the product altogether. The most valuable next proof would extend the finite mass and work guarantees to signals bounded away from zero under a fitted transformation while preserving the one-sum law. Without a result of that sort or an exact finite-precision version, the practical reach remains narrow.

## Reproduction

Run `python3 -B -W error check.py` from this directory and compare stdout to [checks.txt](checks.txt). The checker uses only the standard library, no data inputs and no other project modules. It uses outward integer endpoints in units of $10^{-65}$, integer root bounds, the alternating arctangent series for $\pi/4=\arctan(1/2)+\arctan(1/3)$ and a 50-term exponential expansion after division by 64 with tail at most $2/51!$. Assertions check symbolic coefficients and the headline numerical inequalities. Each printed interval encloses a deterministic **bound** or an explicitly identified mass. Analytical steps, including the pairing argument, global tail estimate and transfer to the simulation law, remain written proofs.
