# Asymmetric margins and the three-square rejection sampler

[Proposal under review, especially §§2 and 5–8](../sums-review/README.md) · [Earlier sampler](../sums/README.md) · [Independent check](check.py) · [Enclosures](checks.txt)

## Verdict

**Pass for the corrected proposal. Pursue the combined result for a leading journal as a theory paper.** I found a counterexample to the first version of (11). The current text has corrected the eigenvalue and updated its numbers. I obtain the same bounds independently. I can also prove stronger guarantees **for exactly the corrected algorithm**, with the same weights, tests and margin event.

| Quantity | Reproduced | Strengthened here |
|---|---:|---:|
| Event probability, fair trials | $>.99296937$ | $>.997823$ |
| Event probability, specified signal | $>.97926122$ | $>.993450$ |
| Acceptance, conditional on any margins in the event | $>.99132312$ | **$>.993126$** |
| Expected scalar trials per return | $<8275.427$ | $<8260.404$ |
| Expected Gaussian or exponential primitives per return | $<8306.822$ | $<8291.742$ |
| Expected dense tests per return | $<.00000854$ | $<.000008522$ |
| Acceptance of any independent blocks of size $\le64$ | $<.997996$ | **$<.987673$** |
| Sampler / block acceptance, size $\le64$ | $>1.00200$ | **$>1.01248$** |
| Sampler / block acceptance, size $\le128$ | | **$>1.00234$** |

The size-64 upper and lower bounds now separate even before cancellation of the unknown target mass. All ratios assume positive competitor acceptance. The comparison allows the partition and each block law to depend arbitrarily on the data. The proposal must be a product across the given blocks in the coordinates defined below and must itself be returned on acceptance. A common random label that induces dependence between blocks escapes the comparison. The revised sampler uses one.

Three ingredients strengthen the finite estimates. The exact generating polynomial of **one margin** allows exponential bounds with the maximum already accounted for. The same marginal second and fourth moments enter the beneficial quartic and costly sextic terms, so their separate worst cases are incompatible. Finally a shifted Gaussian comparison cancels most of the variance term in the product normalizer. I also extend the sharp three-square lower bound to **all Gaussian shifts for every $g\ge3$**, for the specified linearization and smooth contact.

These are inequalities in an ideal real-arithmetic model. They give no speed ratio, finite-bit guarantee, or unconditional runtime over data outside the event. The proof uses no realized dataset, parameter fit, simulation or search over arrays.

## 1. Model and the observable event

There are $g=4096$ rows, $g$ columns and $n=2g$ unknown effects with independent standard normal priors. Conditional on the effects, the $g^2$ binary trials are independent with log odds $\theta_i+\theta_{g+j}$. Let $X$ have one row $e_i^\top+e_{g+j}^\top$ per cell. Write
$$
B=(I+X^\top X/4)^{-1/2},\quad \theta=Bx,\quad R=XB/2,\quad
\eta=BX^\top(Y-1/2),\quad Q=N(\eta,I_n).
$$
Completing the square gives posterior $e^F dQ/Z$, with
$$
F=\sum_{ij} f((Rx)_{ij}),\quad f(y)=y^2/2-\log\cosh y,\quad
Z=E_Q e^F,\qquad C_j=\sum_{il}(Rx)_{il}^j,\quad U=C_4/12.
$$
Write $G_0=g+4$, $\rho^2=G_0/(2g+4)$, $D=1-\rho$, $\lambda=1-2D$, $r=g^2/G_0^2$, $a_0=r/(12g)$. Bars on an indexed family denote its arithmetic mean. A row or column total $r_i$ defines $t_i=(2r_i-g)/\sqrt{G_0}$. The two family means of $t$ coincide, say at $m$. On the two contrast spaces, common shift and opposite shift the eigenvalues of $X^\top X$ are $g,g,2g,0$. Hence
$$
\eta_i=t_i-Dm,\qquad
\sqrt{G_0}(Rx)_{ij}=x_i+x_{g+j}-D(\bar x_A+\bar x_B).
\tag{1}
$$
This diagonalization also makes $Bx$ computable in linear work. On **each** family require
$$
|m|\le .06,\quad \max|t_i|\le5.75,\quad .91\le\overline{t^2}\le1.16,\quad
|\overline{t^3}|\le.26,\quad \overline{t^4}\le4.25,\quad
\overline{t^6}\le29,\quad \overline{t^8}\le360.
\tag{2}
$$
The event imposes no reflection symmetry, equality of the two empirical laws or zero common mean. The probability assertion uses fixed true effects taking the two values $\pm\operatorname{atanh}(d)$ in equal counts **on each side**, for $d=0$ or $1/128$. It is conditional on these effects, for every permutation. This assertion makes no probability claim under prior draws of the effects.

### Probability audit and improvement

Like-sign cells have signed means $E(2Y-1)=\pm d$, unlike cells zero. In either family the positive group has the law $T=S/\sqrt{G_0}$, $S$ a sum of $g/2$ fair signs and $g/2$ signs of mean $d$. The negative group has law $-T$. Distinct margins within one family are independent. Dependence between families is harmless throughout the union bounds.

For reproduction, the centered log mgf of a sign is bounded by $u^2/2$ since its second derivative is a tilted variance at most one. Charge $2e^{-.06^2 G_0/2}$ for the common mean and $2n e^{-(5.75\sqrt{G_0}-gd/2)^2/(2g)}$ for the maximum. For the powers $j=2,3,4,6,8$ take centered moments of the empirical averages at orders $14,10,6,4,4$, respectively. The checker computes raw moments and cumulants in both directions by
$$
 M_k=\sum_{\ell=1}^k {k-1\choose\ell-1}\kappa_\ell M_{k-\ell},\qquad M_0=1
$$
from differentiation of the formal moment generating series. Add cumulants of the signs, take the subsequence of raw moments $M_{j\ell}$, then the $\ell$th cumulant of $S^j$ times $g^{1-\ell}G_0^{-j\ell/2}$ if $j\ell$ is even, zero otherwise. This accounts for reflection before any irrational arithmetic. Set the first cumulant to zero to center. Apply Markov at the nearest forbidden distance and sum over the two families. These computations use exact rationals.

For the improvement use the sufficient stronger cutoff $c=21/4$ **only for this probability estimate**. A smaller cutoff lowers the exponential cost of a rare high power. If $d=p_d/q_d$, the pgf of the count of positive signs in $S$ is
$$
\frac{(A+B_1 z+Cz^2)^{g/2}}{(4q_d)^{g/2}},\qquad
(A,B_1,C)=(q_d-p_d,2q_d,q_d+p_d).
$$
The numerator coefficients $w_i$ follow from differentiation, starting at $w_{-1}=0,\ w_0=A^{g/2}$,
$$
 A(i+1)w_{i+1}=B_1(g/2-i)w_i+C(g-i+1)w_{i-1}.
$$
The checker verifies their sum and every integer division. Charge $n\Pr(|T|>c)$ by these coefficients. For a limiting value $b$ of the empirical $j$th moment, put $\mu=(1+(-1)^j)ET^j/2$ and
$$
 s=\operatorname{sgn}(b-\mu)\min\{|b-\mu|/\operatorname{Var}(T^j),\,7/c^j\}.
$$
This explicit choice caps the absolute power exponent $|sT^j|$ at seven on the cutoff interval. I chose the smaller cutoff and cap to limit the cost of the high powers in this deterministic bound. For both lower and upper violations, the violation indicator with all margins in this family inside the cutoff is bounded by the exponential of $s\sum_i(t_i^j-b)$ times the cutoff indicator. The expectation of this upper bound is exactly
$$
\left[
 E\{1_{|T|\le c} e^{s(T^j-b)}\}
 E\{1_{|T|\le c} e^{s((-T)^j-b)}\}
\right]^{g/2}.
$$
The truncated masses are **unnormalized**. Summing these bounds for both families and all relevant endpoints is valid even though the other family's maximum is dropped in each term. The checker sums the generating coefficients, with no sampling of margins.

For the mean use the same sub-Gaussian bound with a lattice correction. Write $N=g^2$, $x=.06g\sqrt{G_0}$ and $u=x/N$. Under exponential tilt by $\pm u$, the individual sign means have magnitude at most $d+u<.1$ by the variance bound. Each tilted Bernoulli has $4p(1-p)\ge.99$. Fourier inversion bounds any point mass of their count by
$$
 \frac1{2\pi}\int_{-\pi}^{\pi} e^{-.99N\sin^2(t/2)/2}\,dt
 \le \sqrt{\frac{\pi}{2(.99)N}},
$$
using $\sin(|t|/2)\ge |t|/\pi$. Undoing the tilt along the sign lattice of step two gives the two-sided bound
$2e^{-x^2/(2N)}\sqrt{\pi/(2(.99)N)}/(1-e^{-2u})$.
This costs less than $.000204651$. The resulting event floors are $.997823053513$ and $.993450233454$. The smaller cutoff has already been paid for.

## 2. Three squares and the contact obstruction

Set $w_i=x_i-D\rho m$ and $h_i=E_Q w_i=t_i-(1-\rho^2)m$. Uniform selection on each side under $Q$ gives independent variables $W,V$ of mean $a,b$, second moments $p,q$, third moments $e,f_3$. Here $a=b=\rho^2m$ but the algebra below permits unequal means. Write the first three empirical moments of the two $w$ families as
$$
(M,J,e+z)=(a+x_1,p+u,e+z),\qquad
(N,K,f_3+t)=(b+y_1,q+v_1,f_3+t).
$$
Put $s=x_1+y_1,\ d_1=x_1-y_1,\ A=a+b$, $T=E(W+V)^3$, $P=12U/r$, $P_0=E(W+V)^4$ and $P_*=rP_0/12$. Then $P$ is the empirical two-side average of $(w_i+w_{g+j}-Ds)^4$. Its affine part in moment deviations is
$$
P_{\rm lin}=P_0+\Delta_A E_V(w+V)^4+\Delta_B E_W(W+w)^4-4DTs
$$
where $\Delta$ is empirical average minus its $Q$ expectation. The fourth moments enter affinely. Write $L_0=rP_{\rm lin}/12$ and
$$
c_+=(z+t)/2,\qquad c_-=(z-t-3D(p-q)s)/2.
$$
The proposed three squares are
$$
\mathcal S=\tfrac{\lambda}{2}(2s+c_+)^2+\tfrac12(2d_1-c_-)^2+
\tfrac32(u+v_1-2DAs)^2.
$$
Their excess over $P-P_{\rm lin}$ is exactly
$$
\begin{aligned}
&\tfrac{\lambda}{2}(2s-c_+)^2+\tfrac12(2d_1+c_-)^2+
\tfrac{3\lambda}{2}(u-v_1)^2+3D[s(M-N)-(u-v_1)]^2\\
&+6D(1-D)s^2(J-M^2+K-N^2)+3D\lambda s^2(M+N)^2\\
&+D^2s^2\{6(A+Ds/3)^2+D(4-5D/3)s^2\}.
\end{aligned}\tag{3}
$$
To derive it, expand the shifted fourth moment. The unshifted nonlinear part is $4(zy_1+tx_1)+6uv_1$. In the cubic term substitute
$$
 2(JN+KM-pb-qa)=s(J+K)+A(u+v_1)-d_1(p-q)-(M-N)(u-v_1).
$$
Separate $J+K$ into variances and $M^2+N^2$, then complete the squares. The checker discards the constant and linear terms from the raw expansion by degree and compares every coefficient. Since $0<D<1/2$, all terms in (3) are nonnegative.

**Necessity for every shift.** For $g\ge3$ consider any equal-weight family of unit-variance Gaussians with arbitrary means. Its first three mixture moments are realized by $g$ real observations with at least three distinct values. To prove this, a standardized $g$-point empirical law has skewness between $\pm(g-2)/\sqrt{g-1}$. On the compact mean-zero, variance-one sphere, Lagrange multipliers force each coordinate at an extremum to solve the same nontrivial quadratic. The value for $k$ positive and $g-k$ negative observations is $(g-2k)/\sqrt{k(g-k)}$, with the extreme at $k=1$ or $g-1$. Adding independent standard normal noise to the original means preserves the third central moment and increases variance, so the mixture lies strictly inside these endpoints, including for constant means. Normalize the segment joining $e_1-\mathbf1/g$ to $-(e_2-\mathbf1/g)$ to variance one. The endpoints have opposite extremal skewness and every interior point has three distinct values. Continuity and rescaling prove the assertion.

Varying one observation at each of three distinct values gives a nonsingular Vandermonde derivative for the first three empirical moments. Hence a smooth local section exists on both sides at a contact point. In the quadratic part of the residual, $z,t$ enter only as $2\lambda s(z+t)-2d_1(z-t)$. On $u=v_1$, $z+t=Hs$, $z-t=-Hd_1$ this gives $2H(\lambda s^2+d_1^2)+6u^2$ plus a fixed quadratic vanishing on the $u$-axis. Completing in $u$ makes the whole form positive definite for sufficiently large $H$. A sum of fewer than three differentiable squares, each zero at this point, has a common derivative kernel on this three-dimensional section. Along a nonzero such direction it is $o(h^2)$ while the residual grows as a positive multiple of $h^2$. Thus three are necessary under contact even for nonadditive functions. This argument makes no assertion about bounds with slack, a different affine part or the number of mixture components needed by an arbitrary sampler.

## 3. Global envelopes, the failed inequality and its repair

The [cosh product](https://dlmf.nist.gov/4.36.E2) writes $\log\cosh y=\sum_j\log(1+c_j y^2)$ with $c_j=4/((2j-1)^2\pi^2)<1/2$. Integrating the finite geometric identity for $1/(1+x)$ gives alternating polynomial bounds **globally**, including the tails. In particular
$$
 \frac1{45}\sum_{ij}\frac{(Rx)_{ij}^6}{1+(Rx)_{ij}^2/2}\le U-F\le C_6/45.
$$
Indeed the per-factor remainder is $\int_0^{c_jy^2}x^2/(1+x)\,dx$. The coefficient magnitudes $d_{2k}=\sum_j c_j^k/k$ follow by Taylor matching at zero. The checker recovers them through degree 14 via $(\tanh y)'=1-\tanh^2 y$.

For $v=10/G_0$ the square $(y^3-vy(1+y^2/2))^2\ge0$ gives the bound $y^6/(1+y^2/2)\ge (2v-v^2/2)y^4-v^2 y^2$. The **correct** quadratic bound is $C_2\le g\|x\|^2/(g+2)$ from (1). Thus
$$
 \epsilon=\frac{12}{45}(2v-v^2/2),\qquad \tau=\frac{v^2g}{45(g+2)},\qquad
 F\le(1-\epsilon)U+\tau\|x\|^2. \tag{4}
$$
**Adverse control.** The earlier $\tau_0=v^2g/(45G_0)$ fails even for the final inequality in (4). Put every $x_i=\sqrt{v(g+2)/2}$ so every cell argument is $\sqrt v$. The degree-ten lower polynomial gives
$$
 F-(1-\epsilon)U-\tau_0\|x\|^2
 \ge \frac{g^2 v^3}{45}
 \left[\frac2{G_0}-(1/2-45d_8)v-45d_{10}v^2\right]>4.39\cdot10^{-8},
$$
where $d_8=17/2520$, $d_{10}=31/14175$. The current revision fixes this. The main numerical certificate uses only the corrected $\tau$.

### Polynomial main product

Let $k=\rho^2-D\rho$, $p_i',f_i'$ be the opposite family's averaged second and third Gaussian moments at means $t_j-(1-k)m$. This shift includes the subtraction $D\rho m$ from the free coordinate. Define
$$
\begin{aligned}
 A_i(x)&=(1-\epsilon)a_0[x^4+4km x^3+6p_i'x^2+4(f_i'-DT)x+4]+\tau x^2,\\
 L&=(1-\epsilon)L_0+\tau\|x\|^2=c_0+\sum_i A_i(x_i),\\
 G_i&=1+A_i+A_i^2/2,\qquad G=e^{c_0}\prod G_i,\qquad
 A^+=a_0(1.05x^4+15x^2+8),\\
 G^+&=1+A^++(A^+)^2/2,\qquad I=(A^+)^3/6.
\end{aligned}
$$
The equality defines $c_0$ since the variable terms follow from $P_{\rm lin}$. For either family put
$$
 m_* = .06,\quad a_*=\rho^2m_*,\quad p_*=2.16,\quad p_-=1.91-(1-\rho^4)m_*^2.
$$
Then $p,q\in[p_-,p_*]$, $1\le p_i'\le p_*$. The absolute averaged third Gaussian moment for shift $t_i-(1-c)m$ is bounded by
$$
 f_*(c)=.26+3m_*\max(c-.91(1-c),1.16(1-c)-c)+(1-c)^2(2+c)m_*^3
$$
by expanding the cube and adding $3cm$. Set $f_*=f_*(\rho^2)$ and $\ell=f_*(k)+D(2f_*+6a_*p_*)<.63$. Thus $|T|\le 2f_*+6a_*p_*$ and $|f_i'-DT|\le\ell$. Use
$4|km x^3|\le .05x^4+80(km)^2x^2$, $4\ell|x|\le x^2+4\ell^2$, $\tau/a_0<.01$. They imply $0\le A_i\le A^+-2a_0$ and the coefficientwise absolute bounds
$$
 A^\#=a_0[x^4+4km_*x^3+(6p_*+.01)x^2+4\ell x+4],
 \qquad G^\#=1+A^\#+(A^\#)^2/2.
$$
The same coefficient bound $A^\#$ applies to the coordinate polynomial of $L_0$ obtained by setting $\epsilon=\tau=0$.

As $A-A^3/6\le\log(1+A+A^2/2)\le A$ on $A\ge0$ by differentiation, (3) and (4) yield
$$
 F-\log G\le R_*=(r/12)\mathcal S+\sum_i I(x_i).
$$
Even the earlier proposal on (2) has enough slack here. To see it define $E=n(\tau-\tau_0)$. The excess common-shift charge over the contrast bound is at most $E(\rho m+s/2)^2\le E(2\rho^2 m_*^2+s^2/2)$. The retained full squares and (3) supply at least $r\epsilon\lambda s^2/3$ by adding the two opposite first squares with equal weight $\epsilon<1/2$. Also $\sum_i(I_i-A_i^3/6)\ge n(8^3-6^3)a_0^3/6$. The checker compares these two coefficients separately. This salvages the envelope step of the old proof without asserting its false intermediate inequality.

### Tail product

For completeness the following verifies the global fourth-norm step used to justify the rare component. Clip $x$ coordinatewise at $L_c=10.5$, obtaining $b'$. For independent uniform draws $X',Y'$ from its two families put $\mu,\nu$ for means, $p',q'$ for variances, $l=(\mu+\nu)/\sqrt2,\ h=(\mu-\nu)/\sqrt2$. Expand
$4E[(X')^4+(Y')^4]-E[(X'-\mu+Y'-\nu+l)^4]$.
Its constant is $l^4+12l^2h^2+2h^4$, its cross term $-6p'q'$. With centered third and fourth moments $t',w'$ of $X'$, its remaining first-family part is
$$
 3w'+(16\mu-4l)t'+(24\mu^2-6l^2)p'
 \ge3(p')^2+(8\mu^2+32\mu l-22l^2)p'/3.
$$
Project the centered square on the centered variable to get $w'\ge(p')^2+(t')^2/p'$ and minimize in $t'$, with the constant case immediate. Add the other family. The only indefinite term $(8+16\sqrt2)lh(p'-q')/3$ is absorbed by $3(p'-q')^2+12l^2h^2$. Replacing $1/\sqrt2$ by $\rho$ in the common mean costs at most $2^{3/4}(\rho-1/\sqrt2)(E[(X')^4+(Y')^4])^{1/4}$ in fourth norm. Since $\rho-1/\sqrt2\le1/(\sqrt2(g+2))$, this proves $C_4(b')\le4(1+1/g)^4\sum_i(b'_i)^4/g$.

Write $\zeta=4(1+D)^2L_c^2/G_0<1$. Then $\|Rb'\|_\infty^2\le\zeta$ and $\|R\|\le1$. The convex conjugate of $\log\cosh$ has second derivative $1/(1-y^2)$ and vanishing value and derivative at zero. Applying the conjugate inequality at $Rb'$ and integrating that series twice yields
$$
 F\le\tfrac12\|x-b'\|^2+\alpha\sum_i (b'_i)^4,\quad
 \alpha=\frac{(1+1/g)^4}{3g}\left(1+\frac{2\zeta}{5(1-\zeta)}\right).
$$
Set $\omega=\alpha L_c^4,\ h_8=(e^\omega-1-\omega)/L_c^8,\ H_0(x)=1+\alpha x^4+h_8x^8$ and
$$
 H=\prod_i[H_0(x_i)+1_{|x_i|>L_c}e^{\omega+(|x_i|-L_c)^2/2}].
$$
The exponential series on the clip interval, factoring out $x^8$ after the linear term in $x^4$, proves $e^F\le H$. On sign $\sigma$ the additional tail against $Q_i$ has initial height $e^\omega\phi(L_c-\sigma\eta_i)$ and exponential rate $L_c-\sigma\eta_i>0$ where $\phi$ denotes the standard normal density. This verifies integrability. A clip at or below an absolute shift would fail.

### Actual envelope and draw

Use $Z_B=E_Q B$ and $E_B$ for expectation against $B\,dQ/Z_B$ for $B=G,H$. For $b=F-\log G\le0$ the main product suffices. For $0<b\le5$, $(e^b-1-b)/b^2\le(e^5-6)/25<6$ by the series. For $b>5$, $R_*^2/25\ge1$. Consequently
$$
 e^F\le G(1+R_*)+6GR_*^2+HR_*^2/25.\tag{5}
$$
Write the three parts of $r\mathcal S/12$ as $c_l S_l^2$ where $S_l$ is $g$ times the signed linear expression being squared, one label each. The other parts of $R_*$ are $I_i=I(x_i)$. For each fourth-power product separately replace $R_*^2$ by $(\sum_l b_l)\sum_l R_l^2/b_l$, valid by Cauchy. Use
$$
 b_l=c_l\sqrt{U_{B,4,l}}\ \text{for sums},\qquad
 b_i=\sqrt{E_B D_i I_i^2}\ \text{for individual terms},
 \qquad D_i=\begin{cases}G^+/G_i&B=G,\\1&B=H.\end{cases}
$$
Here $U_{B,j,l}$ is the specific bound defined below. In the $G$ terms involving $I_i$ or $I_i^2$, multiply additionally by $D_i$. Call the result $M$ and $Z_{\rm prop}=E_Q M$. Both changes enlarge the envelope. Select a label by its **actual integrated mass**, including all multipliers. The sum of the weights alone need not give the true integrated masses.

For a sum $S=\sum q_i(X_i)$ under a product base, a tilt by $S^j$, $j=2,4$, has scalar conditional polynomial $P_i(x)=E[(b'+q_i(x)+T_{>i})^j]$ where $b'$ is the prefix sum and $T_{>i}$ the independent suffix. Its scalar integral is the preceding conditional power moment. Hence normalized conditionals telescope to $S^j/E_B S^j$. Zero denominators occur only on null prefixes. Four nonconstant suffix moments suffice by binomial convolution. An individual label changes only one coordinate. The full-vector test uses the **entire** $M$ with probability $e^F/M$, yielding success subdensity $e^F/Z_{\rm prop}$ against $Q$. Independent restarts and $Bx$ give iid posterior draws. Only the current scalar is redrawn on an inner failure.

## 4. A common calculation for mass and work

Each family satisfies the following bounds separately. Write $u_j$ for bounds on $\overline{|t|^j}$ from (2), with $u_0=1$, $u_j=\sqrt{u_{j-1}u_{j+1}}$ for odd $j<8$, and $u_j=360(5.75)^{j-8}$ for $j>8$. Let $Y_j=\sum_k\binom jk .03^{j-k}u_k$ and $N_j=\sum_k\binom jk Y_{j-k}E Z_0^k$ for standard normal $Z_0$. Apply $N$ to polynomials by linearity. Both $|h_i|,|\eta_i|\le |t_i|+.03$ and $|w_i-x_i|<.02$. For any product of powers of $w,x$, expand with the same $Z_0$ and replace the two means by $y=|t_i|+.03$ after taking absolute coefficients. The averaged Gaussian majorant is $N$.

For $H$ split at $|t_i|=4$. For $(u,\pi_u)=(4,1),(5.75,360/4^8)$ use
$$
 r_u=L_c-u-.02,\qquad m_u=2e^\omega\phi(r_u)/r_u,\qquad V_u=L_c+E/r_u
$$
for $E$ rate-one exponential. The fraction in each group is at most $\pi_u$ by (2). Both signs together have added mass at most $m_u$ and their absolute moments are bounded using $V_u$. Integration by parts gives $EV_u^j=L_c^j+jEV_u^{j-1}/r_u$. For nonnegative even-coefficient $P$, set
$$
 J_G(P)=N[P G^+],\qquad J_H(P)=N[P H_0]+\sum_u\pi_um_u E P(V_u).
$$
All individual base normalizers without the global constant are at least one.

**Centered calculation by Hermite products.** For a polynomial $q$ dominating absolute nonconstant coefficients of an actual summand and $P$ with nonnegative coefficients use
$$
 \mathcal C_j(q,P)=E_{Z_0}\{[q(y+Z_0)-E q(y+Z_0)]^jP(y+Z_0)\}\big|_{y^i\mapsto Y_i}.
$$
Center at each coordinate's original $Q$ expectation. To verify the majorization despite subtraction, use probabilists' Hermite polynomials with generating function $e^{tz-t^2/2}$. The expansion of $(y+Z_0)^i$ has coefficient $\binom ik E(y+Z_0)^{i-k}$ at $\mathrm{He}_k$. Centering deletes precisely degree zero. Multiplying generating functions gives
$$
 \mathrm{He}_j\mathrm{He}_k=\sum_i \binom ji\binom ki i!\,\mathrm{He}_{j+k-2i}.
$$
All coefficients are nonnegative. Taking the constant Hermite coefficient after multiplication proves the absolute bound for arbitrary signed means and coefficients.

For $G$, evaluate $\mathcal C_j$ with $P=G^\#-1$ for $j=1$ and $P=G^+$ for even $j$. For $H$ use $H_0-1$ or $H_0$, respectively, and add
$$
 \sum_u\pi_um_u E\{[q(V_u+.02)+E q(u+.03+Z_0)]^j\}.
$$
The pointwise replacement by $G^+$ is valid before expansion for even powers. The order-one numerator is centered, so the untilted Gaussian contribution vanishes. Denote the order-one, two and four bounds by $d(q),v(q),k_4(q)$. They control average absolute displacement of the mean, average tilted variance, and average tilted fourth moment about the original mean.

Center the individual summands of each $S_l$ by their family expectation, with the appropriate sign. For the first two use the common polynomial
$q_o(w)=q_1w+w^3/2$, $q_1=2+3D(1.16-.91)/2$, since $|p-q|\le.25$. For the third use $q_e(w)=w^2+4Da_*w$. The sum of the two odd coefficients is $\rho a_0/g$, the even coefficient is $3a_0/(2g)$. Combining their bounds preserves separate labels. The total $Q$ mean of each sum is zero. Independence, the fourth-moment expansion for independent centered variables, and recentering at cost at most two in fourth norm give
$$
 U_{B,2,l}=(nd)^2+nv,\qquad
 U_{B,4,l}=\left[nd+\{3(nv)^2+16nk_4\}^{1/4}\right]^4.\tag{6}
$$

For individual weights bound the average $L^2$ norm of $x^j$ by the triangle inequality **before** averaging. Write $L_j=\sum_k\binom jk Y_{j-k}\sqrt{E Z_0^{2k}}$. For $P=G^+$ or $H_0$, use
$$
 L_j+\sum_{k\ge0}\sqrt{[x^k]\,(P-1)}\,L_{j+k/2}
 +1_{B=H}\sum_u\pi_u\sqrt{m_u E V_u^{2j}},
$$
summing only even $k$. The constant in $G^+-1$ is included. This follows by splitting into a unit Gaussian and each nonnegative extra monomial, then the tails. Multiply by $n$ and the coefficient of each monomial in $I$, summing over $j$, to bound $\sum_i b_i$. The individual mass on the first-order $G$ component is bounded by $nJ_G(I)$. Hence the bound for $1+\sum_l c_l E_G S_l^2+\sum_i E_G D_i I_i$ is $m_{G2}<1.001839355$. The weight sums are bounded by $b_G<.004901471$ and $b_H<.007445681$.

**Ratio of product masses.** Let
$$
 h_4^+=4.25+4(.03)(.26)+6(.03)^2(1.16)+(.03)^4,\quad
 w_+=h_4^++6(1.16)+3,\quad w_-=3+6(p_--1)+(p_--1)^2.
$$
Expanding $h_i^4$ drops a nonpositive cubic-shift term since the family mean is $m$. Jensen applied to $h_i^2$ gives the lower bound. Thus
$$
 P_\pm=r(2w_\pm+6p_\pm^2\ \pm 8a_*f_*)/12,\qquad p_+=p_*,
 \qquad P_-\le P_*\le P_+ .
$$
For $h_0=D\rho m_*$ write $e_4=4h_0 f_*+6h_0^2p_*+4h_0^3a_*+h_0^4$. This bounds the difference of averaged $Q$ fourth moments of $x,w$ by translating the signed moments. Jensen and the polynomial logarithm inequalities give $\log Z_G\ge(1-\epsilon)P_*-nN[I]$, while $\log Z_H\le\alpha\sum_i E_Q x_i^4+n(h_8 N_8+\sum_u\pi_um_u)$. Retain the common fourth moments in the subtraction. With family empirical second moments $t_{2A},t_{2B}$, use $pq\ge p_-^2+p_-(t_{2A}+t_{2B}-2\cdot .91)$ and reduce the upper $w_+$ by $6(1.16-t_{2A})$ on side A and similarly on B. The remaining affine bound increases with both $t_2$ since $6(\alpha g-r/12)>rp_-/2$. Therefore
$$
\begin{aligned}
 \log(Z_H/Z_G)&\le 2(\alpha g-r/12)w_++2\alpha g e_4
 -r p_-(p_-+.5)/2+2ra_*f_*/3\\
 &\quad +n(h_8 N_8+\sum_u\pi_um_u+N[I])+\epsilon P_+ <5.837628 .
\end{aligned}
$$
Call the exponential of the unrounded right side $H_G$. The actual proposal satisfies
$$
 Z_{\rm prop}/Z_G\le R_+:=m_{G2}+6b_G^2+H_G b_H^2/25<1.00274404. \tag{7}
$$
Indeed the integrated charge for each base in (5), before multiplying by the weight sum, is at most that same sum. The implementation uses expressions before any displayed decimal rounding.

## 5. Retain the shared moments in the acceptance proof

Write $\delta_j,\nu_j$ for the §4 bounds with $q(w)=w^j$ under $G$. For the empirical two-side average $\widehat T$ of $(w_i+w_{g+j})^3$, convexity of the fourth power gives
$$
 P-P_{\rm lin}\ge4(zy_1+t x_1)+6uv_1-4Ds(\widehat T-T).
$$
Independence between families bounds $|E_G\widehat T-T|$ by $D_T=2\delta_3+6[p_*\delta_1+\delta_2(a_*+\delta_1)]$. Expand the cubic as the two empirical third moments plus $3JN+3KM$. Covariances of two empirical means in one family are sums of individual covariances divided by $g^2$, bounded by Cauchy. Thus $|\operatorname{Cov}_G(s,\widehat T)|\le 2C/g$ for
$$
 C=\sqrt{\nu_1\nu_3}+3(a_*+\delta_1)\sqrt{\nu_1\nu_2}+3\nu_1(p_*+\delta_2).
$$
It follows that
$$
 E_G(U-L_0)\ge-L_U,\qquad
 L_U=r[8\delta_1\delta_3+6\delta_2^2+8D(\delta_1D_T+C/g)]/12<.000830.
$$
Put $T_j=N[x^j(G^+-1)]$ and $X_2=p_*+T_2$. The map $A_i\mapsto G_i$ is increasing, so $E_G L\ge E_Q L\ge(1-\epsilon)P_*$. In particular $E_G U\ge P_*-L_U-\tau nX_2/(1-\epsilon)$. Jensen, $\log G\le L$ and $F\ge U-C_6/45$ now give the simplified form
$$
 \log(Z/Z_G)\ge \epsilon P_*-L_U-\frac{\tau nX_2}{1-\epsilon}-E_G C_6/45. \tag{8}
$$

To control the last term let $K_6=64\mathcal C_6(w,G^+)$ and
$$
 L_s=2\delta_1+[nK_6+25n^2K_6+15(n\nu_1)^3]^{1/6}/g.
$$
This bounds $\|s\|_6$ by independence. Recentring in sixth norm costs at most two. The partitions of a sixth power with no singleton are $6,4+2,3+3,2+2+2$. The middle two give at most $(15+10)n^2K_6$ by Hölder, with the $3+3$ pairs counted unordered. The last gives at most $15(n\nu_1)^3$. If $M_6$ bounds the sixth moment of $w_i+w_{g+j}$ for independent uniform row and column selections under $G$, Minkowski gives
$$
 E_G C_6/45\le\frac r{45G_0}\Phi_{D L_s}(M_6),\qquad
 \Phi_c(M)=(M^{1/6}+c)^6.
$$
For reproduction use
$$
 M_6(W_6)=2W_6+12(a_*+\delta_1)\sqrt{W_4W_6}
 +30 W_4(p_*+\delta_2)+20(f_*+\delta_3)^2,\quad W_4=w_++T_4.
$$
Indeed the fifth absolute moment is bounded by Cauchy and odd third moments enter as signed family averages. With $W_6=N_6+T_6$ and $P_-$ in (8) this gives $Z/Z_G>.99404334$ and the reproduced acceptance in the table.

### Joint bound

For family $i=A,B$ define the **nonnegative** deficits
$$
 u_i=1.16-\overline{h^2}_i,\qquad z_i=h_4^+-\overline{h^4}_i,\qquad
 u_\Sigma=u_A+u_B,\quad z_\Sigma=z_A+z_B .
$$
Then $p_i=p_*-u_i$ and the fourth family moment under $Q$ is $w_+-z_i-6u_i$. Therefore
$$
 P_*\ge P_\dagger-\frac r{12}\{z_\Sigma+(6+6p_*)u_\Sigma\},\qquad
 P_\dagger=\frac r{12}(2w_++6p_*^2-8a_*f_*). \tag{9}
$$
The positive term $6u_Au_B$ was dropped. Replace $W_6$ in $M_6(W_6)$ by
$$
 W_6^c=Y_6+15h_4^++45(1.16)+15+T_6 .
$$
The per-side bounds on the sixth, fourth and second moments under $G$ are now $W_6^c-15z_i-45u_i$, $W_4-z_i-6u_i$, $p_*+\delta_2-u_i$, by Gaussian expansion and the same tilt terms. Retain the previous fifth-moment argument with $W_6^c$. In the two fourth-times-second products first reduce the second factor and then the fourth. The remaining second factor is at least $p_-+\delta_2$ **in these upper expressions**. Thus the available sixth-moment bound decreases from $M_6(W_6^c)$ by at least
$$
 [15+15(p_-+\delta_2)]z_\Sigma+
 [45+90(p_-+\delta_2)+15W_4]u_\Sigma
 \ \ge\ 20z_\Sigma+380u_\Sigma . \tag{10}
$$
The function $\Phi_c(M)-M$ is increasing on $M\ge0$ for $c\ge0$. Since $\epsilon(45G_0)/12<20$ and $\epsilon(45G_0)(6+6p_*)/12<380$, (10) pays for the entire reduction in (9). In particular
$$
 \log(Z/Z_G)\ge\epsilon P_\dagger-L_U-\tau nX_2/(1-\epsilon)
 -\frac r{45G_0}\Phi_{D L_s}(M_6(W_6^c)).
$$
The right side exponentiates to more than $.99585118927$, giving $Z/Z_{\rm prop}>.993126$ by (7). No claim that $P_*\ge P_\dagger$ by itself is needed. The same cancellation works in the converse below.

## 6. Work including every retry

For a polynomial with nonnegative even coefficients against $N(\eta_i,1)$, fold around $\eta_i$. The sum of its values at $\eta_i\pm z$ has nonnegative even coefficients in $z$. Choose a power by integrated mass, use a chi radius from $k+1$ standard normals for degree $k$, and draw the sign by the two original polynomial values. A tail power of degree $k$ in the standardized excess above $L_c$ uses $k+1$ exponentials, by the integer gamma identity. The translation by $L_c$ preserves nonnegative coefficients. Branch and power can be chosen jointly. On ordinary $G$ coordinates propose with $G^+$ and test $G_i/G^+$. The exceptional coordinate of an individual label takes one trial because of the specified replacement. Other coordinates retain their ordinary rule.

On a sum label majorize the **whole** conditional numerator, using $G^+$ in place of $G_i$ only on the proposal side. For $j=2,4$ let $l=(51/50)^{j-1}$, $h=51^{j-1}$. Convexity yields
$$
 P_i(x)\le l E[(b'+T_{>i})^j]+h Q_j(x).
$$
For $Q_j$ substitute $|x|+.02$ in $q_o$ or $q_e$, add $q_1a_*+f_*/2$ or $p_*+4Da_*^2$ to cover the centering, raise to $j$ and replace odd powers $|x|^k$ by $(x^{k-1}+x^{k+1})/2$. This gives an even polynomial of degree at most $3j$ dominating $|q_i|^j$. On rejection reselect all branches. Otherwise the scalar conditional density could be wrong.

For an ordinary coordinate let $e,e_{\max}$ bound the average and maximum excess over one trial or one normal/exponential draw. Write $g_i=[x^i]\,(G^+-1)$, $h_i'=[x^i]\,(H_0-1)$, $W=E(G^+(5.77+Z_0)-1)$. Valid choices are

| Count | $e$ | $e_{\max}$ |
|---|---:|---:|
| $G$ trials | $N[G^+-1]$ | $W$ |
| $G$ primitives | $\sum(i+1)g_iN_i$ | $9W$ |
| $H$ trials | $0$ | $0$ |
| $H$ primitives | $\sum i h_i'N_i$ | $8$ |

Indeed a folded monomial of original degree $i$ needs at most $i+1$ draws, the unmodified exponential tails need one, and all coordinate denominators are at least one. On a sum label multiply expected excess by the true moment $E_B S^j$. With $U'=U_{B,j,l}$ and $d'=0$ for trials or $8+3j$ for primitives the result is at most
$$
 n[(1+e)l^2-1]U'+nh[l(1+e_{\max})+1+d']J_B(Q_j).\tag{11}
$$
In detail, prefix density contains the conditional denominator, cancelling the reciprocal from the mean cost of geometric retries. The first envelope part at coordinate $i$ therefore costs at most $l(1+e_i)E_B(S-q_i)^j$, where $e_i$ is the individual base excess. Split $S-q_i$ once more to bound this by $l(1+e_i)(l E_B S^j+h E_B q_i^j)$. The second part costs at most $h(1+d')$ times the individual proposal integral of $Q_j$ divided by the actual base normalizer. Subtract $n E_B S^j$ before applying the upper moments. This explains the two uses of $l$ and gives (11) even if expensive trials correlate with the prefix.

For dense tests, use a single log uniform to compare successively with the global degree-12 and degree-14 polynomial brackets of $F-\log M$. Their difference is at most $(d_{10}/4)C_{14}$ by $c_j<1/2$. Each polynomial sum is available from empirical powers by the binomial theorem in linear work. The log uniform has density at most one. Convexity in (1), using the absolute coefficient sums per cell and per coordinate, gives
$$
 C_{14}\le 2^{13}(1+D)^{14}g G_0^{-7}\sum_i|x_i|^{14}.
$$
With $m_{14}=nJ_B(x^{14})$, $a_j=2^{j-1}$, the sum-label bound for $E_B[S^j\sum_i |X_i|^{14}]$ is
$$
 a_j^2 U'm_{14}+(a_j^2+a_j)n J_B(Q_j x^{14}).\tag{12}
$$
Split $S=(S-q_i)+q_i$ by convexity, separate $X_i$ from $S-q_i$, and split the latter again. The product of expectations of $Q_j$ and $|X_i|^{14}$ is bounded by the joint expectation by monotonicity in $|X_i|$.

For the main and individual labels, use $ne$ excess times mass and add at most $8+6j$ primitives for an exceptional coordinate. For dense tests use $m_{14}$ and add
$$
 \max\{(5.77+\sqrt{45})^{14},(L_c+38/(L_c-5.77))^{14}\}
$$
for that coordinate. The largest folded degree is 32, so the fourteenth norm of the radius is at most $\sqrt{33+12}$. The largest tail degree is 24 giving a gamma norm at most $25+13$. These follow by multiplying seven successive chi-square factors or fourteen successive gamma factors and applying Minkowski.

Weight (11) and (12) by $c_l$ on $G2$ and $c_l/\sqrt{U_{B,4,l}}$ on fourth powers. Include the main label on $G2$ only and individual terms with their bounds from §4. Multiply the entire $G4$ and $H4$ groups by $6b_G$ and $H_G b_H/25$, respectively. Add $nR_+$ for nominal trials and primitives. Multiply the dense sum by $(d_{10}/4)2^{13}(1+D)^{14}g/G_0^7$. All are now integrated costs relative to $Z_G$. Divide by the lower bound on $Z/Z_G$ by renewal. Indeed expected cost per success solves $C=E[\text{attempt cost}]+\Pr(\text{failure}) C$, with no independence requirement between cost and failure within an attempt.

The [saved calculation](checks.txt) gives the ceilings in the verdict. At most three uniforms per scalar trial plus two per vector attempt give fewer than $24783.226$ expected uniforms, treating normals and exponentials as primitive draws. Fixed-degree arithmetic, comparisons, label selection, all suffix lists, preprocessing of margins and the final transform require linear work or storage apart from the scalar repeats and dense fallback. Reading raw trials costs $g^2$ once. A dense test costs $g^2$ cell evaluations. A small probability of that test cannot be equated with zero work.

## 7. A stronger independent-block comparison

### Marginal test and coloring

Let $Q'=N(\xi,\sigma^2 I_n)$, $K=D_{\rm KL}(Q'\Vert Q)$. For any $W\ll Q'$ with the same block marginals as $Q'$, an independent-block proposal with acceptance $a_P>0$ must satisfy
$$
 \log a_P\le \log Z-E_W F+K .\tag{13}
$$
In fact the proposed law dominates $a_P e^F dQ/Z$. Its absolutely continuous density against $Q'$ is a product of the absolutely continuous block densities, because all singular terms live on a union of null cylinders. Each factor integrates to at most one. Taking logs, each expected log under $W$ is nonpositive by Jensen. The positive parts are integrable and the sum is bounded below by $\log(a_P/Z)+\log(dQ/dQ')$ since $F\ge0$. This lower bound is integrable. The Gaussian log ratio integrates to $-K$ because it is additive. This proves (13).

Use $b\in\{1,16,32,64,128\}$ as an upper bound on block cardinalities. Sort each family by $t_i$, split into consecutive packets of $b$, and put $\sigma_i=-1$ in the lower half and $+1$ in the upper. No packet crosses the middle since $2b\mid g$. Color each coordinate with one of $b$ colors so every block and every packet have distinct colors. Indeed, the multigraph with blocks and packets as bipartite vertex sets and one edge per coordinate has maximum degree $b$. Pad with isolated vertices to equal side sizes, then add edges pairing the degree deficits. The resulting regular graph has a perfect matching by the neighbor count, and repeated removal provides the colors.

For independent normals $Z_c$ per color set $x_i=\xi_i+\sigma\sigma_i Z_{c(i)}$. Each block has exactly its $Q'$ marginal. For (13) use noise $\sqrt{1-\gamma^2}\sigma_i Z_{c(i)}+\gamma Z_i'$ instead, with independent fresh standard normals $Z_i'$ and $0<\gamma<1$. Apply (13) using the lower polynomial $U-C_6/45$, then take $\gamma\downarrow0$ by polynomial moment continuity. This avoids applying an almost-everywhere density inequality on the support of a singular law.

Every color has exactly balanced signs on each side. Thus the mean subtraction in (1) is deterministic. Put $H_i=\xi_i-D(\bar\xi_A+\bar\xi_B)/2$. For a uniform cell the numerator has mean $H_i+H_{g+j}$ and variance $2\sigma^2$ except on a color match, where the variance is $2\sigma^2(1+\sigma_i\sigma_{g+j})$. Matches have probability $1/b$ and their conditional marginal indices are uniform. Define
$$
 \Psi(\xi,\sigma)=\frac r{12}E(H_i+H_{g+j}+\sigma Z')^4,
 \quad Z'\sim N(0,2),
$$
with independent uniform indices and independent $Z'$. Write $D_{A,c}(H)$ for the mean of $\sigma_i H_i$ in family A at color $c$ and similarly for B. Expanding the conditional fourth moment shows
$$
 E_W U=\Psi(\xi,\sigma)+\frac r b
 \left[\sigma^4+2\sigma^2\overline{D_{A,c}(H)D_{B,c}(H)}\right] .\tag{14}
$$
Here $W$ denotes the limiting law. The terms linear in sign products with just one coordinate squared vanish by sign balance.

At $\xi=\eta,\sigma=1$ we have $H=h$, $\Psi=P_*$. Each $D_{A,c}(h)$ is nonnegative. Its mean **over colors** is the empirical mean absolute deviation of $t$ from a median $z$, including ties. By interpolation this is at least $(E(t-z)^2)^{3/2}/(E(t-z)^4)^{1/2}>.38$. To see the strict bound use (2), put $x=|z|$ and consider
$$
 (.91-.12x+x^2)^3-.38^2(4.25+1.04x+6.96x^2+.24x^3+x^4).
$$
This polynomial is positive. The checker absorbs each negative odd coefficient with $x^j\le(u x^{j-1}+x^{j+1}/u)/2$ for $u=.45,1,1$ at $j=1,3,5$. Each color visits each packet once. The sum of within-packet ranges is at most $11.5$, giving color range $s_b=11.5 b/g$ on each side, with $s_1=0$. Each variance is at most $s_b^2/4$ by comparison to the midpoint. Cauchy therefore bounds the gain in (14) below by
$$
 J_b=\frac r b[1+2(.38^2-s_b^2/4)].
$$

### Sixth moment and reproduction

For the unshifted comparison write $h_3=f_*+3a_*$. For an independent uniform pair the mean numerator's second, fourth and sixth moments are bounded by
$$
 B_2=2(1.16)+2a_*^2,\quad B_4=2Y_4+8a_* h_3+6(1.16)^2,\quad
 B_6=2Y_6+12a_*Y_5+30(1.16)Y_4+20h_3^2.
$$
This uses the signed first and third family moments of $h$. A valid bound for the full numerator's sixth moment is
$$
 B_{6,b}=\min\left\{
 B_6+60B_4+720B_2+960,\ 
 B_6+30B_4+180B_2+120+\frac{480Y_4+2160(1.16)+840}{b}
 \right\}.
$$
The first uses variance four everywhere. The second pays the increase from two to four on matches only, using $(x+y)^k\le2^{k-1}(x^k+y^k)$ for even $k$ and uniform conditional marginal indices.

Writing $\mu_i=E_Q A_i$, we have $E_Q G_i=1+\mu_i+\mu_i^2/2+\operatorname{Var}_Q(A_i)/2$, hence $\log E_Q G_i\le\mu_i+\operatorname{Var}_Q(A_i)/2$. Set $V=n\mathcal C_2(A^\#,1)/2<.009725$. Then
$$
 \log Z_G\le(1-\epsilon)P_*+\tau np_*+V .
$$
Thus the original unshifted comparison bounds $E_W(U-C_6/45)-K-\log Z_G$ below by
$$
 \Delta_b^0=\epsilon P_- -\tau np_*+J_b-V-rB_{6,b}/(45G_0).
$$
Since $Z\le Z_{\rm prop}\le R_+Z_G$, (13) gives $a_P\le R_+ e^{-\Delta_b^0}$. Cancelling the common $Z$ gives $(Z/Z_{\rm prop})/a_P\ge e^{\Delta_b^0}/R_+$. The [saved output](checks.txt) reproduces the four original bounds including the $1.002008796164$ lower bound at 64.

### Shift the reference and cancel most of the variance

A [previous internal comparison](../blocks-review/README.md) already changes Gaussian means and variance for symmetric arrays. The additional step here is to cancel the first and common second Hermite coefficients analytically on the whole asymmetric event. This uses one deterministic choice of reference for every partition.

Let $B_i$ denote the unscaled coordinate polynomial of $L_0$, meaning $A_i$ at $\epsilon=\tau=0$. Under $x_i=\eta_i+Z_i$, write its centered expansion in $\mathrm{He}_1,\ldots,\mathrm{He}_4$ with coefficients $\alpha_i,\beta_i,\chi_i,a_0$. With $j$ an independent uniform opposite-family index,
$$
\begin{aligned}
 \alpha_i&=4a_0\left[E_j\{(h_i+h_j)^3+6(h_i+h_j)\}-DT\right],\\
 \beta_i&=6a_0[E_j(h_i+h_j)^2+2],\qquad \chi_i=4a_0(h_i+a).
\end{aligned}
$$
These follow by expanding the fourth power with one free Gaussian. Put $\beta=n^{-1}\sum_i\beta_i$ and take $\xi_i=\eta_i+\alpha_i$, $\sigma=1+\beta$. In each family $\alpha_i$ increases with $t_i$. Each color has as many upper-half as lower-half indices, so the signed average of the shifts $\alpha_i$ is nonnegative within each color. The common mean shift cancels in that signed average. It follows that every $D_{A,c}(H)\ge D_{A,c}(h)\ge0$ and likewise on B. As $\sigma\ge1$, the gain in (14) remains at least $J_b$.

The function $\Psi$ is jointly convex as an expectation of fourth powers of affine functions. At $(\eta,1)$ its mean gradient is $\alpha$ including the common subtraction $-DT$, and its scale derivative is $2\sum_i\beta_i$, by differentiating the Gaussian fourth moment. Also
$$
 K=\tfrac12\sum_i\alpha_i^2+\tfrac n2[(1+\beta)^2-1-2\log(1+\beta)]
 \le\tfrac12\sum_i\alpha_i^2+n\beta^2
$$
by $\log(1+\beta)\ge\beta-\beta^2/2$. Consequently
$$
 \Psi(\xi,\sigma)-K\ge P_*+\tfrac12\sum_i\alpha_i^2+n\beta^2. \tag{15}
$$
This gain cancels the corresponding part of the upper bound on $\log Z_G$. Specifically convexity of the squared norm for centered variables gives
$$
 \operatorname{Var}_Q A_i\le (1-\epsilon)\operatorname{Var}_Q B_i+
 \tau^2\operatorname{Var}_Q(x_i^2)/\epsilon .
$$
By Hermite orthogonality the half-variance of $B_i$ is $\alpha_i^2/2+\beta_i^2+3\chi_i^2+12a_0^2$. Subtract (15). The two family means of $\beta_i$ coincide since both average the same cell second moment. Within a family $\beta_i$ is $6a_0(h_i+a)^2$ plus a constant. Set $e=(2\rho^2-1)m_*$ so $h_i+a=t_i+(2\rho^2-1)m$ and
$$
 y_2=1.16+2em_*+e^2,\quad
 y_4=4.25+4e(.26)+6e^2(1.16)+4e^3 m_*+e^4.
$$
Using $\sum(\beta_i-\beta)^2\le36na_0^2 y_4$ and $\overline{\eta^2}\le1.16$ bounds the uncancelled expense by
$$
 V'=na_0^2(36y_4+48y_2+12)+n\tau^2(2+4\cdot1.16)/(2\epsilon)<.000746 .
$$

For the sixth moment, put $H_m=5.78$ and
$$
\begin{aligned}
 A_m&=4a_0[H_m^3+3a_*H_m^2+(3\cdot1.16+6)H_m+h_3+6a_*+D(2f_*+6a_*p_*)],\\
 B_m&=6a_0(2+2\cdot1.16+2a_*^2),\\
 c&=2(1+D)(A_m^4\,2V/n)^{1/6}+2B_m15^{1/6}.
\end{aligned}
$$
Indeed $|\alpha_i|\le A_m$, $\beta\le B_m$ by expansion. On **each** family $\overline{\alpha_i^2}\le2V/n$ by Hermite orthogonality and the common coefficient bound $A^\#$ on $B_i$. Hence its sixth norm is at most $(A_m^4\,2V/n)^{1/6}$. The change in the full numerator has sixth norm at most $c<.023982$ by (1), Minkowski and the unit Gaussian sixth moment 15. Use the same color noises for this comparison.

Finally the unshifted $B_{6,b}$ can itself be reduced by at least $20z_\Sigma+380u_\Sigma$ of §5. In $B_4$ retain the deficits $z_i$ in $Y_4$ since $h_4^+\le Y_4$ and $u_i$ in $1.16$. In $B_6$ do the same for each fourth-times-second product, reducing the second factor first. Leave the exceptional match term unchanged. The smaller of the two sets of available coefficients is bounded below by
$$
 30+15(p_--1)>20,\qquad
 180+180(p_--1)+15Y_4>380.
$$
Both alternatives in the minimum therefore admit the same subtraction. Applying $\Phi_c$ preserves the reduction as in (10). Equations (9), (13)–(15) now give
$$
 \Delta_b=\epsilon P_\dagger-\tau np_*+J_b-V'-\frac r{45G_0}\Phi_c(B_{6,b}),
 \qquad a_P\le R_+e^{-\Delta_b},\qquad
 \frac{Z/Z_{\rm prop}}{a_P}\ge e^{\Delta_b}/R_+ .
$$

| Maximum block size | Acceptance below | Relative acceptance above |
|---:|---:|---:|
| 1 | .282313 | 3.5421 |
| 16 | .931054 | 1.0740 |
| 32 | .968366 | 1.0326 |
| 64 | .987673 | 1.01248 |
| 128 | .997658 | 1.00234 |

At 128 only the ratio establishes the ordering. The comparison includes arbitrary smaller blocks and singular block laws. Independence after an arbitrary change of coordinates or selection among several proposed samples would require separate arguments.

## 8. Priority, limitations and a falsifier

**Closest prior work.** [Nygren and Nygren, JASA 2006](https://www.jstor.org/stable/27590791) already use likelihood-subgradient mixtures for independent Bayesian rejection draws, including the logit setting. [Nygren's current account](https://cran.ms.unimelb.edu.au/web/packages/glmbayes/vignettes/Chapter-A08.html) describes its Gaussian-model envelope bound, exponential in dimension. [Cui and Dolgov, §3 and Remark 5](https://link.springer.com/article/10.1007/s10208-021-09537-5) give squared tensor-train conditionals and explicitly discuss scalar rejection. Across a cut the binomial theorem gives rank at most $j+1$ for a sum raised to degree $j$, so the suffix recursions alone are a special case. [Chan's 2026 preprint](https://arxiv.org/abs/2608.21619) constructs independent exact rejection draws with explicit acceptance control via transition twists for scalar Gaussian state dynamics. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) address crossed logistic models with scalable penalized quasi-likelihood estimation.

For the converse, [Lapidoth and Pfister](https://arxiv.org/pdf/1607.02330) study Rényi optimization over product distributions on two finite alphabets. [Kumar and Koller](https://ai.stanford.edu/~pawan/publications/KK-NIPS2009.pdf) optimize worst density ratios over mixtures of trees. The marginal inequality in (13) is elementary weak duality. The [earlier packet argument](../sums/blocks.md), [Gaussian comparison](../blocks-review/README.md) and [asymmetric extension under review](../sums-review/README.md) supply direct internal precedents.

I found no corresponding finite crossed-logistic theorem combining uniform high acceptance, accounted scalar work, and separation from **all** fixed block products in these sources. This targeted check cannot establish worldwide priority. The most defensible contribution is the combination of the quartic reduction with exact rare corrections and a matching finite comparison on a high-probability event. The contact lower bound alone is too specialized to support the broader claim.

**Usefulness and publication fit.** The margin event tolerates distinct skewed families. The signal used for its probability certificate has very small effects, the design is complete, the prior variance is known, and an independent vector's scalar work includes degree-bounded mixture arithmetic. These limitations matter for practical Bayesian computation. The finite theorem plus the structural converse warrants a leading-journal theory submission in my judgment. A paper confined to implementation or the improved decimals belongs in a specialist venue. The strongest next proof would extend the same-event separation and linear expected sampling work to a fitted transformation with nonvanishing true effects, accounting for the fit.

**Falsifiers.** The old common-shift example in §3 is an actual failure of a specific claimed inequality. For the current stronger result, one feasible array satisfying (2) with $Z/Z_G\le .99585118927$ would contradict §5. A single fixed-coordinate product of blocks of at most 64 components with valid unchanged-output acceptance at least $.987673$ would contradict §7. A valid shared-label mixture or a sampler operating after rotation does not meet that falsifier. A violation of the polynomial identity (3), a missed label normalization or an uncharged scalar restart would separately invalidate the corresponding proof step.

## Reproduction

Run `python3 -B check.py` here and compare stdout to [checks.txt](checks.txt). [The checker](check.py) reads no other project files and uses only the Python standard library. The symbolic residual uses sparse rational arithmetic, the margin audit uses cumulants, and the sharpened probability calculation uses an exact integer generating-function recurrence. Decimal intervals at 50 significant digits use directed addition, multiplication and division. Square roots and exponentials are correctly rounded to nearest and then padded by adjacent representable numbers on both sides. Sixth roots use exact rational bisection. The identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ uses the first 40 alternating terms with the next term bounding the remainder. Displayed intervals are rounded outwards.

The program checks strict inequalities and compares all coefficients of (3). Its numeric intervals enclose **bounds**, not measured frequencies or the exact sampler acceptance. The analytic domination, simulation law, local rank, moment inequalities and marginal coupling are written proofs. There is no claim of formal verification or a production implementation.

