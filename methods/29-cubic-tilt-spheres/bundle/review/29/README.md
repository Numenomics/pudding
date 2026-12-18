# Independent logistic draws after a cubic correction

**Referee report on [Numenomics/papers #29](https://github.com/Numenomics/papers/issues/29) · Pursue for a specialist venue, with a different main theorem.**

The [archived claim](../../../tensor-cuts/explorations/ISSUES.md#29--independent-logistic-draws-by-sampling-the-cubic-tilt-on-spheres) survives within its stated classes. A simple sign correction using a normalized Gaussian direction matches both asymptotic orders. The more interesting obstruction appears one order higher in the Taylor expansion.

* **New separation.** There are flat-prior logistic posteriors with $n\asymp d^2$ and exactly the same pure trace cubic structure for which **every** fixed proposal with density depending only on the radius and at most $(1-\epsilon)d$ arbitrary linear projections has acceptance at most $\exp(-c_\epsilon d)$. This includes the issue's angular proposal on this family. An additional arbitrary sign selection can at most double the ceiling. A mixture indexed by observation rows has acceptance bounded away from zero. The result concerns rejection using a fixed proposal, not independent simulation in general.
* **A practical consequence.** On eight new 32-dimensional Gaussian designs the mixture cut median fit CPU from 538 to 91 ms and raised pooled acceptance from 69.7% to 75.6% against the original local angular rule. Including setup, the median cost was 0.296 versus 0.489 ms per independent return for a batch of 2,048 attempts. Reusing an existing fit reverses that result. At 64 dimensions with only 3,000 observations the mixture returned zero.
* **Strongest rebuttal.** On the new two-basis family, a specialized logit-beta proposal beats the row mixture. At $d=257$ the beta method returned 2,042 of 2,048, the row mixture 1,958. A second beta construction works for any unit-norm tight frame in the theorem. Neither requires evaluating an angular mixture. The example establishes a limitation of symmetry in the proposal, not a difficult posterior for all methods.

All statements about exact laws and domination assume real arithmetic. Saved numerical bounds, tests and timings use float64. No interval certificate or exact digital RNG is claimed.

## 1. Audit of the original separation

I used the [original proof](../../../tensor-cuts/explorations/angular/proof.md), [implementation](../../../tensor-cuts/explorations/angular/tilt.py) and [local refinement](../../../tensor-cuts/explorations/angular/local.py). Write $f(z)=\exp[-V(z)]$ in whitened coordinates about a fitted center with $V(0)=0$, gradient $g$ and $\|V''(0)-I\|_{\rm op}\le 2q$. Set $r=\|z\|$, $u=z/r$, $h_i=\|v_i\|^2$ for whitened rows and $w(t)=\sigma(t)\sigma(-t)$. The third derivative is $T=\sum_i w'(t_i)v_i^{\otimes 3}$. Its linear trace part is $(\ell^\top z)r^2$ with $\ell=3\sum_i h_i w'(t_i)v_i/(d+2)$. Contracting the symmetrization of $\ell\otimes I$ verifies this coefficient. For the trace-free residual $H$, $H[u,u,u]=u^\top{\rm flat}(H)\operatorname{vec}(uu^\top-I/d)$. Thus $A=\sqrt{1-1/d}\|{\rm flat}(H)\|_{\rm op}/6$ is valid.

Writing $a=-\ell/6$, $w''=w(1-6w)\in[-1/8,1/24]$ gives

$$
\log f(ru)\le -r^2/2-rg^\top u+r^3a^\top u+qr^2+Ar^3+r^4Q(u),
\qquad Q(u)=\sum_i b_i(v_i^\top u)^4 .
$$

Globally $b_i=1/192$. The lower log bound reverses the $q,A$ terms and uses $-\sum_i(v_i^\top u)^4/576$. Locally on $r\le R_0$, use $b_i=\int_0^1 3(1-s)^2[m_i(s)(6m_i(s)-1)]_+\,ds/24$ where $m_i(s)=w((|t_i|-sR_0\sqrt{h_i})_+)$. The derivative remainder weights place more mass near the endpoint than the value weights $4(1-s)^3$. The integrand in brackets is nondecreasing. Right endpoint sums integrating the weights exactly are conservative for both bounds. A tangent-only row contributes zero to the upper log remainder and at worst $-(v_i^\top z)^2/8$ to the lower. Its score stays in $g$. The original lower bound on $Z=\int f/(2\pi)^{d/2}$ follows by Jensen under a standard Gaussian,

$$
Z\ge\exp(-J),\qquad J=qd+\sum_{\rm kept}h_i^2/192+\sum_{\rm tangent} h_i/8.
$$

The fourth-power Gram calculation is valid by expanding $v_iv_i^\top=h_i I/d+B_i$, bounding the cross term by a largest eigenvalue, and using $\|uu^\top-I/d\|_F^2=1-1/d$ on the squared residual. It is the expensive step.

**Directional identity.** At tilt length $\kappa$, the archived Poisson mean is $\lambda=\kappa^2/(2d)$. The shifted beta density relative to the uniform squared axial projection contributes $x^{2j}(d/2)_j/(1/2)_j$ with rising factorials. Multiplying by $(d/2)^j/(d/2)_j$ and the Poisson probabilities leaves $e^{-\lambda}(\kappa x)^{2j}/(2j)!$. Summation gives a cosh. The sign rule contributes $e^{\kappa x}/\cosh(\kappa x)$, exactly as required. Retrying just the direction after rejecting the joint draw would change the radius law.

### Original four-wise design

For $d=2^m$, $n=10Md^2$, $h=3n/40$, the sign labels $(j,j^3)$ give the needed moments. Two distinct labels' sum determines the unordered pair because the nonzero sum and the sum of cubes determine the product in characteristic two. Including label zero in the pair argument excludes triples. This use of codes for moments is classical, see [Kuperberg](https://arxiv.org/abs/math/0402047). Directly using the second and third moments at first coefficient $\log 3$ gives unwhitened Hessian $\operatorname{diag}(h,3h,\ldots)$ and $T[z,z,z]=-z_1 r^2/(2\sqrt h)$. The fourth moment of the sign projection on $v=z_{2:d}$ is $3\|v\|^4-2\sum v_j^4$. Substitution gives $\sum_i(v_i^\top z)^4\le 2nr^4/(5h^2)$, hence $Q\le B=10/(27n)$. Put $\gamma=1/(12\sqrt h)$.

For $R=1.5\sqrt d$ the original single-shell charge is $BR^4+\gamma^2 R^6/(2d)=O(d^2/n)$. Convexity at the boundary gives a slope $s=R-3\gamma R^2-4BR^3$. Since $s-(d-1)/R\gtrsim\sqrt d$, the exterior radial mass after removing this charge is bounded by

$$
\frac{R^{d-1}e^{-R^2/2}}{[s-(d-1)/R]\,2^{d/2-1}\Gamma(d/2)}=e^{-\Omega(d)}
$$

by the tangent bound on $\log r$ and Stirling. On any central $\chi_d$ interval $r=\sqrt d+O(1)$ a radial envelope must cover $z_1=r$ by continuity, paying at least $\exp(\gamma r^3-Br^4/3)$ relative to the Gaussian. This proves the claimed fixed-$M$ comparison.

**Reflection about an optimized center.** Assume $d^3/n\to0$, $\log n=o(d)$. Let $\phi$ denote the standard normal density and $P$ the normalized posterior. On $r\le R$ the log perturbation is uniformly $o(1)$. The integrated second-order error is $O(\gamma^2 E[Z_1^2\|Z\|^4]+B E\|Z\|^4)=O(d^2/n)$ for a standard Gaussian vector $Z$. The same exterior bound and Gaussian polynomial tails justify truncation and normalization. In $L^1$,

$$
p(z)=\phi(z)(1+\gamma z_1\|z\|^2)+O(d^2/n+e^{-\Omega(d)}).
$$

For $S_m z=2m-z$, Gaussian reflection TV is $2\Phi(\|m\|)-1$. Triangle inequalities and the value at zero restrict the search to $\|m\|=O(\gamma d)$. A Gaussian translation costs an integrated second-order remainder $O(\|m\|^2)$. For the cubic times $\phi$, the directional $L^1$ derivative is bounded by $E[\|Z\|^2+2|Z_1 v^\top Z|+|Z_1(v^\top Z)|\|Z\|^2]=O(d)$ uniformly over unit $v$ by Cauchy–Schwarz. This makes the translated error uniform over those centers. Subtract the reflection, remembering the TV factor $1/2$. Convexity and symmetry remove $m_{2:d}$. Size-biasing by $|Z_1|$ changes the squared radius to $X\sim\chi^2_{d+1}$. The optimized leading term is

$$
\min_m E|\gamma Z_1\|Z\|^2-m^\top Z|
=\gamma\sqrt{2/\pi}\,E|X-b|
=4\gamma\sqrt{2/\pi}\,b f_X(b)
\sim \frac{2\sqrt{2d}}\pi\gamma ,
$$

where $b$ is the median. Integrating the gamma density by parts gives the penultimate equality. The CLT, convergence of standardized medians and bounded second moments give the asymptotic. The remainder is $o(\gamma\sqrt d)$ under these growth conditions. Any centrally symmetric envelope dominating $p$ dominates $\max(p,S_m p)$, with mass $1+\mathrm{TV}(P,S_mP)$. This is tight for envelope mass. The rejection floor is $\mathrm{TV}/(1+\mathrm{TV})$. The claimed separation is correct only when the proposed point is returned unchanged and the center is fixed across attempts.

### A sign correction already matches both orders

For $R$ as above put $\eta=\gamma^2R^6/d$. For $r\le R$,

$$
\cosh(\gamma r^3 u_1)\le e^{\gamma^2 R^6u_1^2/2}
\le (1-\eta u_1^2)^{-d/2}.
$$

Normalize a Gaussian with variance $(1-\eta)^{-1}$ on axis one and unit variance elsewhere. The right side has integrated mass $(1-\eta)^{-1/2}$ against uniform sphere measure. Keep its sign with probability $\sigma(2\gamma r^3 u_1)$, else negate the whole direction. This multiplies the even density by $e^{\gamma r^3u_1}/\cosh(\gamma r^3u_1)$. Add the same $BR^4$ and exterior with frozen tilt. Here $\eta\le0.106/M$, so the integrated overhead is again $O(d^2/n)$ and the same rejection orders follow. Sign selection applied to a purely radial proposal by itself can increase the density by at most two and would fail at fixed $M$.

This construction combines the [Kent–Ganeiber–Mardia angular central Gaussian envelope](https://doi.org/10.1080/10618600.2017.1390468) with sign selection. [Peiretti and Kasprzak, Appendix F.1, pp. 74–75](https://arxiv.org/pdf/2612.12017#page=75) already combine angular Gaussian proposals and logistic sign flips in their local rejection algorithm. Their Algorithm 1 samples a **skew-cosh approximation**. I use the bound above with an exterior and rejection against the full target. The measured sign arm is this adaptation, not a replication of their full partition search.

## 2. A cheaper envelope that preserves the individual row directions

The issue pays for a worst direction in $Q$ after removing a trace. Instead, bound **the exponential** using a mixture. This preserves the small angular volume occupied by an extreme direction. [Implementation](sampler.py) · [Raw trials](trials.csv) · [Summary](summary.csv).

Form $D=\sum_i b_i h_i v_i v_i^\top$ and take $C\ge\lambda_{\max}(D)$, $C>0$. For each nonzero row use $f_i=v_i/\sqrt{h_i}$ and $\omega_i=b_i h_i^2/C$. Complete $\sum_i\omega_i f_i f_i^\top=D/C$ to $I$ using the eigenvectors and eigenvalues of $I-D/C$ as extra rows and weights. Let $I_i$ be one for real rows, zero for these extra rows. Then

$$
p_i(u)=\omega_i(f_i^\top u)^2,\quad \sum_i p_i(u)=1,\qquad
Q(u)=C\sum_i p_i(u) I_i(f_i^\top u)^2 .
$$

In a shell with upper endpoint $b$ write $P=(d+2)/2$, $e=a/\|a\|$ (arbitrary when $a=0$), $\tau=Cb^4/P$, $\eta=\|a\|^2 b^6/(2P)$ and $x=r^3a^\top u$. For $\eta+\tau<1$, Jensen and $e^{Pt}\le(1-t)^{-P}$ give the key inequality

$$
e^{r^4 Q(u)}\cosh(x)
\ \le\ \sum_i \omega_i (f_i^\top u)^2
  \left(u^\top \Omega_i u\right)^{-P}=:H_b(u),\qquad
\Omega_i=I-\eta ee^\top-\tau I_i f_i f_i^\top .
$$

The power $P$ includes the **extra one** from the squared projection. For $c_i=1+\eta(f_i^\top e)^2/(1-\eta)$ and $l_i=1-\tau I_i c_i$ the integrated mass of component $i$ is

$$
M_i=\frac{\omega_i}{d\sqrt{\det\Omega_i}} f_i^\top\Omega_i^{-1}f_i
=\frac{\omega_i c_i}{d\sqrt{1-\eta}\,l_i^{3/2}}.
$$

To see this, integrate $(f_i^\top y)^2 e^{-y^\top\Omega_i y/2}$ in polar coordinates and divide by the standard Gaussian radial integral. The extra radial moment is $d$. For sampling choose $i$ proportional to $M_i$. With $W=I-\eta ee^\top$ and $v=W^{-1/2}f_i/\sqrt{c_i}$, start with a standard Gaussian. Replace its component along $v$ by a fair sign times $\sqrt{\chi^2_3/l_i}$, apply $W^{-1/2}$ and normalize. This draws exactly from the quadratic size bias of the corresponding Gaussian, since in the intermediate coordinates the precision is $I-(1-l_i)vv^\top$ and the weight is proportional to the squared axial coordinate.

Apply the sign flip using $x$ from the **actual radius**. The resulting inner envelope, relative to $r^{d-1}\,dr$ and uniform angles with the common surface constant suppressed, has exponential factor

$$
e^{-r^2/2+b\|g\|+qb^2+Ab^3}\ H_b(u)\ e^x/\cosh(x).
$$

Its radial mass uses $\sum M_i$ because the sign multiplier averages to one under an even measure. Draw truncated chi radii. Beyond $R$ freeze everything at $R$ and multiply by $e^{-s(r-R)}$ with positive lower bound $s$ on the outward derivative of $V$. One valid choice is $R(1-2q)-3(A+\|a\|)R^2-4CR^3-\|g\|$. Another, used to improve tails, is

$$
s=R\lambda_{\min}\left(\sum_i v_i v_i^\top
\frac{\sigma(|t_i|+R_0\sqrt{h_i})-\sigma(|t_i|)}{R_0\sqrt{h_i}}\right)-\|g\|.
$$

This second bound uses *all* rows, including any treated by a tangent. By evenness and radial monotonicity of $w$, its average along a segment is smallest at maximum outward displacement. Integrate the exterior as a truncated gamma with shape $d$ and rate $s$. For stability when $\eta+\tau$ is large one may replace $\eta$ by $c\eta$, $0<c\le1$, and add $1/(2c)$ to the scalar log charge, since $\log\cosh x\le |x|\le cx^2/2+1/(2c)$. The code caps the sum at .85, dropping shells with $\tau\ge.85$. The sign-only arm uses $P=d/2$, no row weights, and adds $B b^4$ to the scalar charge.

Select shells by their integrals. Accept with the ratio of the original target to the **whole** envelope at the signed point. Dividing by the sampled component alone would be wrong. Thus the accepted density is proportional to $f$, the acceptance is $Z/U$ for normalized envelope mass $U$, and the count in $N$ independent attempts stochastically dominates $\operatorname{Binomial}(N,e^{-J}/U)$. An inexpensive lower or upper log bound can settle a comparison before computing the likelihood. The mixture denominator still requires a projection pass.

**Costs.** For $S$ shell endpoints, the row mixture needs $O(nd^3+d^4+S(n+d))$ setup, including a packed $d$ by $d(d+1)/2$ cubic, its small Gram matrix and the weight tables. It needs $O(nd+d^3+S(n+d))$ storage including the rows and fixed-size tiles. The dense fourth-moment fit needs $O(nd^4+d^6)$ work and $O(d^4)$ additional storage. Either still pays for fitting and whitening. Evaluating $H_b$ costs $O(nd)$ per attempt. It can cost more than the likelihood calls it saves. With an analytic trace and no residual, the cubic construction drops out.

**A sufficient regime beyond codes.** If the whitened score and Hessian errors cost $O(1)$ on the ball, $Ad^{3/2}=O(1)$, $\|a\|d=O(1)$, $J=O(1)$, and for fixed $R=c\sqrt d$, $c>1$, both $\eta+\tau\le1-\delta$ and $4CR^2\le 1-c^{-2}-\delta$ hold with fixed $\delta>0$, then the single-shell mixture has acceptance bounded below. Indeed $\sum\omega_i=d$, the $M_i$ sum to $O_\delta(1)$, and the exterior has exponentially small relative mass by the preceding tangent bound. These are checkable sufficient conditions. I do not have a probability theorem for fitted Gaussian designs.

## 3. A different separation on paired logistic designs

Let $p=d-1\ge 2$, $p\le K\le2p$, and choose $K$ unit slope vectors $a_j$ with $\sum_j a_j a_j^\top=(K/p)I$. For each $\pm\sqrt p\,a_j$, use four observations with first feature one (three successes) and six with first feature zero (three successes). Repeat each block $m=Mp$ times, $M\ge1$ an integer. This gives $n=20MKp$ with a flat prior. Examples are two orthonormal bases, or the $p+1$ directions of a regular simplex. Both are nonproduct examples in the tested coordinates.

The score is zero at $(\log3,0)$ and the unwhitened Hessian is $\operatorname{diag}(h,3h,\ldots)$ with $h=3n/40$. In whitened coordinates $z=(z_1,v)$, the predictor displacements are $z_1/\sqrt h\pm x_j$ for the first group and $\pm x_j$ for the second, where $x_j=\sqrt{p/(3h)}a_j^\top v$. Antipodal symmetry and the second moment suffice for the same cubic $-\frac{1}{2\sqrt h}z_1\|z\|^2$ as before. No fourth-moment matching is required.

**Upper envelope.** With global quartic weights, put $k=n/(192h^2)$. The first diagonal entry of $D$ is $C=.4k(1+p/3)$ and all slope eigenvalues are $k(.4+p/3)/3\le C$. Also $J=k[.4(1+p/3)^2+.6(p/3)^2]$. Here $A=q=g=0$ (with $g$ a vector), $\|a\|=\gamma$. At $R=1.5\sqrt d$, $Cd\le 1/(162M)+o(1)$, $\gamma^2 d^2\le1/(216M)+o(1)$, hence $\tau\le .0625/M+o(1)$, $\eta\le .05274/M+o(1)$. The sufficient regime above holds. The [one-shell calculation](frames.py) uses a whole Gaussian for the inner part, rejects its samples beyond $R$, and bounds the exterior radial Jacobian by its log tangent. The resulting excess radius is exponential of rate $s-p/R$. This even avoids incomplete gamma inversion.

**Lower bound for all fixed low-dimensional projections.** Suppose a proposal density depends only on $\|z\|$ and the orthogonal projection on a subspace $L$. Include the first axis in $L$, increasing the dimension by at most one. A shifted center can likewise be included at cost at most one. Put $l=d-\dim L\ge1$. I claim that at fixed $M$, for $l\ge\epsilon d$, its acceptance is at most $\exp(-\Omega_\epsilon(d))$.

1. At $z_1=0$ the log gain of a balanced pair of opposite displacements, **per observation** relative to the fitted quadratic, is
   $$
   F_w(x)=wx^2/2-\tfrac12\log(1+2w(\cosh x-1)).
   $$
   It is nonnegative for $w\ge1/6$ because $\sinh x\le x[1+2w(\cosh x-1)]$ for $x\ge0$ by comparing power-series coefficients. Both $w=3/16$ and $1/4$ qualify. Moreover $F_{1/4}(x)=x^2/8-\log\cosh(x/2)\ge x^4/240$ for $|x|\le1$. Integrate the second derivative of $y^2/2-\log\cosh y$, namely $\tanh^2 y$, using $\tanh y\ge y-y^3/3\ge11y/12$ on $[0,1/2]$. The radius cap ensures $|x_j|\le1$ for every $j$.
2. At $z_1=0$ the derivative of the log likelihood along the first coordinate is nonnegative for each paired block. The average of $\sigma(\log3\pm x)$ is at most $3/4$, by the logistic formula. The first-direction curvature of $V$ is at most $.4n/(4h)=4/3$. Thus for $0\le z_1\le 1$ and $r\le R$,
   $$
   \log f(z)+r^2/2\ \ge\ 12Mp\,x_j^4/240-z_1^2/6
   \ \ge\ (a_j^\top v)^4/(1620Mp)-1/6
   $$
   for **each** $j$. The second inequality uses $K\le2p$.
3. For any fixed visible projection and residual length $\rho$, choose $j$ with $\|P_{L^\perp}(0,a_j)\|\ge\sqrt{l/p}$, which exists by the frame identity. Orient the residual parallel or antiparallel to this projection to reinforce the visible part. Then $|a_j^\top v|\ge\rho\sqrt{l/p}$. The envelope is constant on that residual sphere and must cover the maximum by continuity of the target, even under almost-everywhere domination. This follows by conditioning the Gaussian reference on the visible projection and residual length.
4. The Gaussian probability of $0\le z_1\le1$, $\rho\ge.95\sqrt l$, $r\le R$ is at least
   $$
   P_*=(\Phi(1)-1/2)\Pr(\chi_l^2\ge .95^2 l)-\Pr(\chi_d>R).
   $$
   Hence any such envelope has relative mass at least $P_*\exp[.95^4 l^4/(1620Mp^3)-1/6]$ when $P_*>0$. Divide the row envelope's upper bound on $Z$ by this mass for the acceptance ceiling. For proportional $l$ the exponent grows linearly and $P_*$ stays positive. Even a data-dependent **fixed** choice of $L$ is covered. Arbitrary post-selection of $z$ versus $-z$ is bounded by the sum of the two proposal densities, still a function of $r,P_L z$ with integral two.

The issue's pure trace tilt, radial shells, rank-one shifted Gaussian and the sign-only adaptation all belong to this restricted class here. So does the first polynomial map from [Katsevich and Katsevich, §8.2, equations 8.19–8.21](https://arxiv.org/pdf/2602.23151#page=33) if its pushforward is used directly as the proposal. Its Gaussian shift is axial and $T[y,y,\cdot]$ is a linear combination of $\|y\|^2e_1$ and $y_1y$, so the map commutes with every orthogonal transformation fixing axis one. The same holds for invariant truncation and invariant tail repair. Their Theorem 8.3 is an approximation in TV. This argument places no lower bound on that TV. Higher-order or noninvariant maps, randomly selected subspaces with a noninvariant mixture density, and changes of candidate beyond a sign can escape.

[Saved bounds and simulations](frames.csv) use the standard basis together with the normalized Sylvester–Hadamard basis, $K=2p$, $M=1$. At $p=256$ the floor is 0.94555 with 1,958 observed returns in 2,048. At $p=16{,}384$ the calculated floor is 0.94575 and the axial ceiling is $\exp(-6.94284)<0.000966$. For $l=p/2$ that same small ceiling is first seen on this grid at $p=262{,}144$. **Rows above $p=256$ are analytic formulas only.** The constants are too weak to imply a spectacular finite gap at the sizes simulated.

## 4. Try to beat the proposed method using the same design information

The repetition and pairing allow stronger controls. Here $b=\log 3+z_1/\sqrt h$ denotes the actual first coefficient, $\delta=b-\log 3$, $D_b=\log(1+e^b)-\log4-.75\delta$, and $w=w(b)$. The likelihood relative to the mode is exactly

$$
f(z)=e^{-8mK D_b}\prod_{j=1}^K
 [1+4w\sinh^2(x_j/2)]^{-4m}\cosh(x_j/2)^{-12m}.
$$

Concavity of $\log$ gives $\log(1+4w\sinh^2 y)\ge 8w\log\cosh y$. Define $q=m(12+32w)$ and
$$
Z_s(q)=\int_{\mathbb R}\cosh^{-q}(y/(2s))\,dy
=2s\sqrt\pi\,\Gamma(q/2)/\Gamma((q+1)/2).
$$
A draw from the normalized integrand is $s\operatorname{logit}(\operatorname{Beta}(q/2,q/2))$. Multivariate logit-beta constructions have precedent, including [Bradley, Wikle and Holan](https://doi.org/10.1111/jtsa.12468). The point here is a bound for rejection back to the specified logistic likelihood.

**Two bases.** Write $F_1,F_2$ for the products of the cosh bounds in each basis. Use $F_1 F_2\le(F_1^2+F_2^2)/2$. Either square integrates to $e^{G(b)}$ with $G=p\log Z_s(2q)$ and $s=\sqrt{3h/p}$. Thus one can choose a fair basis and draw $p$ independent transformed betas. The acceptance denominator uses the average of both products. [Code](beta_control.py) · [Results](beta.csv).

**Any frame in the theorem.** Put $Q_{j,:}=\sqrt{p/K}\,a_j^\top$, so $Q^\top Q=I$, and $s=\sqrt{3h/K}$. For $U_b(y)=q\sum_j\log\cosh(y_j/(2s))$, $\nabla^2 U_b\preceq L I$ with $L=q/(4s^2)$. The bounded slope likelihood is $\exp[-U_b(Qv)]$. Lift the slope space to $y=Qv+t$, $t\perp\mathrm{col}(Q)$. With $g_\perp=(I-QQ^\top)\nabla U_b(Qv)$,

$$
U_b(y)\le U_b(Qv)+g_\perp^\top t+L\|t\|^2/2
\le U_b(Qv)+L\|t+g_\perp/L\|^2/2.
$$

Augment the true target by a conditional Gaussian on the redundant space with mean $-g_\perp/L$ and precision $LI$. This integrates to one and gives an envelope proportional to $e^{-U_b(y)}$ with log mass
$$
G(b)=K\log Z_s(q)+\tfrac{K-p}{2}\log[L/(2\pi)].
$$
Draw all $K$ transformed betas, return $v=Q^\top y$ only on acceptance. This corrects the projection, which by itself need not sample the desired density. [Code](lifted.py) · [Two bases and simplex](lifted.csv).

**First-coordinate proposal and a global check.** For either choice, put $b_0=\log3$ and $G_*=G(b_0)+G'(b_0)\delta+cD_b$. Use $c=4p$ for two bases and $c=6K$ for the lift. Here is why $G_*\ge G$ on the entire real line.

Under the normalized integrand with exponent $u>4$, the second and fourth moments of $\sinh(y/(2s))$ are $1/(u-2)$ and $3/[(u-2)(u-4)]$ by substituting $\tanh(y/(2s))$. Since $\log\cosh t\le\sinh^2 t/2$, the absolute first and second derivatives of $\log Z_s(u)$ are bounded by $1/[2(u-2)]$ and $3/[4(u-2)(u-4)]$, respectively, using the expectation and variance identities. For $u=q$, $|u'|,|u''|\le32mw$, $u\ge12m$. With $w\le1/4$, the chain rule gives a bound of $[32/20+3\cdot32^2/(16\cdot10\cdot8)]w=4w$ for the second derivative in $b$. For $u=2q$ the bound becomes $[64/44+3\cdot64^2/(16\cdot22\cdot20)]w<4w$. The additional term in the lift has second derivative at most $(K-p)32w/24$. Thus $G''\le cw=cD_b''$, proving the tangent inequality. The proposal in $b$ proportional to $\exp(-8mK D_b+G_*)$ is logit-beta with shapes
$$
A_0=.75(8mK-c)+G'(b_0),\qquad B_0=.25(8mK-c)-G'(b_0).
$$
Both are positive for $p\ge2$ by the same first-derivative bounds. The relative envelope mass is
$$
U=e^{G(b_0)}\sqrt h\,\mathrm B(A_0,B_0)/
 \left[.75^{A_0}.25^{B_0}(2\pi)^{d/2}\right].
$$
The extra charge on the conditional density is $\exp(G_*-G)$. Reject against the full joint target including its auxiliary Gaussian when applicable. For fixed $M$, $G(b_0)=p\log(2\pi)/2+O(K/m)$ by the gamma ratio expansion and $G'(b_0)=O(K)$. Stirling's formula for the beta term gives a bounded remaining log cost since $h\asymp mK$ and $K^2/(mK)=O(1)$. Both controls therefore also have order-one acceptance.

At $p=256$, $M=1$, all arms below used grouped observations, 16 batches of 128 and a fresh fit. Times are single runs on a shared host.

| Design and method | Lower bound | Returned | Fit + draw CPU, s |
|---|---:|---:|---:|
| Two bases, row mixture | .94555 | 1,958 | 1.595 |
| Two bases, projected beta with correction | .96751 | 2,003 | .991 |
| Two bases, fair basis beta mixture | .98885 | 2,042 | .572 |
| Simplex, projected beta with correction | .97731 | 2,040 | .494 |

These controls need very specific paired binomial counts. The projected beta control handles a simplex without an orthogonal partition. I have no reason to infer good acceptance from it for general unpaired rows.

## 5. Ordinary designs and failures

[Experiment driver](experiment.py) · [All 90 fitted runs](trials.csv) · [Recomputed medians](summary.csv) · [Run log](run.log). The eight new seeds 71401–71408 use the [archived generator](../../../tensor-cuts/explorations/angular/models.py), 3,000 rows, an intercept and iid Gaussian features, logistic coefficients equally spaced from $-.9/\sqrt d$ to $.9/\sqrt d$. The strong signal multiplies that vector by six. Leverage multiplies the second feature by 30 on six rows. Only the leverage case permits tangents for squared lengths above six times the median, in all rejection arms. Wells uses the [two-parameter design](../../../tensor-cuts/explorations/logit/check.py). MNIST uses the [60,000 local training images](../../../apin/upstream/posteriordb/posterior_database/data/info/mnist.info.json), 31 standardized cosine features and intercept. Class labels are parity or zero versus the rest. No predictive accuracy assessment is implied.

Each run fits from zero with seven Newton steps plus a final evaluation. It charges whitening, the local 32-panel bound, all proposal tuning, sample generation, evaluation and failures. Preprocessing, Python imports and CSV writing are excluded. Arms run in randomized order with separate fixed random streams. The dense and cheap arms use 64 equal inner bins with the archived radius scan capped at $\sqrt d+4$. The shifted method takes the archived inflated-axis Gaussian and tail with a corrected lower squeeze for local weights and tangent rows. The sign and row arms use shell widths of .125 except at the origin and scan all endpoints from $\sqrt d$ to $\sqrt d+4$. Cheap uses the same $D$ as the mixture, $Q\le C$ uniformly and the original angular rule. Cheap and rows also have the chord slope. Consequently the comparison is between complete implementations. The analytic separation isolates the effect of directional coverage more cleanly.

| 32D regular, eight designs | Pooled acceptance | Median fit ms | Median production ms | Median cold ms/return | Median warm ms/return |
|---|---:|---:|---:|---:|---:|
| Local dense, issue's Poisson tilt | 69.68% | 538 | 164 | .489 | .114 |
| Same dense bounds, Gaussian direction with sign | 70.02% | 544 | 171 | .500 | .120 |
| Dense shifted Gaussian | 48.50% | 571 | 124 | .711 | .126 |
| Cheap uniform quartic | 17.42% | 84 | 205 | .813 | .586 |
| Row mixture | 75.59% | 91 | 369 | .296 | .237 |
| Trace-shifted independence Metropolis | dependent states | 13 | 247 | .127 | .121 |

Cold includes one whole fit for 2,048 attempts. Warm excludes setup. Both are medians of individual run cost per returned point. Metropolis starts from a proposal, retains repeats and has no burn-in charge. It is only a cost reference. There is no effective sample size or error-per-second conclusion. For fixed design the dense, sign and row rejection arms have the same Jensen numerator. The ratio of their lower bounds is therefore the **exact ratio of their ideal acceptance probabilities** up to numerical evaluation. Across all eight designs the sign/dense ratio is 1.00009–1.00021 and rows/dense is 1.08008–1.08841. This comparison does not rely on Monte Carlo noise. Median full likelihood calls were 1,329.5 for dense versus 1,293 for rows. Every row proposal also evaluated the mixture denominator.

| One run per stress case | Attempts | Dense returns | Sign returns | Row returns | Dense / row cold ms per return |
|---|---:|---:|---:|---:|---:|
| High leverage, 32D | 2,048 | 1,147 | 1,130 | 1,342 | .636 / .340 |
| Strong signal, 32D | 2,048 | 479 | 348 | 82 | 1.38 / 4.96 |
| Regular, 48D | 1,024 | 357 | 354 | 482 | 7.49 / 1.06 |
| Regular, 64D | 1,024 | 61 | 60 | 0 | 168 / infinite |
| MNIST parity, 32D | 512 | 121 | 121 | 181 | 108 / 25.2 |
| MNIST zero, 32D | 512 | declined | declined | declined | no returns |
| Wells, 2D | 8,192 | 8,174 | 8,166 | 8,171 | .00272 / .0632 |

On the 64D case **all 1,024** row attempts came from the exterior. The cheap bound on the worst derivative and the positive-definiteness cutoff force a costly tail. Similarly, 1,663 of 2,048 attempts came from the exterior under strong signal. The zero-digit row fit spent 2.28 CPU seconds before declining. Wells exposes the opposite problem. The original squeeze usually avoids touching the rows, while the mixture pays for its denominator on every attempt. These are reasons to select a route before sampling. The trials do not benchmark such a selector. The new synthetic seeds are separate from exploratory cases. The real datasets are reused from the earlier work, and single-run CPU timings are noisy.

## 6. Priority and decision

* **Correctness.** The original proof works as scoped. Sections 2–4 give proposed real-arithmetic arguments for the new claims. The checks test selected nontrivial identities independently. No electronic rounding guarantee follows from them.
* **Priority.** Independent posterior rejection for GLMs predates this study. Compare [Nygren and Nygren on likelihood subgradients](https://www.jstor.org/stable/27590791) and the [authors' implementation for normal priors](https://cran.r-project.org/web/packages/glmbayes/vignettes/Chapter-A08.html). [Local Paper 05](../../../papers/05-crown-os-star/README.md) tilts a Gaussian with affine bounds inside boxes and treats the exterior separately. Neither implementation was timed against the flat-prior targets. [Durante, Pozza and Szabó](https://arxiv.org/abs/2301.03038) already exploit third-order skew, [Katsevich](https://arxiv.org/abs/2306.07262) analyzes high-dimensional Laplace error and its signed correction, and [Pozza, Durante and Szabó](https://academic.oup.com/jrsssb/article/88/4/1181/8425622) give an optimal skewing rule for symmetric approximations. The [latter's Algorithm 1](https://arxiv.org/pdf/2409.14167#page=10) uses the exact posterior sign conditional. Our cheaper sign uses a cubic proxy and full-target rejection. [Baringhaus and Grübel](https://arxiv.org/abs/2301.03870) already study discrete spherical mixtures. The closest angular competitor is the Peiretti–Kasprzak preprint cited above. The plausible contributions are the quartic mixture, the projection lower bound and the corrected beta controls together. Priority remains open. The [OpenAI Gaussian interpolation and tensor flattening argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/jets.tex#L1-L78) motivated the archived work. That is an analogy here. No transport complexity theorem is used.
* **Usefulness.** A smaller deterministic setup buys better cold-batch performance in a specific regime, including one real classifier. The largest clear win is avoiding a large Gram matrix. A generic victory over MCMC, adaptive envelopes, optimized native code or transformed simulation has not been demonstrated.
* **Publication fit.** **Pursue for a specialist venue** such as JCGS, centered on failure of proposals retaining only a few directions, with the two beta rebuttals and the cheap general mixture as constructive alternatives. I would stop a paper whose main claim is superiority of cubic angular tilting to symmetric proposals. The sign control has the same asymptotic orders. The sharp reflection constant is useful as a supporting result.
* **Single decisive next experiment.** Predeclare a fit-selection rule, then time the first 1,000 independent draws on held-out unpaired logistic datasets with 24–96 coefficients against the best tuned dense, sign, shifted and applicable likelihood-subgradient methods under matching proper Gaussian priors. Charge all routing, retries and zero-output cases under a common time cap. If the mixture gives no reproducible gain over the best eligible cold-start alternative, drop the general performance claim. The mathematical falsifier is even simpler. A single unit vector violating the Section 2 mixture inequality under positive-definite $\Omega_i$, or a fixed low-projection dominating proposal on Section 3 with mass below the displayed lower bound, invalidates the corresponding claim.

## Reproduction

Run in this directory with the adjacent [archived logistic code](../../../tensor-cuts/explorations/angular/) and [local PosteriorDB checkout](../../../apin/upstream/posteriordb/) in place. Tested with Python 3.14.10, NumPy 2.5.5 and SciPy 1.17.0 on one CPU thread. The recorded full trial process peaked at 293,484 KiB. No downloads or build steps are required.

The fast audit recomputes all summaries and bounds, checks size-biased moments by circle quadrature, replays all five exact arms against the full likelihood on a fixture, enumerates a coded example, checks the reflection objective, reconstructs the grouped likelihood with explicit rows and probes the beta envelopes and hidden directions.

~~~bash
python3 -B -W error check.py
~~~

Full reproduction overwrites the local CSVs and timing log. Timings and last digits can vary. Run the longer experiment as a background job where appropriate.

~~~bash
python3 -B -W error -c 'import experiment,resource;experiment.run();print("peak KiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)' > run.log
python3 -B summarize.py
python3 -B -W error frames.py
python3 -B -W error beta_control.py
python3 -B -W error lifted.py
python3 -B -W error check.py
~~~
