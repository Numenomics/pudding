# Exact crossed logistic draws with unbounded effects

[Gaussian theorem](../continuous/gaussian.md) · [Core proof](../continuous/README.md) · [Perfect Gibbs input](../rectangle-review/README.md#2-a-scalar-update-that-is-exact-and-almost-a-common-quantile) · [Exact checks](check.py) · [Saved output](checks.txt)

## 1. Verdict and scope

**The arithmetic theorem survives. The specified rejection proposal is unusable.** For the unit-width bands and constants in the Gaussian theorem, every input fails the finite tests unless $g>e^{30396}$. Even when they pass, the acceptance probability per attempt is at most $\exp(-e^{7464})$. Both bounds hold on *every* data set. They are compatible with a dimension-independent positive lower bound. Section 3 proves them by removing a small amount of slack from the dual inequality.

I would **pursue the combined theorem for a leading journal** in mathematical statistics. I would stop development of the literal proposal for numerical use. The band modification by itself is a specialist contribution. The stronger result below includes a faster setup from sufficient statistics, a smaller moment requirement and a genuinely unconditional cost calculation. The essential external mathematical assumption in this review is the [perfect Gibbs result, §§2–3](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes), under separate review. I use its stated law, work and space guarantees. I do not certify its proof.

### Model and a stronger statement

Index the $g$ rows and $g$ columns by disjoint sets. Write $i\sim j$ for opposite sides and orient cells from row to column. Given true effects, the $g^2$ binary observations are independent with probabilities $p(\theta_i-\theta_j)$, where $A(t)=\log(1+e^t)$ and $p=A'$. A column effect has the reversed sign. The sampling target on **all** $2g$ coordinates has density proportional to $e^{-V}$ with
$$
 V(\theta)=\tfrac12\|\theta\|^2+
 \sum_{i\ {\rm row},j\ {\rm col}}\{A(\theta_i-\theta_j)-Y_{ij}(\theta_i-\theta_j)\}.
$$
The prior is standard normal. Let $k_i$ count row successes or column **failures**, so $\partial_i V=\theta_i-k_i+\sum_{j\sim i}p(\theta_i-\theta_j)$. Centering the truth by its overall mean preserves every probability. Denote this representative by $\theta^0$.

**Strengthening.** Fix an integer $k\ge1$ and put $\delta=1/k$, $P=1+\delta$. There is an algorithm using the margins alone, independent of any true coefficients, moment bound or generating law, with these properties.

* For every array it produces conditionally independent exact draws. Space is $O_k(g)$ excluding outputs. Setup from integer margins takes $O_k(g)$ deterministic work with the grouped construction in §8.1. The simpler version in §7 takes $\widetilde O_k(g)$. A raw array adds $O(g^2)$ to compute the margins. Here and below a tilde permits fixed powers of $\log(2g+2)$.
* For every deterministic sequence satisfying
$$
 \frac1g\sum_i e^{P|\theta_i^0|}\le D_0<\infty,                                      \tag{1}
$$
the expected cost of $m$ outputs after setup is $O_{k,D_0}(mg)$ over the observations and algorithm. Except on data of probability $O_{A,k,D_0}(g^{-A})$ for each fixed $A>0$, the same conditional work bound holds, acceptance per attempt is bounded below and full cell comparison has probability $O(1/g)$ per attempt. Positive constants may depend very badly on $k,D_0$.
* This includes independent identically distributed Gaussian effects within each side, of any fixed means and finite variances, with the same superpolynomial probability conclusion over effects and observations. Take $k=1$ for these laws. More generally the expected work bound holds for independent effects within each side satisfying $\sup_i E e^{s|\theta_i|}<\infty$ for some $s>3P$ before centering. With the compact version of the Gibbs input, $s>2P$ suffices. For these latter statements a polynomial exceptional probability suffices.

All work counts unit-cost arithmetic on reals, comparisons, exp, log, square roots, normal and uniform draws and standard numerical constants. Powers here are fixed or evaluated by exp and log. There is no posterior, quantile or integration oracle. The conclusions concern neither bit complexity nor a practical acceptance guarantee. Sections 4–8 give this modified construction. The end of §8.1 proves an acceptance ceiling below $\exp(-10^{20})$ even for these revised constants.

## 2. Audit of the original argument

Here is the common notation. At a mean-zero center $c$ set $w=p'$, $w_{ij}=w(c_i-c_j)$, $h_i=g^{-1}\sum_{j\sim i}w_{ij}$, $H=\sum_{\rm row}h_i=\sum_{\rm col}h_i$. Let $W$ have entries $w_{ij}$ across the two sides and zero within, $D_h=\operatorname{diag}(gh_i)$, $n=\mathbf1/\sqrt{2g}$, $P_0=I-nn^\top$, $u_i=\sqrt{h_i/(2H)}$. Define
$$
 R=P_0D_h^{-1/2}+nu^\top,\quad T=D_h^{-1/2}WD_h^{-1/2},\quad
 G=D_h^{-1/2}P_0D_h^{-1/2},\qquad M=I-T+uu^\top+G.
$$
Then $Ru=n$ and $R$ maps $u^\perp$ bijectively to $n^\perp$. Put $\Delta_{ij}(x)=x_i/\sqrt{gh_i}-x_j/\sqrt{gh_j}$. With $a_{ij}=c_i-c_j$,
$$
 B_a(t)=A(a+t)-A(a)-p(a)t,\quad
 \Psi(x)=\tfrac12\|Rx\|^2+\sum_{ij}B_{a_{ij}}(\Delta_{ij}(x)).
$$
The Hessian of $\Psi$ at zero is $M$. For a positive tree operator $B$, write $\mathcal B(y)=y^\top By$, $S=I+\Lambda B$, $l=-SR^\top\nabla V(c)$. The target in $y$, up to a constant, is $(2\pi)^{-g}\exp(l^\top y-\Psi(Sy))$. Return $c+RSy$. The Jacobian is constant. These formulas keep the prior-only shift.

**Tree and conditioning.** Separate signs and sides, with $b_i=\lfloor|c_i|\rfloor$, $v_i=e^{b_i+1}$. On one band of size $N$ let $P_j$ average on the occupied cells of the dyadic subdivision at depth $j$, $P_{-1}=0$, $L=\min\{j:4^j\ge N\}$. Define
$$
 B_{\rm loc}=\sum_{j=0}^L (3/8)^j(P_j-P_{j-1})+N^{-1}(I-P_L).
$$
Use $B_{\rm loc}/v_b^\gamma$ on this band. The original uses $\gamma=1$. The orthogonal differences have rank at most $2^j$. The unscaled trace is at most $1+\sum_{j\ge0}(3/4)^j=5$, and every eigenvalue is in $[1/(4N),1]$, including at $N=1$. The total trace is at most $20/(e^\gamma-1)$. The coefficient sequences on the differences are monotone before the last residual for both $B$ and $S^{-1}$. Expanding in the averages and the identity gives absolute coefficient sum at most five per block. This proves their norm bounds in every $\ell^q$ with any weights constant per band.

For a function with bandwise absolute and Lipschitz bounds $A_b,L_b$, the precise dual estimate is
$$
 \left|\sum_i f_i y_i/\sqrt g\right|\le
 \sqrt{\mathcal B(y)}
 \left[\sum_b (N_b/g)v_b^\gamma(A_b+3L_b)^2\right]^{1/2}.                 \tag{2}
$$
Indeed the unscaled squared inverse energy for $f/\sqrt N$ is bounded by $A_b^2+9L_b^2$. The nonconstant components cost $\sum_{j\ge1}4^{1-j}(8/3)^j=8$ and the residual costs $N4^{-L}\le1$ in squared Lipschitz units. Sum the inverse energies before taking a square root. A factor $\sqrt{N_b/g}$ is indispensable. Empty cells and ties need no density assumptions. After assigning leaves, upward and downward passes cost $O(g)$ since $2^L\le2\sqrt N$ on each occupied band.

Write $D=2+g^{-1}\sum v_i^P$, using $P=256$ here. The bounds $1/(4v_iv_j)\le w_{ij}\le e\,v_j/v_i$ imply
$$
 \alpha/v_i\le h_i\le\beta/v_i,\quad
 \alpha=1/(4D),\quad\beta=eD,\quad d=\alpha/(4D\beta^2),\quad M\succeq dI.      \tag{3}
$$
Indeed each side has average $1/v_i\ge1/D$. Use $w_{ij}\ge h_i h_j/(4\beta^2)$ and $H/g\ge\alpha/D$. For $z\perp u$, $t_i=z_i/\sqrt{gh_i}$ satisfies $\sum h_it_i=0$. Expanding $\sum_{ij}h_i h_j(t_i-t_j)^2$ gives $(H/g)\|z\|^2+2(\sum_{\rm row}h_i t_i)^2$. Also $Mu=u$. Within a band $|h'|\le h$ when the opposite family is fixed.

**Series.** For $s_i=\tanh(c_i/2)$ and $1\le j\le r$, the expansion of $p(a_{ij'})^j$ follows by raising $(1+s_i)(1-s_{j'})/[2(1-s_i s_{j'})]$ to power $j$. For clarity $j'$ denotes a column. Write $A^{(r)}=\sum_j p_{rj}p^j$, $C_r=\sum_j|p_{rj}|$, using $p(1-p)\partial_p$ recursively from $A'=p$. In the [Gaussian proof, §3](../continuous/gaussian.md#3-conditioning-and-smooth-factors), the power bound uses $|s|\le1-1/v_b$ and
$$
 |s|^{\max(\ell-1,0)}\le3\cdot12!\,v_b^{12}(1+\ell)^{-12}.
$$
The product rule for $(1\pm s)^j s^\ell h^{-q/2}$ consumes at most one power of $1+\ell$ and $5/2$ more powers of $v_b$. Its stated coefficient $C_f$ suffices for both the function and derivative. At $q=1$, (2) consumes the moment $1+2\cdot15=31$. At $q\ge2$ absolute summation costs $g^{1-q/2}\le1$ times $M_{q,20}(x)$, where $M_{q,a}(x)=g^{-1}\sum_i v_i^a |x_i|^q$. Multiplying the two factors and binomial coefficient gives decay $(1+\ell)^{-18}$. The integral comparison gives tail at most $2(1+\ell_0)^{-17}$ in these units. The stated weaker exponent three is safe. A single uniform geometric rate in the original global coordinate would fail as extreme logits increase.

**Tree widening and inverse.** Let $C_{r,e,f}$ denote the mixed interaction constants from the Gaussian proof or their replacements in §4. With $J_1=\sqrt{\mathcal B}$, the $r=2$ estimate at truncation zero controls the two orientations of $T$. Formula (2) applies to $\sqrt g\,u_i$ with both bounds $\sqrt{D/\alpha}$, keeping $H$ frozen. Also $G\preceq\operatorname{diag}(v_i/(g\alpha))\preceq(4D/\alpha)B$ since $N_bv_b^{1+\gamma}\le gD$. Thus
$$
 |x^\top(M-I)y|\le C J_1(x)J_1(y),\qquad
 C=2C_{2,1,1}+16D^2/\alpha+4D/\alpha.
$$
For $\Lambda=1+C+C^2/d$, $b_0=\Lambda/(1+\Lambda)^2$, the resolvent identity
$M^{-1}=I-(M-I)+(M-I)M^{-1}(M-I)$ yields
$$
 S^{-1}M^{-1}S^{-1}\preceq I-b_0 B,\qquad
 \|M^{-1}S^{-1}b-b\|_2\le C_D J_1(b),\qquad C_D=\Lambda+C/d.              \tag{4}
$$
Use $S^2-M^{-1}\succeq\Lambda B$ and $J_1(S^{-1}b)\le J_1(b)$. The inverse is only used in the proof.

In the original, $|(M-I)_{ij}|\le C_E\sqrt{v_i v_j}/g$ with $C_E=4D/\alpha$ follows by adding the bounds on $T,uu^\top,G$. Applying a row to $M^{-1}t$ gives an error bounded by $C_E\sqrt{D v_i}\|t\|_2/(d\sqrt g)$. For $t=S^{-1}b$ use $\|t\|_2\le\|b\|_2$ and $\|b\|_2/\sqrt g\le2^{1/4}M_{4,40}(b)^{1/4}$. The fourth power of the error consumes $v_i^{42}$, giving the printed $C_z=5+2C_E D^{3/4}/d$. Replacing weighted fourth moments by their maxima would lose uniformity.

**Dual and masses.** The dual argument with the sharper remainder is proved in §§3 and 6. The original gradient bound follows by squaring the two summands in its display separately with factor two, using $M_{2,1}^2\le2M_{4,40}$. Each mixed cubic has coefficient $1/2$, which absorbs the factor $\sqrt2$ from $M_{2,20}^2\le2M_{4,40}$. On the central interval odd pairing gives proposal means $O(v_i^{3/2}/\sqrt g)$ and the even and squared terms give mass errors $O(v_i^{40}/g)$ under (G3). The tails decay exponentially in $g^{1/6}$ up to polynomial factors. The product mass and squared mean norm are bounded for bounded $D$. Jensen's lower bound uses the trace estimate in §6 and $\sum_{ij}[(v_i+v_j)/g]^2=O(1)$ in the original case.

**Center, comparisons and switch.** On the original box $K_g=\max(1,\log(g)/32)$ the least weight is $\gtrsim g^{-1/16}$. The [core continuation estimate](../continuous/README.md#9-finding-a-center-from-the-data) at score $g^{3/4}$ gives $O(g^{-1/8})$. The projected step contracts on the mean-zero subspace by at most $1-2a_g$ since $(1+ga_g)/(1+g/2)\ge2a_g$. The accumulated Euclidean perturbation is $O(g^{-5/2}/a_g)$. This justifies the score test after $O(g^{1/16}\log g)$ steps, each using $O(g^{1/32}\log g)$ terms and sorting. Gaussian maxima clear the box test eventually with superpolynomial probability. The centered even-moment argument for the empirical exponential average is valid within each family, before conditioning on any fit. The logarithmic box is only used for setup.

In the fifth-order comparison the sixth-order error is at most $32 C_6 M_{6,3}(Sy)/(720\alpha^3g)$. The mixed bound and independent log-uniform threshold give reach probability $O(1/g+(1+d')^{-3})$ for the next term, without conditioning on previous ambiguous decisions. At $d_*=O(g^{1/3})$ the full comparison costs $O(g^2)$ with probability $O(1/g)$. Even on atypical passing data, (G3) bounds scalar rejection work and one complete attempt costs $O(g^2)$ in expectation. The original cap of $g$ complete attempts and the slow safeguard give a worst-data mean $\widetilde O(g^3)$ per vector. Section 8 details why this switch is unbiased. The exceptional set can be charged at exponent five. No correctness repair of the original asymptotic statements is needed under the stated Gibbs input.

## 3. A universal adverse certificate for the original constants

Use the original unit-width bands in this section. Put $D=D_*\ge 2e^{256}$. From the formulas of [§§3–5](../continuous/gaussian.md#4-inverse-bounds-and-the-cubic),
$$
 d^{-1}\ge D^4,\quad C\ge D^6,\quad
 \Lambda\ge D^{16},\quad C_D\ge\Lambda,\quad b_0^{-1}\ge\Lambda,\quad
 C_z\ge D^{27/4},\quad C_G\ge D^2 .
$$
For example $C_f\ge D^{5/2}$ is squared with an extra $D$ in $C_{2,1,1}$, and $C_E=16D^2$. Hence $C'_4\ge D^{63/2}$ and $C_*\ge D^{79}/2$. Already the quartic term of (G3) forces
$$
 g^{2/3}\ge C_* v_i^{40}\ge 2^{78} e^{20264}.
$$
This proves $g>e^{30396}$, in particular $t_0=g^{1/12}\ge2$ on passing inputs. For the [rational tree variant](../continuous/bands.py) the same calculation with $v_i\ge2$ gives $g\ge 2^{30513}$.

There is also a **uniform upper bound on actual acceptance**, independent of how loose the earlier lower bound might be. For $p=p(a)$ and $w=p(1-p)$, $B_a^*(wv)$ is the Bernoulli relative entropy at $p+wv$ relative to $p$, by solving the conjugate's scalar maximization. For $|v|\le1/2$, Taylor expansion gives
$$
 B_a^*(wv)\le \tfrac12 wv^2-\tfrac16 A'''(a)v^3+\tfrac23 w v^4.           \tag{5}
$$
Indeed the intermediate probability $r$ satisfies $r\ge p/2$, $1-r\ge(1-p)/2$. The fourth derivative divided by $24$ is at most
$$
 \frac{w^4}{24}\left(\frac{2}{r^3}+\frac{2}{(1-r)^3}\right)
 \le\tfrac23 w[(1-p)^3+p^3]\le\tfrac23 w\le1/6.
$$
In particular one may replace the original $C_0=2$ by $1$ while keeping every other proof constant fixed. Thus a second valid envelope in the **same coordinates** is the original product multiplied by
$$
 \prod_i \exp(-\Delta_* v_i^{40} b(y_i)^4/g),\qquad
 \Delta_*=8\alpha^{-2}C_z^4\ge D^{29},
$$
where $b(t)$ clips at $\pm t_0$. This comparison does not change the actual sampler.

By (G3) the original scalar factor lies between $e^{-1}\phi$ and $e\phi$ centrally, for $\phi$ standard normal. Its integral is at most $5e$ by the two tail slopes of magnitude at least $t_0/2$. Therefore under its normalized law $\Pr(1\le y_i\le2)\ge\phi(2)/(5e^2)>1/1215$. For $a_i=\Delta_* v_i^{40}/g\le1$, $1-e^{-a_i}\ge a_i/2$. Integrating the smaller envelope and dividing by the original gives
$$
 \Pr(\text{accept})\le\prod_i(1-a_i/2430)
 \le\exp(-\Delta_* e^{40}/1215)<\exp(-e^{7464}).                         \tag{6}
$$
Consequently the chance of avoiding the fallback in $g$ tries is at most $g\exp(-e^{7464})$. This is an obstruction for those explicit constants. It gives no lower bound for other proposals or for the complexity of posterior sampling.

## 4. Local series with geometric tails on both indices

For the rest of the report set $P=1+\delta$, $\delta=1/k$, $\gamma=\delta/2$, and use $D=2+g^{-1}\sum v_i^P$ computed at the fitted center. Retain the unit bands and definitions of §2 with the new $\gamma$. This preserves (2)–(4) since $1+\gamma\le P$. Use the following quantities, with $J_1$ as before,
$$
 J_2(x)=M_{2,1+\delta/2}(x),\qquad J_q(x)=M_{q,P}(x)\ (q\ge3),
 \qquad U(x)=M_{4,1}(x).
$$
In particular $J_2^2\le D U$ by Cauchy–Schwarz.

For a signed **row** band at absolute level $b$, let $m$ be its midpoint. For each of its rows and every column put $s=\tanh((c_i-m)/2)$, $t=\tanh((c_j-m)/2)$. Then $|s|\le1/4$ independently of the size of $c_i$, and $|t|\le1$. Use
$$
 p(c_i-c_j)^a=2^{-a}(1+s)^a(1-t)^a
       \sum_{\ell\ge0}\binom{\ell+a-1}{a-1}s^\ell t^\ell .                  \tag{7}
$$
Keep only pairs $b,\ell<L'$ in each derivative expansion. Let $E^{(r)}_{L'}$ denote the exact derivative matrix minus this truncation. For $r=e+f$, $e,f\ge1$ and arbitrary $x,y$,
$$
 \left|\sum_{ij}(E^{(r)}_{L'})_{ij}
 \left(\frac{x_i}{\sqrt{gh_i}}\right)^e
 \left(\frac{y_j}{\sqrt{gh_j}}\right)^f\right|
 \le C_{r,e,f} e^{-\delta L'/4} J_e(x)J_f(y).                              \tag{8}
$$

To see this, on each band the individual factor $(1\pm s)^a s^\ell h^{-q/2}$ or its column counterpart has absolute and derivative bounds
$$
 F_{aq}(1+\ell) v^{q/2}\rho^\ell,\quad
 F_{aq}=2^a(a+q+3)\alpha^{-q/2},\qquad
 \rho=1/4\ \text{on rows},\quad \rho=1\ \text{on columns}.
$$
Use $|s'|,|t'|\le1/2$ and $|h'|\le h$. In a one-family sum against $x_i^q/g^{q/2}$, bound the result by
$$
 K_{aq}(1+\ell)\rho^\ell J_q(x),\qquad
 K_{aq}=F_{aq}(4\sqrt D+D^{q/2}),
$$
with an *additional* factor $v_b^{-\delta/4}$ for the restricted row band. For $q=1$ this follows from (2) since $N_b v_b^{1+\gamma}/g\le Dv_b^{-\delta/2}$. For $q=2$ the extra weight in $J_2$ suffices. For $q\ge3$, use $v_i^P\le gD$ to obtain
$$
 g^{1-q/2}v_i^{q/2}\le D^{q/2-1}v_i^{P-\delta q/2}.
$$
These arguments require only one band restriction. For columns we use the whole family with the same midpoint and no further restriction.

The coefficient inequality
$(1+\ell)^2\binom{\ell+a-1}{a-1}\le a(a+1)\binom{\ell+a+1}{a+1}$
bounds the sum in $\ell$ against $2^{-\ell}$ by $a(a+1)2^{a+2}$. Reserve another $2^{-\ell}$ from $4^{-\ell}$ for the tail. Summing the two row signs over $b$ costs $2/(e^{\delta/4}-1)$. Omitting $b\ge L'$ or $\ell\ge L'$ costs at most the sum of the two tail bounds. Thus (8) holds with
$$
 C_{r,e,f}=\frac4{e^{\delta/4}-1}
 \sum_{a=1}^r |p_{ra}|2^{-a}K_{ae}K_{af}a(a+1)2^{a+2}.
$$
Use these constants in (4). In particular $0\le\log\det S\le\Lambda\operatorname{tr}B$ is bounded when $D$ is bounded. The local shift in (7) matters for work. Evaluating even one term for **every** occupied row band at the start of each decision would allow a growing number of full column passes.

## 5. A weighted inverse without a large moment loss

Write $F=\operatorname{diag}(\sqrt{h_i})$, $\pi_i=h_i/(2H)$, $\Pi=\mathbf1\pi^\top$. In these coordinates
$$
 F^{-1}MF=I-K+\Pi+Q,\quad
 K_{ij}=W_{ij}/(gh_i),\qquad Q=\operatorname{diag}(1/(gh_i))P_0 .
$$
Here $K$ is a reversible Markov kernel for $\pi$. From (3), $K_{ij}\ge d h_j/H$ on the opposite side. Consequently $K^2_{ij}\ge d h_j/H$ on the same side by summing the intermediate probabilities. For $L=(I+K)/2$, $L^2\ge(d/2)\Pi$ entrywise. Subtract this common component and normalize the remainder to get another stationary kernel, contractive on every $L^q(\pi)$ by Jensen. Hence
$$
 \|L^j(I-\Pi)\|_{q\to q}\le2(1-d/2)^{\lfloor j/2\rfloor},\qquad
 (I-K+\Pi)^{-1}=\Pi+\tfrac12\sum_{j\ge0} L^j(I-\Pi).
$$
The inverse has norm at most $R_0=1+4/d$. The absolute row sums of $Q$ are bounded by $2v_{\max}/(g\alpha)$, as are the $\pi$-weighted column sums divided by their column weights by reversibility. Jensen therefore gives the same bound on every $L^q(\pi)$, including $q=4,\infty$.

Use $t_0=\log(2g+2)$ and require
$$
 2R_0 v_{\max}/(g\alpha)\le1/2,\qquad
 20R_0t_0\sqrt{v_{\max}/(g\alpha)}\le1/2.                                \tag{9}
$$
The Neumann series then bounds $\|F^{-1}M^{-1}F\|_{q\to q}$ by $2R_0$. For $b$ obtained by clipping $y$ at $\pm t_0$ and $z=M^{-1}S^{-1}b$ this yields
$$
 U(z)^{1/4}\le C_z U(b)^{1/4},\quad C_z=10R_0(\beta/\alpha)^{1/4},\qquad
 \max_{ij}|\Delta_{ij}(z)|\le 20R_0t_0\sqrt{v_{\max}/(g\alpha)}.
$$
Indeed $2H\|F^{-1}x\|_{L^4(\pi)}^4=\sum |x_i|^4/h_i$ is between $gU(x)/\beta$ and $gU(x)/\alpha$. Use the bandwise norm bound five on $S^{-1}$ before this comparison. For the second estimate, $\|F^{-1}S^{-1}b\|_\infty\le 5t_0\sqrt{v_{\max}/\alpha}$. Both tests hold eventually for bounded $D$, since $v_{\max}\le(gD)^{1/P}$.

## 6. Global envelope and its mass

Put $C^{(3)}(x)=-\sum_{ij} A'''(a_{ij})\Delta_{ij}(x)^3/6$. Fenchel's inequality with slope $w_{ij}\Delta_{ij}(z)$, (5), and the quadratic prior tangent at $Rz$ give
$$
 -\Psi(Sy)\le -b^\top y+\tfrac12 b^\top S^{-1}M^{-1}S^{-1}b+
       C^{(3)}(z)+\tfrac23\sum_{ij}w_{ij}\Delta_{ij}(z)^4.                \tag{10}
$$
The linear term is exactly $-\langle Mz,Sy\rangle=-b^\top y$. Thus no unrestricted cross term in $y-b$ is left. The cubic sign in (5) follows from the third derivative of relative entropy, $(2p-1)/w^2$ at $p$.

Two estimates retain the useful factors $w$. First,
$\sum w_{ij}\Delta_{ij}(z)^4\le(8/g)\sum |z_i|^4/h_i\le8U(z)/\alpha$.
Second, $|A'''|\le w$ gives, with $r_i=|x_i|^2/\sqrt{h_i}$,
$$
 |\partial_i C^{(3)}(x)|\le (r_i+(Tr)_i)/\sqrt g,\qquad
 \|\nabla C^{(3)}(x)\|_2\le2\sqrt{U(x)/\alpha}.
$$
The first bound uses $(a-b)^2\le2(a^2+b^2)$ and the second uses $\|T\|_2\le1$ by similarity to $K$ and symmetry. Integrating on the segment from $b$ to $z$ and using (4) costs at most $2C_z^2 C_D J_1(b)\sqrt{U(b)/\alpha}$. The mixed cubics at $b$ cost at most $\tfrac12(C_{3,2,1}+C_{3,1,2})\sqrt D J_1(b)\sqrt{U(b)}$ by (8). Define
$$
 L_3=2C_z^2 C_D/\sqrt\alpha+
       \tfrac12(C_{3,2,1}+C_{3,1,2})\sqrt D,\qquad
 C_*=\frac{16 C_z^4}{3\alpha}+\frac{L_3^2}{2b_0}.
$$
Apply Young's inequality to $L_3 J_1(b)\sqrt{U(b)}$ against the negative quadratic $-b_0\mathcal B(b)/2$ in (4). The remaining pure terms are $\sum\kappa_i b_i^3/\sqrt g$, where
$$
 \kappa_i=-\epsilon_i\sum_{\text{incident cells}} A'''(a_{\rm row,col})/(6g h_i^{3/2}),
 \qquad \epsilon_i=+1\ \text{on rows},\quad -1\ \text{on columns}.
$$
Finally $-b^\top y+\|b\|^2/2=-\|y\|^2/2+\|y-b\|^2/2$. This proves domination by $\prod_i q_i(y_i)$ for
$$
 q_i(t)=\phi(t)\exp\{l_i t+(t-b(t))^2/2+
              \kappa_i b(t)^3/\sqrt g + C_*v_i b(t)^4/g\}.                \tag{11}
$$
The quartic weight is now $v_i$, in place of the original $v_i^{40}$.

For a centered fit with score at most one in sup norm, $|l_i|\le(1+5\Lambda)\sqrt{v_i/(\alpha g)}$ because the score has zero sum and $S$ acts within bands. Also $|\kappa_i|\le1/(6\sqrt{h_i})$. Require
$$
 |l_i|\le t_0/2,\qquad |l_i|t_0+|\kappa_i|t_0^3/\sqrt g+C_*v_i t_0^4/g\le1.  \tag{12}
$$
These hold eventually for bounded $D$. Sample each coordinate by a three-component envelope. Use the $N(l_i,1)$ density with mass $\exp(l_i^2/2+|\kappa_i|t_0^3/\sqrt g+C_*v_i t_0^4/g)$, and each true tail of (11) starting at $\pm t_0$ with rate $t_0\mp l_i$ and mass $q_i(\pm t_0)/(t_0\mp l_i)$. Choose by masses. Keep tail draws. For a normal proposal outside the interval restart the coordinate, and inside it accept by the ratio to that normal envelope, restarting on rejection. This produces the normalized factor in bounded expected work on **all** passing inputs by (12) and $t_0\ge1$.

For bounded $D$, write $Z_i=\int q_i$. The odd central terms integrate to zero to first order, their squared integral against $\phi$ is $O(v_i/g)$, and the even term contributes $O(v_i/g)$. Taylor's inequality applies uniformly by (12). Pairing $t$ with $-t$ bounds the mean. Tail integrals of every fixed polynomial are $O_A(g^{-A})$ by the boundary heights and slopes. Thus
$$
 Z_i=1+O(v_i/g),\qquad |E y_i|=O(\sqrt{v_i/g}),\qquad E|y_i|^q=O_q(1).
$$
It follows that $\prod Z_i=O(1)$ and $\|E y\|^2=O(1)$.

For the target mass let $Y$ be standard normal in dimension $2g$. Jensen bounds its logarithm below by $E[\|Y\|^2/2+l^\top Y-\Psi(SY)]$. The odd terms through degree three have zero mean. The quadratic term is $\operatorname{tr}(I-SMS)/2$, bounded in absolute value by
$$
 \big[C+\|M\|_2(2\Lambda+\Lambda^2)\big]\operatorname{tr} B/2.
$$
Here $\|M\|_2\le1+C$ and the trace follows from the bilinear estimate in §2. For the fourth-order remainder one must retain the weight when $P<2$. Since $|A^{(4)}|\le w$ and $|(\log w)'|\le1$, the cell error is at most $w_{ij} e^{|\Delta|}|\Delta|^4/24$. Its expectation is $O(w_{ij}\sigma_{ij}^4)$ for $\Delta=\Delta_{ij}(SY)$ with $\sigma_{ij}^2\le(1+\Lambda)^2(v_i+v_j)/(g\alpha)=O(1)$, by the Gaussian exponential moments. Now $\sum w_{ij}\sigma_{ij}^4=O(g^{-1}\sum_i h_i v_i^2)=O(D)$. This gives a positive lower bound on target mass and hence on acceptance, uniform for bounded $D$ and fixed $k$.

## 7. Exact decisions and setup from margins

### Comparisons

Set $r_*=2(k+1)$ and use cell Taylor order $2r_*-1$. For $x=Sy$ the prior, score and (11) are available in linear time. Compare the remaining sum of centered cell functions with the exact threshold from the logarithm of the rejection ratio and an independent uniform. At level $L'\ge0$ use precomputed exact incident derivative sums for pure powers and (7) for mixed powers through the indicated order. An absolute error certificate is
$$
 \frac{2^{2r_*-1}C_{2r_*}}{(2r_*)!\alpha^{r_*}}\,
     g^{2-r_*} M_{2r_*,r_*}(x)
 +e^{-\delta L'/4}
 \sum_{r=2}^{2r_*-1}\sum_{a=1}^{r-1}
 \frac{\binom ra}{r!} C_{r,a,r-a}J_a(x)J_{r-a}(x).                        \tag{13}
$$
This follows from the global Taylor bound, $|a-b|^{2r_*}\le2^{2r_*-1}(|a|^{2r_*}+|b|^{2r_*})$ and (8). Starting at zero, decide outside the error interval. On ambiguity increment $L'$ through the first level with $e^{-\delta L'/4}\le1/g$, then compute all cells if still ambiguous. Only the current level and one row band need be stored. Recomputing a level costs $O_k(g(1+L')^2)$ by separate family summations with successive powers. No $(\text{number of bands})\times g$ table is needed.

Under the product proposal for bounded $D$, $E\mathcal B(Sy)=O(1)$ by independence, trace and squared mean. Also every $x_i$ has bounded fixed moments because the absolute row sums of $S$ are bounded. Weighted Jensen gives $E J_q^2=O_q(1)$ for $q\ge2$ using just $\sum v_i^P/g\le D$. In particular the weights need not be squared. The first term of (13) has expectation bounded by a constant times
$$
 g^{2-r_*}D v_{\max}^{r_*-P}
   =O(g^{1-r_*(1-1/P)})=O(1/g).
$$
The log-uniform threshold has density at most one given $y$, so the next level is reached with probability $O(1/g+e^{-\delta L'/4})$. Multiplying by the next level's quadratic cost in $L'$ and summing to $O_k(\log(2g))$ gives $O_k(g)$ mean work including the final $O(g^2)$ calculation of probability $O(1/g)$. With no bound on $D$, the deterministic cutoff and (12) still give $O_k(g^2)$ mean work per attempt.

### A center computed without the true effects

Use a **pair of simultaneous damped updates** followed by subtraction of the overall mean. For $k_i\in(0,g)$ initialize with $\log(k_i/(g-k_i))$ and subtract the overall mean. Send any extreme margin directly to the safeguard. For an input $x$ define $f_i(x)$ to be the unique root $z$ of
$$
 z-k_i+\sum_{j\sim i}p(z-x_j)=0.
$$
One update replaces every coordinate by $(x_i+f_i(x))/2$ with absolute root accuracy $g^{-4}$ by bisection on $[-g,g]$. Use $\lceil\log^2(2g+2)\rceil$ pairs. Only recenter **after** both updates of a pair. Check that the final $c$ is mean zero with $\|c\|_\infty\le 2\log(2g+2)$ and $\|\nabla V(c)\|_\infty\le1$, then build the bands and test (9), (12). Any failed check invokes the safeguard. Neither the number of iterations nor the score test needs a convergence-rate input.

Here is a contraction argument for the fit and the mode. Let $a$ be any anchor with $g^{-1}\sum e^{P|a_i|}$ uniformly bounded. Put $v_i=e^{\lfloor|a_i|\rfloor+1}$ for this argument. Then $D$ is bounded, $v_{\max}/g=o(1)$ and (3) applies. Consider a substochastic matrix $J$ with opposite-side entries
$$
 J_{ij}=\bar w_{ij}/(1+\sum_{l\sim i}\bar w_{il})
$$
and zero otherwise, where each $\bar w_{ij}$ is within factors $e^{\pm 2R}$ of $w_{ij}(a)$ for some fixed $R$. Symmetry is unnecessary. For large $g$, $J_{ij}\ge a_0/(g v_j)$ across sides with $a_0=e^{-2R}/[4(1+e^{2R}\beta)]$, since $g/v_i\ge1$. Write $L_j=(I+J_j)/2$ for two such matrices. The entries of $L_2L_1$ are at least
$$
 \frac{\min(a_0,a_0^2/D)}{4g v_j}
$$
in column $j$, using one hold across sides and two moves on the same side. These lower bounds have total mass at least a constant $\eta>0$. If $\min e_i\le0\le\max e_i$, then
$$
 \operatorname{span}(L_2L_1 e)\le(1-\eta)\operatorname{span}(e),\qquad
 \operatorname{span}(e)=\max e_i-\min e_i.                                \tag{14}
$$
Subtract the common row measure. Missing mass can be put at zero, which lies between the extrema. This last point is why centering the pair input matters.

**Localizing the mode.** Under (1) use anchor $a=\theta^0$. The variance of the score noise at $i$ is $g h_i(a)\gtrsim g^{1-1/P}$. Except with superpolynomially small probability,
$$
 |\partial_i V(a)|\le |a_i|+\sqrt{g h_i(a)}\,\log(2g+2)\qquad\text{for all }i.
$$
For a sum of independent centered summands bounded by one with variance sum $v$, the exponential moment at $|\lambda|\le1$ is at most $e^{\lambda^2 v}$ by the exponential series. Take $\lambda=\log(2g+2)/(2\sqrt v)$ and both signs, then a union bound. Margins need no joint independence.

Follow $\nabla V(\theta(t))=(1-t)\nabla V(a)$ for $0\le t\le1$. Coercivity and the prior's unit strong convexity give unique continuous solutions, all mean zero. Until $\|e\|_\infty=\|\theta(t)-a\|_\infty$ first reaches one, integrating the Hessian gives $e=Je+r$ with the above form at $R=1$ and
$$
 |r_i|\le|\partial_i V(a)|/(1+e^{-2}g h_i(a))=o(1)
$$
uniformly. Here $e^{-2}$ denotes the exponential constant. The weights obey the bounds by $|(\log w)'|\le1$. Apply (14) to $e=L^2 e+(I+L)r/2$, $L=(I+J)/2$. Its span is $o(1)$, excluding exit. Thus the mode $\theta^*$ is within $o(1)$ in sup norm of $a$ and also obeys a bounded empirical exponential moment.

**Fitting from the margins.** Take anchor $a=\theta^*$ now. For $m_i=g^{-1}\sum_{j\sim i}p(a_i-a_j)$, Jensen applied to $e^{a_i}/(e^{a_i}+s)$ and to its complementary version gives
$$
 a_i-\log\big(g^{-1}\sum_{j\sim i}e^{a_j}\big)
 \le\operatorname{logit}(m_i)
 \le a_i+\log\big(g^{-1}\sum_{j\sim i}e^{-a_j}\big).
$$
Also $\min(m_i,1-m_i)\ge h_i(a)$ and $k_i/g=m_i+a_i/g$. The relative perturbation of either probability is $o(1)$, since $\|a\|_\infty=O(\log g)$ and $\min_i gh_i(a)\gtrsim g^{1-1/P}$. Thus no margin is extreme and the initialization has bounded error span.

For $\|x-a\|_\infty\le R$, the root displacement $f_i(x)-a_i$ is at most $R$ in magnitude by score monotonicity and comparison at $a_i\pm R$. Integrating the score between inputs gives $f(x)-a=J(x-a)$ with the indicated weight bounds. Start a pair with error of mean zero and span at most a fixed $R-1$ exceeding the initial bound. Both updates remain within radius $R$ before the last bisection error for large $g$, since the exact damped matrices are substochastic. The two errors add at most $2g^{-4}$ in sup norm. Recentering preserves span, so (14) gives the recurrence
$$
 s_{\rm next}\le (1-\eta)s+4g^{-4}.
$$
This closes the induction. After the prescribed number of pairs, $\|c-\theta^*\|_\infty\le s=O(g^{-4})$ because the error is centered. Absolute Hessian row sums are at most $1+g/2$. This proves the score test, the size test and bounded $D$ on the same good event. The remaining tests then pass eventually.

### Accounting for the arithmetic

For each opposite family form $F_b(t)=\prod_j(1+e^{-b_j}t)$ at the current neighbor values $b$. At arbitrary simultaneous query points $t_i=e^{z_i}$ one has
$$
 \sum_j A(z_i-b_j)=\log F_b(t_i),\qquad
 \sum_j A^{(r)}(z_i-b_j)=(t\partial_t)^r\log F_b(t)\big|_{t=t_i}.
$$
The latter uses $F_b$ and its first $r$ ordinary derivatives by repeated differentiation of $tF_b'/F_b$. Values of $F_b$ are strictly positive. For columns, convert derivatives of order $r\ge2$ to the row orientation by $(-1)^r$ since $A(-t)=A(t)-t$. Use the actual signed coefficient again in expanding $\Delta^r$. The score at order one uses the failure counts directly. This handles bisection rounds, the final exact score and all pure derivative sums, including the cubic coefficients and $h_i$. Duplicate query points are harmless.

Use balanced polynomial products and multipoint evaluation by recursive remainders as in [the batch arithmetic argument](../rectangle-review/README.md#22-accounting-for-the-dense-edges). Over exact reals, multiplication with radix-two convolution takes $O(n\log(2n))$ operations with linear workspace and half-angle roots. Reversal and Newton doubling for the reciprocal of a reversed monic divisor give fast division. Rebuilding the descendant products when needed in depth-first order costs at most $O(g\log^3(2g))$ per family per round, with $O(g)$ live coefficients since retained sizes on one path decay geometrically. See [Giorgi, Grenet and Roche](https://arxiv.org/abs/2002.10304) for low-space polynomial algorithms. A pair takes $O(\log(2g))$ rounds, so $O_k(g\log^6(2g+2))$ suffices for all setup including band assignment and the exact derivative pass. This is a deterministic bound even for data that fail a later test. None of the nonlinear root approximations is substituted for an exact density.

## 8. Failure, averaging and independence

Use the [all-array perfect Gibbs kernel](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes) independently on each call. The assumed input is an exact independent posterior vector from margins with $O(g)$ space and uniform expected work $\widetilde O(g^3)$ using direct sums, or $\widetilde O(g^2)$ using the compact batch bound for this complete array. No accelerated continuous-signal result is used.

For each requested output after passing all tests, try at most $N=\lceil\log^2(2g+2)\rceil$ **complete** attempts with fresh randomness. Return the first acceptance or use the independent perfect sampler if all fail. On a failed setup go there immediately. For fixed margins with one-attempt success probability $a$, the accepted sublaw on a set $E$ is $a\pi_{\rm post}(E)$ by the pointwise envelope. Summing the $N$ sublaws with factors $(1-a)^{j-1}$ and adding $(1-a)^N\pi_{\rm post}$ gives exactly $\pi_{\rm post}$. The same identity applies to the original cap $g$. New randomness for each output gives conditional independence. A cap on elapsed work inside an attempt could bias the answer. For example propose two values with probabilities $(3/4,1/4)$ and accept with probabilities $(1/3,1)$. The accepted sublaw is $(1/4,1/4)$. If only the second value needs a long comparison and is interrupted, a fresh uniform fallback on all unresolved cases gives $(5/8,3/8)$ instead of equal probabilities.

On the good event the mean cost per attempt times $\sum_{j=0}^{N-1}(1-a)^j$ bounds all attempt work, since reaching a new attempt is independent of its future randomness. The probability of calling Gibbs is at most $e^{-aN}$, smaller than every inverse polynomial uniformly for $a$ bounded below. Elsewhere the mean cost is $\widetilde O(g^b)$ with $b=3$ for direct sums, $b=2$ for the compact version, because $N$ is polylogarithmic. A data exception of probability $O(g^{1-b-\varepsilon})$ for any fixed $\varepsilon>0$ therefore suffices. This proves the assertion for deterministic truths under (1).

For random effects with $s>bP$, put $X_i=e^{P|\theta_i|}$ **before** centering. Choose $bP/s<\lambda<1$ for the proof only. The chance any $X_i>g^\lambda$ is $O(g^{1-\lambda s/P})$ by Markov and a union bound. Within a family the truncated values $X_i\wedge g^\lambda$ have bounded means and are independent. Using $e^x\le1+(e-1)x$ on $[0,1]$ in the exponential moment at $g^{-\lambda}$ shows that the probability their average exceeds a sufficiently large fixed bound is at most $\exp(-c g^{1-\lambda})$. Centering multiplies the empirical bound by at most another constant, by Jensen applied to the full average. This gives (1) with adequate exceptional probability, with no assumption of independence between families. For Gaussians fix $\lambda=1/2$ and use arbitrarily high fixed moments for the maximum. The same fixed threshold for the truncated averages works for every polynomial exponent. Conditional on the effects, the preceding observation-noise estimates are uniform on (1). Finally use linearity of expectation over all $m$ outputs sharing the setup, with no union bound over $m$.

### 8.1 Removing the setup logarithms for integer margins

**Further strengthening.** With ordinary integer array indexing the entire setup from counts in §1 can be made $O_k(g)$ deterministically. All the probabilistic conclusions still hold. In particular $m$ outputs from the margins cost $O_k(g+mg)$ in joint expectation, with constants also depending on the truth bounds or generating laws. This alternative uses the [bounded-center grouped construction, §§4–5](../continuous-review/README.md#4-fitting-in-linear-work-from-integer-margins). The necessary changes for unbounded signals are the widths of the margin groups, the bandwise error control, and the inverse with unequal estimated and actual degrees. It also avoids any need for adaptive series in the decision itself. The grouped decision needs a dense comparison only with probability $O_k(g^{-5})$ per attempt on the good event. Sections 4 and 7 give a separate route with simpler exact derivative preprocessing.

**Groups.** Apply a counting histogram to each family. As in §7 immediately use the safeguard if a margin is zero or $g$. Split at $g/2$ with consistent ties and on either half group by the integer $j$ such that
$$
 j^2\le q_i=\min(k_i,g-k_i)<(j+1)^2 .
$$
Consecutive squares can be generated during the histogram pass. There are $O(\sqrt g)$ occupied groups. Replace $k_i$ by its group mean $\bar k_i$. Then $|k_i-\bar k_i|\le2\sqrt{q_i}$ and the sum of all margins is unchanged. Use the center algorithm of §7 on these weighted groups. Write its centered answer as $t$, and require $\|t\|_\infty\le 2\log(2g+2)$ and $\|\nabla\bar V(t)\|_\infty\le1$ for the grouped objective. The exact pass over group pairs costs $O(g)$. During bisection the opposite-side sum is a rational function
$$
 \sum_{J} N_J\,s e^{-t_J}/(1+s e^{-t_J})
$$
at $s=e^z$, with the current group neighbor values $t_J$ and group counts $N_J$. Combine by balanced fraction addition **without repeating factors by multiplicity**. The numerator and denominator degrees are at most the group count. Multipoint evaluation as in §7 costs $\widetilde O(\sqrt g)$ in all rounds combined, hence $O(g)$. Work over coordinates is confined to a fixed number of passes.

For the proof of admission, on the observation event in §7 the smaller count $q_i$ is $O(g/v_i)$ at the true anchor. In fact for a positive anchor coordinate the mean failure count is at most $e^{-a_i}\sum_{j\sim i} e^{a_j}$, and for a negative one use the mean success count. The noise bound is $o(g/v_i)$ uniformly. Thus changing the margins adds only $O(\sqrt{g h_i(a)})$ to the score bound. The continuation and fitting proofs still apply, with a different constant in that bound. They use fractional counts only in the score and initial logits, and the sum constraint still enforces a centered mode. On this event $t$ is within $o(1)$ of the true anchor and $D$ computed with bands at $t$ is bounded.

Set
$$
 \zeta_i=\frac{k_i-\bar k_i}{1+g h_i(t)},\qquad c=t+\zeta .
$$
All group sums of $\zeta$ vanish, so $c$ is centered and $W(t)\zeta=0$. On the good event $|\zeta_i|=O(\sqrt{v_i/g})$ for $v_i$ now taken at **$t$**. Require $\max|\zeta_i|\le1/4$. Taylor expansion of the score at $t$ cancels the entire margin perturbation to first order. Its remainder at $i$ is at most
$$
 e^{1/2}\Big[g h_i(t)\zeta_i^2+\tfrac14\sum_j\zeta_j^2\Big]=O(1)
$$
by $|A'''|\le w$, the log-Lipschitz bound on $w$, and the moment bound. This proves an eventual bounded score at $c$ without requiring a bound known to the algorithm.

**Computed coefficients.** Approximate $A^{(r)}(c_i-c_j)$, $r=1,2,3$, by Taylor expansion of degree $m_0-1$ at $t_i-t_j$, where $m_0=14(k+1)$. Check
$$
 \max_{r=1,2,3} C_{r+m_0}(2\|\zeta\|_\infty)^{m_0}/m_0!\le g^{-6},\qquad
 g^{-6}\le\min_i h_i(t)/8.
$$
Both hold eventually since $\|\zeta\|_\infty=O(g^{-1/(2(k+1))})$. For every group pair, use sums of powers of the opposite displacements to accumulate polynomial coefficients in the local displacement. Then evaluate once per coordinate. This costs $O_k(g)$, including storage, and gives a zero-sum approximate gradient $\hat G_c$ with sup error $\le g^{-5}$, approximate average degrees $\hat h_i$ with error $\le g^{-6}$ from $h_i(c)$, and approximate incident third derivative sums with error $\le g^{-5}$. Use the same oriented edge polynomial in both gradients so their contributions cancel in the total. The actual score bound to use is $\|\hat G_c\|_\infty+g^{-5}$. It may be computed even on bad data.

Use $\hat h$ everywhere in the **transformation** $R,u,\Delta$, with $B$ built at $t$. Write $h^c=h(c)$, $w^c=w(c)$ and $\alpha'=\alpha/4$, $\beta'=3\beta$. The tests imply
$$
 \alpha'/v_i\le \hat h_i,h_i^c\le\beta'/v_i,\quad
 1/2\le h_i^c/\hat h_i\le2,\qquad
 w^c_{ij}\ge \hat h_i\hat h_j/(8\beta'^2)
$$
by the weight ratio $e^{\pm1/2}$. The exact transformed Hessian used in the proof is
$$
 M=\operatorname{diag}(h^c/\hat h)-T+uu^\top+G,\qquad
 T_{ij}=W(c)_{ij}/(g\sqrt{\hat h_i\hat h_j}).
$$
Neither the diagonal discrepancy nor the true off-diagonal entries can be dropped from the dual identity. The proof of (3) gives $M\succeq d'I$ with $d'=\alpha'/(8D\beta'^2)$.

**Tree bounds with a displaced center.** Compute
$$
 J_*=\max_b\sqrt{N_b}\max_{i\in b}(|\zeta_i|+g^{-6}/h_i(t)),\qquad
 L_*=(8+8J_*)\sqrt{D/\alpha'}.
$$
Here $N_b$ counts coordinates of a signed tree band, distinct from a margin group. Both quantities are bounded on good inputs since $N_b v_b/g\le D$. For $|f|,|f'|\le A$ on the real line the sum on either side satisfies
$$
 \left|\sum_i f(c_i)y_i/\sqrt{g\hat h_i}\right|\le A L_* J_1(y).           \tag{15}
$$
Indeed use $h_{\rm opp}(s)=g^{-1}\sum_{j\sim i}w(s-c_j)$ with opposite values fixed. It is at least $\alpha'/v_b$ throughout the band extended by $1/4$ at each end, by comparison with the opposite values at $t$. The function $f/\sqrt{h_{\rm opp}}$ and its derivative have bounds $A\sqrt{v_b/\alpha'}$ and $2A\sqrt{v_b/\alpha'}$. Apply (2) at $t$. Shifting to $c_i$ and replacing $h_i^c$ by $\hat h_i$ adds an entrywise error before division by $\sqrt g$ bounded by $4A\sqrt{v_b/\alpha'}(|\zeta_i|+g^{-6}/h_i(t))$, by the mean value theorem. The inverse tree norm squared on this band costs at most $4N_b v_b^\gamma$ times the squared Euclidean error. Summing gives at most $64 A^2 J_*^2 D/\alpha'$ additional squared inverse norm for the error vector, proving (15) by the triangle inequality.

Apply (15) first to a column sum of $w(s-c_j)$ and to its derivative, then to the resulting function of the row. The two orientations of $T$ are controlled by $C_T=2(C_2+C_3+C_4)L_*^2$ in the bilinear bound of §2. Both the diagonal discrepancy in absolute value and $G$ are dominated by $(4D/\alpha')B$. Since $Tu=\operatorname{diag}(h^c/\hat h)u$ and $J_1(u)\le1$, use
$$
 C=C_T+(C_T+4D/\alpha')^2+8D/\alpha'
$$
and (4) with $d'$. This also proves the trace bounds. Group values determine the tree leaves, so assignment takes $O(g+\sqrt g\log(2g))$.

**Inverse and scalar correction.** In §5 replace $F,\pi$ by the versions built from $\hat h$. For the likelihood part use
$$
 L=I-\tfrac14\operatorname{diag}(1/\hat h)
                 [\operatorname{diag}(h^c)-W(c)/g].
$$
This is reversible for $\pi$ with holding probability at least $1/2$ and cross-transition at least $(d'/4)\hat h_j/\hat H$, $\hat H=\sum_{\rm row}\hat h_i=\sum_{\rm col}\hat h_i$. The equality holds by summing the same edge coefficients. Thus $L^2\ge(d'^2/16)\Pi$ entrywise, by one hold across sides or two moves on the same side. The inverse of $4(I-L)+\Pi$ has the series in §5 with prefactor $1/4$ instead of $1/2$, of norm at most $R_0=1+16/d'^2$. Apply the same perturbation proof, (9) and the $C_z$ formula with the primed constants.

In §6 the fourth sum bound becomes $16U(z)/\alpha'$ and the gradient bound $4\sqrt{U(x)/\alpha'}$, using $h^c/\hat h\le2$ and $\|T\|_2\le2$ by the weighted row sums. Each mixed cubic uses (15) on its linear side and $M_{2,1}/\alpha'\le\sqrt{D U}/\alpha'$ on its squared side. Hence one may take
$$
 L_3=4C_z^2 C_D/\sqrt{\alpha'}+(C_3+C_4)L_*\sqrt D/\alpha',\qquad
 C_*=\frac{32 C_z^4}{3\alpha'}+\frac{L_3^2}{2b_0}.
$$
Use the computed gradient and third sums for $\hat l,\hat\kappa$ with the *same* transformation as for their true counterparts. With $h_-=\min_i\hat h_i$ require
$$
 (1+5\Lambda)g^{-5}/\sqrt{gh_-}\le1/g,\qquad
 g^{-6}/(6\sqrt g\, h_-^{3/2})\le1/g.
$$
These bound the errors in $l$ and $\kappa/\sqrt g$ respectively and pass eventually. Use (11) with hatted coefficients and **add** $(|t'|+|b(t')|^3)/g$ to each log factor at scalar argument $t'$. In (12) substitute $|\hat l_i|+1/g$ and $|\hat\kappa_i|/\sqrt g+1/g$ for the respective absolute linear and cubic coefficients. Use an unshifted Gaussian envelope of mass $e$ centrally and exact tail rates $t_0\mp\hat l_i-1/g$. The corrections are even and have Gaussian integral $O(1/g)$ in the exponent centrally. The mass argument in §6 applies since the true score is bounded on good inputs, $|\kappa_i|\le1/(3\sqrt{\hat h_i})$, and the variance sum uses $h_i^c\le\beta'/v_i$.

**Exact decision in one enclosure.** Write $x=Sy$, $d_i=x_i/\sqrt{g\hat h_i}$. Use the exact prior and data linear terms in $V(c+RSy)-V(c)$. Expand both nonlinear terms at the group differences $t_i-t_j$, using shifts $u_i-u_j$ with $u=\zeta+d$ and $u=\zeta$ respectively. At degree $m_0-1$ the combined absolute error is bounded by
$$
 \frac{2^{m_0-1} C_{m_0} g}{m_0!}\sum_i (|\zeta_i+d_i|^{m_0}+|\zeta_i|^{m_0}).
$$
Each polynomial sum costs $O_k(g)$ by binomial expansion against group power sums. If the threshold is ambiguous, evaluate all cells exactly. Uniform scalar moments and bounded absolute row sums of $S$ give an expected radius $O(g^2 g^{-m_0/(2(k+1))})=O(g^{-5})$ on good inputs. This retains $O_k(g^2)$ worst-input mean work per attempt and gives $O(g)$ on good inputs. The switch and expectation proof in §8 apply unchanged. This establishes $O_k(g)$ setup and expected linear cost starting with the first output under the stated laws.

**A practical obstruction persists.** Both revised proposals also have a provably tiny acceptance ceiling with the constants given here. In the integral form of (5), the normalized weight for interpolation fraction $t$ is $4(1-t)^3$. On $t\le1/2$ each intermediate probability and complement is at least $3/4$ of the original one, reducing $2/3$ to $16/81$ there. Consequently $(15/16)(16/81)+(1/16)(2/3)<1/4$ is a valid coefficient of $w v^4$. As in §3, decrease the quartic envelope constant by
$$
 \Delta_*=8(2/3-1/4)C_z^4/\alpha
$$
for the exact-degree proposal, or use $16$ and $\alpha'$ in the grouped one. In either case $D>4$, $d^{-1}\ge2^{14}$, $R_0\ge2^{16}$ and $C_z\ge10\cdot2^{16}$, so $\Delta_*>2^{82}$. The finite tests then force $t_0\ge2$, and the scalar mass argument of §3 with $v_i$ replacing $v_i^{40}$ proves acceptance $\le\exp(-\Delta_*/1215)<\exp(-10^{20})$. The asymptotic improvement in setup does not fix the numerical obstruction.

### 8.2 A direct comparison with affine likelihood envelopes

The lower bound of the [bounded-center comparison](../continuous-review/README.md#3-sharp-piece-count-for-a-competing-class) extends to the present regime. Work on the good inputs of §1 using the exact-degree proposal of §§4–7 just for the analysis. Let $d_0=2g-1$. Consider an unnormalized envelope $e^{-W_0}\ge e^{-V}$ which, on each slice $n^\top\theta=\text{constant}$, splits into at most $N$ convex pieces with $\nabla^2 W_0\preceq I$ within each piece on the slice. This covers prior-times-likelihood-tangent pieces, with the precision condition understood in the original coordinates.

In $y$ coordinates the slices have normal $Su$. Use the convex region $\max_{ij}|\Delta_{ij}(Sy)|\le1$. Its posterior probability tends to one since the product proposal puts $1-o(1)$ probability on $\|y\|_\infty\le t_0$, the row sums of $S$ in absolute value are bounded and $t_0\sqrt{v_{\max}/g}=o(1)$. The acceptance lower bound transfers the probability estimate. For $h\perp Su$, $Sh\perp u$. Thus on a piece in this region the gap $V-W_0$ has directional second derivative at least
$$
 e^{-1}(Sh)^\top(I-T)Sh\ge (d/e)\|h\|^2
$$
by the likelihood part of (3). The midpoint inequality bounds the diameter of the set of gap $\le s$ on this piece by $\sqrt{8es/d}$.

The posterior density in $y$ is bounded by $C^{2g}$ using (11), (12) and the mass lower bound for some fixed $C$. Its marginal in the unit normal direction to the slices is normal of standard deviation $1/\|Su\|$, since $n^\top\theta=u^\top Sy$ is an independent prior coordinate of the posterior in the original space. Restrict that unit normal coordinate to $[-g,g]$, losing $o(1)$ probability. Integrating across these slices and using the ball volume bound $(2\pi e/d_0)^{d_0/2}$ at unit radius gives
$$
 \Pr_{\rm post}(V-W_0\le s)\le o(1)+2g C^{2g} N
                  (16\pi e^2 s/(d d_0))^{d_0/2}.
$$
For acceptance at least fixed $p_0>0$, $E_{\rm post}\exp(V-W_0)\le1/p_0$. Taking $s=\log(4/p_0)$ forces $\log N\ge (d_0/2)\log g-O(g)$. For $N\le e^{C' g}$ take $s=cg$ for a sufficiently small fixed $c>0$ to obtain exponentially small acceptance. This extends the necessity argument to unbounded effects. It gives no general runtime lower bound for implicit piece representations or arbitrary curved envelopes.

## 9. Priority, limitations and checks

* [Nygren and Nygren](https://doi.org/10.1198/016214506000000357) and [Nygren's implementation account](https://cloud.r-project.org/web/packages/glmbayes/vignettes/Chapter-A05.html) already give rejection envelopes for Bayesian generalized linear models, including logit. [Nygren’s hierarchical treatment, §§3–4](https://www.geocities.ws/drkanygren/Exact_Sampling_HB.pdf) also treats hierarchical logit via a conditional likelihood maximizer. [Marsman et al.](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0169787) specifically exploit Rasch score matching for ability posteriors and exchange updates. Here both sides of the complete Rasch array remain jointly random. [Chan, Theorems 1–2](https://arxiv.org/pdf/2608.21619#page=10) gives exact rejection and a nonvanishing acceptance regime for scalar state-space smoothing with a growing grid. Dimension-stable rejection as such has precedent.
* [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) develop fast crossed logistic fitting using penalized quasi-likelihood. [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875) give scalable Bayesian computations including locally centered crossed-effect updates. A fair comparator can use the same margins and multipoint evaluations for a near-linear gradient or Gibbs sweep. The distinguishing target here is an independent whole posterior output in linear expected arithmetic after setup. A cost per sweep alone cannot establish or refute that guarantee.
* [Chatterjee, Diaconis and Sly, Theorem 1.5 and Lemma 2.1](https://arxiv.org/pdf/1005.1136#page=9) already use geometric iteration and two-matrix contraction for the degree-sequence beta model. Their displayed rate depends on sup norms. The fit in §7 uses a shared lower measure proportional to $1/v_j$, two lazy updates and centering, with bounds from an empirical exponential moment. The [local perfect-sampling study](../rectangle-review/README.md) also uses contraction and translation control. [Wilson](https://arxiv.org/abs/math/9910050) is prior art for read-once perfect sampling.
* The priority candidate is the combined guarantee, especially the local expansion in (8), the weighted inverse in §5 and the fit from integer margins in §8.1. The competing class in §8.2 is restricted to the indicated slice curvature and convex pieces. This targeted search does not establish a first. The proof covers complete square arrays with known prior and logistic likelihood. It gives no uniform rate at $P=1$, for arbitrary missingness, unknown variance components or adversarial data. All-array **correctness** and worst-array polynomial work rely on the specified Gibbs input. No claim concerns competitive wall time, portable floating-point exactness or a general lower bound.
* **Decisive next proof.** Seek an explicit useful finite lower bound on acceptance for a redesigned envelope, starting at balanced margins. Equation (6) rules this out for the original constants. The end of §8.1 also rules out a useful lower bound for the modified constants. The main points to challenge in the stronger theorem are the centered contraction (14) and the displaced tree bound (15). A failure of (8) would affect the exact-degree route in §7.

Run `python3 check.py` in this directory. The [standard-library checker](check.py) uses only rational and integer identities, with [recorded stdout](checks.txt). It independently checks derivative sums from polynomial products, expansion and dual coefficients, a nonconstant rational weighted kernel, the grouped score cancellation and moment expansion, the adverse exponents and the failure switch. It does not sample a posterior, benchmark an algorithm or replace the uniform arguments above.

