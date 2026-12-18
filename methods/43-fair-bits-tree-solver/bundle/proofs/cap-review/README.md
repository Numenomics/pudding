# A hard cap on random bits for a rounded posterior

**Review verdict.** The minimax cap in [the submitted theorem](../tree/frontier.md) is exactly **2,821,772,544 independent fair bits** under its information model. I found no mathematical or numerical failure in the two files under review. The calculation below is independent of [the submitted program](../tree/frontier.py) and its interval library. It resolves a narrower question as well. If the seed is uniform on an arbitrary number $N$ of points, every $\log_2N\le 2821772543.68753862$ fails and every $\log_2N\ge2821772543.68864847$ suffices. That leaves a window of **0.00110985 bits**. This statement does not assume optimal error is monotone in arbitrary integer $N$.

Support counting alone is off by **20** in the integer exponent. [Section 6](#6-what-the-hard-cap-costs-beyond-support-size) proves the real log gap tends to $\log(1/\epsilon)$ nats. [Section 4](#4-coarser-grids) gives a sub-bit formula on every polynomially shrinking grid. The first correction to the submitted center is $Dh^2/24$ nats. [Section 5](#5-the-next-rounding-term) identifies the next term on very fine grids, including an Euler constant from fractional remainders. The integer verdict is independent of these extensions. The result allows unbounded deterministic computation and assumes exact knowledge of the target.

## 1. Scope and the two reductions

Let $D=2^{26}$, $h=2^{-40}$ and $\epsilon=10^{-6}$ for the finite result. The target density is

$$
 f(x)=Z^{-1}\exp(-\|x\|^2/2-V(x)),\qquad x\in\mathbb R^D,
$$

where $V$ is finite and convex. An affine minorant ensures integrability. The output is the ordered vector of all $\lfloor X_i/h\rfloor$. Its countable law is $p$. Error is joint total variation $\frac12\sum_j|p_j-q_j|$ before any conditioning on success. A different deterministic map from a uniform seed to the output is allowed for each target, with unrestricted target information, computation and storage. Padding unused bits makes a hard cap $L$ equivalent to $N=2^L$ equiprobable inputs. An extra failure symbol cannot help since its probability can be reassigned to an underrepresented target symbol. There is no shared continuous random variable.

Every subclass containing the standard Gaussian inherits the finite result. In particular a product of 64 signed logistic forest posteriors with $2^{20}$ vertices per draw has this dimension. Each negative log likelihood is a sum of convex softplus functions of affine predictors. The empty forest supplies the witness when allowed. A requirement of exact independence under the approximate sampler, a cost for deterministic work, an expected bit budget or a fixed nonempty graph changes the problem. A deterministic table implementing the optimum can be enormous. The result gives no end-to-end inference speedup.

### Conditional Gaussian comparison

Use natural logs. Write $a=\log N$, $k=D/2$, $C=D\log(\sqrt{2\pi}/h)$ and $Q_s,f_s$ for the survival function and density of $\Gamma(s,1)$, with survival one on nonpositive arguments. Put

$$
 H_p(b)=\sum_j\min(p_j,e^{-b}),\quad
 H_f^\circ(b)=\int\min(f(x),e^{-b}h^{-D})\,dx,\quad
 G(b)=Q_{k+1}(b-C).
$$

For a standard Gaussian $\phi_D$, $H^\circ_{\phi_D}=G$ since $-\log(h^D\phi_D(Z))=C+\|Z\|^2/2$ and clipping adds an independent unit exponential in the survival function. Denote the reported standard Gaussian by $p^G$.

I checked the proposed conditioning even for a nonsmooth $V$, arbitrarily narrow directions, far translations and dependence between coordinates. Conditioning on any previously observed bins applies convex interval restrictions to the coordinates integrated out. Factoring $e^{-x_i^2/2}$ out of the remaining marginal leaves a log-concave function by [Prékopa, Theorems 6 and 8](https://rutcor.rutgers.edu/~prekopa/SCIENT2.pdf#page=8). One can integrate a single variable at a time. Between two parameter values, transport their normalized positive conditional densities on the common interval by the increasing map $T$. The interpolated change of variable $(1-t)x+tT(x)$ has derivative at least $T'(x)^t$. Substituting $T'=p_0/(p_1\circ T)$ cancels the normalized factors in the log-concavity inequality and gives the geometric mean bound for the integrals. Fixed earlier *real* coordinates also preserve the same curvature.

For the next normalized density $g$ let $x$ be its $\Phi(z)$ quantile. A support line gives $g(x+u)\le g(x)e^{su-u^2/2}$. If $s\ge-z$ integrate on the negative half-line, otherwise on the positive half-line. Comparison with $\phi(z+u)/\phi(z)$ gives $g(x)\ge\phi(z)$ in either case. Hence the increasing quantile map has derivative at most one. This proves the needed scalar version of [Caffarelli's contraction theorem](https://www.ceremade.dauphine.fr/~carlier/Caffarelli-Contraction). Each preimage bin is an interval of length at least $h$ in an independent normal coordinate.

For such a partition and $p_j=\int_{I_j}\phi$, the following two bounds will be useful, with $u>0$.

$$
 \sum_j\min(p_j,hu)\ \le\
 \min\left\{\int\min(\phi,u)+h^2/4,\ 
              \int\min(\phi,ue^{2h^2})\right\}. \tag{1}
$$

To check the first bound, subtract clipping from one. The excess interval $\{\phi>u\}=(-r,r)$ is empty or connected. A bin covering at least $h$ of it pays its whole excess $\int_{I_j}(\phi-u)_+$. Only two partial bins can remain. In each, select a length-$h$ subinterval containing the entire intersection. The deficit on the outside pieces is at most $(\ell_1^2+\ell_2^2)\|\phi'\|_\infty/2<h^2/8$ by integrating distance from the crossings. This covers the case of two crossings in a single bin.

For the second bound the claim is automatic when $r\le 2h$, or when the excess interval is empty. Otherwise the deficit outside either crossing at distance $s$ is at most $u(rs+s^2/2)$. The total lost excess is at most $u(rh^2+h^3/3)$. Raising the level from $u$ to $ue^{2h^2}$ raises the Gaussian integral by at least

$$
 2u\int_0^{2h^2}\sqrt{r^2-2s}\,ds\ \ge\ (8/3)urh^2,
$$

using $\sqrt{r^2-2s}\ge r\sqrt{1-s/(2h^2)}$. This proves (1).

In $H_p(b)=\mathbb E\min(1,e^{-b}/\prod_i p_i)$ the factors are realized conditional probabilities. Replace the last factor by $h\phi(Z_D)$ using (1) at the level given by the prefix. Continue backwards, keeping the replacement normals independent. For the Gaussian lower bound integrate the minimum separately on each grid cell. Thus uniformly in $b$,

$$
 G(b)\le H_{p^G}(b),\qquad H_p(b)\le
 \min\{G(b)+c,\ G(b-2Dh^2)\},\qquad c=Dh^2/4. \tag{2}
$$

The second estimate alone weakens the grid condition in the submitted (6) to $Dh^2=o(1)$ for a vanishing uncertainty. Its contribution to the uncertainty in nats is $O(Dh^2)$.

**Adverse control.** The standard Gaussian does not maximize every clipped mass even among its translates. Take width 2 in dimension one and compare a boundary at zero to a cell centered at zero. The first law has two central masses in $(.477,.478)$, the second has one in $(.682,.684)$. All other individual masses are below $.2$. At cap $.2$ the centered cell gives larger clipped mass, at $.6$ it gives smaller. The checker verifies the intervals via Taylor integration. Also, majorization alone cannot order optimal rounding loss. For $N=2$, $(1/2,1/2)$ is exact whereas $(3/4,1/4)$ incurs TV $1/4$.

### Discrete optimization

Every attainable probability is an integer multiple of $1/N$ and every such law is attainable. Put $v_j=Np_j$, $w_j=\{v_j\}$, $K=\sum w_j=N-\sum\lfloor v_j\rfloor$. Reward for a unit of probability $1/N$ in the overlap is $1/N$ for each floor unit, then $w_j/N$, then zero. Allocate the last $K$ units to the largest remainders. Summability ensures these exist on countable support, including ties. This is [Böcherer and Geiger, Algorithm 1 and Proposition 1](https://arxiv.org/pdf/1307.6843#page=4), already proved for countable laws.

The largest $K$ remainders sum to $\min_{0\le\lambda\le1}[K\lambda+\sum(w_j-\lambda)_+]$. Subtracting from $K$ and dividing by $N$ gives the exact dual

$$
 R_N(p)=\sup_{t\ge0}F_p(t),\quad
 F_p(t)=N^{-1}\sum_j j_\lambda(v_j),\qquad
 j_\lambda(v)=\min(\{v\},\lambda)-\lambda\{v\},\quad \lambda=e^{-t}.
$$

Terms with $v<1$ equal $\min(v,\lambda)-\lambda\min(v,1)$, those with $v\ge1$ lie in $[0,\lambda(1-\lambda)]$. Consequently

$$
 H_p(a+t)-\lambda H_p(a)\le F_p(t)\le(1-\lambda)H_p(a+t). \tag{3}
$$

The right inequality follows directly for $v<1$ too. There is no missing factor of two. At fixed $t$ the lower expression is nonincreasing in $a$ since its contribution per unit of mass is constant for $v\le\lambda$, decreases to zero on $[\lambda,1]$ and stays zero. The same holds for the continuous Gaussian version. Dyadic budgets are nested by tape padding.

## 2. Independent finite certificate

Run the following from this directory. The same command reproduces the full [saved output](checks.txt).

```bash
python3 -B check.py | diff -u checks.txt -
```

[check.py](check.py) uses only integer arithmetic, with no imported code, sampling, fitted constants or cdf evaluations. It refuses to run with assertions disabled. The run here took about three seconds on one CPU thread. The checker also compares the dual and both bounds against exhaustive allocations on 1,456 four-label instances. Those fixtures test the algebra. The analytic proof handles the full class.

For $L=2821772544$ I obtain the following enclosures, rounded outwards.

| Quantity | Certified interval |
|---|---|
| Gaussian lower test at $L-1$, $t=7.07$ | $[1.00040653965955169,1.00040653965955178]\,10^{-6}$ |
| Upper test at $L$, original opposite endpoints | $[0.99984538928457032,0.99984538928457040]\,10^{-6}$ |
| Optimizing $t$ for the continuous upper curve | $[7.0667159412842,7.0667159412860]$ |
| Upper test with narrower endpoints | $[0.99981985587788654,0.99981985587788662]\,10^{-6}$ |

These intervals enclose the bounding expressions. Optimal TV can lie strictly inside the bounds. The lower test is $G(a+t)-e^{-t}(G(a)+c)$. The upper curve is $(1-e^{-t})G(a+t)+c$. Its derivative has the sign of $Q_{k+1}(x)/f_{k+1}(x)-(e^t-1)$ for $x=a-C+t>0$. The ratio is decreasing since it equals $\int_0^\infty(1+u/x)^k e^{-u}du$, and the checker proves the opposite signs on the proposed bracket. The extra $L+12$ tail charge in the submitted code also checks out. This review does not certify a streaming implementation.

### Independent arithmetic

The submitted recurrence sums 60,001 positive Poisson terms including the initial one. Its omitted ratio is bounded by the geometric series starting with the next multiplier $(k-60000)/x$. I checked the direction of both divisions, the log range reduction, the first omitted power 163, the Stirling inequalities and the imported Machin and exponential remainder signs. The two-sided factorial bound used there is [Robbins (1955)](https://heuklyd.github.io/papers/pdf/Robbins-1955.pdf). The code's statements for the finite table are strict when evaluated at full precision. The stray backtick in the reference to section 3 in (6)'s proof is editorial.

Here is a different tail calculation. With $n=k$, put

$$
 I_j=\int_0^\infty y^j(1+y)^n e^{-xy}\,dy,\qquad
 r_j=xI_j/I_{j-1}.
$$

Substitution in the gamma integral gives $Q_{n+1}/f_{n+1}=x I_0$. Integrate the derivative of $y^j(1+y)^{n+1}e^{-xy}$, retaining the nonzero endpoint for $j=0$. This gives

$$
 r_j=\frac{jx}{x-n-1-j+r_{j+1}},\qquad
 xI_0=\frac{x}{x-n-1+r_1}.
$$

All denominators used have positive constant part. Start with $0\le r_{200}\le200x/(x-n-201)$ from positivity alone. Reverse the endpoints on each of 199 subsequent reciprocal steps. This needs no assumption about convergence at infinite depth.

For the log factorial residual $R_n$ after the leading Stirling terms, $R_n\to0$ and

$$
 R_n-R_{n+1}=\sum_{m\ge1}\frac{(2n+1)^{-2m}}{2m+1}.
$$

It lies between $1/[12(n+1)(n+2)]$ and $1/[12n(n+1)]$ by the first term and a geometric sum. Telescoping gives the independent bounds $1/[12(n+1)]<R_n<1/(12n)$. Use $\log f_{n+1}(x)=n\log(x/n)-(x-n)-\frac12\log(2\pi n)-R_n$.

The unit is $10^{-64}$. The checker uses $\pi/4=\arctan(1/2)+\arctan(1/3)$ with alternating bounds, 199 terms of $-\log(1-y)$ for $0\le y\le1/2$ with remainder at most $2/(200\cdot2^{200})$, and Taylor degrees 201 and 202 for $e^{-x}$ on $[0,32]$. Taylor's theorem gives the signs even when early magnitudes increase. Every operation rounds its endpoints outward. For the phase control, integration through power 83 gives a lower bound and adding power 85 gives an upper bound. The square comparisons for the normalizing constant are exact.

## 3. Squeezing the finite window

The original inequalities alone give failure through $2821772543.68682861$ and success from $2821772543.69558716$ in $\log_2N$. Two refinements yield the narrower window at the start of this report.

### A monotone upper bound for the actual rounding error

Use the successive conditional preimages from section 1. In the interval containing the sampled $Z_i$ select a length-$h$ subinterval containing $Z_i$. Its minimum density is at least $\phi(Z_i)\exp(-h|Z_i|-h^2/2)$. Thus on $\|Z\|\le (1+1/256)\sqrt D$,

$$
 v=Np_{\rm realized}\ \ge\ w=\exp(a-C-\|Z\|^2/2-\delta),
 \qquad \delta=(257/256)Dh+Dh^2/2.
$$

The complement has mass at most $e^{-512}$ by optimizing the chi-square exponential bound. Indeed $((1+s)^2-1-2\log(1+s))/2\ge s^2/2$ for $s>0$. No independence between a coordinate and the location of its bin is assumed.

For $\lambda\le1/2$ a nonincreasing majorant of $j_\lambda(v)/v$ is

$$
 U_\lambda(v)=\frac{\min(v,\lambda)-2\lambda\min(v,1/2)+\lambda\min(v,1)}{v}.
$$

It agrees up to $1/2$, is $\lambda$ up to 1, then $\lambda/v$. Evaluating at $w$ instead of $v$ gives the uniform upper test, writing $z=a-C-\delta$,

$$
 F_p(t)\le Q_{k+1}(z+t)-e^{-t}B(z)+e^{-512},\qquad
 B(z)=2Q_{k+1}(z+\log 2)-Q_{k+1}(z).
$$

For the positive $B$ certified here the unique stationary maximum in the bracket follows since $e^t f_{k+1}(z+t)$ increases. The sign test in the program multiplies $e^{-t}B-f_{k+1}$ by the positive survival-to-density ratio. Each factor is enclosed independently. The $\lambda>1/2$ region is below goal by $(G(a)+c)/2$ from (3). These upper tests remain valid for every larger $a$ by monotonicity of $U_\lambda$ and $G$.

### Recovering part of the Gaussian lower remainder

For $m\ge1$ put $P(s)=H_p(a-\log s)$. The contribution from $m\le v_j\le m+1$ to the dual is exactly

$$
 P(m+\lambda)-(1-\lambda)P(m)-\lambda P(m+1).
$$

This follows by checking the linear pieces of the three minima. All contributions are nonnegative. For $p^G$, replacing $P$ by the continuous Gaussian costs at most $c$ per interval in a lower bound. After changing variables $v=e^{a-C-Y}$ with $Y\sim\Gamma(k,1)$, the first 32 such continuous terms sum to

$$
 \int_1^{33} j_\lambda(v) f_k(a-C-\log v)\,\frac{dv}{v^2}.
$$

For $(L-1)\log 2\le a\le L\log 2$, the density is at least $f_k(L\log 2-C)$ since the entire range is above $k$. Off the initial fraction $\lambda$ of each interval, $j_\lambda(v)=\lambda(1-\{v\})$. Dropping those initial pieces costs at most $\lambda^2\sum_{m\ge1}m^{-2}<2\lambda^2$ in the unweighted-density integral. Thus add to the original lower test at $t=7.07$ the positive quantity

$$
 \lambda f_k(L\log2-C)
 \left(\sum_{m=1}^{32}m^{-1}-\log33-2\lambda\right)-32c.
$$

It is uniform on the stated band. Below the band the original lower test suffices. The checker verifies both refined endpoints at the printed decimals as well as the rational bisection witnesses. The procedure does not extrapolate a fitted TV curve or rely on monotonicity of $R_N$ for general $N$.

## 4. Coarser grids

### Review of the submitted asymptotic

Let $0<\epsilon<1$ be fixed, $D\to\infty$, $Q_{k+1}(x_\epsilon)=\epsilon$, $r=f_{k+1}(x_\epsilon)$, $t_0=\log(\epsilon/r)$ and

$$
 A=C+x_\epsilon-1-t_0.
$$

A center $B$ with uncertainty $O(e_D)$ in nats means that budgets $a=L\log2<B-K e_D$ fail and those above $B+K e_D$ succeed for some fixed $K$ and all large $D$. This is the precise interpretation of $\lceil(B+O(e_D))/\log2\rceil$. It does not settle a bit when the interval straddles a multiple of $\log2$.

The gamma central limit theorem, including half-integer shapes by a bounded-shape remainder, puts $x_\epsilon=k+O_\epsilon(\sqrt k)$. Stirling gives $r\asymp_\epsilon D^{-1/2}$. The density derivative is $O_\epsilon(1/D)$ in a central window of width $O(\sqrt D)$, and the global density maximum is $O(1/\sqrt D)$. At $a=A+v$, $|v|\le1$, the continuous upper maximum has $t=t_0+O_\epsilon(1/\sqrt D)$ by the decreasing ratio test, evaluated first at $t_0\pm1$. Its value is $\epsilon-rv+O_\epsilon(1/D)$. The continuous lower test at $t_0$ loses only $O_\epsilon(\log D/D)$ since $\lambda_0=e^{-t_0}=r/\epsilon$ and $G(a)-G(a+t_0)=O_\epsilon(\log D/\sqrt D)$. Both envelopes extend to more distant budgets in the required directions by (3). Dividing the additive grid charge by $r$ proves exactly the submitted (6). The horizontal estimate in (2) improves its uncertainty to

$$
 O_\epsilon(Dh^2+\log D/\sqrt D). \tag{4}
$$

The subtracted term in the Gaussian lower test uses the *upper* bound on $H_{p^G}(a)$, so it remains valid after this improvement.

### A phase comparison for all polynomially shrinking widths

Here is a wider regime with an explicit replacement center. Define the one-dimensional density $g_h=\phi*\mathrm{Unif}[-h/2,h/2]$. Put $X_h\sim g_h$, $W_h=-\log(hg_h(X_h))$, and let $\mu_h,\sigma_h^2,\kappa_h$ be its mean, variance and third centered moment. Write $z=\Phi^{-1}(1-\epsilon)$. For any fixed $\eta>0$ and $h=O(D^{-\eta})$, the minimax center is

$$
 \boxed{B_h=D\mu_h+\sqrt D\,\sigma_h z
    +\frac{\kappa_h}{6\sigma_h^2}(z^2-1)
    +\log\frac{\phi(z)}{\epsilon\sigma_h\sqrt D}}
 \quad\text{with uncertainty }\quad
 O_{\epsilon,\eta}(h^2+\log D/\sqrt D). \tag{5}
$$

In particular for $Dh^4=o(1)$ one may use

$$
 A+\frac{Dh^2}{24}
 \quad\text{with uncertainty }\quad O_\epsilon(Dh^4+h^2+\log D/\sqrt D). \tag{6}
$$

At $h\sim c_0/\sqrt D$ the displacement of the real threshold is $c_0^2/24$ nats. The integer effect depends on the ceiling. For slower polynomial shrinkage (5) keeps the true moments. The continuous noise appearing in these moments is a proof device. The sampler has no free dither.

**Step 1. A conditional partition dominates a shifted regular grid in concentration.** In any preimage partition of the standard normal into intervals of length at least $h$, select a subinterval of width $h$ containing zero inside the bin containing zero. Extend it to a regular grid in both directions. The $m$ largest masses of the regular grid can be chosen consecutive and including the selected interval, since the masses decrease with absolute midpoint. The corresponding consecutive $m$ original bins cover their union, because the central bin covers the selected interval and every step extends at least $h$. Thus the ordered original probabilities dominate in every partial sum, with equal totals. Equivalently their clipped mass is no larger at any cap, since $\sum(p_j-u)_+=\sup_m(\sum_{j\le m}p_j^\downarrow-mu)$. The chosen shift can depend on the prefix. This comparison still holds against any nonnegative mixture of clipping tests.

The regular grid with midpoints $x_j=\theta+jh$ has masses $hg_h(x_j)$. Averaging its realized information over a uniform shift $\theta$ of length $h$ gives exactly the law of $W_h$ by integration over the cells of the midpoint lattice. This is the scalar dither identity behind [Zamir and Feder's randomized quantization](https://ieeexplore.ieee.org/document/119699/). We must control the worst shift and every history, so averaging alone is insufficient.

**Step 2. Uniform smoothing.** Define $K_m(y)=\Pr(W_{h,1}+\cdots+W_{h,m}+E\ge y)$ for independent copies and $E\sim\mathrm{Exp}(1)$. Fix any integer $q\ge2$. There is a fixed $m_0(q)$ such that for $m\ge m_0$ and $1\le j\le q$,

$$
 \|K_m^{(j)}\|_\infty\le C_q m^{-j/2} \tag{7}
$$

uniformly for sufficiently small $h$. Here are details justifying the needed uniformity. The function $\ell_h=-\log g_h$ satisfies $\ell_h'(0)=0$ and $1-h^2/4\le\ell_h''\le1$ by differentiating the tilted integral $\phi(x)\mathbb E e^{xU-U^2/2}$ with $|U|\le h/2$. All higher fixed derivatives are bounded by the corresponding tilted cumulant bounds for bounded $U$. In particular the centered information has uniformly bounded moments of each fixed order and variance tending to $1/2$, by Gaussian tails and dominated convergence.

For its characteristic function $\chi_h$ the modulus is at most $e^{-ct^2}$ near zero by Taylor expansion and is uniformly less than one on any compact annulus by continuity down to $h=0$ and the continuous nondegenerate limiting law. For $|t|\ge1$, remove $|x|\le |t|^{-1/2}$ from the integral of $g_h(x)e^{it\ell_h(x)}$. That piece costs $O(|t|^{-1/2})$. On each remaining half-line integrate by parts using $g_h/\ell_h'$, whose absolute value decreases away from zero and starts at $O(\sqrt{|t|})$. This gives the same bound. Fourier inversion now proves (7) by integrating $|t|^{j-1}|\chi_h(t)|^m$. Take $m_0>2q+2$ and use a sufficiently large fixed outer cutoff to get exponential decay there. The additional exponential factor has characteristic modulus at most one.

**Step 3. The worst conditional phase is close to the phase average.** With $W_h(x)=-\log(hg_h(x))$ and arbitrary $y$, apply the shifted trapezoidal rule to

$$
 T(x)=g_h(x)\big[K_m(y-W_h(x))-K_m(y-W_h(0))\big].
$$

Subtracting the constant changes neither quadrature error nor its sign, since $h\sum_jg_h(x_j)=\int g_h=1$. The mean value theorem, (7), the bounds on $\ell_h$ and Gaussian decay show $\int|T^{(q)}|\le C_q/\sqrt m$. In detail the undifferentiated bracket costs $O(x^2/\sqrt m)$, and each differentiated bracket is bounded by a fixed polynomial in $|x|$ times $1/\sqrt m$. Derivatives of $g_h$ have uniform Gaussian envelopes times polynomials. Periodize $T$ at spacing $h$ and integrate by parts $q$ times in each nonzero Fourier coefficient. Summing the absolute bounds gives quadrature error at most $2\sum_{j\ge1}j^{-q}(h/(2\pi))^q\|T^{(q)}\|_1$. This is uniform in $y,\theta$.

Conditional on a prefix, the one-step expression $\sum_i p_i K_m(y+\log p_i)$ is a mixture of $\sum_i\min(p_i,e^{S-y})$ over an independent remaining information sum $S$. Thus step 1 allows the regular grid upper bound. Step 3 replaces that grid by its phase average with error $C_q h^q/\sqrt m$. The Gaussian is a regular grid already and the error for it is two-sided.

For the last $m_0$ steps use (2), and also (2) averaged over independent uniform grid phases. Both the Gaussian grid and $K_{m_0}$ lie between the continuous Gaussian profile and that profile shifted right by $2m_0h^2$. The general conditional law obeys the same upper bound. Starting there and iterating backwards gives, with $d=2m_0h^2$,

$$
 K_D(b+d)-C_q\sqrt D h^q\ \le H_{p^G}(b),\qquad
 H_p(b)\le K_D(b-d)+C_q\sqrt D h^q. \tag{8}
$$

All comparisons hold conditionally before averaging. No independence of the selected phases is needed.

**Step 4. Invert the smooth comparison.** Let $s=\sigma_h\sqrt D$, $\beta=\kappa_h/(6\sigma_h^2)$ and $x=D\mu_h+sz+1+\beta(z^2-1)$. Uniformly for bounded $v$,

$$
 K_D(x+v)=\epsilon-\phi(z)v/s+O_\epsilon(D^{-1}),\qquad
 -K_D'(x+v)=\phi(z)/s+O_\epsilon(D^{-1}).
$$

For clarity, these are direct Fourier expansions. For the centered sum with $E-1$ included, divided by $s$, the characteristic function on $|t|\le D^{1/12}$ is
$$
 e^{-t^2/2}\left[1+\frac{\kappa_h(it)^3}{6\sigma_h^3\sqrt D}\right]
 +O\!\left(D^{-1}e^{-ct^2}(t^2+t^4+t^6)\right).
$$
Expand the log near zero to fourth-order remainder using the uniform fourth moments. The centered exponential contributes $O(t^2/D)$. Outside this range the three frequency bounds of step 2 make both the integral and the integral with weight $1/|t|$ exponentially small in a positive power of $D$. Invert for the density and for the cdf difference by dividing the difference of characteristic functions by $-it$ before inversion, justified by integrability and zero difference at infinity. The first survival correction at standardized $z$ is $\kappa_h(z^2-1)\phi(z)/(6\sigma_h^3\sqrt D)$, yielding the display. The extra $1$ in $x$ is exactly the mean of $E$.

Take $t_h=\log(\epsilon s/\phi(z))$. At $a=B_h+v=x-1-t_h+v$, the continuous upper test with $K_D$ is, for $t=t_h+u$ and bounded $u$,

$$
 \epsilon-\frac{\phi(z)}s[v+u+e^{-u}-1]+O_\epsilon(D^{-1}).
$$

The region $t\ge t_h+2$ is excluded by $K_D(a+t_h+2)$ alone. On $0\le t\le t_h-1$ the derivative is positive by the uniform density expansion over this $O(\log D)$ window, where $K_D=\epsilon+o(1)$ and $-K_D'=(1+o(1))\phi(z)/s$. Hence the maximum has the displayed value at $u=0$ up to $O_\epsilon(1/D)$. The lower test there loses $O_\epsilon(\log D/D)$ using (7). By (8) the further uncertainty in nats is $O_q(h^2+D h^q)$. Choose $q>3/(2\eta)$ to get (5). For more distant budgets the original pointwise tests are monotone in $a$.

Finally, near $w=0$,
$$
 \log\int g_h^{1-w}=\log\int\phi^{1-w}+w h^2/24+O(h^4)
$$
with three derivatives in $w$. Indeed $g_h=\phi+h^2\phi''/24+O(h^4)$ under integration. Differentiating the tilted integral in step 2 with $U=hU_0$ bounds the needed $h$ derivatives relative to $g_h$ by polynomials in $|x|$, so Taylor remainders after the $w$ derivatives are integrable uniformly. The second-order coefficient uses $\mathbb E_{\phi^{1-w}/\int\phi^{1-w}}(X^2-1)=w/(1-w)$. Thus $\mu_h$ increases by $h^2/24+O(h^4)$ relative to the information of $h\phi(Z)$, while $\sigma_h^2=1/2+O(h^4)$ and $\kappa_h=1+O(h^4)$. Applying step 4 also to the unblurred information gives $A$ up to $O_\epsilon(D^{-1/2})$ in that case, since $K_D=G$. Taking $q\ge 6$ in (8) proves (6).

## 5. The next rounding term

On the narrower regime $h\le D^{-3/2}$ one can go further. Retain the exact gamma notation of section 4, let $\lambda_0=r/\epsilon$, and denote Euler's constant by $\gamma_{\rm E}$. A minimax center in nats is

$$
 \boxed{ A-\tfrac12(k/x_\epsilon-1)
   -\lambda_0(1+t_0-\gamma_{\rm E}) }
 \quad\text{with uncertainty }\quad
 O_\epsilon\!\left(Dh+\frac{\log^2 D}{D}\right). \tag{9}
$$

For $h=o(D^{-3/2})$ this resolves every term of order $D^{-1/2}$ in the displacement from $A$. At the endpoint $h=D^{-3/2}$ it still identifies the larger logarithmic term. These are asymptotic statements at fixed $\epsilon$. The coefficients alone should not be used to round the finite answer.

The difficulty is that $j_\lambda$ oscillates, so the clipping comparison cannot simply be substituted in the exact dual. The following argument controls possible gains from those oscillations. Define $v_f=e^a h^D f$, and define $F_f^\circ(t)=(e^ah^D)^{-1}\int j_\lambda(v_f(x))\,dx$. Binning $f$ followed by spreading its masses uniformly in each cell gives a histogram $\bar f$ with $F_p(t)=F^\circ_{\bar f}(t)$ and $H_p=H^\circ_{\bar f}$. This is an analytic identity. We show uniformly for $a=A+v$, $|v|\le1$,

$$
 \sup_f R_N(p)=\sup_t F_{\phi_D}^\circ(t)
             +O_\epsilon(h\sqrt D+D^{-2}). \tag{10}
$$

### 5.1. Continuous stability from sublevel volumes

Let $f^*$ be the symmetric decreasing rearrangement about zero, so every upper level set is replaced by a ball of equal volume. Write $T=\mathrm{TV}(f^*,\phi_D)$. For $D\ge2$ the ratio $f^*/\phi_D$ is nonincreasing in radius. Here is a proof giving the extra property beyond ordinary continuous majorization.

Translate to the mode of $f$. Along any ray the potential above its minimum is $\rho^2/2$ plus a convex function minimized at zero. Let $R_\theta(y)$ be the radius of that ray's sublevel at potential height $y>0$. It satisfies $R_\theta(y_2)^2-R_\theta(y_1)^2\le2(y_2-y_1)$ for $y_2\ge y_1$. With spherical **probability** measure, the equal-volume ball has squared radius $\|R_\theta(y)^2\|_{L^{D/2}}$. The triangle inequality gives the same increment bound. Inverting, the rearranged potential minus squared radius over two is nondecreasing. All rays are continuous and strictly increasing away from the mode by strong convexity.

Consequently $J(q)=\int_{B_q}(f^*-\phi_D)$, with $B_q$ the centered ball of Gaussian mass $q$, is concave in $q$, zero at both endpoints and has maximum $T$. Its derivative in Gaussian mass is the decreasing density ratio minus one. Hence $J(q)\ge\min(q,1-q)T$. Testing the excess over the cap for $f^*$ on the ball where $\phi_D>e^{-b}h^{-D}$ yields

$$
 G(b)-H_f^\circ(b)\ge J(q)\ge\min(q,1-q)T. \tag{11}
$$

On any central annulus with $q,1-q\ge c_0>0$, monotonicity also gives $|f^*/\phi_D-1|\le T/c_0$ by integrating over the interior or exterior. Both facts will be needed. Rearrangement preserves integrals depending only on the density value.

For $|t-t_0|\le1$ put $b=a+t$. In (11) $q\to1-\epsilon$ uniformly. Decompose
$$
 F_f^\circ=H_f^\circ(b)-\lambda H_f^\circ(a)+J_f,\qquad
 J_f=(e^a h^D)^{-1}\int j_\lambda(v_f)\mathbf 1_{\{v_f\ge1\}}.
$$
The second term can gain at most $\lambda T$ over its Gaussian value, since clipping differences for normalized laws are bounded by TV. The first loses at least $c_\epsilon T$.

For $T$ larger than a small fixed constant, $0\le J_f\le\lambda$ is absorbed by that loss for large $D$. For smaller $T$, work with $f^*$ and split according to $u=v_{\phi_D}$. On $1/2\le u\le D$ we are in a central annulus, since the width in gamma coordinates is $\log(2D)$ and the center is $x_\epsilon+O_\epsilon(\log D)$. The function $j_\lambda(w)\mathbf1_{\{w\ge1\}}$ is continuous and 1-Lipschitz. Thus the gain here is at most $C_\epsilon T$ times the Gaussian mass of this annulus, or $O_\epsilon(T\log D/\sqrt D)$. On $u<1/2$ the ratio is bounded above by its value at the outer boundary of the annulus, which is below 2 for small enough $T$. Both integrands vanish. On $u>D$ the absolute gain is at most

$$
 \lambda\int_D^\infty f_k(a-C-\log u)\,\frac{du}{u^2}=O_\epsilon(D^{-2}),
$$

using the density zero outside positive arguments. Hence for some $c_\epsilon>0$,

$$
 F_f^\circ(t)\le F_{\phi_D}^\circ(t)-c_\epsilon T+O_\epsilon(D^{-2}). \tag{12}
$$

The $D^{-2}$ remainder can even be replaced by $O_\epsilon(D^{-1}e^{-c'_{\epsilon}\sqrt D})$. Replace the cutoff $D$ in this split by $e^{\alpha\sqrt D}$ with sufficiently small fixed $\alpha>0$. The Gaussian mass of the annulus is now at most $C\alpha+o(1)$ by the global density bound. Both endpoint quantiles remain a fixed distance from zero and one, so choose $\alpha$ small enough to absorb the annular gain in (11). The inner integral gives the asserted exponentially decreasing remainder. The histogram error in (10) still remains.

### 5.2. Why a nearly extremal histogram can be compared to its density

There is no uniform small histogram error over all strongly log-concave densities. We first exclude very thin directions for a competitive law.

For fixed $a$ in (10), it suffices to consider pairs $(p,t)$ reaching the Gaussian lower test $G(a+t_0)-\lambda_0(G(a)+c)$, since the Gaussian itself reaches at least that value. By (2) and the unimodal upper envelope, such pairs have $|t-t_0|\le1$ for large $D$. Indeed at $t=t_0+u$, $u=\pm1$, the upper test loses $r(u+e^{-u}-1)+O_\epsilon(1/D)$ from $\epsilon-rv$, while the lower test is within $O_\epsilon(\log D/D)$. In particular $H_p(b)\ge G(b)-O_\epsilon(D^{-1/2})$ for $b=a+t$.

Let $\rho=D^{-1/2}$, $f_\rho=f*\phi_{\rho}$ with $\phi_{\rho}$ the isotropic Gaussian kernel of coordinate standard deviation $\rho$. Conditional spreading inside each cell couples $f$ to $\bar f$ within distance $h\sqrt D$. After convolution the two laws differ by TV at most $h\sqrt D/\rho$, obtained by integrating the Gaussian directional derivative. Clipping is concave, so convolution increases the continuous clipped integral of $\bar f$. Therefore $H_{f_\rho}^\circ(b)\ge G(b)-O_\epsilon(D^{-1/2})$. Completing the square in the convolution and applying Prékopa shows that $f_\rho$ has curvature at least $1/(1+\rho^2)$. After rescaling to curvature one the reference Gaussian profile at this test is $G(b-\frac D2\log(1+\rho^2))=G(b)+O_\epsilon(D^{-1/2})$. Thus the deficit from this rescaled reference is at most $C_\epsilon/\sqrt D$.

For clarity, that bound forces every projection of the rescaled density to have variance bounded below by a fixed positive number. Choose any unit direction first in an orthonormal basis, and generate real coordinates by successive conditional normal quantiles. Each conditional log density exceeds or equals $\log\phi(Z_i)$ by section 1. If the first marginal $g$ has standard deviation $s$, the interval about its mean of radius $2s$ contains mass at least $3/4$. The part there with $g<1/(16s)$ has mass at most $1/4$. Intersecting the rest with $|Z_1|\le2$ leaves at least $1/4$. For sufficiently small $s$, $\log(g/\phi(Z_1))\ge M$ on this event for any prescribed fixed $M$. The remaining independent normal reference sum plus the clipping exponential has law $\Gamma((D-1)/2+1,1)$. Conditional on this event the loss is at least the mass of an interval of length $M$ starting at the rescaled threshold minus $C+Z_1^2/2$. This lies within $O_\epsilon(\sqrt D)$ of the mean and has mass at least $c_\epsilon M/\sqrt D$ for all large $D$, by Stirling. The constant may be taken independent of fixed $M$ once $D$ is sufficiently large depending on $M$. Choosing $M$ large contradicts the deficit bound. Undo the rescaling and subtract the variance $\rho^2$ to conclude $\operatorname{Cov}(f)\succeq c_\epsilon I$.

We now bound the integrated gradient. Center $X\sim f$ at its **mean**, absorbing any linear term into $V$. Put $\Delta=D-\mathbb E\|X\|^2$. Scalar contraction gives each variance at most one by taking two independent copies. Integration by parts gives
$$
 \mathbb E\nabla V(X)=0,\qquad \mathbb E[X\cdot\nabla V(X)]=\Delta.
$$
Finite convex potentials are locally Lipschitz and differentiable almost everywhere. These integrations hold line by line. On each unit interval a coordinate section of the density is unimodal and its total variation is at most twice the maximum there. The Gaussian envelope from an affine minorant makes the resulting bounds summable even with a linear weight.

Choose a subgradient $g_0$ of $V$ at zero and put $W(x)=V(x)-V(0)-g_0\cdot x$. Then $0\le\mathbb EW\le\mathbb E[X\cdot\nabla W]=\Delta$. Each centered unit projection has uniformly bounded fourth moment by scalar contraction, comparing two independent copies and using Jensen. Its variance lower bound therefore implies $\Pr(u\cdot X\ge r_0)\ge p_0>0$ for fixed $r_0,p_0$ depending only on $\epsilon$. Indeed interpolation bounds its first absolute moment below, centering gives half of that for the positive part, then Cauchy–Schwarz bounds the tail probability below. By Markov, $\{W\le 2\Delta/p_0\}$ has support function at least $r_0$ in every direction and contains that ball by convexity. If $\Delta=0$, $W$ vanishes everywhere by positivity. Testing the supporting inequality at a point of the ball in the gradient direction gives
$$
 r_0|\nabla W(x)|\le x\cdot\nabla W(x)+2\Delta/p_0.
$$
Taking expectations and using $\mathbb E\nabla V=0$ gives $\mathbb E|\nabla V|\le2\mathbb E|\nabla W|=O_\epsilon(\Delta)$.

Rearrangement minimizes the integral against $\|x\|^2$ by filling centered balls at every level. Consequently
$$
 \Delta\le\int\|x\|^2(\phi_D-f^*)\,dx
 \le DT+\mathbb E_{\phi_D}(\|Z\|^2-D)_+\le DT+\sqrt{2D}.
$$
Thus $\|\nabla f\|_1=\int|\nabla f|\le C_\epsilon(\sqrt D+DT)$.

On each cube the dimension-free $L^1$ Poincaré bound gives $\|f-\bar f\|_1\le C h\|\nabla f\|_1$ after summing. One proof maps independent normals to the cube coordinatewise by the scaled normal cdf, with derivative norm at most $h/\sqrt{2\pi}$. Bound deviation from the mean by the expected difference of two independent copies. Connect their normal inputs by $Z\cos t+Z'\sin t$ for $0\le t\le\pi/2$. The velocity at each $t$ is an independent standard normal vector, so the expected absolute directional derivative is bounded by an absolute constant times $h$ times the average gradient norm on the cube. Local Lipschitzness suffices.

Finally $j_\lambda$ is 1-Lipschitz, including at the integers, so $|F_p-F_f^\circ|\le C_\epsilon h(\sqrt D+DT)$. The term $O_\epsilon(hDT)$ is absorbed by (12). For the Gaussian itself the histogram cost is $O(h\sqrt D)$ directly. This proves (10). The argument bounds rearranged distance and only invokes the histogram estimate on competitive targets.

### 5.3. Evaluation of the Gaussian dual

Write $d=f_{k+1}'(x_\epsilon)=(k/x_\epsilon-1)r$. For $|t-t_0|\le1$ the residual from section 5.1 is
$$
 J_{\phi_D}=\int_1^\infty j_\lambda(u) f_k(a-C-\log u)\,\frac{du}{u^2}
 =\lambda r\gamma_{\rm E}+O_\epsilon(D^{-3/2}\log D).
$$

Indeed $f_k(x_\epsilon)=r+O_\epsilon(1/D)$ and $\|f_k'\|_\infty=O(1/D)$ by evaluating the derivative at its extrema $k-1\pm\sqrt{k-1}$ for large $k$. The weight $(1+\log u)/u^2$ is integrable. The difference between $j_\lambda(u)/\lambda$ and $1-\{u\}$ is bounded by one on the first $\lambda$ part of each unit interval and zero elsewhere, with total weighted cost $O(\lambda)$. Finally
$$
 \int_1^\infty(1-\{u\})\,du/u^2
  =\sum_{m\ge1}\left(\frac1m-\log(1+1/m)\right)=\gamma_{\rm E}.
$$

With $t=t_0+u$, $|u|\le1$, Taylor expansion of $G(a+t)-\lambda G(a)+J_{\phi_D}$ now gives
$$
 \epsilon-rv-r(u+e^{-u}-1)
 -\tfrac12d(1-v-u)^2
 -\lambda_0 e^{-u}r(1-v+t_0-\gamma_{\rm E})
 +O_\epsilon(D^{-3/2}\log^2D).
$$
Here $f_{k+1}''=O_\epsilon(D^{-3/2})$ in the central window. The two correction terms change by at most $O_\epsilon(|u|\log D/D)$ from their value at zero. Since $u+e^{-u}-1\ge c' u^2$ on this interval, optimizing improves the value at zero by at most $O_\epsilon(D^{-3/2}\log^2D)$ by completing a square. The same localization as in section 5.2 applies to the continuous Gaussian maximum. At $u=0$ the displayed main expression decreases in $v$ with derivative $-r+O_\epsilon(1/D)$. Solving about $v=0$, dividing (10)'s residual by $r$ and using $v=O_\epsilon(\log D/\sqrt D)$ at the root proves (9). For dyadic caps the implications outside the local window follow by padding, or by the coarse envelopes. This is how the Gaussian lower witness and the full class agree through the stated order despite the failure of exact grid majorization.

## 6. What the hard cap costs beyond support size

Allow arbitrary probabilities on at most $M$ output labels with the same full knowledge of the target. The optimal error is the probability outside the $M$ heaviest labels. Equivalently it is

$$
 \mathcal E_M(p)=\sup_b [H_p(b)-M e^{-b}].
$$

Indeed the mass inside is the minimum over caps $u$ of $Mu+\sum_j(p_j-u)_+$, attained between adjacent ordered masses. Arbitrary weights are a genuine relaxation of the hard cap. This also supplies an exact comparison to optimal fixed-length almost-lossless source coding.

For the Gaussian continuous curve the analogous calculation fills a ball of volume $Mh^D$. Let $y$ solve $Q_k(y)=\epsilon$. Dividing the volume of the ball of radius $\sqrt{2y}$ by $h^D$ and taking the log gives the real log support threshold

$$
 S_*=C+y+\log f_{k+1}(y).
$$

It follows directly from (2) that $\log M<S_*$ fails for the Gaussian and $\log M\ge S_*+2Dh^2$ suffices for the class. The shift of $b$ rescales $M$ by $e^{-2Dh^2}$. The checker brackets $y$ by $Q_k=Q_{k+1}-f_{k+1}$ and tests the increasing volume at both ends using only small negative exponentials. It proves failure through $\log_2 M=2821772523.76522350$ and success from $2821772523.76522446$. The smallest power-of-two support budget has exponent **2,821,772,524**. The difference of the two integer exponents is **20**. Realizing those arbitrary weights may require additional random bits.

There is also a simple general gap law. In the polynomial-width regime of (5), the real log support center is $B_h+\log\epsilon$ with uncertainty $O_{\epsilon,\eta}(h^2+D^{-1/2})$. To see this, write $S=\sum_{i=1}^D W_{h,i}$. Then $K_D(b)=\mathbb E\min(1,e^{S-b})$. The expression $K_D(b)-Me^{-b}$ has derivative $e^{-b}(M-\mathbb E[e^S\mathbf1_{S<b}])$. At the maximum it equals $\Pr(S\ge b)$. At error $\epsilon$, the expansion in step 4 without $E$ gives $b=D\mu_h+sz+\beta(z^2-1)+O_\epsilon(D^{-1/2})$, and
$$
 M=e^b\int_0^\infty e^{-u} f_S(b-u)\,du
   =e^b[\phi(z)/s+O_\epsilon(D^{-1})].
$$
Here $f_S$ is the density of $S$. Its uniform derivative bound $O(1/D)$ follows from the same Fourier estimate (7) without $E$. Substitution gives the stated center. Applying (8) translates the horizontal shift into a log support shift. The vertical error $O_q(\sqrt D h^q)$ changes the log threshold by $O_{\epsilon,q}(D h^q)$, since the slope of the maximized expression in $\log M$ has magnitude $M e^{-b}\asymp_\epsilon D^{-1/2}$ uniformly in a fixed neighborhood of the target error. Choose the same $q$ as in section 4.

Hence before taking ceilings the minimax log cost of fair sampling exceeds the minimax log support cost by **$\log(1/\epsilon)+o(1)$ nats** on all these grids. Second-order equivalence of the two information problems is compatible with this nonzero constant.

### What survives at fixed width

For the full class at any fixed $h>0$, write $q_\theta$ for the scalar Gaussian regular grid probabilities and $H_{\max}=\max_{0\le\theta\le h}\sum_j -q_{\theta,j}\log q_{\theta,j}$. The minimax center is $D H_{\max}$ up to $O_{h,\epsilon}(\sqrt D)$ nats. Indeed for any prefix, step 1 of section 4 and concavity give, for $0<t\le1/2$,
$$
 \mathbb E[e^{t I_i}\mid\text{prefix}]=\sum_j p_{i,j}^{1-t}
 \le\max_\theta\sum_j q_{\theta,j}^{1-t}\le e^{tH_{\max}+C_h t^2},
$$
where $I_i$ is the next realized conditional information. The concave power is a positive mixture of caps by integrating its negative second derivative. Gaussian tails and the elementary lower bound on each mass by $h$ times the smallest density on its bin make the Taylor bounds uniform in phase and the maximum attained. Iterate, add the independent clipping exponential, and use Markov with $t=D^{-1/2}$ at $DH_{\max}+K\sqrt D$ for large fixed $K$. This makes $H_p(a)\le\epsilon$, sufficient by (3). For the reverse direction translate each coordinate of a product Gaussian to the maximizing phase. Its information sum has mean $DH_{\max}$ and variance $O_h(D)$. At $a=DH_{\max}-K\sqrt D$, (3) with a large fixed clipping shift and Chebyshev gives error above $\epsilon$ for large $K$. This argument uses the availability of translated Gaussians and does not identify the coefficient of $\sqrt D$.

## 7. Priority, limitations and decision

**Correctness.** The finite verdict uses sections 1–2. The sharper finite brackets in section 3 and the support comparison in section 6 are separately certified. Sections 4–5 give analytic arguments, with no numerical extrapolation. The difficult points are the prefix-dependent grid phases and the lack of a uniform density-to-histogram error for very thin targets. The proof handles the first by smooth averaging only after a fixed number of coordinates, and the second by first excluding thin directions for competitive laws. The arithmetic checker does not formally verify these proofs.

**Closest prior results.** [Melbourne and Roberto, Corollary 2.5](https://arxiv.org/pdf/2110.03641#page=8) already prove continuous Gaussian majorization for this strong log-concavity class. This implies continuous clipped-mass order. The grid inequalities, the ratio and deficit argument for the oscillatory rounding objective, and the uniform control over adaptive phases require additional work. [Böcherer and Geiger](https://arxiv.org/pdf/1307.6843#page=5) settle the exact allocation given the probabilities. [Saad, Freer, Rinard and Mansinghka](https://arxiv.org/abs/2001.04555) study limited probability precision with entropy-efficient sampling, a model that can include variable consumption. The hard cap here forces denominator $2^L$. No advance in the underlying allocation algorithm is claimed.

[Nomura and Han, Theorems 3.1 and 3.4](https://arxiv.org/pdf/1106.1879#page=7) give second-order general-source resolvability and equivalence to fixed-length source coding at that order. Their variational distance is the full $\ell_1$ distance, twice our TV. [Nomura and Yagi](https://arxiv.org/abs/2404.11097) give first- and second-order smooth Rényi characterizations under multiple divergences. [Sakai and Tan](https://arxiv.org/abs/2003.05545) give higher-order expansions for smooth Rényi quantities and associated coding problems. Logarithmic terms in coding asymptotics and the entropy identity for dithered quantization have ample precedent. The identifiable additional claims here concern a minimax **constant gap** on changing grids, a higher-order correction for exact probability rounding, and a certified finite integer for a whole dependent class. I found no matching theorem in these primary sources. That is a bounded literature comparison and leaves priority open.

**Usefulness.** This is a lower bound and a matching existence theorem for a precisely specified output. It does not bound time, arithmetic precision, access to the likelihood, table construction, storage or the number of bits needed by a practical posterior sampler. It does not apply to a continuous target in TV, for which a finite seed always gives error one. Neither the empty-forest witness nor worst-case excess over the support bound predicts the cost on a particular data set. All asymptotic constants can depend on fixed $\epsilon$. No result here treats a vanishing target error or claims a universal extremizer for a fixed coarse grid.

**Decisive falsifier.** Either a deterministic mapping of $2^{2821772543}$ equiprobable inputs attaining TV at most $10^{-6}$ for the rounded standard Gaussian, or an allowed target whose optimal $2^{2821772544}$-type distance exceeds that tolerance, refutes the main answer. For the extension, a polynomial-width sequence with a nonvanishing departure from $\log(1/\epsilon)$ in the difference of real log thresholds would refute section 6. Integer ceilings must be removed in that test.

**Publication judgment — pursue for a specialist venue.** A focused information-theory paper at ISIT would be a reasonable first target. The strongest presentation is a result on fixed-length source simulation for quantized strongly log-concave laws. The exact integer is an application. A posterior-computation claim would require a computational model and an implementable upper bound. The single most useful next proof is to settle the minimax threshold for **fixed nonzero width**, by determining whether adaptive conditional grid shifts can change the coefficient of $\sqrt D$ relative to the best translated product Gaussian. The phase reversal in section 1 and the accumulated quadrature error in (8) explain why the current proof leaves that question open.
