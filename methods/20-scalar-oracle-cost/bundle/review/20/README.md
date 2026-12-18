# How tempering changes the cost of a batch of scalar draws

**Referee report on [Numenomics/papers #20](https://github.com/Numenomics/papers/issues/20). Pursue for a specialist venue.** The proposed squared logarithm survives review. It is the wrong benchmark for the ordinary products in much of the motivating example. I obtain a separation using the **same likelihood**, with a sharp dependence on the number of factors, their range, and, for a concentrated subclass, the ratio of data size to requested accuracy.

Take $M$ independent draws from a density on $[0,1]$ with log numerator

$$
f(x)=C+\beta\log P(x),\qquad
P(x)=\prod_{j=1}^n(1-x+\rho_j x),\qquad 1\le \rho_j\le B.
$$

The oracle knows the factors. The sampler knows $n\ge1$, $\beta$, and $4\le B\le\infty$ (the last allows arbitrarily large finite ratios). Write $L=1+\log M$. For $M$ sufficiently large, uniformly in $n,B$, the worst-case expected number of log-value calls has the following orders.

| Class | Minimax calls for the whole batch |
|---|---|
| Ordinary likelihood, $\beta=1$ | $\Theta(\min\{n,L\})$ |
| Average log likelihood, $\beta=1/n$ | $\Theta(\min\{n,L\min(L,\log B)\})$ |
| Ordinary, with **every** $\rho_j\in[2,4]$ | $\Theta(\min\{n,1+L/\log(2+n/L)\})$ |

These are proposed theorems with proofs below. In the third row the sampler knows that every ratio lies in $[2,4]$. In particular, if $n$ grows as a fixed positive power of $M$, it takes only a bounded number of calls in that row. In the first row many factors can be nearly flat. In the second row a bounded range already removes one logarithm. The full squared logarithm is possible with a single common power, even though no separate exponent carries information.

**Observation model.** In trial $j$, let $D_j$ be Bernoulli with parameter $x$ and let $C_j$ be an independent Poisson clutter count with mean $\lambda_j>0$. Observing $D_j+C_j=1$ in each independent trial gives the displayed $P$ as the likelihood ratio against $x=0$, with $\rho_j=1/\lambda_j$. This is a collection of one-object, one-record matching problems with continuous weights. A uniform prior gives the first row. The second uses a power posterior. For an ordinary model with a common, parameter-independent scaling on the hard family, record successes with probabilities $c(1-x+\rho_j x)$ for a common known $c\le1/B$ (choose a finite ceiling containing the construction when $B=\infty$). The ratio oracle for the Poisson example discards the parameter-free data likelihood. A compulsory extra output containing that likelihood could convey additional information. No lower bound is claimed for a known graph, a finite unweighted catalogue, or a sampler given the individual rates.

## Oracle and verdict on the original proof

Count all setup, draws tried and rejected **when a value is read**, and fallback evaluations. The target stays fixed during a run. Cost is the supremum over inputs of the mean total calls, minimized over measurable randomized algorithms. Randomness and real arithmetic are free, including the ideal continuous random variates used by rejection sampling. The upper bounds produce the exact product law. The lower bounds allow any output rule and joint total variation error at most a fixed $\varepsilon<1/8$, with an oracle returning any fixed bounded-order jet. Writing down $M$ answers still takes linear work. There is no promise of bit complexity, or of exact simulation on floating-point hardware.

I checked the [issue body](../../../tensor-cuts/explorations/ISSUES.md) against the [original derivation](../../../tensor-cuts/explorations/frontier/09/README.md). Here is a reconstruction of its vulnerable steps. Use $\ell=\log M$, $h=\ell/200$, $k=\lfloor h\ell/32\rfloor$, $t_i=e^{-i/h}/2$, $1\le i\le k$. The family is

$$
f_\theta(x)=\tfrac14\log(1+x)+\tfrac14\log(2-x)
  +\sum_{j=1}^k\frac{t_j^2(1+\theta_j)}{2k}
           \log\frac{x+t_j}{1+t_j},\qquad \|\theta\|_2=1 .
$$

* The fixed terms contribute at most $1/4$ in absolute slope and curvature between $1/8$ and $1/2$. Each added slope is at most $t_j/k$ and each curvature at most $1/k$. Hence $|f'|\le3/4$, $1/8\le-f''\le3/2$, the total exponent is at most $3/4$ and the normalized density is at least $e^{-3/4}$ everywhere.
* Put $\eta=M^{-1/8}$ and $w=t_i\eta$. The ratio of probabilities of the second and first consecutive bins of width $w$ starting at $t_i$ is a weighted average over $u\in[t_i,t_i+w]$ of $\exp(f(u+w)-f(u))$. Its log differs from $w f'(t_i)$ by at most $3w^2$ by the curvature bound. Both expected counts are at least $c M^{27/32}$. The probability of **any** relative count error exceeding $\eta^2$ is at most $4k\exp(-c' M^{11/32})$ by multiplicative Chernoff. On the good event the log count ratio divided by $\eta$ recovers $t_i f'(t_i)$ with uniform error $O(\eta)$. No independence between different bin counts is needed.
* Subtract the known vector at $\theta=0$. The remaining map is $A\,\mathrm{diag}(t_j^2)/(2k)$, where $A_{ij}=t_i/(t_i+t_j)$. The inverse calculation below gives total Euclidean error $O(k^{5/2}M^{1/16+\pi^2/200-1/8})$. The exponent is $-0.01315198\ldots$. Projection onto the unit ball, with zero used on undefined counts, gives vanishing worst-case mean squared error. The asymptotic constant is poor. At $M=2^{20}$ this formula gives **zero** hidden coordinates.
* For the upper bound with arbitrary nonnegative exponents summing to at most one, the midpoint ceiling $2e^{f(1/2)}$ and a uniform proposal need at most four trials per draw in expectation. Each affine factor increases at most twofold from the midpoint, and contraction by $s$ from a maximizer toward either endpoint preserves at least a fraction $1-s$ of the maximal density. Trim $1/(8M)$ at each end. On a panel of length $w\le2d$ at distance $d$ from the nearest boundary, interpolation of $f$ at $m$ Chebyshev roots has error at most $2(w/(4d))^m/m$ by the derivative formula for a log affine and the monic node polynomial. Tripling distance from either end to the midpoint and taking $m=\lceil\log_2(2M)\rceil$ costs $O(L^2)$ calls. Testing the exact log threshold in the strips and whenever its distance from the interpolant is at most that error costs $O(1)$ expected calls in total. The conditional log threshold has density at most one.

### Cauchy inversion and randomized stopping

For distinct positive $t_i$, set $p_i=\prod_{l\ne i}(t_i+t_l)/(t_i-t_l)$. Solving $Av=b$ amounts to interpolating $Q(z)\sum_j v_j/(z+t_j)$ of degree at most $k-1$, with $Q(z)=\prod_j(z+t_j)$. Its values at $t_i$ are $Q(t_i)b_i/t_i$. Evaluation at $-t_j$ and division by $Q'(-t_j)$ give

$$
(A^{-1})_{ji}=\frac{4t_j p_jp_i}{t_i+t_j}.
$$

For either geometric grid in this report,

$$
\log |p_i|\le2\sum_{r\ge1}\log\coth(r/(2h))
\le 2h\int_0^\infty \log\coth(u/2)\,du=\pi^2h/2 .
$$

The integrand is decreasing and equals $2\sum_{m\ \mathrm{odd},\,m>0} e^{-mu}/m$. Thus $\|A^{-1}\|_\infty\le4k\exp(\pi^2h)$ in maximum row sum. [The independent audit](check.py) verifies the orientation and signs by rational multiplication.

For all lower bounds, put the uniform law on the sphere and expose the random tape, independent of $\theta$. Suppose each call can be simulated by at most $b$ adaptive scalar affine measurements of $\theta$. After orthogonalizing the query directions, conditional on the transcript the remaining vector is uniform on the sphere of its remaining radius in the orthogonal complement. This follows inductively since the next direction is fixed by the history. In residual dimension $d$ the next independent direction removes a mean fraction $1/d$ of the squared radius. Pad dependencies and early stops with arbitrary unused directions. After at most $r$ calls, any estimator has mean squared risk at least $1-br/k$ if $br\le k$.

Truncate a sampler **just before** call $r+1$, outputting the zero estimate if truncated. On completion apply the projected decoder. Its contribution to risk is bounded by the untruncated risk using the same tape, without conditioning the product law on completion. Thus

$$
1-br/k\le o(1)+4\varepsilon+\Pr(Q_{\rm calls}>r).
$$

Take $r=\lfloor k/(2b)\rfloor$. The probability on the right is bounded below by a positive constant, hence the expected number of calls is $\Omega_b(k)$. This also works for small $k$ since the expectation is at least $(r+1)\Pr(Q_{\rm calls}>r)$. The $4$ is the range of the projected loss. Joint TV is essential, as copying one exact draw into all slots gives perfect marginals.

**Oracle limits.** In the original construction each log derivative of any chosen finite order is affine in the hidden coordinates. In the constructions below a full jet through order $q$ is simulated from $q+1$ scalar measurements, even if the answer is subsequently transformed by a log or a power. A single derivative of arbitrarily high, unbounded order of the *log* need not admit that simulation. Neither does an integral oracle or a side channel reporting all factors. The entire jet at one point would determine these analytic functions. On a known finite family of distinct analytic numerators, a generic single exact query distinguishes every pair by avoiding their isolated coincidences. This objection extends to a known countable catalogue in the unrestricted measurable model with fixed scaling. It is the reason to use continuous weights and to specify the normalization convention explicitly.

## Matching upper bounds for the three rows

Two universal tools will be useful. First, $n+1$ values of $\exp(f/\beta)$ interpolate a polynomial of degree at most $n$, up to an irrelevant fixed multiplier. All later rejection decisions can use the polynomial, including when $\beta=1/n$. This is an exact-arithmetic cap and can be numerically ill-conditioned. Second, in rejection sampling with fixed unnormalized proposal ceiling, the expected number of trials hitting a specified area under that ceiling up to $M$ acceptances is $M$ times its area divided by the target mass. Sum over trials conditional on each fresh trial being reached. A squeeze with exact fallback therefore preserves the full iid law.

**Ordinary product.** Write $y=1-x$, $d_j=1-1/\rho_j$, $G(y)=\exp(f(1-y)-f(1))=\prod(1-d_j y)^\beta$, $S=f(1)-f(1/2)$ and $\lambda=S/\log 2$. For both powers,

$$
\lambda\le\beta\sum d_j\le 2S,\qquad
(1-y)^{2S}\le G(y)\le e^{-\lambda y},\qquad
Z_G\ge 1/(1+2S).
$$

Use $d/2\le-\log(1-d/2)\le d\log2$ and $\log(1-dy)\ge d\log(1-y)$. The two initial calls are charged. If $S=0$ sample uniformly. Otherwise propose under the exponential on $[0,1]$. Its integral divided by $Z_G$ is bounded by a constant. Put $R=\min(1,L/\lambda)$. Direct tests on $y>R$ cost at most $M(1+2S)e^{-L}/\lambda=O(1)$ when the tail exists.

For $\beta=1$, the product rule gives $|G^{(m)}|/m!\le e_m(d)\le (2S)^m/m!$ throughout the interval, with $e_m$ the elementary symmetric polynomial. Interpolate **the density** on $[0,R]$ using $m=\lceil3L\rceil$ Chebyshev roots. The absolute error is at most

$$
2(SR/2)^m/m!\ \le\ 2(e/6)^{3L}
$$

since $SR\le L$. Test the true value only if the vertical uniform threshold is within that distance of the interpolant. The expected number of these calls is at most twice the error times $M R(1+2S)=O(ML)$, hence $O(1)$. Take the better of this construction and exact recovery by degree. No $\log n$ search for the mode is required.

**Average log likelihood.** Here $G(y)\ge1-y$ and a unit ceiling suffices. For finite $B$, write $a=1/(B-1)$, otherwise $a=0$. In the original $x$ coordinate, every log derivative of order $m\ge1$ has absolute value at most $(m-1)!/(x+a)^m$. Start at $x=0$ if $a\ge1/(8M)$ and at $1/(8M)$ otherwise, testing the skipped strip directly. Triple $x+a$ until reaching one in $x$, shortening the last panel. The same log interpolation proof as in the original problem needs $O(L)$ values on each of $O(\min(L,\log B))$ panels. Taking the degree cap proves the second upper bound.

**Every factor informative.** Now $\beta=1$, $1/2\le d_j\le3/4$. For $n\le4L$ exact recovery is within a constant of the third row. Otherwise propose under $e^{-ny/2}$ and set $R=2L/n<1/2$. The mass is at least $1/(1+n)$, so tail tests again cost $O(1)$. On $[0,R]$ the log derivative of order $m$ is bounded by $(m-1)!\,n[(3/4)/(1-3R/4)]^m$. At $m=\lceil 2+3L/\log(n/L)\rceil$ Chebyshev roots the error is at most

$$
\frac{2n}{m}\left(\frac{3R}{16(1-3R/4)}\right)^m
\le \frac{2n}{m}(L/n)^m\le 2L e^{-3L}.
$$

Together with the bounded expected proposal count per draw this gives the claimed cost. This is a reason to compare both interpolation strategies at fixed $n$.

## Lower bounds with a single common power

The key is to vary a polynomial **affinely** in a spherical vector while keeping every root negative. Merely moving the roots independently gives nonlinear responses and would lose the information argument.

For $h\ge1$, take $t_i=e^{-i/h}$ (no factor $1/2$ here), $\delta=1/(16kh)$, and define

$$
P_0(x)=\prod_{j=1}^k(1+x/t_j),\qquad
P_\theta(x)=P_0(x)\left(1+\delta\sum_{j=1}^k\theta_j\frac{x}{x+t_j}\right).
$$

This is a polynomial of degree at most $k$ with constant term one. At each $z=-\exp(-(i+1/2)/h)$, $i=0,\ldots,k$, every $|z/(z+t_j)|\le 1/(1-e^{-1/(2h)})\le 3h$. Thus the parenthesis differs from one by at most $3/16$, and the signs alternate as for $P_0$. There is one root $-\tau_j$ in each intervening gap. Consequently

$$
P_\theta(x)=\prod_j(1+x/\tau_j),\quad
e^{-(j+1/2)/h}<\tau_j<e^{-(j-1/2)/h},\qquad
\rho_j=1+1/\tau_j.
$$

All coefficients of $P_\theta$ are affine in $\theta$. Taking known integer multiplicities, multiplying by known factors, then applying any fixed power and log can be simulated from the corresponding jet of $P_\theta$. Repetitions introduce no new measurements. All lower bounds use $C=0$.

### Decode by ratios to the left endpoint

Use $\ell=\log M$ throughout the proofs, for sufficiently large $M$. In the ordinary case take

$$
k=\min(n,\lfloor\ell/200\rfloor),\qquad h=2k.
$$

Use one copy of $P_\theta$ and $n-k$ neutral factors $\rho=1$. The root brackets put the informative ratios in $[2,4]$. In the average-log case take

$$
h=\ell/200,\qquad
k=\min\{n,\lfloor h\ell/32\rfloor,\lfloor (h/2)\log(B-1)\rfloor\}.
$$

Omit the last cap for infinite $B$. Here $(k+1/2)/h\le\log(B-1)$ eventually, so the ratios are admissible. Use $r=\lfloor n/k\rfloor$ copies of $P_\theta$, with neutral padding to exactly $n$ factors. In both cases the density is proportional to $P_\theta^\gamma$, where $\gamma=1$ or $r/n$, so $1/\gamma\le 2k$. Neutral padding is inessential. Known nearly flat positive slopes of size $1/n$ may be substituted by dividing out their known contribution in the decoder. They change the bounds on density and slope only by constants.

Let $p$ denote the normalized density. Ordinary products here satisfy $p\ge4^{-k}$ and $|f'|\le3k$. Average-log products have $\rho_j\le1+\exp(1/(2h))M^{1/32}$, hence $p\ge c M^{-1/32}$ and $|f'|\le C_1 M^{1/32}$. Both cases therefore obey the latter pair of bounds. Use rightward bins of width $M^{-3/8}$ at zero and at the $t_i$. They fit since $1-t_1$ is at least order $1/\ell$. For all bins, the empirical density is within relative error $O(M^{-1/4})$ of its value at the left endpoint except on an event of probability at most $2(k+1)e^{-c M^{3/32}}$. Indeed, the log bias is at most $C_1 M^{1/32-3/8}$, and the least expected count times $M^{-1/2}$ is at least $c M^{3/32}$.

The normalization disappears **before** any inversion. The exact identities are

$$
\frac{(p(t_i)/p(0))^{1/\gamma}}{P_0(t_i)}-1
=\delta (A\theta)_i,\qquad A_{ij}=\frac{t_i}{t_i+t_j}.
$$

The quantity before subtracting one stays between $1-\delta k$ and $1+\delta k$. Relative count errors propagate to absolute errors $O(k M^{-1/4})$ on the left by taking logs and exponentiating. Inverting and projecting as above gives Euclidean error at most

$$
O\left(\sqrt k\, k e^{\pi^2h}\delta^{-1} k M^{-1/4}\right)=o(1).
$$

Indeed $h\le\ell/100$, and the remaining prefactor is polynomial in $\ell$. The spherical argument proves the first two lower bounds. This proof uses neither coefficient queries nor observations of density values at returned samples.

**Bounded-curvature variant for the original issue.** The average-log lower bound can even retain the original shape constraints if the fixed factors may favor both directions. Set $h=\ell/200$, $k=\lfloor h\ell/32\rfloor$ and $N=4\lceil8 k M^{1/16}\rceil$. Use a single $P_\theta$ and

$$
D(x)=(1+x)^{N/2-k}(1-x/2)^{N/2},
\qquad f=N^{-1}\log(D P_\theta).
$$

All $N$ exponents equal $1/N$. The fixed terms have absolute slope at most $1/2$ and curvature between $(N-k)/(4N)$ and one. The hidden terms add at most $k e^{1/(2h)}M^{1/32}/N$ in slope and $k e^{1/h}M^{1/16}/N$ in curvature. For large $M$ the issue's bounds still hold. In the ratio equation raise to $N$ and divide by $D(t_i)P_0(t_i)$. This replaces the factor $k$ from powering errors by $N$ and still gives $o(1)$, since $1/16+\pi^2/200<1/4$. Thus arbitrary separate fractional powers are unnecessary even under the shape restriction. The factor count is larger in this variant.

### Decode a concentrated ordinary likelihood near the right endpoint

This step accounts for the third row. Put $D_*=\min(n,\ell/\log(2+n/\ell))$. For $D_*$ larger than a fixed threshold, let $k=\lfloor cD_*\rfloor$ for a sufficiently small universal constant $c$, take $h=2k$, and multiply $P_\theta$ by $(1+x)^{n-k}$. Every ratio is in $[2,4]$. Write $H_0(x)=P_0(x)(1+x)^{n-k}$. Set $x_i=1-i/(2n)$, $y_i=1-x_i$. The density is proportional to $P_\theta(x)(1+x)^{n-k}$.

For $y$ near these locations, $p(1-y)\ge (n/2)e^{-3ny}$ because $Z_G\le2/n$ and $|f'|\le3n$. Leftward bins of width $M^{-3/8}/n$ at each $x_i$ and at one have log bias at most $3M^{-3/8}$. Each expected count times $M^{-1/2}$ is at least $c_1M^{1/8}e^{-2k}$, which diverges at a polynomial rate for small $c$. The same relative precision $O(M^{-1/4})$ holds with probability tending to one uniformly.

Write $a_j(x)=x/(x+t_j)$ and $v=\theta/(1+\delta\,a(1)^\top\theta)$. Direct cancellation yields

$$
-\frac{1}{\delta y_i}\left[\frac{p(x_i)H_0(1)}{p(1)H_0(x_i)}-1\right]
=\sum_j\frac{1}{x_i+t_j}\frac{t_j}{1+t_j}v_j .
$$

The bracketed ratio before subtracting one is bounded by two. The left side therefore has estimation error $O(n\delta^{-1} M^{-1/4})$ per row. The diagonal coefficients on the right are bounded below by a positive constant. For $C_{ij}=1/(x_i+t_j)$ the same rational interpolation as before gives

$$
|(C^{-1})_{ji}| =
\frac{\prod_l(x_i+t_l)\prod_{l\ne i}(x_l+t_j)}
{\prod_{l\ne i}|x_i-x_l|\prod_{l\ne j}|t_j-t_l|}.
$$

The numerator is at most $2^{2k-1}$. The first denominator product is $(i-1)!(k-i)!/(2n)^{k-1}$, at least $[(k-1)/(4en)]^{k-1}$ since $\binom{k-1}{i-1}\le2^{k-1}$. The second is at least $[(k-1)/(4e^{3/2}k)]^{k-1}$ by the mean value theorem. For $k=1$ empty products equal one. This bounds the row sums by $k C_2^k(n/k)^{k-1}$ for an absolute constant $C_2$. Including the factor $n$ from the left gives total error at most

$$
\operatorname{poly}(k)(C_3n/k)^k M^{-1/4}.
$$

To see uniform convergence, take $C_3\ge e$ and use monotonicity of $z\log(C_3 n/z)$ for $0<z\le n$. For $u=n/\ell$, $w=\log(2+u)$, one has $n/D_*=\max(1,uw)\le(2+u)^2$. Hence

$$
k\log(C_3n/k)\le cD_*[\log(C_3/c)+2w]
\le c\ell[\log(C_3/c)/\log2+2]\le \ell/8
$$

for sufficiently small $c$. Normalizing the estimate of $v$ gives $\theta$ to vanishing error since $\|v\|$ is bounded away from zero. The spherical argument now proves the bound when $D_*$ is large.

For bounded $D_*$ a uniform constant lower bound suffices. Compare all $d_j=1/2$ with all $d_j=3/4$. The event $1-x\le 1/n$ has probabilities tending to $1-e^{-1/2}$ and $1-e^{-3/4}$ as $n\to\infty$ by integrating $(1-dy)^n$. These stay separated for all sufficiently large $n$. For the finitely many smaller $n$ use a cut at $1-x=1/2$, with strict separation by the monotone likelihood ratio. The empirical frequency distinguishes the two uniformly as $M$ grows. Until the first call the two runs can be coupled identically, so the probability of at least one call must be at least $1-2\varepsilon-o(1)$. This handles even $n$ growing faster than exponentially in $M$.

## Ordinary products with factors in both directions

The moderate generalization relevant to the motivating examples allows arbitrary nonnegative affine factors, positive in the interior, each appearing with an integer multiplicity counted in $n$. I obtain an upper bound $O(\min\{n,\log(2+n)+L\})$. This is sharp up to constants for $n$ at most any fixed power of $M$ by the first lower bound. The dependence on larger $n$ in this general case is open. The key improvement is to apply a single complex-analytic bound to the localized **product**.

Here are the localization details, adapting the [original superlevel construction](../../../tensor-cuts/explorations/frontier/09/README.md). Write $F=\max f$. The set $f\ge F-1$ has length at least $w_0=1/(n+1)$, since contraction by $w_0$ toward either endpoint from a maximizer preserves at least $(1-w_0)^n\ge e^{-1}$ of the peak. Ternary search brackets a maximizer within length $w_0/8$ using $O(\log(2+n))$ calls. The better of the interior bracket ends gives $c$ with $f_0=f(c)\ge F-1$. Domain edges may serve as untested sentinels. With $I_s=\{f\ge f_0-s\}$ and $w=|I_1|$, concavity gives $|I_L|\le Lw$ and $Z\ge w e^{f_0-1}$. Bisect each end of $I_1,I_L$ from $c$ to the corresponding edge to tolerance $\Delta=w_0/(16M)$, keeping both inner and outer brackets.

Use the ceiling $f_0+1$ on the outer $I_1$ bracket and $f_0-|x-c|/D$ beyond each end at distance $D$ from $c$. Concavity justifies the latter since the end is at or beyond the one-unit drop, or no tail exists. The integral of the exponentiated envelope is $O(w e^{f_0})$. Beyond the outer $I_L$ bracket, reject immediately above the tighter log ceiling $f_0-L|x-c|/D_L$, where $D_L$ is that side's distance to the outer end. The area for remaining tail tests is at most $(Lw+2\Delta)e^{f_0-L}/L$. Thus these and the two bracket uncertainties cost $O(1)$ expected calls across the batch.

Map the inner $I_L$ bracket affinely onto $[-1,1]$. Divide the numerator by its midpoint value to get $G(z)=\prod_j(1+b_j z)$, $|b_j|<1$. Both endpoint logs and the midpoint log differ by at most $L+1$. Concavity and the identity at opposite endpoints give

$$
\left|\sum_j b_j\right|\le L+1,\qquad
\sum_j b_j^2\le-\sum_j\log(1-b_j^2)\le2(L+1).
$$

For complex $z$, $|1+b_jz|\le\exp(b_j\Re z+b_j^2|z|^2/2)$ by $1+u\le e^u$. Hence $|G|\le e^{6(L+1)}$ on $|z|\le2$. Cauchy's derivative estimate on radius-one circles about real points in $[-1,1]$ bounds $|G^{(m)}|/m!$ by the same quantity. The Chebyshev interpolation error is at most $2^{1-m}e^{6(L+1)}$. Choose $m=1+\lceil8(L+1)/\log2\rceil$ to make this at most $e^{-2(L+1)}$. The ambiguous area is at most $2Lw e^{f_0+1}e^{-2(L+1)}$, again costing $O(1)$ expected calls. All bisections together cost $O(L+\log(2+n))$. Exact degree recovery supplies the alternative cap.

For the original issue with arbitrary total power bound $W$, the same localization uses $w_0=1/(1+W)$. The product need no longer be entire. Its **log** still has every positive even derivative nonpositive. On the inner bracket of length $J$, trim both ends by $J/(16ML)$, with direct tests there. Grow the distance from each end by a factor $3/2$ toward the middle. If a resulting panel is at distance $d$ from the bracket boundary, Taylor expansion at each panel point out to $\pm d$ through order $m+1$ for even $m$ has nonpositive remainders. Odd terms cancel, giving $|f^{(m)}|d^m/m!\le L+1$. Panel length at most $d/2$ therefore gives error at most $(L+1)2^{-m}$ even at arbitrary distinct nodes. Taking $m=O(L)$ large enough on each of $O(L)$ panels recovers the claimed $O(\log(2+W)+L^2)$ upper bound. I see no gap in that extension.

## Numerical attempt to break the comparison

[Experiment](experiment.py) · [all 72 runs](results.csv) · [independent arithmetic and result checks](check.py) · [saved check output](checks.txt)

Each entry below is the median **total** value calls for 65,536 accepted draws over four sampler seeds, with setup included. The degree cap is the cost of a separate ideal-arithmetic algorithm for either power. It is included to avoid attributing a gain to a method that ignores known degree.

| Fixed synthetic likelihood | $n$ | Ordinary, density | Ordinary, log | Average log, log | Degree cap |
|---|---:|---:|---:|---:|---:|
| Five strong factors and 91 nearly flat | 96 | 15 | 68 | 55.5 | 97 |
| Dense, $d_j$ uniform on $[.10,.75]$ | 512 | 24 | 7 | 17 | 513 |
| Small, $\log\rho_j$ uniform on $[0,12]$ | 12 | 15 | 34.5 | 74.5 | 13 |

In the sparse fixture the five $\log\rho_j$ are uniform on $[8,24]$ and other $d_j$ on $[0,.003]$. Fixture seed 20261216 is fixed, sampler seeds are 0–3. Runs at 1,024 draws are also saved. The dense fixture has many informative factors and some weaker ones. It tests the advantage of local log interpolation under concentration, without fitting the stricter lower cutoff in row three of the theorem.

**Fairness and cost.** Both implementations receive only scalar values, $n,\beta$, and a public bound $d_j\le d_*$, equal to .75 for dense and one otherwise. Both pay for the two values defining the same exponential proposal and for all nodes, rejections that need fresh tests, and tail tests. The code counts every node even if it happens to duplicate a prior call. No tuning runs or oracle reads are omitted. For each of four tail cutoffs it minimizes an analytic upper estimate of setup plus fallback calls over node counts through 96 per panel. The log version tries six geometric growth factors. Its bound on a panel $[a,b]$ of width $w$ is

$$
\frac{2}{m}\min(n\beta,2S/d_*)\left(\frac{w d_*}{4(1-d_* b)}\right)^m ,
$$

by $\beta\sum d_j^m\le d_*^m\min(n\beta,2S/d_*)$. The density version uses the elementary symmetric bound above, with zero analytic interpolation error after degree $n$. The reported prediction is a cost bound in ideal arithmetic, not a bound for an individual run. It excludes the heuristic floating-point guard. The two readings of the initial level and slope proxy explain the small example's 15 versus the separate 13-call cap.

The common random stream allows a pathwise falsification test. After each run a separate evaluator checks **every** decision by summing the log factors directly, including rejected proposals. All 2,760,282 comparisons agreed. These comparisons include reused trials between strategies and are not independent replicates. The audit calls are withheld from the algorithms, counted separately by the trial column, and timed separately. The recorded sampler times include grid search, table creation, fallbacks and trace storage. They exclude fixture generation and the referee replay. No failed sampler run was discarded. This is query evidence, not a speed claim. In particular these are vectorized Python implementations on synthetic data, with a heuristic roundoff guard and no certification of joint TV in finite precision.

**Two adverse controls.** Density interpolation loses on the dense fixture. More fundamentally, apply a degree-two shortcut to the geometric mean of the factors $x$ and $1$. Interpolation of $\sqrt{x}$ at $0,1/4,1$ gives $(7x-4x^2)/3$. At $x=1/16$ this is $9/64$, below the threshold $3/16$, whereas the true height $1/4$ accepts. This endpoint example belongs to the original affine class. By continuity the strict error persists with a sufficiently small positive intercept. To exploit degree one must first remove the common power.

### Reproduce independently

The fast check uses only Python's standard library. Run inside this directory.

~~~bash
python3 check.py
~~~

It multiplies rational Cauchy matrices by the proposed inverse, checks the sign brackets over the **entire** unit sphere on rational grids, solves both ratio decoders independently by exact elimination, checks the mesh bound through $k=1024$, and audits the saved rows and medians. It also reproduces the failed square-root shortcut. For the original decoder the good-event input errors are bounded by $5\eta$ since $t_i\le1/2$. The inverse signs factor into row and column signs. One alternating error vector therefore attains all absolute row sums at once. The check computes the worst Euclidean error over that box before projection, including the $2k/t_j^2$ weights. It is $0.002384$ at $M=2^{512}$ ($k=19$) and $1.815\times10^{-5}$ at $M=2^{1024}$ ($k=78$). These are deterministic conditioning calculations. No enormous batches are simulated.

Full regeneration used Python 3.14.10 and NumPy 2.5.5. It streams direct evaluations in chunks of at most 512 proposals. Timings vary. The following leaves the supplied files in place.

~~~bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 experiment.py > rerun.csv
diff <(cut -d, -f1-12,15-16 results.csv) <(cut -d, -f1-12,15-16 rerun.csv)
python3 check.py | diff checks.txt -
~~~

## Priority and publication decision

* **Closest published query result.** [Chewi, Gerber, Lu, Le Gouic and Rigollet, COLT 2022, pp. 3 and 6](https://proceedings.mlr.press/v178/chewi22b/chewi22b.pdf#page=6) explicitly allow proposal reuse and give a constant expected number of additional calls per exact draw after initialization, with a sharp condition-number result for a single draw. [Achddou et al., ALT 2019, Definition 1 and loss on p. 6](https://proceedings.mlr.press/v98/achddou19a/achddou19a.pdf#page=6) optimize rejections under a budget in an adaptive rejection model. Those performance criteria leave open an arbitrary sampler whose **entire** product output reveals unknown continuous directions but whose accepted outputs may never be queried. [Zhang's December 2026 preprint](https://arxiv.org/abs/2612.22215) is especially close on joint output freedom and charging distinct queries. Its finite interval weights and compulsory acquisition of returned items change the information problem.
* **Closest algorithmic precedents.** [Gilks and Wild](https://academic.oup.com/jrsssc/article/41/2/337/6990256) adapt proposal and squeeze bounds. [Evans and Swartz, §2](https://www.sfu.ca/~tswartz/papers/newgen.pdf#page=3) explicitly provide higher polynomial envelopes. [Olver and Townsend](https://arxiv.org/abs/1307.1223) amortize Chebyshev approximation by numerical inversion. [Barvinok, Theorem 1.1](https://combinatorialpress.com/article/ojac/vol14/186.pdf#page=1) approximates real-rooted polynomial values from low coefficients under root separation. That information access and the desired relative approximation differ from point-query batch sampling. No priority claim is warranted for interpolation, rejection, or rapid reuse alone. [Devroye and Gravel](https://arxiv.org/abs/1511.02273) illustrate how different the bit model is, with interval extrema oracles.
* **Mathematical ingredients.** [Gao, Li and Wellner, §4](https://sites.stat.washington.edu/jaw/JAW-papers/jaw-gao-li.procAMS.10.pdf#page=11) use Cauchy determinants for entropy of Laplace transforms. [Trefethen, Nakatsukasa and Weideman](https://people.maths.ox.ac.uk/trefethen/clustering.pdf) explain root-exponential convergence via geometric clustering. These are approximation precedents. [Traub, Wasilkowski and Woźniakowski, §5](https://iiif.library.cmu.edu/file/Traub_box00029_fld00003_bdl0001_doc0001/Traub_box00029_fld00003_bdl0001_doc0001.pdf#page=16) precede the adaptive linear-information argument. [Xia and Yuan, Appendix G.2, equations 162–163](https://arxiv.org/pdf/2610.19652#page=80) give the spherical conditional increment calculation itself. The distinctive step here is the perturbation preserving real roots, simulated by affine measurements and recoverable from the required iid output. This comparison does not establish priority.
* **Connection to the lab examples.** [Alexandersson and Saud, Theorems 2.2 and 4.3](https://arxiv.org/pdf/2610.41502#page=19) give the matching convention and claw-free sink result motivating the [local count likelihood lemma](../../../tensor-cuts/explorations/frontier/09/README.md). Where that lemma supplies an ordinary product, the mixed-direction bound applies, with $n$ counting affine factors including multiplicities. The Poisson example in this report is a direct one-record derivation and uses no graph theorem. Exact evaluation of a general matching sum may itself be prohibitive.

**Correctness.** I would accept the original asymptotic proof with the explicit oracle and joint-law qualifications above. The new separation has matching arguments on the declared classes. A decisive falsifier would be a uniform $o(\log^2 M)$ expected-call algorithm at joint TV below $1/8$ on the common-power construction with $n$ of order $\log^2 M$ and $B=M$, or a violation of the all-direction root brackets or inverse bound. Giving a sampler individual rates or a complete jet changes that test.

**Usefulness.** The theory distinguishes actual ordinary likelihoods from tempered targets. The small and dense controls rule out a universal preference for the density implementation. Exact real arithmetic, continuous weights and worst-case growth in $M$ sharply limit its engineering interpretation. I would drop any deployment recommendation pending certified arithmetic and comparisons to optimized inversion. The finite code does not test the asymptotic lower-bound constant.

**Fit.** Pursue for a specialist venue in randomized algorithms or computational mathematics. Lead with the ordinary-versus-tempered separation and the concentrated subclass. A leading general statistics submission would need substantially broader practical relevance. **Strongest next proof** — settle whether the extra $\log n$ localization cost is necessary for mixed-direction ordinary products with unrestricted $n$. That would decide if the logarithmic batch law extends uniformly to the original nonmonotone applications even when data size dwarfs batch size.
