# Arbitrarily small rejection in linear work for a crossed posterior

**What improves.** The [first exact sampler](../moment-design/README.md#3-exact-iid-sampling-with-a-random-work-budget) uses a product envelope. On a $g$ by $g$ binary array with balanced margins the limiting outer acceptance is $e^{-1}$. On independent fair observations it is $e^{-4}$. Here is a different proposal with **outer acceptance $1-O_J(g^{-J})$ for any fixed integer $J\ge1$**, still in $O_J(g)$ expected arithmetic per independent vector after one pass over the observations. It also gives rigorous upper and lower bounds on the normalizing constant. The new proposal is more expensive per attempt. It can be sampled exactly by conditioning one coordinate at a time.

The [Lean proof](../../proof-assistant/Envelope.lean) checks the finite fourth-moment inequality, the first-order scalar sandwich and several finite-law consequences. The first-order construction gives an explicit finite comparison in [Section 7](#7-a-finite-comparison) using [integer arithmetic](check.py). All positive results concern the complete design and weak signals specified below. Work counts assume exact real arithmetic and standard random primitives. No empirical fitting, Monte Carlo calibration or finite-precision claim enters the proof.

**After independent review.** The [revised upper polynomial](../envelope-review/README.md) gives a finite lower bound of 99.902857% at balance, with fewer than 8,201 expected scalar trials in the specified 8,192-dimensional calculation. Its coefficient arithmetic can dominate work. The [single-sum construction](../sums/README.md) removes the multivariate coefficient tables and supplies a comparison against every product proposal in the chosen coordinates.

## 1. Statement

Let $y_{ij}$ be independent binary observations conditional on row and column effects with log odds $\theta_i+\theta_{g+j}$ and independent standard normal priors on the $2g$ effects. Write $X_{ij}=e_i+e_{g+j}$, stacked as the rows of $X$, and put
$$
 D=(I+X^\top X/4)^{-1/2},\qquad R=XD/2,\qquad
 \eta=DX^\top(y-1/2),\qquad \theta=Dx .
$$
All data dependence is through the margins. Use the reference $Q=N(\eta,I_{2g})$ on the $x$ scale. Completing the square gives the exact posterior
$$
 P(dx)=Z^{-1} e^{F(x)}Q(dx),\quad F(x)=\sum_{ij} f((Rx)_{ij}),\quad
 f(v)=v^2/2-\log\cosh v,\qquad Z=E_Q e^F\ge1.                          \tag{1}
$$
In particular the data probability is $2^{-g^2}\det(D)e^{\|\eta\|^2/2} Z$ for the labeled binary array. The eigenspaces of $D$ are the within-family contrasts, common shift and opposite shift. Their eigenvalues are $2/\sqrt{g+4},2/\sqrt{2g+4},1$. Writing $\bar x_A,\bar x_B$ for family means,
$$
 (Rx)_{ij}=\frac{x_i+x_{g+j}-(1-\rho)(\bar x_A+\bar x_B)}{\sqrt{g+4}},
 \qquad \rho=\sqrt{(g+4)/(2g+4)} .                                     \tag{2}
$$

**Theorem.** Assume $\max|\eta_i|=O(\sqrt{\log g})$ and $g^{-1}\sum|\eta_i|^h=O_h(1)$ for every fixed positive integer $h$. For each fixed $J$ finitely many of the moment conditions suffice. Given the margins there are deterministic bounds $Z_-\le Z\le Z_+$ with $Z_+-Z_-=O_J(g^{-J})$, computable in $O_J(g)$ real operations. There is a rejection sampler with the following properties.

* Accepted values are independent exact posterior draws. The outer acceptance probability is $Z/Z_+\ge1-O_J(g^{-J})$. The law of one proposal before the outer test is within TV $1-Z/Z_+$ of the posterior.
* The expected work per returned vector and initial setup cost are $O_J(g)$. Storage is $O_J(g)$. A full $g^2$-cell evaluation occurs with probability $O_J(g^{-J})$ per vector attempt. Reading the raw binary array once costs $O(g^2)$.
* The hypotheses hold at balanced margins. They hold with probability approaching one for each required finite set of moments with data generated as independent fair coins or with uniformly $O(g^{-1/2})$ true logits. To see this, the standardized sums of signs in each family have uniformly bounded means and subgaussian tails by independence. Within each family these variables are independent, so each empirical moment concentrates by its bounded second moment. Use a union bound for the maximum. The formula for $D$ passes these bounds to $\eta$ by bounded multipliers and the family means.

The constants can grow quickly with $J$. We compare **outer** acceptance. The coordinate samplers themselves have a random cost. In particular a finite bound on the number of likelihood evaluations is a separate resource. Persistent signals of order one, missing cells and continuous unknown variance components are outside this theorem.

## 2. A product measure for rare corrections

We need a tractable upper bound for $e^F$ with uniformly bounded integral. For clarity we reproduce the essential inequalities of [the original proof](../moment-design/README.md#31-a-fourth-power-inequality-with-a-sharp-limiting-constant).

For independent variables $A,B$ of means $a,b$ and finite fourth moments,
$$
 E(A+B-(1-1/\sqrt2)(a+b))^4\le4(E A^4+E B^4).
$$
Indeed let $l=(a+b)/\sqrt2$, $u=(a-b)/\sqrt2$, and write $p,q$ for the variances. With third and fourth central moments $t,w$, one has $w\ge p^2+t^2/p$ by orthogonal projection, using a zero last term if $p=0$. In the difference between right and left, bound $3w+(16a-4l)t$ below by $3p^2-p(16a-4l)^2/12$ and similarly for $B$. The remaining lower bound is
$$
 3(p-q)^2+
 \left(\frac{16\sqrt2-18}{3}l^2+\frac43 u^2\right)(p+q)
 +\frac{8+16\sqrt2}{3}lu(p-q)
 +l^4+12l^2u^2+2u^4 .
$$
It is nonnegative by $3(p-q)^2+12l^2u^2\ge12|lu(p-q)|$. Apply the result to independent uniform row and column labels. By the triangle inequality in fourth norm and $\rho-1/\sqrt2\le 1/[\sqrt2(g+2)]$, the change to $\rho$ increases the bound on that norm by a factor at most $1+1/g$. Consequently $\sum(Rx)_{ij}^4\le4(1+1/g)^4\sum x_i^4/g$.

Let $L=g^{1/4}$, $\lambda=(1+1/g)^4/[3(1-9/\sqrt g)]$, and require $g>81,\max|\eta_i|<L$. Put $b_i=\operatorname{clip}(x_i,-L,L)$. Since $\|Rb\|_\infty\le3g^{-1/4}<1$, the convex conjugate of $\log\cosh$ at $u=(Rb)_{ij}$ is at most $u^2/2+u^4/[12(1-9/\sqrt g)]$, by integrating its second derivative $1/(1-u^2)$. The tangent bound on $\|Dx\|^2/2$ at $Db$, the conjugate bound using $Rb$, and $D^2+R^\top R=I$ give
$$
 0\le F(x)\le E(x):=\sum_i[(x_i-b_i)^2/2+\lambda b_i^4/g].
$$

Write $a=e^\lambda-1$. Use an explicit product **majorant**, with density against $Q$ given by
$$
 H(x)=\prod_i h(x_i),\qquad
 h(t)=1+a t^4/g+\mathbf 1_{\{|t|>L\}}\exp(\lambda+(|t|-L)^2/2).
                                                                         \tag{3}
$$
On the central interval the chord of the exponential bounds $e^{\lambda t^4/g}$. On the tails the final term covers the corresponding factor exactly. Thus $H\ge e^E\ge e^F$. Under the base Gaussian with mean $\eta_i$ the two tail components are exponentials in $|t|-L$ of rates $L\mp\eta_i$, with masses $e^\lambda\phi(\pm L-\eta_i)/(L\mp\eta_i)$. Here $\phi$ denotes the standard normal density. The middle component is a full Gaussian times the nonnegative polynomial $1+a t^4/g$. All moments, including the normalization, are explicit.

Let $Z_H=E_Q H$ and $Q_H=H Q/Z_H$. The mass of coordinate $i$ is $1+a E_Q x_i^4/g+O(e^{-c\sqrt g})$. Hence $1\le Z_H=O(1)$. For every fixed $h\ge1$, both independent product laws have $g^{-1}\sum_i E|x_i|^h=O_h(1)$. Furthermore the expectations of $g^{-1}\sum_{i\in A} x_i^h$ under the two laws differ by $O_h(1/g)$, and likewise in the other family. Indeed the change per coordinate is bounded by $C_h(1+|\eta_i|^{h+4})/g$ plus an exponentially small term. This is the only change-of-measure estimate we need.

## 3. Global polynomial upper and lower bounds

Let $\ell=\lceil(J+1)/2\rceil$. Use the polynomial $u$ that truncates the Taylor series of $f$ through degree $4\ell$, and let $l$ retain also the term of degree $4\ell+2$. Then for every real $t$,
$$
 l(t)\le f(t)\le u(t),\qquad u(t)-l(t)=d_\ell t^{4\ell+2},\quad d_\ell>0.
$$
This is a global alternating bound. From [the product for cosh, DLMF 4.36.2](https://dlmf.nist.gov/4.36.E2), write $\log\cosh t=\sum_{h\ge1}\log(1+c_h t^2)$ with $c_h=4/[\pi^2(2h-1)^2]$. For $w\ge0$ the two consecutive Taylor polynomials of $\log(1+w)$ bracket it by integration of the finite geometric series. Summing the brackets is legitimate since $\sum c_h<\infty$. The coefficients are rational, obtained by formal division from $\cosh$ and $\sinh$. In particular $u=t^4/12$ and $l=u-t^6/45$ at $J=1$.

Write $U=\sum u((Rx)_{ij})$, $V=\sum l((Rx)_{ij})$ and $\nu=E_Q U\ge0$. Every sum of fixed powers $h$ in (2) is
$$
 \frac{g^2}{(g+4)^{h/2}}\,
    \text{a fixed polynomial in the two families' empirical moments through order }h .
$$
This follows by expanding the power in the two cell indices and the empirical means. For $h\ge4$ even the prefactor is bounded. Empirical moments fluctuate by $O(g^{-1/2})$ in each fixed $L^q$, $q\ge2$, under either law. Subtract an independent copy, condition on the magnitudes of the differences and bound the random-sign sum in $L^q$ by a constant times its Euclidean coefficient norm. Jensen and the averaged $hq$ moment bound give the claim. Polynomial multiplication preserves this rate by Hölder. Section 2 controls the shift of the empirical means between the two laws. Thus under **both** $Q$ and $Q_H$,
$$
 \nu=O(1),\qquad \|U-\nu\|_q=O_q(g^{-1/2}),\qquad
 \|U-V\|_q=O_q(g^{1-2\ell})=O_q(g^{-J}).                               \tag{4}
$$
Only a fixed number of moments is used below.

## 4. A square and a second square for its error

Let $T(z)=\sum_{d=0}^{2J-1}z^d/d!$, $s=U-\nu$, $t=V-\nu$, and $\beta_J=2^{1-2J}/(2J)!$. Our envelope is
$$
 \boxed{e^\nu T(t)\ \le\ e^F\ \le\
   M:=e^\nu\left[T(s/2)^2+\beta_J H s^{2J}\right].}                      \tag{5}
$$
This avoids integrating the exponential of a fourth power against a Gaussian, which would diverge. Both terms in the upper envelope are squared polynomials times products of one-dimensional measures.

For the lower bound, odd truncation gives $T(t)\le e^t$ on the whole line. For $s<0$, $e^{F-\nu}\le e^s$ and
$$
 e^s-T(s/2)^2=(e^{s/2}-T(s/2))(e^{s/2}+T(s/2))\le\beta_J |s|^{2J}
$$
because the first factor is nonnegative and at most $|s/2|^{2J}/(2J)!$, and the second is at most two. If $s\ge0$ and $F\le\nu$, the square is at least one. Otherwise, put $b=F-\nu\in(0,s]$. Now $T(s/2)\ge T(b/2)\ge0$. The same factorization at $b$ bounds the shortfall by $\beta_J e^b b^{2J}\le\beta_J H s^{2J}$. These three cases give (5).

Set $Z_-=e^\nu E_Q T(t)$ and $Z_+=E_Q M$. They are deterministic. The polynomial $T(s/2)^2-T(s)$ starts in degree $2J$, since the Taylor coefficients through $2J-1$ agree. By (4) its expected absolute value is $O_J(g^{-J})$. The expected change from $T(s)$ to $T(t)$ is of the same order by (4) and Hölder, and $E_Q H s^{2J}=Z_H E_{Q_H}s^{2J}=O_J(g^{-J})$. This proves the claimed bound on $Z_+-Z_-$. At $J=1$ the explicit formulas are
$$
 \frac{Z_-}{e^\nu}=1-E_Q(U-V),\qquad
 \frac{Z_+}{e^\nu}=1+\frac14 E_Q(U-\nu)^2+\frac14 Z_H E_{Q_H}(U-\nu)^2 .   \tag{6}
$$
The second square corrects a gap in the first even on unbounded tails. Dropping it invalidates a rejection sampler.

## 5. Integrating and sampling each term

All costs below are for fixed $J$. We give the construction to distinguish an easily integrable upper bound from an actual way to draw from it.

### Fixed-dimensional polynomials of sums

For each coordinate let $v_i(x_i)$ contain its contributions to the two vectors of empirical power sums through degree $4\ell+2$. Then $S=\sum_i v_i(x_i)$ has fixed dimension, and $U,V,T(s/2),s^J$ and every required polynomial are functions of $S$ of bounded degree. Let $B_i$ be either the Gaussian coordinate law, or its normalized tilt by $h$. For a polynomial $P$ of $S$ compute the polynomial in $y$
$$
 A_i(y)=\int P\left(y+\sum_{a=i}^{2g}v_a(x_a)\right)
             \prod_{a=i}^{2g} B_a(dx_a)
$$
backwards. Start with $A_{2g+1}=P$ and integrate $A_{i+1}(y+v_i(x_i))$ in one variable. Every coefficient uses only a fixed number of explicit moments. Thus $A_1(0)$ costs $O_J(g)$ including setup. This computes $\nu$ first, then the two masses in (5) and the lower integral. Store the backward arrays for the two upper components. In (3) the normalization constants of the tilted products multiply back into the second mass.

Choose the upper component with probability proportional to its mass. It has $P$ equal to a square. Skip zero masses. Given prefix sum $y$, draw the next coordinate from the density
$$
  \frac{A_{i+1}(y+v_i(x_i))}{A_i(y)} B_i(dx_i),\qquad y\leftarrow y+v_i(x_i).
$$
The numerator polynomial is globally nonnegative by its integral definition. The denominator is positive along the sampled path almost surely. These ratios telescope to the desired density. The number of polynomial coefficients can be large. In particular this is a fixed-order complexity theorem.

### Drawing a nonnegative univariate polynomial tilt

After centering the Gaussian coordinate or changing variables on either exponential tail to $u=(L\mp\eta_i)(|x_i|-L)$, the unnormalized density is a **sum** of at most three terms. Each is a known positive weight times a nonnegative polynomial $p(u)=\sum_{a=0}^d p_a u^a$ against a standard normal or a rate-one exponential. For the Gaussian part of $Q_H$ include the factor $1+a x_i^4/g$ in this polynomial. Compute the masses by moments, choose a term by its mass, and disregard zero terms. Overlap between Gaussian and tail supports is allowed.

Propose from the density proportional to $\sum |p_a| |u|^a$ against the indicated reference. The absolute moments are explicit. For the normal, choose a power proportional to its contribution, draw a chi variable with $a+1$ degrees of freedom by the Euclidean norm of $a+1$ independent normals, and give it an independent fair sign. For the exponential use a sum of $a+1$ independent exponentials. Accept with probability $p(u)/\sum |p_a||u|^a$. Values at a common zero have probability zero.

The mean number of trials is bounded by a constant depending on $d$ alone. The weighted coefficient sum and $\int |p|$ are norms on each finite-dimensional polynomial space. Equivalence follows by minimizing the second continuously on the compact unit sphere of the first, where a nonzero polynomial has positive integral. Since $p\ge0$, the second equals the target mass. This uniform bound absorbs any prefix and any coordinate shift. Thus exact generation of a vector from $M Q/Z_+$ takes $O_J(g)$ expected work.

## 6. The last comparison and its cost

For $x$ drawn as above take an independent uniform random $u\in[0,1]$. Accept if $u M(x)\le e^F$. This gives the target law exactly. To avoid a full calculation, first accept if $u M(x)\le e^\nu T(t)$, an $O_J(g)$ test. On every other outcome evaluate $F$ directly, then accept or reject. The probability of needing that full evaluation is
$$
 1-\frac{E_Q(e^\nu T(t))_+}{Z_+}\le\frac{Z_+-Z_-}{Z_+}=O_J(g^{-J}).
$$
A useful optional early rejection is $uM(x)>e^U$. All decisions are exact, even if $T(t)$ takes negative values. A direct evaluation costs $O(g^2)$. Thus each attempt costs $O_J(g+g^{2-J})=O_J(g)$ in expectation. Independent restarts divide the expected cost by $Z/Z_+$, regardless of dependence between cost and decision in one attempt. Repeating the algorithm with fresh random variables yields iid draws. The proposed draw and the eventual first accepted draw can be coupled to be equal on first success. This gives the stated TV bound if the outer step is skipped.

These guarantees charge Gaussian and exponential generation and the operations for $D$, $X^\top(y-1/2)$ and $R$ via (2) and the eigenspaces. They use independent real uniforms, ideal Gaussian or equivalent draws and real arithmetic with square roots, exponentials and logarithms at unit cost. The univariate comparisons and signed cancellations in the coefficient arrays would need numerical analysis before production use.

## 7. A finite comparison

Take $g=4096$, balanced margins and $J=1$. The posterior dimension is 8,192. An array with alternating zeros and ones has these margins. The code [check.py](check.py) uses rational interval arithmetic. The bounds are on acceptance for independent proposals, averaged over all proposals, with no simulation.

Here is the calculation being certified. Under either symmetric product law let $\mu_i$ denote one-coordinate moments and $a_0=(1-\rho)/g$. Two cells sharing $h=0,1,2$ indices have numerator coefficient pairs in (2) of four types,
$$
 (1-a_0,1-a_0),\quad (1-a_0,-a_0),\quad
 (-a_0,1-a_0),\quad(-a_0,-a_0),
$$
with multiplicities $h,2-h,2-h,2g-4+h$. For a type $(u,v)$ form
$$
 B_{uv}(z,w)=\sum_{a,b=0}^4\frac{\mu_{a+b}}{a! b!}(uz)^a(vw)^b .
$$
Multiply the four polynomials to the indicated powers, discarding exponents above four in either variable. The $z^4w^4$ coefficient times $(4!)^2/(g+4)^4$ is the joint fourth moment of the two cell predictors. Ordered pairs have multiplicities $g^2(g-1)^2,2g^2(g-1),g^2$ respectively. This gives $E U^2$ after division by $144$. The coefficient of $z^4$ alone gives $E U$ after multiplication by $4!g^2/[12(g+4)^2]$. Under $Q$ the row variance is $h_0=2(1-1/g)/(g+4)+2/[g(2g+4)]$. Thus $\nu=g^2h_0^2/4$ and $E_Q(U-V)=g^2h_0^3/3$.

The original product-envelope acceptance is $Z/E_Q e^E$. Jensen gives $\log E_Q e^E\ge2\lambda(3-E[G^4\mathbf1_{\{|G|>8\}}])$ for standard normal $G$. On this tail $G^4\le G^{12}/8^8$, and $E G^{12}=10395$. Comparing this lower bound with (6) cancels the unknown posterior integral.

At $g=4096$ the [enclosures](checks.txt) give
$$
 \frac{Z_-}{Z_+}>0.99449291,\qquad
 \frac{E_Q e^E}{Z_+}>3.7674 .
$$
Thus the outer acceptance exceeds **99.449%**, the full-likelihood probability per attempt is below **0.551%**, and the outer acceptance is over 3.76 times the original sampler's. The mean number of full evaluations per accepted vector is below $0.005508/0.99449<0.00554$. A deterministic comparison of total CPU times would require controlling the costs of polynomial arithmetic, random draws, special functions and rounding. The certificate evaluates the exact real-arithmetic bounds. It gives no such CPU comparison.

The checker evaluates product moments with a truncated bivariate generating function and outward integer rounding. It cross-checks each Gaussian joint moment by pairings, $E(X^4Y^4)=9h_0^4+72h_0^2c^2+24c^4$ at covariance $c$. The exponential interval uses a positive Taylor series on $[0,1]$ followed by five squarings. The alternating arctangent series and Machin identity enclose $\pi$ in the Gaussian tail. From this directory run `python3 -B check.py` and compare stdout to [checks.txt](checks.txt).

## 8. Prior work and assessment

* [Nygren and Nygren](https://doi.org/10.1198/016214506000000357) already give exact rejection sampling for Bayesian generalized linear models, including logit. The sharper contribution here concerns arithmetic and rejection probabilities in a specific growing coupled family.
* [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) study scalable logistic regression with crossed effects. This calculation exploits complete observation and a fixed scale. Sparse arrays involve a separate graph problem.
* [Dolgov et al.](https://arxiv.org/abs/1810.01212) and [Cui and Dolgov](https://arxiv.org/abs/2007.06968) give sequential sampling with low-rank tensor trains, including squared representations. The passage through finitely many power sums is a special exact contraction of this kind. Neither sequential conditioning nor squaring a polynomial is a priority claim.
* [Katsevich and Katsevich](https://arxiv.org/abs/2602.23151) construct higher-order Laplace transports. Our construction uses a pointwise upper density and an exact rejection correction. The specific combination to check for prior work is the global tail bound, two nonnegative polynomial components, a matching lower normalizer and fixed-order linear arithmetic.
* [A parallel derivation](../exact-review/README.md) extends the problem to nonzero anchors, complete rectangles and bounded-degree missing entries. It also shows why the proposed prior fallback in the original work does not give a favorable expectation over all possible binary data. Conditional expected work on a good set is the relevant quantity here.
* The [initial exact sampler](../moment-design/README.md) provides the fourth-moment inequality and the crucial global control outside the central region. The [invertible transport](../replication/README.md) and its [extension to two unknown precisions](../map-review/README.md) allow persistent effects and instead control both KL directions.

**Assessment.** This is a credible mathematical statistics project alongside the original sampler. The gain is a rigorously shrinking outer rejection probability while retaining exactness and linear expected arithmetic. A counterexample to (5), a tilted product violating the required empirical-moment bounds, or a family of fixed-degree nonnegative polynomials with unbounded trial cost after norm normalization would falsify the argument. A much stronger practical result would bound the coefficient counts and provide a numerically certified implementation for modest $J$. The proof and finite certificate alone warrant no production change.
