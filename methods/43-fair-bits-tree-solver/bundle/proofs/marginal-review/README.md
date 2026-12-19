# How accurately can the two passes recover every marginal?

[Independent checks](check.py) · [Saved transcript](checks.txt) · [Reviewed argument](../tree/marginals.md) · [Reviewed implementation](../tree/marginals.py)

**Verdict.** Yes, throughout the stated finite domain and with sufficient memory. The signed compression, child deletion and propagation argument work. The actual implementation has a substantially sharper limit than the advertised $2^{-50}$. Let $T$ be the largest one-coordinate total variation error over all eligible inputs and vertices. Let $C$ be the largest absolute CDF error, also maximizing over all integer thresholds. I obtain

$$
\boxed{2^{-69}<T<2^{-68},\qquad 2^{-70}<C<2^{-69}.}
$$

These are thresholds for this program. Its limiting error comes from evaluating the density at cell midpoints. **Integrating the same stored polynomials exactly** gives a separate continuous-density approximation with TV below $2^{-87}$, hence the same guarantee for any reporting grid. No new messages are needed. Section 6 gives a separate finite-precision construction for arbitrary accuracy and queries about any two sites, including nonadjacent pairs.

## 1. Scope and target

The prior is independent $N(0,1)$ at $1\le n\le N=2^{20}$ vertices of a simple forest. Each edge has one independent Bernoulli response conditional on its two effects. Absorb $2Y_e-1$ into both signs and the offset. Write $p(t)=(1+e^{-t})^{-1}$ and $h=2^{-40}$. The density is proportional to

$$
 \prod_i e^{-x_i^2/2}\prod_{ij}p(\gamma_{ij}+s_{ij}x_i+s_{ji}x_j),
 \quad s_{ij},s_{ji}\in\{-1,1\},\quad
 \gamma_{ij}\in h\mathbb Z\cap[-N,N].
$$

In the audited implementation the reference law at $i$ is that of $\lfloor X_i/h\rfloor$. The code takes the six integers $(i,j,Y_e,s_i,s_j,\gamma_e/h)$ per edge before sign absorption. Its `cdf(i,j)` is the mass strictly below $j$ in report units. TV is half the $\ell^1$ distance. The conclusions hold deterministically for every vertex and every event in its report space, with no union charge. Dependence between vertices remains. Products of the returned scalar laws do not in general approximate a joint law.

I reviewed [the marginal code](../tree/marginals.py), the paths it calls in [tree.py](../tree/tree.py) and [arith.py](../tree/arith.py), and the [main proof](../tree/README.md) and [arithmetic estimates](../tree/arithmetic.md). The examined Python files have SHA-256 prefixes `d7cd8c09c44c4f77`, `07770f937d3c6e61` and `8721ce43c1b475c1` respectively. This audit covers neither the tape sampler nor its bit lower bound. No fitted inputs, random draws or searches for a bad instance were used.

## 2. A reference comparison that only pays for one midpoint

Write $f_i$ for the **continuous** marginal density and $P_i^m$ for the discrete distribution with masses proportional to $h f_i((j+1/2)h)$ on the entire integer line. Write $\widehat P_i$ for the implemented law. The key intermediate guarantee is

$$
             \operatorname{TV}(\widehat P_i,P_i^m)<2^{-87}. \tag{1}
$$

This comparison keeps the other variables continuous in the definition of $P_i^m$. A joint midpoint error summed over every vertex conceals the sharp scalar threshold.

### Windows and scalar integration

I give the details needed from the base calculation because conditioning on an extreme hub value could otherwise invalidate (1).

* The posterior and each component cut off by a fixed exterior neighbor have negative log Hessian at least $I$, even under a linear tilt. The [Brascamp–Lieb variance inequality, equation (1.3) in Carlen, Cordero-Erausquin and Lieb](https://arxiv.org/pdf/1106.0709#page=2) applied under every tilt gives $E e^{v^\top(X-E X)}\le e^{\|v\|^2/2}$ by integrating the second derivative of the log moment generating function.
* Let $a$ be the full mode. The random internal signed pair logit differs from its value at the means by a centered fluctuation $Z$ with $E e^{\pm Z}\le e$. Jensen applied to the reciprocal denominator of $p$ and of $1-p$ puts $E p(t+Z)$ between $p(t-1)$ and $p(t+1)$. Subtract the mode score from the mean score. After changing vertex signs down the tree, the displacement satisfies a linear equation with matrix $I+L_w$, a weighted Laplacian plus identity. Its right side is a divergence of edge terms of magnitude at most $w_e$ and one boundary term of magnitude at most one. Here $w_e\in[0,1/4]$ are logistic secant slopes. For row $r$ of the inverse at $i$, the minimum principle and constant row sums give a probability vector. Summing the equations below child $c$ of $u$ in the tree rooted at $i$ gives $w_{uc}(r_u-r_c)=\sum_{j\in T_c}r_j\ge r_c$, so $r_c\le r_u/5$. The total edge contribution is at most $\sum_j r_j\operatorname{dist}(i,j)\le-\sum_j r_j\log_5 r_j\le\log_5 n$. This bounds the mean displacement by $\log_5 n+1$, uniformly in the exterior value.
* `_graph` removes a minimum current degree, ignoring stale heap entries. Every accepted vertex has zero or one remaining neighbor. The code rejects cycles, repeated pairs, loops and out-of-domain entries. For `_centers` the scalar score has slope at most $-1$ and its zero lies in $[-d_i,d_i]$. The computed score error is below $2^{-476}$, so the grid bisection and early exit cost less than $2h$, including when the upper endpoint is the closest point. Compare to the full mode by shifting the scalar input by $r$. Each neighbor with error $D$ can then cause an adverse score change at most $\min(1,(D-r)_+/4)$. Earlier updates within $r+2h$ cost at most $Nh/2$ total. The one later neighbor costs at most one on the first scan, and at most $(A-r)_+/4$ after a preceding bound $A$. Take $r=1+Nh/2$ first and $r=A/5+Nh/2$ later. Four scans and integer rounding give $|c_i-a_i|<0.51$, $|c_i|\le d_i$. Thus $I_i=[c_i-24,c_i+24]$ contains the relevant mean with margin exceeding 13, even at a cut.
* Let $m_i$ be the least power of two at least $16+d_i/32$. In a scalar integral hold all other coordinates fixed. Throughout the strip $|\Im z|\le1$ the Gaussian modulus costs $e^{1/2}$ and each logistic factor costs at most $\sec(1/2)<8/7$ relative to the real line. Real tilts cost nothing in this comparison. [Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16) bounds the relative error for any shift of the infinite lattice by $2e^{1/2}(8/7)^{d_i}/(e^{2\pi m_i}-1)<2^{-142}$. This also covers the much finer midpoint spacing. Decay is Gaussian, and positivity allows successive replacements. For the untilted mixed law, apply this result separately to the normalizer and the two exponential tilts at $\pm13$ for each coordinate. Its probability outside the windows is at most $2n\exp(-169/2+2n\,2^{-141})$.

Consequently, **at fixed real $x_i\in I_i$**, replacing the independent neighboring subtrees by their truncated coarse grids, with full endpoint weights, costs below $2^{-98}$ in log mass *in total*. Apply the preceding product and tail estimates over their disjoint vertex sets. At the root itself the infinite midpoint mass $Z_m=\sum_j h f_i((j+1/2)h)$ has $|Z_m-1|<2^{-142}$ by just one scalar replacement. Dropping its outside cells costs below $2^{-98}$ as well by the same tilt argument. These steps never compare atomic and continuous measures in TV.

## 3. Checking the two passes and sharpening their arithmetic

Use real units for fixed-point integers divided by $S=2^{512}$. For a centered edge logit $u$, define $R(x,y)=p(u+s(x-c)+t(y-c'))/p(u)$. Throughout the box $e^{-48}\le R\le e^{48}$. Each conceptual message $M(y)$ is an average of $R(x,y)$ over a positive probability distribution on the source coarse grid. It has real log slope at most one. A conceptual message here is the exact function defined from the **computed** weights. It need not agree with an exact subtree integral.

### Forward arithmetic and interpolation

The scalar estimates in [the arithmetic proof](../tree/arithmetic.md) apply on every marginal path. I checked the following details.

1. For `exp_neg`, the argument below the cutoff 400 is reduced by 1024, then 90 nested terms and ten squarings are floored. The contraction by $1/2$ and the squaring bound give $1024(2^{-91}/91!+4/S)+1023/S<2^{-498}$. The cutoff error is smaller. In `log_mantissa` the odd series has argument at most $1/3$. Flooring the square costs at most $2/S$, a power at most $5/S$, so $2040/S+2/(341\cdot3^{341}(1-1/9))<2^{-500}$ suffices. The early zero exit is exact for this floored recurrence. The leading exponent in `logint` is below 1200 here. An error allowance of $2^{-460}$ per log is ample.
2. `acts` complements its probabilities exactly. The two formulas for `edge_values` at $\pm z$, $z\ge0$, are $1/(p(u)+(1-p(u))e^{-z})$ and $e^{-z}/(p(u)e^{-z}+1-p(u))$. They avoid a quotient of two tiny likelihoods. Fewer than $2^{31}$ progression steps give absolute exponential error below $2^{-466}$. Both denominators and the positive exponential exceed $2^{-70}$. Including the final floor gives relative error below $2^{-390}$ for the ratios. This covers either saturated sign of the offset.
3. For degree $q=64$ equispaced cardinal interpolation the sum of absolute cardinal weights is at most $2^q$. Indeed the ordered distances to the knots after omitting one knot are bounded by $1,\ldots,q$ in knot units. The product for all knots is at most $q!q$ in those units. The real remainder and Cauchy's estimate therefore bound the error by $B(q!/q^q)(\delta/a)^{q+1}$ on a panel of length $\delta$, given modulus bound $B$ on disks of radius $a$ about its points. One can subtract a separate constant at each derivative center.
4. On a disk of radius $a<\pi$ a shifted logistic divided by its real center value has magnitude between $e^{-a}$ and $e^a/\cos(a/2)$. At a fixed displacement all terms of a message lie in a common sector of angle at most $a$, because the boundary sign is shared. Project onto its bisector. Both the ratio of message values and its reciprocal are bounded by $e^a/\cos(a/2)$. Thus at $a=2$ the analytic log changes by less than 5. Half-unit panels incur log interpolation error below $2^{-211}$ per message. The forward knot error is below $2^{-387}$ by positive averaging and the first two items.

`_message` reflects the source for negative source sign and the output for negative target sign. For $m>128$ it uses the appropriate target stride $m/128$ in a direct product. Otherwise the source is spread by $128/m$ and `_convolve` returns $\sum_k w_k v_{k+j}$ by extracting digit $2K-j$ of the packed product, $K=6144$, numbering from the left with zero first. No carries occur since $(K+1)2^{513+583}<10^{360}$. Precision and exponent limits exceed the full product length, the decimal traps forbid rounding and left padding restores leading zeros. The reverse pass uses this same primitive on nonnegative parts separately.

### Removing exactly one child

Upward elimination visits children before parents. In reverse order a node $j$ gets just one new message if it has a parent. For all its children it shares the same full coarse weights $w_j$. The exact function against which `_backward` must be compared for child $i$ is

$$
 M_{j\to i}(y)=
 \frac{\sum_x w_j(x) R(x,y)/M_{i\to j}(x)}
      {\sum_x w_j(x)/M_{i\to j}(x)}. \tag{2}
$$

Only the ordinary forward log table for $i$ is used in the reciprocal. The full weights are positive. The numerator and denominator here precede any signed compression. The argument order `_backward(b,upward[i],u,sj,si)` uses the correct source and target signs. The code processes only actual children, and releases their upward tables after their sole exclusion.

For $m\le128$, `_collapse` inserts zeros between coarse nodes. For $r=m/128>1$ let $u$ now denote the local **integer** panel index. For a nonknot each coefficient is

$$
 w\,(-1)^{64-k}\binom{64}{k}\prod_{\ell\ne k}(u-r\ell)
 = w\,64!\,r^{64}L_k(u/r).
$$

The divided factor is nonzero and divides the full product even for negative values. A knot goes directly to its slot with the same scale, including the final right endpoint. Thus for $c=1$ or $64!r^{64}$,
$\sum b_k F(t_k)=c\sum w_j(x)\mathcal I F(x)$ and
$\|b\|_1\le 2^{64}\sum b_k=2^{64}c\sum w_j(x)$.
Clipping negative coefficients fails even for $F=1$.

**Tighter disk and floor bounds.** Use radius 3 for $F=1/M$ and $F=R/M$. It is still strictly inside the analytic strip. Item 4 gives a bound of $512$ for either factor relative to the real center, since $\cos(3/2)>1/16$ and $e^3<32$. Their product varies by a factor at most $e$ along a half panel. Therefore the relative interpolation error is at most

$$
             512^2\cdot3\, (64!/64^{64})6^{-65}<2^{-236}. \tag{3}
$$

Let $\ell_0$ be the smallest stored child log in real units. Then $e^{\ell_0}/M\in[e^{-49},2]$, so the stored reciprocal scale and the edge evaluations incur combined relative error below $2^{-378}$. Apply the nodal error locally to each source point before summing its positive weight. The extra charge is at most $3\cdot 2^{64-378}$.

Normalize the compressed coefficients by $\|b\|_1$ as in the code. For fixed $y$ put $R_{\min}=\min_x R(x,y)$, and take $R=1$ in the denominator calculation. The ideal scaled sum is at least $2^{-64}e^{-49}R_{\min}$. **At fixed target**, $\max_x R(x,y)\le e^{48} R_{\min}$. Each signed coefficient floor changes its value by less than $1/S$, including a negative floor. The relative charge is at most
$2\cdot6145\cdot2^{-512+64}e^{97}<2^{-293}$, allowing for computed ratios. This comparison avoids charging two independent worst offsets. The floored coefficients have magnitude at most $S$ in integer units. Both sums remain strictly positive, and the difference of the two integer convolutions is exact. Including the two logarithms gives reverse knot log error below $2^{-233}$ against (2). The looser radius-two and floor estimates in the reviewed proof also pass.

### Error propagation with a scale per direction

At a visit let $G_j(x)=e^{-x^2/2}\prod_k M_{k\to j}(x)$ over the messages present. The single reverse input and all forward inputs together give a pointwise log error at every requested grid value below

$$
 \eta=N(2^{-211}+2^{64-387})+2^{64-233}+2^{-512}<2^{-168}. \tag{4}
$$

`refine` subsamples exactly on coarser meshes and floors the exact aggregate interpolant once otherwise. The Gaussian log is an exact dyadic here. Define $\bar w_j=w_j/S$ and let $A_j$ be the computed peak log on this grid. Then $\bar w_j$ equals $e^{-A_j}G_j$ times a factor in $[e^{-\eta},e^\eta]$, plus a term of magnitude below $2^{-319}$.

For clarity, fix a directed cut $j\to i$. Use $D=M_{i\to j}$ at a reverse send and $D=1$ on a forward send. Define an omitted positive scale recursively by

$$
 L_{ji}=
 \left(\prod_{k\sim j,\ k\ne i} L_{kj}\right)
 \frac{e^{A_j}}{m_j}\sum_x\frac{\bar w_j(x)}{D(x)}.
$$

This is well founded on the size of the source side. Use the weights and peak of the particular sending visit, which may differ between the two passes. The computed weights and conceptual functions are already fixed. Multiplying the conceptual outgoing message by $L_{ji}$ leaves precisely the sum with integrand $\bar w_j R/D$. In the exponential term $D$ cancels out of $G_j$ at a reverse send. The small weight error can depend on the excluded child, but it is bounded **uniformly**. At a peak the unfloored scaled weight is at least $1/2$. There are fewer than $2^{23}$ coarse points and the ratio of maximum to minimum of $R/D$ is at most $e^{96}<2^{139}$. Thus the local absolute log error is at most $2(2\eta+2\cdot2^{23+139-319})<2^{-153}$. Center likelihood constants and Gaussian constants may be omitted on both sides.

Positive sums add the log errors from disjoint incoming components. At a final root the omitted factors are constant in its coordinate, and the total log charge is at most $N2^{-153}$. Using this argument directly on signed coefficients, or treating the total subtree error as fresh knot noise at every level, would invalidate the induction.

### Final law and the meaning of relative error

`_Node(...).given(None,0)` uses $J$ equal to the least power of two at least $(d+16)/4$ and $64J$ knots per unit. For $\delta=1/J$ the real variation factor of $G$ on one panel is at most $e^{\delta(2d+24)}<2^{12}$. Relative to any real point in that panel its modulus on disks of radius $2\delta$ about panel points is bounded by
$\exp(3\delta(2d+25)+4d\delta^2)<2^{42}$.
Indeed the Gaussian costs at most $\exp(3\delta(d+24)+2\delta^2)$ and each positive likelihood average at most $e^{3\delta}\sec\delta$. Use $\delta(d+16)\le4$.

The target of the last interpolation is
$B_+=e^{-A}G+2^{-320}$ with its own peak $A$. The preceding bounds hold for this protected function too. Equation (4) and the exponential error give relative knot error below $2^{-166}$, since $2^{-498}/2^{-320}=2^{-178}$. Thus the polynomial in real weight units has pointwise relative error to $B_+$ at most
$2^{76-166}+2^{42}(64!/64^{64})2^{-65}<2^{-89}$.
It is positive throughout. **The qualification about the floor matters.** A uniform relative bound to the unprotected $G$ would be false. Even an isolated Gaussian has $e^{-24^2/2}<2^{-400}$ at the outer endpoint. The floor is controlled in total mass. A peak has a midpoint within $h$ and a one-sided interval of length $h$ inside the window with scaled $G\ge1/2$, by the log slope bound. The floor costs at most $96\cdot 2^{-320}/h$ relative to either sum or integral.

The implemented `_Law` sums the polynomial over midpoints. A panel has $L=2^{40}/J$ cells and midpoint coordinates $(2l+1)/a_0$, $a_0=2L/64\in\mathbb N$, in knot units. Telescoping differences of consecutive even powers about each odd integer gives
$(k+1)S_k(r)=2^k r^{k+1}-\sum_{j=k-2,k-4,\ldots\ge0}\binom{k+1}{j}S_j(r)$
for the odd power sums. Induction clears the coefficients with $(k+1)!$. Thus `masses` and `cumulative` with `at` use the same multiplier $64!a_0^{64}$, with the extra $65!$ divided out exactly. `cut` handles outside codes and exact boundaries before a partial panel. The endpoint knot is never an extra report label. `cdf` returns an exact rational and rejects invalid indices and noninteger boundaries.

Normalizing the positive approximants, applying Section 2 and charging the floor gives at most
$2\cdot2^{-89}+4(2^{-98}+N2^{-153})+2^{-268}<2^{-87}$ in TV. This proves (1).

**Direct improvement.** Use the exact same nodal values and integrate each degree-64 polynomial. In local knot coordinates replace each power $v^k$ by $v^{k+1}/(k+1)$ for prefixes. The Jacobian $1/(64J)$ cancels on normalization. Full-panel prefixes and a single partial antiderivative suffice. The very same bound just proved applies to the continuous law against $f_i$ by integrating over $I_i$ and charging its outside tail. Pushing forward by any measurable scalar reporting rule only decreases TV. This change is demonstrated independently in `continuous_cdf` in [check.py](check.py). The reviewed `cdf` itself still uses midpoint sums.

### Complexity of the reviewed code

Sorting, heap work and four scans cost $O((n+|E|)\log(2+n/h))$ bounded-precision operations. At the specified constants the rest uses $O(n+\sum_i d_i)$ operations and storage with large absolute factors. Each node sends up at most once. Its wide strided products cost $O(6145\,m_i)$, and each full reverse table is collapsed once at cost $O(65\,m_i)$ up to window constants. Each child then gets one or two fixed-size packed products. This avoids $\sum d_i^2$ even at a star. All $m_i,J_i$ are $O(1+d_i)$. A query uses a stored panel prefix and bounded degree arithmetic, plus reading and operating on the supplied integer. The integer size of an arbitrary external threshold is not bounded by the forest.

These are fixed-precision counts. In particular $J=2^{19}$ is possible, with **1,610,612,737** fine knots for one hub. The maximum is a computation under the exact-arithmetic and sufficient-resource assumptions, with no assurance of fitting on a workstation. No random calls, `_Law.draw`, sampler-only edge branch, evidence constants or adaptive precision decisions enter this result.

## 4. Sharp whole-bit thresholds for this program

Let $\phi$ be the standard normal density, $Z\sim N(0,1)$, and define

$$
 F(t)=E p(t+Z),\quad H(t)=-(\log F)''(t),\quad H_*=\max_t H(t),
 \quad A=1+(N-1)H_*,\quad W=\frac{h^2 A\phi(1)}{12}.
$$

In fact both $T$ and $2C$ lie between $0.9995W$ and $1.00001W$. The proof uses no numerical optimization of $H$.

### A curvature budget for the entire forest

An incoming continuous likelihood average over a detached branch has the form $E p(t\pm Y)$ under its detached endpoint distribution. Its negative log curvature is $a-v$ where $q=1-p(t\pm Y)$, $a=E_*[q(1-q)]$, $v=\operatorname{Var}_*(q)$ and the star means reweighting by $p(t\pm Y)$. It is at most $1/4$. It is nonnegative by induction from the leaves. Indeed the detached endpoint has potential curvature at least one, so after reweighting it has curvature at least $1+q(1-q)$. The one-dimensional [Brascamp–Lieb inequality](https://arxiv.org/pdf/1106.0709#page=2) gives $v\le E_*[(q(1-q))^2/(1+q(1-q))]\le a$.

For a **single leaf** the detached law is Gaussian and the curvature is $H(t)$. In the tilted leaf law with potential $U$, $E_*[(U')^2]=1+a$ and $|E_*[(q-E_*q)U']|=a$ by integration by parts. Cauchy–Schwarz gives $v\ge a^2/(1+a)$. Also $a+v=(E_*q)(1-E_*q)\le1/4$. Consequently
$H\le a/(1+a)$ and $2a\le1/4+H$, hence $H^2+5H/4-1/4\le0$. Symmetry gives $H(0)=4(F'(0))^2$. Since $\log\cosh u\le u^2/2$,
$F'(0)\ge E e^{-Z^2/4}/4=\sqrt{2/3}/4$. Therefore

$$
 1/6\le H(0)\le H_*\le(\sqrt{41}-5)/8<0.176. \tag{5}
$$

The maximum is attained in $(-6,6)$. For $t\ge6$ use $F(t)\ge1/2$ and $H(t)\le 2e^{-t+1/2}$. At $-t$, use $H(-t)\le E_*p$ and $F(-t)\ge e^{-t+1/2}-e^{-2t+2}$ to bound it by $e^{-t+3/2}/(1-e^{-t+3/2})$. Both are below $1/6$.

For any vertex, every nonleaf branch consumes at least two of the other vertices, and $1/4<2H_*$. Thus for $f=f_i=e^{-V}$ including the normalization, $1\le V''\le A$. This count is what makes a star competitive against all topologies.

### Two Gaussian extremal bounds

For $s=V'(x)$ and $a=V''(x)$ the map $x\mapsto s$ is a bijection. Integrating the upper curvature from the mode $x_0$ gives $f(x_0)\le\sqrt{A/(2\pi)}$. The inequality $V(x)-V(x_0)\ge s^2/(2A)$ follows by evaluating the upper quadratic at $x-s/A$. Hence

$$
 \|f'\|_\infty\le A\phi(1),\qquad
 \int |f''|
 =2\int(a-s^2)_+ f(x)\,dx
 \le 2\sqrt{A/(2\pi)}
 \int (1-s^2/A)_+e^{-s^2/(2A)}\,ds
 =4A\phi(1). \tag{6}
$$

The equality before the inequality uses $\int f''=0$. The inequality changes variables using $ds=a\,dx$. The last integral follows by differentiating $u\phi(u)$ on $[-1,1]$. Both bounds are attained for a Gaussian of precision $A$.

For a remainder bound, condition on all the other real coordinates. For the scalar conditional potential $U$, $1\le U''\le \Lambda=1+(N-1)/4$ and $|U'''|\le\Lambda$. Integration by parts gives $E(U')^2\le\Lambda$, $E(U')^4=3E[(U')^2U'']\le3\Lambda^2$. Differentiating the conditional density three times and averaging gives $\|f'''\|_1\le6\Lambda^{3/2}$. These derivatives are integrable by Gaussian decay with bounded logistic scores at fixed $n$.

### Midpoint bias for sets of reports

On a cell $I$ with midpoint $m$, $\int_I f-h f(m)=\int_I K f''$, where $K(x)=(h/2-|x-m|)^2/2$. This kernel has mean $h^2/24$. Subtract that mean and subtract $f''(m)$ from $f''$ in the remainder. For **any** union $D$ of cells this yields

$$
 \left|\int_D f-\sum_{m\in D\cap h(\mathbb Z+1/2)}h f(m)
       -\frac{h^2}{24}\int_D f''\right|
 \le \frac{h^3}{8}\|f'''\|_1.
$$

For TV, the largest absolute integral of $f''$ over any set is at most $\|f''\|_1/2$. For a lower half-line it is at most $\|f'\|_\infty$. Define
$\rho=2^{-87}+2^{-140}+(6/8)h^3\,513^3$,
covering (1), midpoint normalization and the last remainder. Then
$T\le W+\rho$ and $C\le W/2+\rho$, with $2\rho<W/100000$ by (5).

## 5. A matching adverse star

Use $d=N-2$ leaves and one hub. Set all outcomes to success, all leaf signs positive and exactly half the hub signs positive. Choose the common offset $\gamma$ to be a nearest multiple of $h$ to a maximizer $t_*$ in (5). This is an existence argument over allowed inputs. For a fully specified example giving the same whole-bit lower bounds one can take $\gamma=0$, as detailed below.

The hub density is proportional to
$e^{-x^2/2}[F(\gamma+x)F(\gamma-x)]^{d/2}$.
It is even with mode zero. Put $B=1+d H_*$. For $k=1,2,3$ the absolute derivatives $|p^{(k)}|$ are at most $p$, and $|p^{(4)}|\le2p$, from the multipliers $(1-p)$, $(1-p)(1-2p)$, $(1-p)(1-6p(1-p))$ and $(1-p)(1-2p)(1-12p(1-p))$. Thus $|H''|\le2+4+3+12+6=27$ by the fourth log derivative formula. Since $H'(t_*)=0$, the hub potential obeys

$$
 B[1-96(x^2+h^2)]\le V''(x)\le B.
$$

Here the linear terms in $(\gamma-t_*\pm x)^2$ cancel and $27/(2H_*)\le96$. On $|x|\le1/32$ integrate this to get
$$
 Bx^2/2-B(8x^4+48h^2x^2)\le V(x)-V(0)\le Bx^2/2.
$$

The lower expression is at least $0.48 Bx^2$. Relative to the Gaussian normalizer at the same peak, the excess is bounded by the following expression with $v=0.96$.

$$
 \frac{24}{Bv^{5/2}}+\frac{48h^2}{v^{3/2}}
       +64e^{-0.48 B/1024}<0.00017.
$$

Indeed $e^u-1\le u e^u$ bounds the interior excess by integrating $B(8x^4+48h^2x^2)e^{-vBx^2/2}$ on the whole line. Outside, use the convex tangent with slope at least $0.9B/32$ at $1/32$ and its reflection. The loose factor 64 covers division by $\sqrt{2\pi/B}$ since $B>174760$.

Choose $r=h\lfloor1/(h\sqrt B)\rfloor$. Then $r\sqrt B\ge1-513h$,
$V'(r)\ge Br(1-32/B-48h^2)$ and $f(r)\ge\sqrt{B}\phi(1)/1.00017$. Since $B/A>1-2^{-19}$, these give
$|f'(r)|>0.9996 A\phi(1)$.
Apply the last formula in Section 4 to $[-r,r)$ and $(-\infty,r)$ respectively. Their leading errors are $h^2|f'(r)|/12$ and $h^2|f'(r)|/24$. Subtracting $\rho$ proves the claimed lower bounds for $T$ and $2C$. Finally $0.24<\phi(1)<0.243$ and (5) place the resulting interval strictly between $2^{-69}$ and $2^{-68}$.

**Explicit falsifier of an extra bit.** Take the same star at $\gamma=0$. Now put $B=1+dH(0)$. Taylor at zero still cancels the opposing linear terms, so
$|V''(x)-B|\le96B x^2$. The lower estimate and normalizer upper bound above are unchanged. In the bound for $f(r)$ include the additional factor $e^{-8/B}\ge1-8/B$ from the upper estimate. Hence
$|f'(r)|>0.9995 B\phi(1)$.
Using $B\ge1+d/6$ and subtracting $\rho$ again gives $T>2^{-69}$ and $C>2^{-70}$. This needs no knowledge of the maximizing offset. In fact no real-valued threshold calculation is needed either. Set $r=1/512$ (report boundary $2^{31}$) in this zero-offset star. Now $r\sqrt B>4/5$ and $B(r^2/2+8r^4)<1/2$ by (5), so $|f'(r)|>0.79 B\phi(1)$. This already gives $h^2|f'(r)|/24-\rho>2^{-70}$ for the CDF and more than $2^{-69}$ on the symmetric interval. Testing only the threshold zero would miss the leading error by symmetry.

## 6. A separate theorem for continuous pair queries

Here is a way to dispense with midpoint bias, a fixed precision and even the reverse exclusion step. This is a mathematical construction, separate from the Python implementation audited above.

**Theorem.** Allow arbitrary $n$, the same signed forest likelihood, and arbitrary dyadic offsets written with at most $b$ total integer and fractional bits per offset. For integer $t\ge1$ put $s=t+\lceil\log_2(2n)\rceil+10$. On a bit-cost random-access machine, $n\,\mathrm{poly}(s+b)$ deterministic preprocessing time and bits of storage suffice to construct a positive rational piecewise polynomial Markov model within $2^{-t}$ in joint **continuous** TV. One can additionally index it within the same complexity to return, for any pair, a representation of a probability law within $2^{-t}$ in TV of that pair's true posterior. Rectangle probabilities with $b'$-bit dyadic endpoints cost $\mathrm{poly}(s+b+b')$ bit operations **per query**, including high-degree endpoints. The pair representation uses references to the stored endpoint tables and is fixed before choosing the rectangle. All dyadic reports follow by pushforward. Separate pair queries can differ slightly on shared projections because the index rounds long path products.

### 6.1 Local distributions and cancellation

Root each component by elimination as before. Use integer windows of radius $L=4s$. One scan with internal bisection spacing at most $1/(16n)$ and score error below that spacing suffices for mode error less than 2 after integer rounding, by the first-scan argument in Section 2. Thus each continuous mean is within $2+\log_5 n$ of its center. The true joint probability outside the windows is below $2n e^{-2s^2}<2^{-t-3}$. Now work throughout on these windows.

Process children before parents. For each vertex $i$ construct a positive normalized rational piecewise polynomial $g_i$ on its window. For child $i$ of $j$, let $x$ be the parent coordinate and $y$ the child coordinate. Define the following **exact targets**, using the computed $g_i$,

$$
 M_i(x)=\int g_i(y)R_{ji}(x,y)\,dy,\qquad
 T_i(x,y)=R_{ji}(x,y)/M_i(x),\qquad
 g_j^*(x)\propto e^{-x^2/2}\prod_{i\text{ child of }j}M_i(x).
$$

Each $g_j^*$ is normalized. Let $q$ be the least power of two at least $256s$. We construct
$\|g_i-g_i^*\|_1<2^{-q/2}$ and a polynomial $P_i$ with
$\|P_i-T_i\|_\infty\le 2^{1-2q}$, $\int g_i(y)P_i(x,y)\,dy=1$ for every $x$. Here and below polynomials can have different pieces on different panels. Use consistent rounding at shared knots. Since $|x-c|,|y-c'|\le L$, $R,1/R,M,1/M\le e^{2L}<2^{q/16}$ and $2^{-q/8}\le T_i\le2^{q/8}$.

The model with root laws $g_r$ and transition densities $g_i(y)P_i(x,y)$ is stochastic. In the formal product with root $g_r^*$ and edge factors $g_i^*(y)T_i(x,y)$, **all** $M_i$ cancel, leaving a constant times the true density on the box. These latter factors need not integrate to one row by row. Their row $L^1$ distances to the computed factors are at most
$\tau=2^{-q/3}$ by the preceding bounds, also at roots. Order vertices parent first and telescope. Taking absolute values at one differing factor, integrating the suffix in reverse order and bounding every unnormalized row mass by $1+\tau$ gives joint $L^1$ error at most $(1+\tau)^n-1$. Normalization costs at most this much in TV. Together with the tail it is below $2^{-t-2}$. This single comparison avoids multiplying interpolation norms down a long chain.

### 6.2 Constructing the local factors with finite precision

Use common panels of width $2^{-8}$ and the $q+1$ equidistant knots on each. All interpolation, polynomial integration and sums below are exact rational operations between the explicitly indicated roundings.

* For real values of the other argument, on a disk of radius one the sector bound in Section 3 controls the relative modulus of $R,M$ and their reciprocals by 4, and the change of $\log M$ by 3. Thus scalar interpolation of $R,T$ in either argument, or $\log M$ in its argument, has absolute error below $2^{-7q}$ using $16\cdot2^{q/8}(2^{-8})^{q+1}$. Tensor interpolation costs at most $(1+2^q)$ times the scalar error by applying the two operators successively.
* At common parent knots approximate $R$ at the child knots to absolute error $2^{-12q}$, interpolate in the child coordinate and integrate against $g_i$ exactly. Positivity and normalization of $g_i$ give absolute error below $2^{-6q}$ in $M_i$ there. Form $\log M_i$ and $R/M_i$ at the requisite knots, rounding the final values within $2^{-12q}$. The above lower bounds on $M_i$ put their total nodal errors below $2^{-5q}$. Tensor interpolation of this ratio gives a polynomial $P^0$ with error below $2^{-2q}$ even after the $2^{2q}$ amplification. Set
  $$
  P_i(x,y)=P^0(x,y)+1-\int g_i(z)P^0(x,z)\,dz.
  $$
  This doubles the error bound at most and gives exact row normalization. The lower bound on $T_i$ implies strict positivity. This correction avoids a rational function of the parent coordinate.
* Sum the computed child logs at common knots **once**. Add the exact Gaussian log after interpolating that sum. For $B_i=e^{-x^2/2}\prod M_k$ the resulting log error is below $n(2^{-7q}+2^q2^{-5q})<2^{-3q}$. Subdivide the common panels into panels of width $\delta_i=2^{-8-\lceil\log_2(2d_i+L+2)\rceil}$. At their $q+1$ knots subtract the largest computed log $A_i$ across the vertex, exponentiate within absolute error $2^{-12q}$ and interpolate. Add the constant $2^{-q}$ to the interpolant and normalize by its exact integral to get $g_i$.
* To check this last step let $B=e^{-A_i}B_i$. The real log slope is at most $2d_i+L$, since $|c_i|\le d_i$. For disks of radius $16\delta_i$ about a small panel use a real panel knot for comparison. The modulus of $B$ is bounded by
  $$
  \exp\{2^{-3q}+17\delta_i(2d_i+L)+(16\delta_i)^2/2+
                        d_i(16\delta_i)^2\}<4.
  $$
  This uses $\log\sec(u/2)\le u^2$ for the small imaginary displacements. Interpolation of $B$ costs at most $4\cdot16^{-q-1}$, and the nodal error costs at most $4\cdot2^{q-3q}$. Their sum is below $2^{-q}$. The added constant ensures strict positivity. An interval of length $\delta_i$ next to a maximizing knot gives $\int B\ge\delta_i/2$. Integrating the absolute error and normalizing gives $L^1$ error at most $16L\,2^{-q}/\delta_i<2^{-q/2}$, as required.

There are $O(L(1+d_i+L))$ small panels per vertex. A single upward edge may integrate over all panels of its source, at polynomial cost per panel. Every vertex is the source of at most one such edge. The aggregate log table avoids reevaluating all child messages separately on every small panel.

### 6.3 A path index with bounded precision

Write a downward path transition as $g_v(z)P_{uv}(x,z)$, for ancestor $u$ and endpoint $v$. Composition at the intermediate vertex $w$ takes the form

$$
 P_{uv}(x,z)=\int P_{uw}(x,y)g_w(y)P_{wv}(y,z)\,dy. \tag{7}
$$

The result has degree at most $q$ per surviving coordinate on common panels. Its value for any fixed $x,z$ is an average of the second factor $P_{wv}(\cdot,z)$ under the first transition. Precompute tables for all existing $2^j$-step ancestor paths ending at each vertex by concatenating halves, with ancestor pointers. To prevent growth of rational sizes, after each composition round the endpoint nodal values to within $2^{-12q}$, re-interpolate and apply the exact row correction of Section 6.2 with $g_v$. Before this rounding interpolation would be exact. The new uniform error is at most $\epsilon=2^{1-10q}$. The averaging property shows inductively that the minimum stays above $2^{-q/8}-2^{1-2q}-n\epsilon>0$, and the analogous upper bound stays below $2^{q/8}+1$. The triangle inequality and row normalization bound the worst-row $L^1$ error of a composition by the sum of those of the two kernels. Hence any path of length $l$ assembled in this way has row error at most $(l-1)\epsilon$ against the exact path in the constructed model.

For two sites in a component, find their lowest common ancestor by lifting the deeper vertex to equal depth and then lifting both by decreasing powers of two while their ancestors differ. Use three paths at most, from the root to this ancestor and from there to the sites. Split each into powers of two and combine in path order, with the same rounding rule. Identity paths are omitted. Given the branching coordinate the two proper branches are independent. If a target is the branching coordinate, impose its interval there. If both sites coincide intersect the intervals. Different components use independent root paths. All path choices are fixed by indices. The extra TV charge is at most $n\epsilon$ since the constituent edges are disjoint. This proves the claimed pair accuracy for all pairs simultaneously.

For the integrals cache moments of $g_i$ up to order $3q$ in **common-panel coordinates**, with cumulative totals at small-panel boundaries within each common panel. A restricted interval uses these totals and at most two partial small-panel polynomial integrations. Equation (7) needs orders through $2q$. At the branching vertex one incoming and two outgoing polynomials need orders through $3q$. The number of surviving coordinates and the number of powers in each direction are bounded by a constant and $O(q)$ respectively. This is why a query at a hub does not scan all its incident edges or even all its small panels.

### 6.4 Bit accounting

Here $\mathrm{poly}$ hides absolute polynomial degrees. The following details are necessary for the bit model.

* All interpolation knots are dyadic of bit length polynomial in $s$. For the scalar operations, round within the indicated tolerance by rational enclosures. For example compute $e^{-x}$ for $x\ge0$ to $2^{-40q}$ by truncating to zero above $100q$ and otherwise using $4096q$ Taylor terms. The Lagrange remainder is at most $(100e/4096)^{4096q}$. Edge ratios use the stable formulas of Section 3 with shifts at most $2L$, so even dividing by denominators bounded below by $e^{-2L}$ leaves more than enough guard bits. For positive logarithms reduce by powers of two, then use $100q$ terms of twice the odd series with argument at most $1/3$, including for $\log 2$. The scalar mode scan can use the same exponential precision and stop when its computed score is within a mesh step of zero. It needs $O(\log(2+n))$ bisections per vertex with a dyadic mesh chosen between $1/(32n)$ and $1/(16n)$. Large offsets affect input bit counts, never the number of Taylor terms.
* Common-coordinate cardinal coefficients on integer knots have denominator dividing $q!$. Dyadic changes of coordinates of degree $O(q)$ add $O(q(s+\log q))$ bits. Antiderivatives of products through degree $4q$ can use a common denominator $(4q+1)!$ times these denominators. For a fixed vertex, **all** small panels use the same width, dyadic nodal rounding and denominator bounds. Their sums add only logarithmically many bits in the panel count. The one positive integral dividing out the $g_i$ normalization is then a rational of polynomial bit length shared across that vertex. The same applies to its prefix moments. There is no product of denominators over $d_i$ neighbors. Logs and ratios were rounded back to a common dyadic mesh before aggregation.
* In the path index every corrected table depends on dyadic rounded nodal values and only the endpoint's moments. One contraction before the next rounding involves a bounded number of such tables and polynomially many common-panel entries. Their exact integer bit lengths and the bit costs of their sums and products are polynomial. The $O(n\log(2+n))$ tables and $O(\log(2+n))$ query contractions therefore meet the stated bounds. The endpoint bit length enters only in final partial integrals.

This is an existence and complexity result with conservative constants. The Python checker verifies the exact algebra of (7) and the correction on a rational fixture. It does not implement the arbitrary-precision index.

## 7. Exact checks and decisive failure criteria

Run from this directory on CPython 3.14 with the sibling tree sources in place. The command reproduces [checks.txt](checks.txt).

~~~bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B check.py > checks.txt
~~~

[check.py](check.py) uses the standard library, integer products and rational bounds. It calls the reviewed code directly and does not import the original checker. The scalar certificates use Taylor enclosures with directed dyadic rounding, the alternating arctangent series with Machin's identity, and integer square roots. The remaining checks are deliberately distinct from those inequalities.

* The compression fixture uses strictly positive weights with large nonknot spikes, a shared endpoint and the last right endpoint. Direct cardinal products reconstruct every coefficient. The resulting $\|b\|_1/\sum b$ exceeds $2^{48}$. In the saturated negative case with synthetic incoming log $-x$ and both signs negative, the limiting reverse log is $-y-\log E_w e^x$. A geometric sum and rational exponential enclosures check all 6,145 outputs within the asserted tolerance. The difference between the saturated likelihood ratio and the pure exponential has relative size at most $2e^{-N+48}$ here. Direct signed integer products also check selected packed digits. This is a stress test of a local primitive, with no claim that these spiked weights arise from a posterior.
* The direct strided forward path is exercised at $m=256$ along with all smaller dyadic projections. A degree-64 polynomial $(a_0v+1)^{65}-(a_0v-1)^{65}$ makes each midpoint prefix telescope to $(2r)^{65}$. The check includes the smallest and largest fine panel lengths.
* In the six-site fixture replace the very negative saturated edge by its exponential and the very positive edge by one. Writing $p(z)=e^{z/2}/(2\cosh(z/2))$ for the remaining two edges makes the whole simplified density symmetric about $(1/2,-1,1,1/2,0,0)$. Restoring the two factors reweights by a product in $[0,1]$ with expected deficit at most $2e^{-N+4}$ by the sub-Gaussian bound under the simplified density. Thus all six exact center CDFs are within that amount of $1/2$. This checks edge orientation, outcome absorption, branch removal and multiple successive reverse sends. There are also rejection and outside-boundary checks.
* The independent Gaussian CDF uses an alternating power series and rational bounds for $1/\sqrt{2\pi}$. It distinguishes the implemented midpoint bias from the exact antiderivative at an ordinary panel boundary and inside a panel. The antiderivative uses Newton differences independently of the original power sums. Finally a bilinear two-edge example checks path contraction via moments against its closed form, including row repair after rounding.

The mathematical falsifier for the reviewed guarantee is a single eligible vertex with a certified event discrepancy of at least $2^{-50}$. A discrepancy of $2^{-68}$ would already refute my stronger upper bound. A negative final mass or nonpositive reverse log argument on an eligible input would refute the claim of a law on the whole domain. For the other direction, the explicit star rules out claiming $2^{-69}$ TV or $2^{-70}$ CDF for the current midpoint program. Small fixtures alone could never establish the universal result.

## 8. Priority, usefulness and publication

**Correctness.** I find no failure of the stated marginal guarantee. The two qualifications worth making explicit are the protected target of the pointwise relative error and the scale $L_{ji}$ for a reverse send. The sharper finite thresholds, the antiderivative result and Section 6 are deductions in this review. Their scope is one observation per edge, known parameters and acyclic dependence. The construction provides absolute probability accuracy. Relative accuracy for rare events and accuracy after conditioning on tiny-probability reports require separate work.

**Closest prior work.** [Kschischang, Frey and Loeliger](https://www.isiweb.ee.ethz.ch/papers/arch/aloe-2001-1.pdf) already give the two-direction sum-product schedule. For a finite tree with fixed state count, prefix and suffix products also handle all exclusions with cost linear in degree. [Hiscott, Fox, Parry and Bryant](https://academic.oup.com/gbe/article/8/5/1338/2939555) give continuous tree quadrature and ancestral posterior calculations, with an $O(nM^{-4})$ likelihood error theorem for their threshold model at resolution $M$. [Ogden](https://arxiv.org/abs/1312.1903) exploits sparse dependence for likelihood calculations in mixed models. [Noorshams and Wainwright](https://jmlr.org/papers/v14/noorshams13a.html) combine series approximations and stochastic updates for continuous belief propagation. The closest symbolic counterpart is [Zeng et al.](https://proceedings.mlr.press/v119/zeng20a.html), who amortize exact marginal inference over tree-structured weighted model integration. Fast marginal queries after preprocessing also have precedent in [Sümer et al.](https://jmlr.org/papers/v12/sumer11a.html).

The relevant distinction is control of the approximation **and its bit cost** for these smooth, unbounded, non-Gaussian posteriors at arbitrary degree. Straight prefix products on degree-dependent grids can still cost $\sum_i d_i m_i$. The transpose interpolation in Section 3 and the normalized transitions in Section 6 are two ways to avoid that cost. The cited results give serious alternatives for related problems. They do not by themselves imply the all-input finite certificate here. This comparison does not establish priority for the combined theorem.

**Usefulness.** For repeated tail probabilities or uncertainty intervals, I recommend the exact antiderivative readout first. It removes the largest demonstrated error while preserving the original elimination. Section 6 adds nonlocal queries and a coherent continuous model, with constants too large to infer practical speed. No maximum-size run or empirical speed comparison was made.

**Publication fit — pursue for a specialist venue.** Lead with finite-precision continuous inference at unrestricted degree, supported by the sharp failure threshold of the simpler readout. An isolated improvement of a conservative error budget is a weaker paper. The single most useful next proof would replace the worst-case uniform small panels by a certified adaptive partition with a much smaller explicit total knot bound, while preserving the positivity and degree-independent query bounds. That would address the billion-knot hub directly.

