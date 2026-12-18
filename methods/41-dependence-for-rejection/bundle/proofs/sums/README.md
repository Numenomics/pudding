# Exact crossed logistic draws with one running sum

[Finite certificates](checks.txt) · [Integer checker](check.py) · [Cost of generating the corrections](cost.md) · [Lower bound for all independent blocks](blocks.md)

**Further checks.** The [independent sampling audit](../sums-review/README.md) reproduces these three finite examples, gives a three-square identity and studies an asymmetric class. The [independent converse](../blocks-review/README.md) reproduces all 12 block ceilings and proposes a rotation-independent lower bound. [Lean](../../proof-assistant/Sums.lean) checks the general quartic and three-square inequalities, the scalar logarithm estimate, the finite sum bound and pointwise envelope implications. It does not check the full sampler.

## 1. What changes

In a dense binary array, every row effect interacts with every column effect. We can make exact, independent joint posterior draws with a proposal whose main component samples all coordinates independently in a fixed transformed basis. A rare component keeps just one running scalar sum and up to four of its remaining moments. On the examples below, that component is needed on fewer than one in 400 attempts. The small probability of drawing a dependent vector changes a worst-case upper bound on the density ratio by a large factor.

Here and throughout the note, acceptance means **outer acceptance**, including all proposal labels. The following comparisons use $g=4096$ rows and as many columns, with one binary trial per cell and independent standard normal priors on 8,192 coefficients. Each family has the indicated list of deviations from 2,048 successes, repeated equally. The examples describe classes of deterministic data. They are not simulation results.

| Deviations per family | Proposed acceptance above | Any product below | Any independent blocks of size at most 64 below | Mean scalar trials per return below | Mean dense checks per return below |
|---|---:|---:|---:|---:|---:|
| All zero | 99.81% | 36.99% | 98.62% | 8,208 | 0.000398 |
| $\pm1,\ldots,\pm32$ | 99.59% | 21.86% | 98.02% | 8,226 | 0.000657 |
| $\pm2,\pm4,\ldots,\pm64$ | 98.06% | 4.56% | 97.09% | 8,358 | 0.002448 |

**Meaning of the comparison.** The two upper bounds allow any distribution within each independent block in the specified coordinates and any partition meeting the size cap. They concern exact accept-or-reject sampling from that proposal. Mixing different product laws across a shared label is outside this comparator, as are MCMC transitions, different bases and direct transformations of the draws. At balance the optimal scalar product acceptance converges to $e^{-1}$. On the third example our acceptance exceeds that of every product by a factor above 21.93. See [the proof](blocks.md). The hard limit concerns proposal attempts. A very inexpensive proposal could still win on time.

**Arithmetic theorem.** Given the margins, for the arrays specified in Section 2, both constructions below have $O(g)$ deterministic preprocessing, expected $O(g)$ real operations per returned joint vector and outer rejection $O(1/g)$. Every fixed polynomial has bounded degree independent of $g$. They require no table of multivariate polynomial coefficients. The second construction uses a product label with probability $1-O(1/g)$, single squared-sum corrections, and fourth-power corrections with total probability $O(1/g^2)$. Even the latter require at most one running sum. The exact test can avoid all but $O(1/g)$ expected dense likelihood calculations per return. Reading the raw binary data costs $O(g^2)$ once.

The competing [higher-order construction](../envelope-review/README.md) gives a better balanced acceptance certificate of 99.90% and allows any fixed polynomial rejection order. It uses multivariate polynomial integration on the main path. Our improvement concerns the structure of the calculation, the nonconstant examples and the comparison with arbitrary block proposals. Exact real arithmetic, independent continuous Gaussian and uniform primitives, and unit-cost exp, log, square roots and comparisons are assumed. No wall-clock or floating-point claim follows. For a different method with bounded bit use, see [the rounded sampler](../rounded/README.md).

## 2. Model and Gaussian coordinates

Given $\theta\in\mathbb R^{2g}$ let $Y_{ij}$ be independent with log odds $\theta_i+\theta_{g+j}$. Write $X_{ij}=e_i+e_{g+j}$ for the design vectors, and use $X$ for the matrix of their transposes. Set
$$
 B=(I+X^\top X/4)^{-1/2},\qquad \theta=Bx,\quad R=XB/2,\quad
 \eta=BX^\top(Y-1/2),\quad Q=N(\eta,I_{2g}).
$$
The posterior law on $x$ has density $e^F/Z$ against $Q$, with
$$
 F=\sum_{ij} f((Rx)_{ij}),\quad f(t)=t^2/2-\log\cosh t,\quad Z=E_Q e^F.
$$
This follows by completing the square in the Bernoulli likelihood. Put
$$
 \rho=\sqrt{(g+4)/(2g+4)},\quad D=1-\rho,\quad r=g^2/(g+4)^2,\quad
 (Rx)_{ij}=\{x_i+x_{g+j}-D(\bar x_A+\bar x_B)\}/\sqrt{g+4}.                 \tag{1}
$$
Subscripts $A,B$ refer to the first and second families. Each has $g$ coordinates. For the matrix $B$ the two within-family contrast spaces, common shift and opposite shift have eigenvalues $2/\sqrt{g+4},2/\sqrt{2g+4},1$ respectively. This proves (1) and the linear cost of both maps. The observation totals suffice.

For the asymptotic statement assume $\max|\eta_i|=O(\sqrt{\log g})$ and $g^{-1}\sum|\eta_i|^d=O_d(1)$ for every fixed positive integer $d$. A finite number of these empirical moment hypotheses suffice for the stated rates. Under independent fair trials or fixed logits uniformly $O(g^{-1/2})$, these bounds hold with probability approaching one for each required finite list, by concentration of the independent standardized totals within each side. The two sides need not be independent. No probability assumption on observations is used for the finite table. In particular persistent nonzero effects at one trial per cell are outside the asymptotic theorem.

## 3. A pointwise bound by a product and a few squares

The elementary bounds
$$
 U-C_6/45\le F\le U,\qquad U=C_4/12,\qquad C_l=\sum_{ij}(Rx)_{ij}^l
$$
follow by two integrations from $f''=\tanh^2$. The [alternating bounds](../envelope/README.md#3-global-polynomial-upper-and-lower-bounds) will also be used in the final test.

Define $w_i=x_i-D(\bar\eta_A+\bar\eta_B)/2$. For the empirical law of $w$ in each family, write its first three moments as
$$
 a+x_1,\ p+u,\ e_3+z;\qquad b+y_1,\ q+v,\ f_3+t,
$$
where $a,p,e_3$ and $b,q,f_3$ are the respective expectations under $Q$. Define $W,V$ as independent variables with laws equal to the respective expected empirical laws. Equivalently, choose one index uniformly on each side and independently sample its shifted Gaussian. Write $T=E(W+V)^3$. Let
$$
 P=\frac{12U}{r},\qquad P_0=E(W+V)^4,\qquad
 s=x_1+y_1,\quad M=a+x_1,\quad N=b+y_1,\quad J=p+u,\quad K=q+v.
$$
Then $P$ is the empirical two-side average of $(w_i+w_{g+j}-Ds)^4$. Its linearization about the expected empirical moments is
$$
 P_{\rm lin}=P_0+\Delta_A E_V(w+V)^4+\Delta_B E_W(W+w)^4-4DTs,               \tag{2}
$$
where $\Delta$ is empirical average minus its expectation, on the indicated side. Fourth empirical moments enter only linearly. Write $\lambda=1-2D$.

**Lemma.** For every real array,
$$
 \begin{aligned}
 P-P_{\rm lin}\le {}&
 \frac{\lambda}{2}\big[2s+(z+t)/2\big]^2+
 \frac12\big[2(x_1-y_1)-(z-t)/2\big]^2\\
 &+(3+6D|a+b|)(u^2+v^2)\\
 &+\left(6D(|p-q|+|a+b|)+\frac{8D^3(a+b)^2}{4-D}\right)(x_1^2+y_1^2).
 \end{aligned}                                                             \tag{3}
$$
Every square here is a square of **one additive sum** of univariate polynomials of degree at most three.

**Proof.** The full residual is
$$
 \begin{aligned}
 &4\{z(y_1-Ds)+t(x_1-Ds)\}+6uv\\
 &-6Ds(a+b)(u+v)+6Ds(x_1-y_1)(p-q)\\
 &-6D(1-D)s^2(J+K)+6Ds(M-N)(u-v)\\
 &+12D^2s^2MN-4D^3s^3(M+N)+D^4s^4 .
 \end{aligned}
$$
Subtracting the brace term including its factor four from the two leading squares in (3) gives the same two squares with the signs of $z,t$ reversed. The next line is at most $6D|a+b|(x_1^2+y_1^2+u^2+v^2)+6D|p-q|(x_1^2+y_1^2)$ by Cauchy. Use $2MN\le J+K$, $M+N=s+a+b$. Completing one square bounds the final two terms by $4D^3s^2(a+b)^2/(4-D)$. The terms still to control, apart from $6uv$, are at most
$$
 -6D(1-2D)s^2(J+K)+6Ds(M-N)(u-v)
 \le\frac{3D}{1-2D}(u-v)^2 .
$$
Here $(M-N)^2\le2(J+K)$ and the zero case follows directly. As $D<.3$, the coefficient is below three. Add $6uv=3(u^2+v^2)-3(u-v)^2$. This proves (3). The [checker](check.py) verifies the residual and the square identities by exact multivariate coefficient comparison.

### A product lower bound on the linearized log scale

Write $rP_{\rm lin}/12=c_0+\sum_i A_i(w_i)$ with $A_i\ge0$. This always can be done without optimization. For a row coordinate take
$$
 A_i(w)=\frac{r}{12g}\{E_V[(w+V)^4-4DT(w+V)]+3|DT|^{4/3}\},
$$
and likewise for a column. Nonnegativity follows by minimizing $y^4-4DTy$ on the line. Set $c_0=rP_0/12-\sum E_Q A_i$. Other choices differing by constants are allowed. Use
$$
 G=e^{c_0}\prod_i(1+A_i+A_i^2/2),\qquad
 R_*=\frac{r}{12}\{\text{right side of (3)}\}+\sum_i A_i^3/6 .
$$
For $a'\ge0$, $\log(1+a'+a'^2/2)\ge a'-a'^3/6$ by differentiation. Consequently
$$
                         F-\log G\le R_* .                              \tag{4}
$$
In the finite examples symmetry gives $a=b=e_3=f_3=0$, $p=q$. Take the sharper nonnegative
$$
 A_i=\frac r{12g}(x_i^4+6p x_i^2),\qquad c_0=-rp^2/2 .
$$
The whole correction then has just two mixed squares, one square from each family of second moments and a sum of univariate terms. The two mixed sums have coordinate contributions $2x+x^3/2$ on both sides and $2x-x^3/2$ with opposite signs on the two sides. The two second-moment sums use $x^2-p$.

## 4. Global tail protection

We need an integrable product $H\ge e^F$. Set $L>\|\eta\|_\infty$, $\zeta=9L^2/g<1$ and
$$
 \alpha=\frac{(1+1/g)^4}{3g}\left(1+\frac{2\zeta}{5(1-\zeta)}\right),\quad
 \omega=\alpha L^4,\quad b_8=(e^\omega-1-\omega)/L^8,
$$
$$
 H=\prod_i h(x_i),\qquad
 h(x)=1+\alpha x^4+b_8 x^8+1_{\{|x|>L\}}\exp\{\omega+(|x|-L)^2/2\}.
$$
With $b$ denoting $x$ clipped coordinatewise at $\pm L$, the [global conjugate and fourth-power inequalities](../envelope-review/README.md#1-target-and-global-domination) give
$$
 F\le E=\|x-b\|^2/2+\alpha\sum_i b_i^4.
$$
Indeed use $R^\top R+B^2=I$, the quadratic tangent on $B b$ and the convex conjugate of log cosh at $R b$. The conjugate remainder over its quadratic is at most $\tfrac1{12}u^4(1+2\zeta/(5(1-\zeta)))$ for $u^2\le\zeta$. Then $\sum(Rb)^4\le4(1+1/g)^4\sum b_i^4/g$ by the fourth-power estimate. That estimate also has a [finite-law Lean proof for the limiting coefficient](../../proof-assistant/Envelope.lean). On $|x|\le L$, the positive exponential series implies $1+\alpha x^4+b_8 x^8\ge e^{\alpha x^4}$ by factoring out $x^8$ in the remainder. The extra tail covers the rest. The densities $H\,dQ$ and $G\,dQ$ are products with masses $Z_H,Z_G$. After multiplying by $Q$, each extra tail is an exponential in $|x|-L$ of rate $L\mp\eta_i$, with computable mass.

## 5. Two actual proposals

Decompose $R_*=\sum_l R_l$ into the at most six squared terms of (3), including their coefficients, and $2g$ separate univariate terms $A_i^3/6$. Drop identically zero terms. Let $\mathbb E_H$ denote expectation under $H\,dQ/Z_H$, and put $\beta_l=(\mathbb E_H R_l^2)^{1/2}$ and $\beta=\sum_l\beta_l$. Consider the two **unnormalized** proposal densities against $Q$,
$$
 M_1=G+H R_*,
 \qquad
 M_2=G(1+R_*)+\frac{\beta H}{2}\sum_l R_l^2/\beta_l .                      \tag{5}
$$
An empty sum means zero. From (4), if $b=F-\log G>0$, then
$$
 e^F-G\le e^F b,\qquad e^F-G(1+b)\le e^F b^2/2.
$$
These follow from the first two lower Taylor bounds for $e^{-b}$ or the corresponding integral remainders for $e^b$. Cauchy gives $R_*^2\le\beta\sum R_l^2/\beta_l$. Thus both $M_j\ge e^F$ everywhere, including tails and also when $b\le0$. The total masses are
$$
 Z_1=Z_G+Z_H\mathbb E_H R_* ,\qquad
 Z_2=Z_G(1+\mathbb E_G R_*)+Z_H\beta^2/2 .
$$

Choose a label in (5) with probability proportional to its integral. For $G$ simply use the independent product. A single-coordinate tilt changes one marginal. A label with $(\sum_i q_i(x_i))^d$, $d=2$ or $4$, requires just the running sum of already generated values and the raw moments of degrees one to $d$ for the remaining sum. Compute suffix moments by the binomial theorem in one backward pass or remove the next variable by triangular inversion. At each step draw the marginal with density against its base proportional to the conditional expectation of the power given the prefix and current coordinate. This is a nonnegative univariate polynomial of degree at most twelve. Iterated conditioning gives the stated joint density. The exact construction and retry accounting are in [the cost proof](cost.md).

With the chosen point draw a fresh uniform $U_0$ and accept iff
$$
             \log U_0+\log M_j(x)\le F(x).
$$
Evaluate the **whole** mixture for the chosen proposal. The accepted subdensity is $e^F/Z_j$ against $Q$. Repeat the entire attempt on failure. Draws are exact independent posterior vectors after applying $B$. Even on unbounded tails or a very unlikely label, the law requires no guesses about acceptance. For array sizes below the clip test or outside the data class, the [perfect sampler](../perfect-review/README.md) is a separate option. A fallback chosen after a failed attempt must start independently.

## 6. Complexity proof

Take $L=g^{1/4}$ for the asymptotic proof. Fixed moments of $\eta$ imply $\sum E_Q A_i^k=O_k(g^{1-k})$ for each fixed positive integer $k$ since the unscaled polynomial coefficients are bounded. Hence $Z_G=e^{rP_0/12}(1+O(1/g))$ by Taylor expansion of the individual log normalizers. The second-order contribution to the logarithm involves the variance of $A_i$. Also $1\le Z_H=O(1)$ by the same single-coordinate estimate for its two polynomial terms plus Gaussian tail bounds. Both normalized product laws have bounded averaged absolute moments of each fixed order. With respect to $Q$, each of their empirical moment means of fixed positive degree changes by $O(1/g)$, since the total absolute changes in the unaveraged moments are bounded. This follows by Cauchy–Schwarz on the polynomial tilts separately at each coordinate, then summing the polynomial bounds in $|\eta_i|$. The extra exponential tails have total moment cost exponentially small in $\sqrt{g}$ because eventually $L-|\eta_i|\ge L/2$.

Independence gives every centered empirical moment $L^s$ norm $O_s(g^{-1/2})$ for fixed $s\ge2$ under either tilted law and under $Q$. For even $s$ expand the power of the centered sum. At most $s/2$ distinct indices occur, each at least twice, with the sum of each required absolute moment $O_s(g)$. General fixed $s$ follow by monotonicity of norms. Thus for each square $R_l$, $\mathbb E_G R_l,\mathbb E_H R_l,\beta_l=O(1/g)$. Across the univariate terms, the three sums are $O(g^{-2})$. This proves $Z_1,Z_2=e^{rP_0/12}+O(1/g)$, the label rates and the linear complexity for normalization and generation. To bound rejection from below on the mass scale, use $E_Q U=rP_0/12+O(1/g)$ by polynomial expansion about the empirical means, and $E_Q C_6=O(1/g)$ by (1). Thus $Z\ge\exp(E_Q U-E_Q C_6/45)=e^{rP_0/12}-O(1/g)$. The outer rejection probability is $O(1/g)$.

Each dense check can use the margins in the linear part and $O(g^2)$ direct cell calculations. For example compare first to the global brackets of degrees eight and ten for $F$, computed from empirical powers in linear work. On the independent main label their width has expectation $O(g^{-3})$ by the tenth moment bound. The density of $\log U_0$ is bounded by one, so only this fraction can require a dense check. Charge *all* other labels a dense check if desired, for $O(1/g)$ probability per attempt. Dividing by the acceptance probability proves the per-return claim. Setup and the returned vector require $O(g)$ storage. There is no assumption of independence between cost and acceptance within an attempt.

## 7. Scope and prior work

The squared proposal and inverse conditioning constructions have direct precedents in [Cui and Dolgov](https://arxiv.org/abs/2007.06968). [Nygren and Nygren](https://doi.org/10.1198/016214506000000357) already obtain iid draws by rejection in logistic models. [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) address the scaling of the underlying crossed model. [Lapidoth and Pfister](https://arxiv.org/abs/1607.02330) study Rényi divergence minimization over products. What warrants further review is the combination of (3), the rare additive corrections, the comparison against all independent blocks and the explicit cost on the same high-dimensional posterior. No claim to priority for rejection, low rank or importance weighting is intended.

The examples have **weak signal**. The second and third have 64 distinct margins and can be extended to increasing numbers of distinct margins by splitting both sides symmetrically among displacements of order $\sqrt g$. This gives the stated asymptotic rate without a fixed number of types. It does not repair the [bad constants](../continuous-review/README.md#2-a-finite-obstruction-on-balanced-data) of the unrelated general proposal. A practical claim needs stable sampling on a machine and accounting of all setup and decision costs. The costs proved here are in specified operations, without an assertion of measured speed.
