# Computing coordinate slices under a hard cap

[Main theorem](README.md) · [Radial arithmetic](balls.py) · [Decoder](radial.py) · [Checks](check.py)

The goal is an absolute CDF error below $2^{-140}$ on an active prefix. The power-series orders are conservative. There is no oracle for a high-dimensional ball probability in the implementation. We first give the formulas and then bound all truncation and arithmetic errors.

## 1. What needs to be evaluated

Write $r$ for the remaining energy and $d$ for the number of unreported coordinates, **including** the next one. Use $p=d/2$, $a=(d-1)/2$. For shape $b>0$, set
$$
     P_b(r)=\int_0^r e^{-t} t^{b-1}dt/\Gamma(b),\qquad
     f_b(r)=e^{-r} r^{b-1}/\Gamma(b).
$$
Use $P_0(r)=1$ at $r\ge0$ and $f_0=0$ at positive arguments. Thus $F_d=P_p$ and $V_d=(2\pi r)^p/\Gamma(p+1)$. The CDF of the next coordinate is a mixture with Gaussian weight
$$
    \omega=\left(1+\exp\{\log V_d(r)-d\log\delta-L\log2-\log p(v)-\log P_p(r)\}\right)^{-1}.
$$
Here $p(v)$ denotes prefix probability in the main proof. The two coordinate densities at $|z|<\sqrt{2r}$ are
$$
  \frac{e^{-z^2/2}P_a(r-z^2/2)}{\sqrt{2\pi}\,P_p(r)},\qquad
  \frac{\Gamma(p+1)}{\sqrt{2\pi r}\Gamma(a+1)}
             (1-z^2/(2r))^a .                                         \tag{7}
$$
Integrate from zero to $z$ and add $1/2$. Only cuts with $|z|\le10$ are needed. All dimensions decrease by one on each successful transition. The case $r\le0$ at a nonterminal step stops. The branch $d\ge512,\ r<d/4$ stops before any affected comparison. Once the approximation to $P_p(r)$ is below $2^{-80}$, stop as well. The estimates below make these legitimate stops under the main theorem.

Use integer units $Z=2^{180}$ for coordinates and $E=2Z^2$ for energy, with initial $x=33\,581\,974+1/8$. The stored energy is $rE$. The expenditure for an interval with endpoint integers $A,B$ is $\max(A^2,B^2)$. Grid boundaries begin at spacing $2^{-128}$. A length at most 20 falls below $2\delta$ in at most 45 halvings. Every midpoint is exactly representable. This explains the large denominators in the source.

## 2. Starting constants and elementary functions

Unless stated otherwise, arbitrary-size integers are scaled by $S=2^{1536}$, with $\xi=1/S$ the rounding unit. Every floor has error below one unit even for negative numbers. The following loose error bounds allow ample guard digits.

* Machin's identity uses 400 alternating terms of $\arctan(1/5)$ and $\arctan(1/239)$. Each recursively floored power equals the floor of its exact counterpart, by division by an integer. The omitted terms and floors give absolute error below $2^{-1518}$ for $\pi$. The floor of the integer square root of $2S$ times this numerator gives $\sqrt{2\pi}$ within $2^{-1517}$.
* Logarithms use twice the odd series at $(u-1)/(u+1)$ for $1\le u\le2$. The same contraction proof as in [the tree arithmetic](../tree/arithmetic.md#1-scalar-functions) gives error at most $6000\xi+2/(1001\cdot3^{1001}(1-1/9))$. Even with the leading binary exponent and repeated use of $\log 2$ for positive integers of length below $2^{16}$, the error is less than $2^{-1495}$. All log inputs in these routines have fewer than 4,096 bits. The probability ratios of the tree solver can have longer representations and enter through a prior integer division.
* For $-1400\le y\le4$ reduce $y$ by $4096$, evaluate 240 nested Taylor steps with a floor at each step and then square twelve times with floors. The reduced value has magnitude below $1/2$. Intermediate Taylor values have magnitude at most two and the propagated error contracts by $1/2$. The initial error is at most $6\xi+2(1/2)^{241}/241!$. During squaring the exact results never exceed $e^4<55$, so a factor of 112 per step plus a fresh floor suffices by induction. The final absolute error is below $2^{-1430}$. Replacing $e^y$ by zero for $y<-1400$ obeys the same estimate.
* For the first two log gamma values $b=D/2,(D-1)/2$ use Stirling's series through the term with $B_{48}$, with the Bernoulli numbers computed as rationals. The [first omitted term bound](https://dlmf.nist.gov/5.11#iii) is $|B_{50}|/(50\cdot49\,b^{49})<2^{-1100}$. Descend by $\log\Gamma(b-1)=\log\Gamma(b)-\log(b-1)$ while $b>1$. All log gamma errors, incorporating $D$ such operations, are below $2^{-1080}$.

The [incomplete gamma recurrences](https://dlmf.nist.gov/8.8) give $P_{b-1}=P_b+f_b$ at positive arguments for $b\ge1$. At the two initial shapes the complement of $P_b(x)$ is evaluated as
$$
 f_b(x)\sum_{j=0}^{199999}\frac{(b-1)\cdots(b-j)}{x^j}
              +1-P_{b-200000}(x).
$$
The empty product is one. The omitted term is bounded by the initial density times the next product divided by $1-(b-200001)/x$. Indeed in the integral from $x$ to infinity the power grows at log slope at most $(b-200001)/x$. The product is at most $\exp(-\sum_{j=1}^{200000}(x-b+j)/x)$ by $1-u\le e^{-u}$. This estimate is below $2^{-1000}$ including a conservative geometric and density factor. The recurrence for the terms contracts, so summing the rounding errors costs below $200001^2\xi$. The initial probabilities are accurate to $2^{-990}$.

## 3. Large remaining energy

Here $r\ge128$ and $p/r\le2$ by the early guard. Set $t=z^2/100\le1$ and $\alpha=50/r\le25/64$. For the uniform term expand $(1-\alpha t)^a$. For the Gaussian term put
$$
 H(t)=e^{-50t}P_a(r-50t).
$$
Then $H'=-50 H-50 f_a(r)(1-\alpha t)^{a-1}$, with $H(0)=P_a(r)$. These identities give the coefficient recurrences in `begin`. Integrating a term of degree $j$ in $t$ with respect to the coordinate multiplies it by $z/(2j+1)$. At $d=1$ the second term in $H'$ vanishes. For the other degrees the log density computation of $f_b(r)$ uses $r\ge128$ and the elementary estimates of Section 2. It costs below $2^{-1060}$ in absolute error. In fact $f_b(r)<3$ for $b\ge1/2$, since the integral on $[r,r+1]$ is at least $e^{-1}\sqrt{r/(r+1)}\, f_b(r)$. The uniform prefactor in (7) is below two. This follows by Jensen from $\Gamma(a+3/2)/\Gamma(a+1)\le\sqrt{a+1}$ and $p\le 2r$. These facts justify the bounded exponential domain.

To move from $r$ to $r-u$ with $0\le u\le50$, update **by subtraction**, using
$$
 P_b(r)-P_b(r-u)
 =50 f_b(r)\int_0^{u/50} e^{50v}(1-\alpha v)^{b-1}dv.             \tag{8}
$$
For $l(v)=e^{50v}(1-\alpha v)^{b-1}$ one has
$(1-\alpha v)l'=(50-\alpha(b-1)-50\alpha v)l$.
This gives the two-term recurrence in `_loss`. Update $P_{p-1/2}$ by (8), and use $P_{p-1}(r-u)=P_p(r-u)+f_p(r-u)$ for the second member of the new pair. When $d=2$ this latter probability is exactly one. If $r-u<128$ the next probability is evaluated directly by Section 4. In particular crossing the branch threshold never requires stepping upwards in energy. **The errors in the propagated probabilities add.** Multiplying a CDF evaluation by $e^u$ to recover a tiny difference would give a quite different error recursion.

For the analytic remainder use the disk $|v|\le2$. It avoids all cuts. For $b-1\ge0$ the complex power has magnitude at most $\exp(100(b-1)/r)\le e^{200}$. Negative exponents needed here are at least $-1$ and their cost is below five. The additional exponential in (8) costs at most $e^{100}$. For $H$ one may instead use
$$
 H(t)=P_a(r)(1-\alpha t)^a\, E[\exp(-50t(1-U))],
$$
where $U$ is a gamma random variable of shape $a$ conditioned to be in $[0,r]$ and divided by $r$. For $a=0$ take $U=0$. Thus every raw series is bounded by $2^{436}$ on the disk. Through degree 1,024 its absolute tail on $[0,1]$ is below $2^{-588}$. Formula (8) incurs less than $2^{-578}$ from the tail, including its prefactors.

**Floors in the series.** In the power recurrence the magnitude of the multiplier at step $j$ to $j+1$ is at most $100/(j+1)$ until the exponent is crossed, then at most $25/64$. A negative exponent gives the latter bound throughout. In (8) the sum of absolute multipliers is at most $171/(j+1)+.4$. Thus errors in the two latest coefficients can grow by at most
$$
      \prod_{l=1}^{285}285/l\ \le e^{285}<2^{412}
$$
before their maximum ceases increasing, apart from fresh floors. This uses $171/l+.4\le 285/l$ through 285. The larger real estimate also covers the power recurrence. Fewer than $2^{11}$ floors therefore give less than $2^{-1110}$ absolute coefficient error. All products involving $r$ in these recurrences are ratios of integers with a final single floor. Horner evaluation for arguments in $[0,1]$ is nonexpanding in previous absolute error.

The integral in (8) before its scalar factor is below $2^{436}$ in magnitude on this domain. Even $2^{-1060}$ density error therefore costs less than $2^{-613}$ including the factors. Thus each step introduces less than $2^{-575}$ to either gamma probability, including the shape recurrence. During all $2^{26}$ steps the absolute CDF error remains below $2^{-548}$. For $H$ the initial CDF error and the errors of products with $f_a$ can grow by a factor at most $\prod_{l=1}^{50}50/l<2^{73}$ under the first-order recurrence, ignoring the addition of the new errors each time. The coefficient errors are below $2^{-460}$ including all $2^{11}$ steps. Summing and integrating with the prefactors in (7) gives absolute error below $2^{-350}$ on active prefixes, since $P_p(r)\ge2^{-81}$. Here an error in the normalizing constant can be bounded separately by its relative size times the exact normalized half probability, which is at most one. All terms for $G$ and the uniform density are combined using the same dyadic mixture weight. The error in that weight is treated separately in Section 5.

## 4. Small remaining energy

Here $0<r<128$ and $d<512$. Expand $e^{-t}=e^{-r}\sum_{j\ge0}(r-t)^j/j!$ on the ball, for energy $t$. Integrating each term gives
$$
     P_p(r)=\frac{e^{-r}r^p}{\Gamma(p+1)}\sum_{j\ge0} u_j,\qquad
     u_0=1,\quad u_{j+1}=r u_j/(p+1+j).
$$
The normalized distribution of the first coordinate in term $j$ is that of a uniform ball in dimension $d+2j$ with the same radius. This follows by integrating the other coordinates, or by first integrating out the $2j$ extra coordinates of a uniform ball. The coordinate CDF is
$$
      \tfrac12+\tfrac12\operatorname{sign}(z)\,
       I_{z^2/(2r)}(1/2,(d+1)/2+j)
$$
inside the ball and has its appropriate endpoint value outside. $I$ is the [regularized incomplete beta function](https://dlmf.nist.gov/8.17). The sum of the $u_j$ is in $[1,e^{128}]$. The tail after 1,024 terms is at most $2\cdot 128^{1025}/1025!<2^{-1590}$. Floors in the weights can amplify by at most $e^{128}$ by the same product argument as before. Their summed absolute error is below $2^{-1320}$. Even with the largest sum and the error on log gamma, the direct probability error is below $2^{-870}$. The prefactor of this series is at most one by the series itself.

For $y=z^2/(2r)$ use
$$
 I_y(1/2,b+1)=I_y(1/2,b)+D_b,\qquad
 D_b=\frac{\sqrt y(1-y)^b}{b\,\mathrm B(1/2,b)},\qquad
 D_{b+1}=(1-y)\frac{b+1/2}{b+1}D_b.
$$
This follows by differentiation and the value at zero. Start at $b=1$ with $\sqrt y$ or $b=1/2$ with $2\arcsin(\sqrt y)/\pi$. Integer square roots of the floored scaled ratios approximate $\sqrt y,\sqrt{1-y}$ to within one unit. Taking the ratio of the smaller to the larger costs at most $5\xi$. Use the acute arctangent or its complement, computing $\arctan u=2\arctan(u/(1+\sqrt{1+u^2}))$ by the 650-term odd series. The new argument is below $.42$. Geometric error propagation and the series remainder cost less than $2^{-1510}$ in this angle. The recurrence for $D_b$ contracts and the cumulative terms add. Through at most 1,281 terms the beta errors are below $2^{-1470}$. Terms outside the domain are recognized by exact integer comparisons. Normalization of the positive mixture and flooring the final mass thus cost below $2^{-1200}$.

## 5. Cuts, normal probabilities and state precision

The normal CDF on $|z|\le10$ uses the 512-bit scale $U$ of the tree functions. Write $w=z^2/100$. Compute
$$
  \Phi(z)=1/2+\frac{z}{\sqrt{2\pi}}
                  \sum_{j\ge0}\frac{(-50)^j w^j}{j!(2j+1)}.
$$
The tail past 420 has absolute value below $10\cdot 50^{421}/421!<2^{-680}$. Coefficient recurrence floors amplify by at most $e^{50}$. At $0\le w\le1$ the accumulated coefficient and Horner errors cost at most $10\cdot 422^2 e^{50}/U$ apart from the argument and normal constant. Their respective budgets are $10\cdot50 e^{50}/U$ and $10 e^{50}(2/U)$. This gives absolute CDF error below $2^{-410}$. Integer ratios provide the desired bin cut probability within $1/U$.

For inversion the only accepted stopping criteria are an absolute CDF residual at most $2^{-240}$ or a bracket of width at most $2^{-129}$, in addition to the clipping test at 10. Normal density on the full window exceeds $2^{-74}$. Thus the first test or clipping ambiguity costs at most $2^{-164}$ before rounding. Nonterminating comparisons have the correct sign. Up to twelve guesses can be arbitrary interior points and every subsequent one bisects, so 160 iterations suffice. The initial guess is checked like all others. The Newton denominator is positive by the window density bound and the error of the exponential. Rounding down to width $2^{-128}$ and snapping the last two grid intervals to the endpoints gives error less than $2^{-124}$. At negative cuts use reflection. Even a clipped true quantile is sent exactly to the endpoint, since any crossing ambiguity costs less than a single rounding unit.

On retained subintervals the normal probability exceeds $\delta\phi(10)>2^{-116}$. The CDF errors in the difference therefore cost below $2^{-292}$ relative, and $2^{-290}$ in log. The stored log prefix probability after all steps is accurate to $2^{-263}$. Equation (7) of this note uses the same fixed $r$ in both laws. Every log of a positive dyadic energy has a positive integer argument since $r\ge2^{-361}$. The scalar logarithms, log gamma recurrence, and active normalizer bound give total error below $2^{-258}$ in the log odds. The logistic slope bound and fixed point division in `begin` give a mixture probability within $2^{-256}$. Perturbing one mixture probability between two exact CDFs costs at most its absolute error. Adding the previous charges makes the mixture CDF error below $2^{-140}$, including final floors and clamping to $[0,1]$. Stops at a computed $P_p(r)<2^{-80}$ imply a true value below $2^{-79}$, and continuing implies a true value above $2^{-81}$. These uses are separated by a slack factor.

## 6. Work, reproducibility and boundaries

One call to `draw` constructs a radial state, then uses one top-down tree conditional and one interval split per requested coordinate, stopping early only as specified. The two initial gamma tails use 200,000 terms apiece. All later transitions have uniformly bounded arithmetic counts at these precisions. Each cut requires a scalar cumulative probability of the previously compiled polynomial, one clipped normal inversion and a polynomial evaluation or a short positive mixture. An interval is located in at most 46 binary cuts followed by at most 45 halvings. The base range register never exceeds 129 bits. The normal and ball calculations use much wider integers. The physical grid is implicit. This is a fixed-domain implementation, not a practical full-size execution or a theorem about unit-cost arbitrary-size arithmetic.

The [check program](check.py) tests the two gamma recurrences, the large- and small-radius CDFs, their overlap with cases having explicit integrals, signed interval boundaries, the reserve constants and the finite end-to-end code. It uses no Monte Carlo. The conditional analytic bounds remain written arguments. A single valid prefix with a cut error above $2^{-140}$ or a nonmonotone reported-bin partition in the active interior would refute a needed lemma. The code only addresses the stated dyadic observations and reporting rule.
