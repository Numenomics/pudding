# Audit of the finite radial decoder

**Verdict.** I find no failure of the $2^{-140}$ absolute cut error, no reversed split and no extra source of randomness in [balls.py](../radial/balls.py) or [radial.py](../radial/radial.py). This supports the numerical step in the [claimed cap](../radial/README.md) of $L=2\,821\,772\,544$ bits at $D=2^{26}$ reports. The conclusion assumes the given posterior tables, their quantile separation on the active window, the reserve inequality and the [information lower bound](../tree/frontier.md). I did not independently prove those four inputs. The calculation below is uniform in the history. It does not infer a worst-case bound from test points.

**A smaller implementation.** [compact.py](compact.py) uses 512 fractional bits and radial degree 420 throughout. The original uses 1,536 and 1,024. The argument below proves the required error for both. The smaller version has 421 coefficients per large-radius cut and 421 nonnegative weights per small-radius profile, down from 1,025. Its two initial incomplete gamma sums each take 120,000 terms, down from 200,000. It preserves the integer energy, register and tape limits. It can select a different label on the same address. This is a reduction in arithmetic work, with no claim about full-run wall time.

[Audit program](check.py) · [Saved transcript](checks.txt) · [Numerical note reviewed](../radial/numerics.md)

## 1. What the code has to compute

Write $p=d/2$, $a=p-1/2$, $P_b(r)=\Pr\{\operatorname{Gamma}(b,1)\le r\}$, $f_b(r)=P_b'(r)$, $P_0=1$, $f_0=0$ at $r>0$. At an active prefix $v$, let $m$ be its probability under the independent normals using the **actual dyadic intervals**. Let $r$ be remaining energy and $\delta=2^{-40}(1-2^{-32})$. With $V=(2\pi r)^p/\Gamma(p+1)$, the required Gaussian weight is
$$
 \omega=\operatorname{logistic}\big(L\log 2+\log m+\log P_p(r)+d\log\delta-\log V\big).
$$
Within $|z|<\sqrt{2r}$ the two densities to mix in that order are
$$
 \phi(z)P_a(r-z^2/2)/P_p(r),\qquad
 \frac{\Gamma(p+1)}{\sqrt{2\pi r}\Gamma(a+1)}
            (1-z^2/(2r))^a.
$$
This follows by slicing a $d$-ball. The log odds in `begin` have the correct sign, including at the two saturations. The large branch computes the signed integral from zero plus $1/2$. The small branch computes folded probabilities, then halves them and applies the sign. At $d=1$ the laws reduce to a truncated ordinary normal and a uniform interval.

At the start of every **large** active step the stored pair represents $(P_p(r),P_a(r))$ and the two log gammas have arguments $(p,a)$, with a placeholder at zero. Write $u$ for the current charge, $r'=r-u$ and
$$
 J_b=P_b(r)-P_b(r')=50 f_b(r)\int_0^{u/50}
    e^{50v}(1-50v/r)^{b-1}\,dv.
$$
The new pair for $d\ge2$ and $r'\ge128$ is
$$
 \left(P_a(r)-J_a,\quad P_p(r)-J_p+f_p(r')\right).
$$
Integration by parts gives $P_{p-1}=P_p+f_p$. See also [Gil, Segura and Temme, (2.8) and (2.11)](https://arxiv.org/pdf/1306.1754#page=4). The code uses the **new** radius for the added density. At $d=2$ it sets the second member exactly to one. The new logs are the old second log and $\log\Gamma(p)-\log(d-2)+\log 2$ for $d>2$. At $d=1$ no further pair is required.

Each new probability inherits just one old probability with coefficient one. Every density is evaluated afresh. A step can land below the *next* $d/4$ guard while still having $r'\ge128$. Only the old ratio $p/r\le2$ is needed for either integral. The endpoint density obeys $f_b(s)\le e\sqrt{1+1/s}<3$ for all $b\ge1/2,\ s\ge128$, by integrating over $[s,s+1]$. Thus the update remains in range. A transition below 128 cannot return, and `begin` overwrites the needed probability before using it. The unused second probability there can be stale.

## 2. A common error proof at lower cost

The bounds use the less favorable parameters of the two codes. The check verifies the [variant](compact.py) against both source files modulo packaging and nine literal changes. In addition to the radial scale, degree and initial count, Machin uses 128 terms, the log series 170, the reduced exponential 90, the acute arctangent 225, and both Bernoulli loops stop at 24. The 421 normal coefficients, Newton checks, physical grid, $Z=2^{180}$, $E=2Z^2$ and range register are unchanged.

### Constants and starting probabilities

Let $\xi=2^{-512}$ bound each signed floor error in real units. In these estimates a quantity in units of $\xi$ is an absolute error. All relevant logarithms have integer inputs shorter than 4,096 bits after division of the physical table probability. For $\pi$ the 400-term floor budget plus the 128-term remainder is bounded by $20(400\xi+5^{-257})<2^{14}\xi$. The square root costs less than $2^{15}\xi$ including its floor. In the log series $0\le v\le1/3$ before rounding, so the error of $v^2$ is at most $2\xi$ and each successive odd power has error at most $4\xi$ by contraction. Including divisions and the odd tail gives
$$
 6000\xi+\frac{2}{341\cdot3^{341}(1-1/9)}<2^{13}\xi .
$$
A zero fixed-point term can simply be continued as zero. Each scaled log or log of an integer costs below $2^{26}\xi$, including the exponent correction. The initial Stirling remainder through $B_{24}$ or $B_{48}$ is below $2^{-600}$ by the positive-real first omitted term rule in [Johansson, Theorem 3.1](https://arxiv.org/pdf/2109.08392#page=13). Multiplication by the initial shape and at most $D$ log subtractions keep the log gamma errors below $2^{55}\xi$.

The exponential is evaluated only up to argument 4. In addition to the density bound above, Jensen gives $\Gamma(a+3/2)/\Gamma(a+1)\le\sqrt{a+1}$, so the large-branch uniform prefactor is below two. The small-series prefactor below is at most one. Below $-1400$ returning zero is safe. Division of the other arguments by 4096 leaves magnitude below $1/2$. The nested Taylor error is at most $6\xi+2(1/2)^{91}/91!$ by contraction. Every input to a squaring has exact value at most $e^2<8$. Including floors, $8\cdot17^{12}\xi<2^{54}\xi$ suffices by induction. Density and prefactor log arguments have errors below $2^{58}\xi$ by the log estimates and $d\le D$. Even allowing derivative 55 gives a common absolute error below $2^{-446}$ after exponentiation.

Set $x=33\,581\,974+1/8$. The starting tail multiplies by $(b-j)/x$ at iteration $j$ because the integer denominator is exactly $8x$. After $n=120000$ terms the omitted upper tail equals $1-P_{b-n}(x)$. Bound its integral by its starting density times $[1-(b-n-1)/x]^{-1}$ using the tangent bound on the log power. At both initial shapes this is bounded by
$$
 3\cdot250\exp\left(-[n(x-b)+n(n+1)/2]/x\right)<2^{-438}.
$$
The omitted tail decreases for more terms. All multipliers are positive and below one. Charging $200001^2\xi$ for terms, a density multiplier below $2^{18}$ and the final floor gives starting probability errors below $2^{-425}$.

### Large energy and a shorter Taylor expansion

Here $r\ge128$ and $p/r\le2$ on the old state. Put $\alpha=50/r$, $t=z^2/100$. The two raw power series have exponents $a$ and $a-1$ on $1-\alpha t$. Their coefficient update multiplies by $\alpha(j-\text{exponent})/(j+1)$. The Gaussian series $H(t)=e^{-50t}P_a(r-50t)$ satisfies
$$
 H(0)=P_a(r),\qquad H'=-50H-50 f_a(r)(1-\alpha t)^{a-1}.
$$
The loss integrand $l(v)=e^{50v}(1-\alpha v)^{b-1}$ has coefficients
$$
 l_{j+1}=\frac{(50+\alpha(j+1-b))l_j-50\alpha l_{j-1}}{j+1},
 \qquad l_{-1}=0,\quad l_0=1 .
$$
These are exactly the integer multipliers in `begin` and `_loss`. The denominator $2j+1$ in a cut comes from integration in $z$ and the denominator $j+1$ in a loss comes from integration in $v$.

**Analytic remainders.** Use a variable Cauchy radius $\rho=\min(4,3r/160)\ge12/5$. Then $\alpha\rho\le15/16$. For $w=50v/r$, $s=\Re w$, $t_0=|w|\le1$,
$$
 |1-w|^2=(1-t_0)^2+2(t_0-s)
       \le (1+(t_0-s)/2)^2\le e^{t_0-s}.
$$
The middle inequality uses $0\le(t_0-s)/2\le t_0$. For $0\le b-1\le 2r$ this absorbs the growth of the power against $e^{50\Re v}$. A negative exponent costs at most 16. Thus $|l|\le16e^{50\rho}$. On the real integration segment $|l|\le2e^{50}<2^{74}$.

For $H$, also allow its two scalar inputs to be the *computed* $P_a,f_a$ of magnitudes at most 2 and 4. Variation of constants along a radial segment of the disk bounds the exponential times the power at fraction $\eta$ along that segment by
$$
 16 e^{50\rho(1-\eta)}(1+50\rho\eta/r)^{2r}
 \ \le\ 16(1+50\rho/r)^{2r}.
$$
The logarithm of the expression on the left increases because $50\rho/r<1$. Consequently $H$ and both raw powers are bounded by $2^{14}(1+50\rho/r)^{2r}$, using $2+4\cdot 50\rho\cdot16<2^{14}$.

The two inequalities
$$
 \rho^{420}>2^{342}e^{50\rho},\qquad
 \rho^{420}>2^{262}(1+50\rho/r)^{2r}
$$
hold uniformly. Up to $r=640/3$ the log margins are concave in $r$ and the second power is $(31/16)^{2r}$. Check both endpoints. Above this threshold use $e^{400}$ for the power. The omitted Taylor tail is at most the disk maximum divided by $(\rho-1)\rho^{420}$. This gives $2^{-338}$ for $l$ and a conservative $2^{-247}$ for the other three series.

**Arithmetic and propagation.** The sum of absolute multipliers in the loss recurrence at step $k=j+1$ is at most $70/k+25/64$, since $|50-\alpha b|\le50$. Through step 115 it is at most $115/k$ and thereafter below one. Each floor can therefore grow by at most $e^{115}<2^{166}$. With $T=2^{11}2^{166}\xi$, each loss coefficient error is below $T$. Including integral factors, Horner floors, the fresh density and the shape correction, one new update costs less than
$$
 4\cdot2^{11}(50T+2\xi)+50\cdot 2^{74}2^{-446}
          +150\cdot2^{-338}+\xi+2^{-446}<2^{-312}.
$$
By the one-parent recurrence the large-state probability error stays below $2^{-425}+D2^{-312}<2^{-285}$, uniformly over all valid histories.

A power recurrence multiplies by at most $100/k$ before crossing its exponent, then at most $25/64$. Its error is below $B=2^{11}2^{145}\xi$ since $e^{100}<2^{145}$. For the Gaussian coefficients compare first to the exact ODE with the computed initial data. This leaves only fresh forcing errors and floors to amplify by $e^{50}<2^{73}$, giving per coefficient $A=2^{11}2^{73}(200B+\xi)$. On the real segment the error from changing the two scalar inputs to the ODE is at most $2^{-285}+100\cdot2^{-446}<2^{-284}$, since the homogeneous multiplier is $e^{-50t}\le1$. This last separation avoids an artificial exponential amplification of the accumulated CDF error.

At an active step the computed $P_p$ is at least $2^{-80}$ and the true one exceeds $2^{-81}$. The normalized integrated Gaussian error from the series is bounded by
$$
 10\cdot2^{81}\big(2^{11}A+2^{-247}+2^{-284}\big)<2^{-158}.
$$
The uniform series error is smaller. A change in the Gaussian denominator acts on the exact normalized half integral of magnitude at most one, costing at most $2^{81}2^{-285}$. Likewise, perturbing $\sqrt{2\pi}$ acts by its relative error on that normalized half integral. The remaining prefactor errors, coefficient floors and final Horner floors cost less than $2^{-430}$ in total. The uniform prefactor error is at most $2^{-446}$ against a raw integral of magnitude at most ten, and both rounded scalar prefactors can be applied directly to the series error bounds above. The common mixture weight is handled below.

### Small energy, near-zero normalizers and the mixture

For $0<r<128$, $d<512$. Expanding $e^{-t}=e^{-r}\sum_{j\ge0}(r-t)^j/j!$ in the ball at energy $t$ gives
$$
 P_p(r)=B_p(r)\sum u_j,\quad B_p=e^{-r}r^p/\Gamma(p+1),\quad
 u_0=1,\quad u_{j+1}=r u_j/(p+j+1).
$$
Integrating out $2j$ extra coordinates of a uniform ball gives exactly the weight $(r-t)^j$ up to a constant. The folded scalar CDF of term $j$ is therefore $I_y(1/2,(d+1)/2+j)$ at $y=z^2/(2r)<1$. The reserve component uses $j=0$.

The relevant truncation is **relative to retained mass**. Independently of $p$,
$$
 \frac{\sum_{j>420}u_j}{\sum_{j\ge0}u_j}
 \le\frac{2u_{421}}{u_{128}}
 \le\frac{2\cdot128^{293}\,128!}{421!}<2^{-300}.
$$
This bounds both the absolute probability loss and the change in the normalized mixture. Floors in the weights cost below $2^{22}e^{128}\xi$ in summed absolute error by bounding any product of consecutive ratios by $128^k/k!$. Since $\sum u_j\le e^{128}<2^{185}$ and $B_p\le1$, the complete probability error is below $2^{-259}$. In particular the code can decide the stop even at the smallest positive dyadic energy without using a relative bound there.

In `_small_values` the variable `b` is twice the beta shape $\beta$. Differentiation gives
$$
 I_y(1/2,\beta+1)-I_y(1/2,\beta)
 =\frac{\sqrt y(1-y)^\beta}{\beta\,\mathrm B(1/2,\beta)}.
$$
The successive difference multiplies by $(1-y)(\beta+1/2)/(\beta+1)$, just the coded fraction. Odd $d$ starts at $\beta=1$ with $\sqrt y$, even $d$ at $\beta=1/2$ with $2\arcsin\sqrt y/\pi$. The comparison $z_{\rm int}^2\ge r_{\rm int}$ precedes division, so equality and overshoot both give one exactly. Interior square roots use $\lfloor\sqrt{\lfloor n\rfloor}\rfloor=\lfloor\sqrt n\rfloor$. The larger root is at least $1/\sqrt2$ before rounding. Forming the smaller-to-larger ratio thus costs at most $5\xi$. The half-angle arctangent uses an argument below $.42$ with error below $16\xi$ by direct division. Its squared ratio has error below $16\xi$, so contraction by $.42^2$ keeps each power error below $64\xi$. The remainder after 225 terms costs below $\xi$ including doubling. Including the complement, $\pi$ and all 650 possible terms, starting CDF and difference errors are below $2^{22}\xi$. Each subsequent difference adds at most $3\xi$ in error since the exact multiplier and difference are at most one. After at most 1,281 increments the CDF error is below $2^{35}\xi$. The positive sum for normalization is at least one, so even twice the weight error plus truncation, beta errors and final floors costs below $2^{-297}$.

Both branches now justify the stop at computed $P_p<2^{-80}$, which implies true $P_p<2^{-79}$. Continuing implies true $P_p>2^{-81}$. The log normalizer error on continuation is below $2^{-178}$ from the probability error, plus scalar logarithm floors. The prefix log bound in Section 3, the elementary estimates and $L<2^{32}$ give a log odds error below $2^{-175}$. The logistic slope is at most $1/4$. The rational calculation via $\exp(-|\mathrm{odds}|)$ has denominator at least one, including either saturation. A change of weight perturbs a mixture CDF by at most that change. Combining all charges, including clipping the numerical result to $[0,1]$, gives **absolute CDF error below $2^{-140}$**.

## 3. Quantiles, range orientation and the terminal leaf

* On $[-10,10]$ the scaled normal integral uses 421 terms. The integrated absolute remainder is below $10\cdot50^{421}/421!<2^{-680}$. With the smaller scale, charge up to $2^{16}\xi$ for the inverse normal constant. The coefficient, argument, Horner and constant errors together are bounded by $10(422^2+50+2^{16})2^{73}\xi<2^{-410}$. Each accepted cell has mass at least $\delta\phi(10)>2^{-116}$. The log mass error from two CDF evaluations and integer logs is below $2^{-290}$, hence the prefix log error is below $2^{-263}$ after $D$ positions.
* Reflection in `cutpoint` is applied to the rational input **before** its floor to the working scale. The positive half uses an upper clipping test with $2^{-240}$ tolerance, then a certified residual or a shrinking bracket. Since $\phi(10)>2^{-74}$, a residual or ambiguous clipping costs below $2^{-164}$ in location before snapping. A comparison outside tolerance has the right sign. Newton is only a guess, with positive derivative on this window. Even ignoring the first 13 iterations leaves 147 bisections, more than sufficient to reduce width 10 to $2^{-129}$ on the $2^{-180}$ grid. Flooring to $2^{-128}$ and snapping the endpoint region costs less than $2^{-124}$ overall. This proves location accuracy. Order for the forest also uses the supplied separation of adjacent interior knots. I make no exact monotonicity claim for two arbitrary, nearly identical rational inputs.
* A width at most 20 falls below $2\delta$ in at most 45 halvings. Knots are multiples of $2^{52}$ in integer coordinate units. Thus all midpoint tests succeed, and `max(z0*z0,z1*z1)` is the exact supremum energy charge in units $E^{-1}$. A negative residual is possible, with no attempted logarithm of it.
* At every live node, the true mixture is symmetric and nonincreasing away from zero. It has support radius at most $\sqrt{2x}$, so mass between the outer cuts is at least $\min(1,10/\sqrt{2x})>2^{-10}$. Thus the independently floored outer cuts cannot cross. An internal cut is clamped between its two ancestor boundaries. Since the true cut lies between the true ancestors, this preserves the common $2^{-128}+2^{-140}$ error bound by induction. The tree of index midpoints, then dyadic subdivisions, depends only on the prefix and earlier comparisons along that branch. It defines a single ordered partition for all addresses.
* The [range implementation](../tree/tape.py) retains $[l,h)$ by subtracting $l$ and replacing the size by $h-l$. The test `pos <= address` sends an exact tie to the **right** and skips empty address ranges. Refilling shifts both address and size by the same number of places, preserving contiguous cylinders, with missing low bits set to zero. A completed prefix fixes the size and refill count, independently of the unknown digits. Under an unlimited tape the remaining integer address is uniform conditional on that prefix. With a cap, the decoder follows exactly the corresponding $j/2^L$ path. It makes no uniformity assumption about a finite-tape address conditional on survival.
* At $d=1$ the code returns a selected label even if its worst endpoint lies outside the ball. A straddling cell can have positive probability. Its residual is negative, so it was already excluded from the reserve guarantee. At residual exactly zero the completed leaf is eligible because $F_0(0)=V_0(0)=1$. No terminal call to `begin` is made. For shorter requests complete the proof law with dummy coordinates. If a failure occurs **after** the requested length, the projection must preserve the already requested prefix. A failure at or before that length maps to the all-zero output. This projection agrees with `draw`. Applying a full-batch zero-on-failure rule first and only then projecting could change this marginal.

The coarse law has $48\cdot2^{40}$ bins. After subdivisions and the two tails there are at most $2^{46}+20/\delta+2<2^{47}$ parts. Summing the two endpoint errors of each part over $D$ transitions costs at most $2D\,2^{47}(2^{-128}+2^{-140})<2^{-52}$ in TV for the unlimited-tape law. This bound is uniform in the refined prefix, including active prefixes whose probability is tiny. Treat early failures at different addresses as distinct leaves until projection. On the finite tape the number of addresses for a surviving leaf with real range $[u,v)$ is exactly $\lceil 2^L v\rceil-\lceil 2^L u\rceil$, so its loss relative to the unlimited-tape probability is strictly less than $2^{-L}$. This is precisely where the separate reserve premise enters.

**Edits I recommend in the original proof.** State the terminal and suffix conventions just given. Say “through degree 1,024” in the [small-series argument](../radial/numerics.md#4-small-remaining-energy), since the displayed remainder starts at 1,025 and the loop includes $u_0$ through $u_{1024}$. Spell out that the bound on $p/r$ applies to the old state and the new density needs only $r'\ge128$. These are clarifications. I found no required code repair.

## 4. Reproduction, checks and falsifiers

From this directory, the full deterministic audit is

```bash
python -B check.py > checks.txt
```

It takes about six seconds here, using Python integer arithmetic and the neighboring source files. Imports disable bytecode output. [checks.txt](checks.txt) records both implementations. There is no simulation, tuning or dependency on a special-function library. The checker uses outward dyadic bounds at 960 fractional bits. It encloses $\pi$ by $6\arcsin(1/2)$ and uses factorials for small gamma arguments. At the two large shapes the gamma CDF uses a **forward lower** series with a geometric tail enclosure, independent of the decoder's descending upper series. Its log gamma enclosure uses explicit rational Bernoulli values and an analytic remainder.

For independent interior cuts put $s=z^2/2$. Repeated differentiation of $e^{-s}P_a(r-s)$ at zero gives $(-1)^jP_{a-j}(r)$. Extend the symbols by $B_{b-1}=bB_b/r$ and $P_{b-1}=P_b+B_{b-1}$, with $B_b=e^{-r}r^b/\Gamma(b+1)$ initially. These rules also define all needed negative indices by the analytic derivative identity, with $B_{-1}=0$ at the first pole. The uniform numerator is $e^{-s}B_a(r-s)$ and gives derivatives $(-1)^j B_{a-j}$. The check sums both sequences through degree 800, using exact rational factors $(-s)^j/[j!(2j+1)]$ and outward-rounded shape values. The respective scales after integration are $z/(\sqrt{2\pi}P_p)$ and $z/(\sqrt{2\pi}B_p)$.

On the test disk $|v|\le2$ replacing $s$ by $sv$, the raw Gaussian series is bounded by $(1+2s/r)^a e^{2s}$ by rescaling the gamma integral to $[0,1]$. The normalized volume series is bounded by $(1+2s/r)^a\sqrt{(a+1)/r}$ by Jensen. Both are below $2^{436}$ at the tested large radii and at small radii with $s/r\le1/4$, $r\ge2^{-161}$. For the additional unit-disk cut $z=3/4$ use $|v|=3/2$, maxima below 8. This gives the checker's $2^{-364}$ raw absolute allowance, with the volume series normalized first. The signed cut fixtures require error below $2^{-160}$.

The checks include a reachable empty-forest prefix, independent synthetic states on the two sides of the guard, extreme log odds, both beta starts, the near-tangent disk, exact half-address ties and $r'=0$ versus $r'<0$. The synthetic histories isolate arithmetic and need not be reachable posterior paths. The adverse sign control proves that the first maximum charge removes more than $2^{-26}$ from the second starting probability. Adding that loss instead fails the next paired-state assertion. A single reachable cut outside the $2^{-140}$ allowance, a noncontiguous surviving leaf, or a call for extra bits after exhaustion would refute a necessary implementation claim. The check is finite evidence for the code and the arithmetic constants. The induction above carries the claim over all histories.

## 5. Assessment

**Correctness.** The radial arithmetic passes subject to the stated external lemmas. The smaller variant meets the same numerical tolerances. I have not executed $2^{26}$ physical splits or checked the entire forest compiler.

**Priority.** The sequential interval technique is established in [Han and Hoshi (1997)](https://doi.org/10.1109/18.556116). [Saad et al. (2020)](https://arxiv.org/abs/2001.04555) optimize approximation under probability-precision constraints for a supplied discrete distribution. [Draper and Saad (2026)](https://arxiv.org/abs/2505.18879) give strong online recycling results for rational distributions with amortized entropy guarantees. The distinctive question here is whether one can achieve the exact finite worst-case bit cap by evaluating only scalar posterior conditionals and radial functions. None of these comparisons establishes priority. The arithmetic reduction alone is a supporting result.

**Usefulness.** The method avoids a joint output table. It still pays for the tree compilation, two long starting series, up to 46 physical index comparisons, up to 45 further subdivisions and hundreds of wide-integer operations per radial cut. Conditional query evaluation and inversion can dominate. The parameter reduction leaves those costs in place.

**Publication fit.** Pursue for a specialist venue as part of the full construction. The strongest next proof would replace the fixed parameter tuple by an explicit complexity theorem in dimension, grid width and tolerance, showing where a scalar decoder can attain the certified integer optimum. That would clarify which parts of the cap result survive changes in the reporting problem.
