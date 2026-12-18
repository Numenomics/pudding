# Continuous posterior summaries from the same tables

[Antiderivative implementation](continuous.py) · [Proof of the approximation bound](../marginal-review/README.md#3-checking-the-two-passes-and-sharpening-their-arithmetic) · [Original table calculation](marginals.md) · [Tests](check.py)

The two passes already store values of a positive polynomial density on each panel. Use that density on the entire panel. This avoids computing the mass of a reporting cell by evaluation at its midpoint. The distinction matters at a high-degree hub. In the [review's example](../marginal-review/README.md#5-a-matching-adverse-star) midpoint sampling places a floor on the attainable accuracy. Every panel degree here is 64.

~~~python
from fractions import Fraction
from marginals import Marginals
from continuous import Continuous

table = Marginals(2, [(0, 1, 1, 1, -1, 0)])
x = Continuous(table.laws[0])
probability = x.cdf(Fraction(3, 10))
median_bounds = x.quantile_bounds(Fraction(1, 2))
mean, variance = x.mean, x.variance
~~~

For every site $i$ the stored normalized density $\widehat f_i$ has $\mathrm{TV}(\widehat f_i,f_i)<\eta=2^{-87}$ by the [continuous bound](../marginal-review/README.md#3-checking-the-two-passes-and-sharpening-their-arithmetic). Here $f_i$ is the **unrounded** one-coordinate posterior density. This applies to every interval, including those chosen after seeing the results, with no Monte Carlo. The approximate law has a density. A finite grid output is a different object.

**How the program computes the integral.** If the polynomial in scaled knot position is $\sum a_j v^j$, integrate $v^k$ times it for $k=0,1,2$ by replacing monomial $a_jv^j$ with $a_jv^{j+k+1}/(j+k+1)$. The shared factor $67!$ clears these denominators in addition to the cardinal basis's $64!$. Full panel integrals are cached by applying this linear operation once to each basis vector. The uniform Jacobian cancels on normalization. Within a panel $X-c=(v+\mathrm{offset})/(64J)$, where $c$ is the integer center and $J$ the number of panels per unit. The code applies the binomial theorem to that translation before summing moments. Probabilities, means, variances and thresholds use integer or rational arithmetic.

**Unbounded moments.** The TV statement alone would be insufficient. The true distribution outside $[c-24,c+24]$ satisfies
$$
      \Pr(|X-c|>24+t)\le 2\exp(-(14+t)^2/2),\qquad t\ge0,
$$
by (1)–(2) in the [tree analysis](README.md#2-why-a-fixed-window-covers-each-coordinate) with no boundary edge and the center error below $.51$. Clamp $X-c$ to $[-24,24]$. The mean truncation cost is at most $2e^{-98}/14$. For the second moment the cost is at most $4e^{-98}(24/14+1/14^2)$ by tail integration. The remaining errors for the centered first and second moments are at most $48\eta$ and $576\eta$. The true centered mean has magnitude below 10, the other at most 24. Subtracting squares to form the variance now gives
$$
    |\widehat E X-E X|<2^{-81},\qquad
    |\widehat{\mathrm{Var}}X-\mathrm{Var}X|<2^{-75}.
$$
These are absolute errors in the stated natural scale. The moment derivation above is a direct consequence of the marginal review and subgaussian bound, separate from the check of the program.

**Quantiles.** For a rational $p$ strictly between zero and one, locate the panel of each of the two levels $p\pm\eta$ by binary search over the prefix integrals. Bisect inside that panel, keeping the low endpoint for $p-\eta$ and the high endpoint for $p+\eta$. The true CDF is continuous and strictly increasing. At the returned low endpoint its value is at most $p$, and at the high endpoint it is at least $p$. At an exact panel boundary the following panel starts at the desired level and is also correct. The user-chosen depth controls the extra interval width from bisection. The unknown true density at the requested quantile affects the width already required by the TV bound. If a level reaches zero or one the corresponding endpoint is `None` and denotes an unbounded side. This preserves the guarantee even in an arbitrarily far tail.

No additional messages or probability evaluations are needed to change the reporting precision. The data structure is for individual marginal laws. Simultaneous questions about two or more effects require their joint dependence. A separate [pair-query construction](../marginal-review/README.md#6-a-separate-theorem-for-continuous-pair-queries) is a proof specification.
