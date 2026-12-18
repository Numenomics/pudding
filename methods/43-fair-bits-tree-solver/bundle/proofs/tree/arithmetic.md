# Numerical proof for the forest reference

[Main theorem](README.md) · [Local arithmetic](arith.py) · [Elimination](tree.py) · [Finite tape](tape.py) · [Checks](check.py)

The reference uses Python integers. The one packed convolution uses a decimal library for an exact product of **integers**, with traps for rounding. This proof assumes correct integer, comparison, allocation and data-structure operations and a fair source of the requested bits. A memory or system failure is outside the arithmetic model. Every statement below concerns the domain in the main theorem. All error estimates are absolute unless specified as relative.

## 1. Scalar functions

Write $S=2^{512}$ and $\xi=1/S$. Represent a dyadic number by its signed integer numerator with denominator $S$. The prior halves of squares are exact. All needed coordinates have denominators dividing $2^{41}$, including signs, centers and the reported parent midpoints.

* For $x\ge400$ replace $e^{-x}$ by zero. Otherwise evaluate $e^{-x/1024}$ by 90 nested steps $a\gets 1-\lfloor av/j\rfloor_\xi$, starting at one with $j=90,\ldots,1$ and $v=\lfloor x/1024\rfloor_\xi$. Both recurrences, with and without floors, remain in $[0,1]$. At most $2\xi$ fresh error occurs per step and errors contract by $1/2$. Ten floored squarings cost in total at most
$$
          1024(2^{-91}/91!+4\xi)+1023\xi <2^{-498}.
$$
The truncation at 400 also meets this bound. This proves the error of `exp_neg`.
* For $1\le a/b\le2$ use $v=(a-b)/(a+b)$ and twice the odd series for $\operatorname{atanh}(v)$. Truncate after 170 terms, flooring $v,v^2$, powers and quotients. The squared argument is within $2\xi$ of the true square and each odd power within $5\xi$ by induction using contraction $1/9$. Zero powers stay zero and the early exit agrees exactly with continuing the floored recurrence. Error is at most $2040\xi+2(1/3)^{341}/(341(1-1/9))<2^{-500}$. This covers `LOG2`. For `logint` reduce the integer by its leading power of two. In the forward calculation the inputs are positive integers below $2^{1200}$. Even a leading exponent of $2^{40}$ contributes at most $2^{-460}$.
* `acts` evaluates $p(x)$ by dividing $e^{-|x|}$ by $1+e^{-|x|}$, flooring and complementing as required. Error is below $2^{-496}$ by the unit Lipschitz bound. The score for centering errs by less than $2^{-476}$. Also $\log p(x)=\min(x,0)-\log(1+e^{-|x|})$ is within $2^{-496}$ in `logp`. The constant $\log\sqrt{2\pi}$ in (7) is enclosed by a rational logarithm calculation in the checker. The code truncates a fixed 75-place decimal and then floors to the arithmetic grid.
* In `edge_values` put $p_0=p(u),q_0=1-p_0$. At arguments $u\pm t$ with $t\ge0$, the ratios to $p_0$ are respectively
$$
                \frac1{p_0+q_0e^{-t}},\qquad
                \frac{e^{-t}}{p_0e^{-t}+q_0}.
$$
Here $0\le t\le48$. The forward CDF uses a fresh center logit at the given parent value, so in that evaluation $t\le24$. Generate successive $e^{-t}$ by multiplying by the fixed one-step value and flooring. Fewer than $2^{31}$ steps cost below $2^{-466}$. Both denominators and nonconstant numerators are at least $e^{-48}>2^{-70}$. Using the exact complements returned by `acts`, the normalized numerator and denominator have relative errors below $2^{-393}$. The final floored ratio has relative error below $2^{-390}$. There is no division by a vanishing tail probability.

## 2. Interpolation independent of the number of descendants

Consider equispaced interpolation on a panel of length $\delta$, at $q+1$ nodes including endpoints, with $q=64$. In coordinates $0\le v\le q$ the cardinal polynomials are
$$
          L_j(v)=\frac{(-1)^{q-j}}{j!(q-j)!}\prod_{l\ne j}(v-l).
$$
For each $r=1,\ldots,q$, at least $r+1$ of all nodes lie within distance $r$ of $v$. Removing one knot gives a product of the remaining distances no larger than $q!$. Thus $\sum |L_j(v)|\le2^q$, and the product of all $q+1$ distances in original units is at most $\delta^{q+1}q!/q^q$. By the real interpolation remainder and Cauchy's derivative estimate, if the function on the complex circle of radius $a$ about every real panel point is bounded in modulus by $M$, then
$$
     \left|f(x)-\sum L_j(v) f(x_j)\right|
               \le M\,(q!/q^q)(\delta/a)^{q+1}.                      \tag{8}
$$
For derivatives of positive order one may subtract the function's value at the real circle center before applying Cauchy. No norm estimate on an entire recursive interpolation is needed.

For a real $t$ and complex $z$ with $|z|\le2$, the ratio $p(t+z)/p(t)$ has magnitude between $e^{-2}$ and $e^2/\cos(1)<16$. Its argument lies between 0 and $\Im z$, interpreted in either order. The real shift costs $e^{\pm2}$ by the unit log slope. The reciprocal denominator at the imaginary shift gives the magnitude and sector bounds. Each message averages ratios of that form with **one common sign** of the imaginary displacement for that edge. Projection onto the sector bisector therefore gives
$$
      1/16 < |M_i(y+z)/M_i(y)| <16.
$$
This uses positive real weights regardless of the graph below the edge. A single analytic log exists in the disk, with difference from the center below $\log16+2<5$. For $\delta=1/2,a=2$, (8) gives error below $2^{-211}$ per incoming log. At the real knots averaging the positive computed edge ratios with integer weights, then subtracting two integer logs, costs below $2^{-387}$ per log. Interpolating the sum and flooring once therefore incur error at most
$$
          2^{20}(2^{-211}+2^{64}2^{-387})+\xi < 2^{-180}.            \tag{9}
$$
This refers to $\log G_i$ defined with the actual positive weights of each child. The incoming log table itself has 6,145 entries including both endpoints. `refine` subsamples if the requested spacing is coarser. Otherwise it multiplies the cardinal interpolant by $64!$ and the rescaling denominator to power 64 to evaluate it exactly before the final floor.

**Convolution.** A coarse variable is on $48m+1$ nodes with $m\le2^{16}$. When $m>128$, ordinary integer dot products with a strided edge table give all the message values. For smaller $m$, insert $128/m-1$ zeros between consecutive weights, so the resulting array $w$ has length $K+1$ with $K=6144$. Let $v$ be the edge values of length $2K+1$. The required inner products are $\sum_i w_i v_{i+j}$, $0\le j\le K$. Write the weights as high-to-low digits and the edge values in reverse order. Then the digit at high-to-low position $2K-j$ of the product is the indicated sum. The two separate reversals for the two design signs simply reflect the corresponding centered interval. Digits are base $10^{360}$. Each coefficient is at most $(K+1)2^{513}2^{583}<10^{360}$ so there are no carries. `_convolve` keeps the entire product, including leading zero padding, with precision and exponent range larger than its full length. No floating approximation to these masses is used.

## 3. Converting the conditional to a fine-grid law

On a panel of width $\delta=1/J_i$, let $x_*$ be a real evaluation point. Put $B(x)=G_i(x)$ at a component root or $G_i(x)p(u+s_i(x-c_i))/p(u)$ at fixed parent. In the latter expression $u$ includes that parent value. The latter normalization is constant in $x$. For $z$ on a circle of radius $2\delta$ about any point of the panel,
$$
       |B(z)|\le B(x_*)\exp(3\delta(2d_i+25)+4d_i\delta^2)
                 \le 2^{42} B(x_*).
$$
Indeed $|x|\le d_i+24$ on the window and $\delta\le1/4$. The real log slope of each child average is at most one. For the complex comparison the Gaussian modulus costs at most $\exp(3\delta(d_i+24)+2\delta^2)$ including the prior's imaginary part. Each of at most $d_i$ likelihoods or messages costs at most $e^{3\delta}\sec(\delta)\le e^{3\delta+4\delta^2}$. The extra $3\delta$ in the stated bound more than covers the imaginary prior cost. Apply $(d_i+16)\delta\le4$. On the real panel the ratio between any two values is below $2^{12}$.

Let $E(x)$ denote the single incident edge factor at the fixed parent or 1. The function actually interpolated at the fine stage approximates
$$
                  B_+(x)=e^{-A}B(x)+2^{-320} E(x),
$$
where $A$ is the largest computed log of $G_i$ among the fine-stage knots. Both positive terms satisfy the same circle and real-panel estimates. Formula (8) at radius $2\delta$ gives relative error below $2^{-110}$. In the inputs to this interpolation, (9) gives relative error below $2^{-179}$ in the exponential term before its evaluation. The absolute error of `exp_neg` is below $2^{-498}$, which costs at most $2^{-178}$ relative to the added floor. Including the edge calculation gives relative error below $2^{-176}$ at each knot. Its propagation costs at most $2^{64}2^{12}2^{-176}$. Together these imply relative error below $2^{-88}$ to $B_+$ at all real arguments, hence positivity of the interpolant, including in its remote tails.

At the knot attaining $A$ there is a reported midpoint at distance at most $h$. The variation in $\log G_i$ over that distance is bounded by $(2d_i+25)h$. Thus the total fine mass of $e^{-A}G_i$ in unscaled grid units is at least $1/2$. Adding the floor changes the mass by at most $2^{46}2^{-320}$. Even multiplying by $E$ and charging a factor of $2^{139}$ gives a relative charge below $2^{-130}$. In fact $E$ uses $t\le24$ here, so its maximum-to-minimum ratio is at most $e^{48}<2^{70}$, giving a charge below $2^{-200}$. At the coarser upward stage the stated $2^{-150}$ log bound follows from $2\cdot2^{23}\cdot2^{-319}2^{139}$ and (9).

**Exact sums inside a panel.** A panel contains $N=2^{40}/J_i$ cells. In the interpolation coordinate the midpoints are $(2l+1)/A_0$, $0\le l<N$, $A_0=2N/64$ a positive integer. For $S_j(k)=\sum_{l<k}(2l+1)^j$, telescoping even powers about each odd integer gives
$$
        (j+1) S_j(k)=2^j k^{j+1}
                   -\sum_{i=j-2,j-4,\ldots\ge0}\binom{j+1}{i}S_i(k).
$$
This gives both the integer recurrence and the polynomials in $k$ used by `cumulative`. The denominator of every coefficient divides $(j+1)!$ by induction. All full and partial panel totals have a common positive multiplier $64! A_0^{64}$ against the actual polynomial sum in nodal units. The extra $65!$ in the prefix polynomial is divided out exactly. In `_Law.draw` the comparison $r\,\mathrm{mass}\le (a+1)\,\mathrm{total}-1$ is exactly $\lfloor r F\rfloor\le a$. The two binary searches together find the last such boundary and `keep` retains the next nonempty part. The same computation gives one deterministic CDF without rounding any of the internal transition probabilities to floating point.

## 4. Costs

Ordering, sorting and four coordinate optimizations use $O((n+|E|)\log(2+n/h))$ edge and heap operations. The cost of the $1/128$ log grid is independent of degree. The coarse counts $m_i$ and reporting-panel counts $J_i$ are bounded by absolute multiples of $1+d_i$, so their sums are $O(n)$ on a forest. Each child has at most one parent in the upward construction. Even using naive dot products per edge therefore gives $O(n)$ arrays and operations after setup at these fixed precisions, apart from the bit searches and the constants for interpolation. The top-down calculation costs $O(Bn)$ such operations including its searches for $b=40$. It stores the complete output. It does not enumerate the $2^{40}$ cells in a unit interval.

For the literal constants a generic low-degree vertex can already need 24,577 large integers for its downward table. The highest-degree node can exceed a billion. Memory for the largest input in this Python implementation can be prohibitive. The complete finite certificate is a proof about the specified computation given sufficient resources. The checker uses small symbolic or arithmetic cases, including exact evidence and symmetry, and never generates a maximum-size batch. Cost bounds on **random** bits exclude deterministic memory and deterministic integer work. No inference speedup follows just from entropy.
