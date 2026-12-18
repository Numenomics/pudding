# Fixed-length simulation by sequential integer allocation

**Review verdict.** The [submitted reserve proof, §§1–5](../radial/README.md) and [its constants](../radial/constants.py) pass under the stated scalar probability premises. The algorithm can attain **2,821,772,544 fair bits** on the full logistic forest task with a polynomial number of scalar queries. My independent upper certificate for its unconditional joint TV is below $9.998725\,10^{-7}$. At one fewer bit the Gaussian requires more than $1.00040653\,10^{-6}$. The largest caveat is the cost of the scalar computations. I did not review their separate implementation.

**Additional result.** Sections 4–7 give a second sequential algorithm. It assigns integer seed counts at every prefix using the conditional CDF there and a one-dimensional reference distribution. It needs no uniform-ball slice queries. It achieves the [unrestricted cap-review threshold](../cap-review/README.md#4-coarser-grids) to $O_{\epsilon,\eta}(h^2+\log D/\sqrt D)$ **nats** for every $h=2^{-b}=O(D^{-\eta})$, $\eta>0$. This includes $h\asymp D^{-1/4}$, where an energy bound losing $O(Dh)$ would swamp the constant-order correction. The deterministic work outside a specified CDF oracle is polynomial in $D,b$ and the bit length of the location bound, at the budgets of interest. Section 8 gives a different regime with vanishing TV tolerance. These are mathematical constructions. The [checker](check.py) certifies the finite margins and small exact fixtures, and [checks.txt](checks.txt) records its output.

The key step is [the price bound (7)](#5-the-price-of-rounding-an-internal-count). A real-valued budget can be split by equating marginal gains. Rounding those allocations independently could overspend the fixed number of seeds. Instead, optimize the **integer** split at each node and bound the change to its marginal-gain calculation by a small shift of the Gaussian clipping threshold. At large remaining dimension an even cheaper additive bound suffices.

## 1. Task and assumptions

Take $f(x)\propto \exp(-\|x\|^2/2-V(x))$ on $\mathbb R^D$, $V$ convex and finite. Sample the whole ordered label vector $(\lfloor X_i/h\rfloor)_i$ to TV at most $\epsilon$, with one target-dependent map of a uniform seed on $N=2^L$ points. TV is the sum of positive deficits. There is no conditioning on success. A seed may be padded to exactly $L$ bits. The minimax claim concerns all these densities, or a subclass containing the standard Gaussian with the requisite queries. Approximate rows need not be exactly independent.

The finite case has $D=2^{26}$, $b=40$, $\epsilon=10^{-6}$. The [forest study](../tree/README.md) allows up to 64 requested independent draws, each with at most $2^{20}$ standard normal effects. Each forest edge has a Bernoulli logit equal to a known offset plus its two signed effects, with the offset a multiple of $h$ of magnitude at most $2^{20}$. The softplus terms are convex. The empty forest gives the lower witness. A smaller requested prefix may be extended by fictitious Gaussian coordinates and then projected. The decoder only evaluates the prefix needed.

I use the [tree window, message and joint midpoint estimates](../tree/README.md#2-why-a-fixed-window-covers-each-coordinate) and [scalar interpolation bounds](../tree/arithmetic.md#3-converting-the-conditional-to-a-fine-grid-law) as inputs, checking their application to the new argument. In the submitted decoder I assume deterministic access to the scalar probabilities and stopping decisions at their stated guarantees, including error below $2^{-140}$ for the mixture CDF **after** accounting for accumulated prefix error. Approximation of a separate factor to that same absolute accuracy need not imply this premise. Section 7 specifies the oracle for the additional construction.

### Scalar comparison

Conditioning on earlier reported intervals restricts the integrated coordinates to a convex set. Factoring out the next Gaussian leaves a log-concave function by [Prékopa (1973), Theorem 6](https://rutcor.rutgers.edu/~prekopa/SCIENT2.pdf#page=8). This also holds with some variables fixed. For the resulting density $g$, let $x$ be its $\Phi(z)$ quantile. A supporting line gives
$$
 g(x+u)\le g(x)e^{su-u^2/2}.
$$
If $s\ge-z$ integrate on $u\le0$, otherwise on $u\ge0$, comparing the exponential to $\phi(z+u)/\phi(z)$. In both cases $g(x)\ge\phi(z)$. The monotone transport from a standard normal has derivative at most one. This is the scalar case of [Caffarelli's contraction theorem](https://www.ceremade.dauphine.fr/~carlier/Caffarelli-Contraction). Each exact reporting cell pulls back to a normal interval of length at least $h$. Successive independent normals realize the conditional partitions, even with arbitrary dependence on earlier labels.

## 2. Audit of the proposed decoder

### From the actual tables to widths

At one vertex of degree $d_i$ in the parent-first order, let $g$ be the exact continuous subtree marginal with its exterior parent fixed to the previously reported midpoint, or the root marginal. Only the one boundary edge is needed. Its log derivative has magnitude at most $2d_i+24$ on the window $[c_i-24,c_i+24]$, since $|c_i|\le d_i$ and each edge score has magnitude at most one. The second derivative of the marginal log density is the conditional mean of the direct log second derivative plus a variance of the score. The lower curvature follows from §1, the upper from dropping that nonnegative variance. Thus $1\le-(\log g)''\le1+d_i/4$. The scalar mass beyond the window is at most $2e^{-169/2}<2^{-120}$ by the inherited uniform mean margin and sub-Gaussian estimate.

Write $p^0_j$ for exact bin integrals of $g$. Taylor's formula at each midpoint bounds the error relative to $hg(\text{midpoint})$ by
$$
 c=\frac{h^2}{24}\left[(2d_i+24)^2+1+d_i/4\right]e^{(2d_i+24)h}
 <1.516\,10^{-13}.
$$
Here $|g''|\le g[(2d_i+24)^2+1+d_i/4]$ and the exponential compares any two values on the cell. Even $d_i=2^{20}$ passes. Sum the positive scalar weights **before** integer range rounding. Up to one common scale, the non-floor part comes from midpoint values with log perturbation below $2^{-97}$ and interpolation relative error below $2^{-88}$. The latter applies to the positive sum including the floor, so the same pointwise multiplier may be distributed over the two positive terms. The unperturbed floor ratio is below $2^{-200}$, using the fixed-parent edge ratio $e^{48}$ across the window. Thus the calculated probabilities satisfy
$$
 (1-\alpha)p^0_j\le q_j\le (1+\alpha)p^0_j+e_j,\qquad
 \alpha=2^{-40},\quad e_j\ge0,\quad \sum e_j<2^{-198}.
$$
Indeed the normalizing ratios for the non-floor part are bounded by $(1-c)(1-2^{-86})/(1+c)$ and $(1+c)(1+2^{-86})/[(1-c)(1-2^{-120})]$. The $2^{-86}$ allowances include dividing by the total with the floor present. No relative upper bound for the floor in each remote cell is required.

For either cumulative tail write $T$ for the true value and $T'$ for its calculated value. If $T'>2^{-79}$, then $|T'-T|\le\alpha T+2^{-120}+2^{-198}$ gives
$$
 \frac{1-\alpha}{1+\rho}\le T'/T\le\frac{1+\alpha}{1-\rho},\qquad
 \rho=2^{79}(2^{-120}+2^{-198}).
$$
Both ratios are within $2^{-37}$ of one. This verifies both directions directly. At $u=10.01$, $\phi(u)u/(1+u^2)>2^{-79}$ is a lower bound for $\Phi(-u)$ by integration by parts. Hence both tails qualify at either central endpoint. The two comparisons persist under common linear interpolation of the respective cumulative probabilities between endpoints.

Set $I(t)=\phi(\Phi^{-1}(t))$. Its concavity follows from $I''=-1/I$. Since both endpoint limits vanish,
$I(t')/I(t)\le\max(t'/t,(1-t')/(1-t))$. Parametrizing each quantile integral by the same fraction of its bin probability gives the lower width
$$
 \frac{1-2^{-40}}{1+2^{-37}}h-2\cdot2^{-124}
 >\delta=h(1-2^{-32}).
$$
This avoids subtracting two cumulative errors of the order of the bin mass. The remaining margin exceeds $2.04\,10^{-22}$. A clipped bin intersecting $[-9.5,9.5]$ of width at most $0.1$ has two such central endpoints even allowing knot errors. A larger bin is already safe. Exact duplicate knots may be omitted. One deterministic bisection tree common to all probabilities preserves order. Snapping only within the stated total errors near $\pm10$ cannot affect the inner window. Halving widths at least $2\delta$ preserves the lower bound.

The pointwise estimate serves the width argument only. For joint TV the comparator is the joint fine midpoint model. For a conditional scalar density with other real or midpoint values fixed, integration by parts gives $\int|g''|\le2(1+d_i/4)$. Cellwise midpoint integration costs at most $h^2\int|g''|/8$ in summed absolute error. Telescoping the product integrals gives at most $\exp((D+B|E|/2)h^2/4)-1$ before truncation for $B$ draws with edge set $E$. The [tree analysis, §§3–5](../tree/README.md#3-two-lattices-and-arbitrary-conditional-probabilities) bounds the normalized joint discrepancy by $2^{-54}$ and the further table error by $D2^{-86}$. Together these fit $2^{-50}$. Multiplying the much larger pointwise estimate by $D$ would fail. In particular $g$ here need not be the true marginal conditioned on earlier reported bins.

### Prefixes, stopping and terminal counts

Write $F_d(r)$ and $V_d(r)$ for the standard normal mass and volume of $\|z\|^2\le 2r$ in $d$ dimensions. Both are zero for $r<0$ and both are one for $d=0,r\ge0$. Use $x=33581974+1/8$. On a refined prefix let $p$ be its independent-normal probability, $s$ the sum of the suprema of $z^2/2$ over its successive intervals, $r=x-s$, and $d$ the remaining dimension. At an eligible prefix the required absolute mass is
$$
 W=pF_d(r)+V_d(r)/(N\delta^d).
$$
The integral over a child interval $J$ of
$$
 p\phi(z)F_{d-1}(r-z^2/2)+V_{d-1}(r-z^2/2)/(N\delta^d)
$$
is at least that child's $W$ by monotonicity and $|J|\ge\delta$. Its integral over all $z$ is the parent's $W$. Therefore normalized transitions started with unit mass dominate $W$ on every retained path when $W_{\rm root}\le1$. A completed retained path has positive internal residuals since every remaining positive-width interval contributes positive supremal energy. Equality $r=0$ at the terminal vertex is harmless. The terminal lower bound is $p+1/N$.

On paths inside the inner window the energy overestimate is at most $20Dh<1/512$. The excluded normal probability for radius or window is bounded by
$$
 Q_k(x-1/512)+2D\phi(9.5)/9.5,\qquad k=D/2,
$$
where $Q_s$ denotes survival of a unit-rate gamma of shape $s$. For the stop with $d\ge512$ and $r<d/4$, any otherwise retained completion has remaining normal energy at most $d/4$. The exponential Markov bound summed over these $d$ is
$\sum_{d\ge512}\exp[(1/4-\log(2)/2)d]<10^{-19}$.
For $F_d(r)<2^{-79}$, condition on the **original** prefix. The remaining normals are still independent and the probability of an otherwise retained completion is at most $F_d(r)$. Sum over disjoint prefixes of each length, then over lengths, to get $D2^{-79}$. Neither stop needs to be rare under the changed transitions.

A finite comparison need not resolve an exact tie. Given an approximation to $F_d(r)$ within $2^{-140}$, one can stop when the estimate is below $2^{-79}+2^{-140}$. Every continuation has $F_d(r)\ge2^{-79}$ and every such stop has $F_d(r)\le2^{-79}+2^{-139}$. The checker includes the extra $D2^{-139}$. More generally a certified interval can stop on an unresolved comparison, charging its width in the same way. Use the same deterministic stopping rule in both versions of the changed law. The other residual test is dyadic.

For clipping, couple the original table labels and the rounded partition with the same normals until their first disagreement. On the inner event there is no clipping-tail cost. A changed knot costs at most $2^{-124}$ by the density bound, hence at most $D2^{46}2^{-124}=2^{-52}$ overall. This single coupling matters. Adding a TV charge for tails after already paying for the inner event would count some paths twice.

At each split a range $R\ge2^{128}$ is divided at the floored approximate CDF times $R$. Clamping inside already computed ancestor cuts preserves the normalized error bound $2^{-128}+2^{-140}$ by monotonicity of the exact cuts. This induction allows nonmonotone estimates. Fix the search order, compute identical knots identically, and let every comparison depend on the prefix and cut alone before testing the address. There are fewer than $2^{47}$ parts including tails, since the total refined length is at most 20. The unlimited-tape law $\widetilde R$ differs from the exact changed law $R_*$ by less than $2D2^{47}(2^{-128}+2^{-140})<2^{-52}$. One may keep distinct stopped prefixes as tagged failures.

A prefix with $u$ bits read corresponds to consecutive $u$-bit words. Refilling replaces each by consecutive children, then restricting to a subrange keeps them consecutive. This proves the interval property by induction even though different prefixes have different $u$. A half-open interval $[a,b)$ gets **exactly**
$\lceil Nb\rceil-\lceil Na\rceil$ seeds when using $L$ bits then zeros. Thus each retained refined leaf satisfies
$$
 (p-R_N)_+\le(R_*-\widetilde R)_+.
$$
Sum the deficits. Unretained mass is paid under the original normals, with the coupling above, then project successes and failures to reported outputs. A single reserve for a fragmented coarse label would fail. At $N=4$ the two intervals $[1/16,1/4)$ and $[5/16,1/2)$ together have expected count $3/2$ and actual count zero.

The result uses two outer cuts, binary search over at most $48\cdot2^{40}$ physical cells and at most $\lceil\log_2(20/\delta)\rceil$ bisections within the selected bin, with a constant number of scalar probability operations per cut plus prefix updates. This is $O(D(1+b))$ such operations for the displayed window sizes. An unlimited tape, a complete output table and an independent uniform within the selected interval are all unnecessary. The finite forest preparation and each queried CDF use the separate polynomial-size tree calculation at these precisions. A general density with arbitrary translation requires a location bound or a quantile oracle for a comparable search guarantee.

## 3. Independent finite certificate

Run the following command here to reproduce [checks.txt](checks.txt) in full.

```bash
python3 -B check.py | diff -u checks.txt -
```

[check.py](check.py) has no lab imports. It uses integer intervals with unit $2^{-192}$ and exact rational tests. Assertions are mandatory. The following are outer bounds rounded away from the feasible region where appropriate.

| Quantity | Certified statement |
|---|---:|
| $Q_k(x)$ available at the root | $>9.99870649\,10^{-7}$ |
| Actual volume reserve | $<9.5776330\,10^{-7}$ |
| Submitted Bernoulli upper bound on the reserve | $<9.5788145\,10^{-7}$ |
| Energy and inner-window exclusions | $<9.99872463\,10^{-7}$ |
| All submitted TV charges | $<9.998725\,10^{-7}$ |
| Gaussian lower test at $L-1$ | $>1.00040653\,10^{-6}$ |

Set $C_d=d\log(\sqrt{2\pi}/h)$ and $f_s$ equal to the gamma density. The volume charge is $e^{x+C_D-L\log2}f_{k+1}(x)(h/\delta)^D$. The submitted calculation bounds the last factor by $1/(1-D2^{-32})$. I also enclose it directly by repeated squaring. For the survival calculation I evaluate $Q_{k+1}(y)/f_{k+1}(y)$ by backward Horner iteration. At depth $j=49152$ the normalized suffix is between 1 and $y/(y-k+j)$ by the decreasing Poisson ratios. Replace it successively by $1+(k-j')\,\text{suffix}/y$ for $j'=j-1,\ldots,0$. Subtract one from the final factor for $Q_k/f_{k+1}$. The density uses
$$
 \log f_{k+1}(y)=k\log(y/k)-(y-k)-\tfrac12\log(2\pi k)-R_k,\qquad 0<R_k<1/(12k)
$$
by [Robbins (1955), (1)–(2)](https://heuklyd.github.io/papers/pdf/Robbins-1955.pdf). The independent implementation uses $6\arcsin(1/2)$ with successive term ratio below $1/4$, the first 204 powers of $1-1/z$ for $\log z$ on $[1,2]$ with tail below $2^{-192}$, and the degree-64 exponential on $[0,1/2]$ with remainder at most $2/(2^{65}65!)$ before eight squarings. Endpoint rounding is outward. The submitted forward Poisson recurrence, logarithmic reduction and tail subtraction also have the required signs.

For the converse let $H_p(a)=\sum_j\min(p_j,e^{-a})$, with $a=\log N$. For any integer allocation $m_j$ summing to $N$, write $z=Np_j$. Then
$$
 (z-m_j)_++\lambda m_j\ge\min(z,\lambda)+\lambda(z-1)_+,\qquad 0\le\lambda\le1.
$$
For $z<1$ check zero and positive counts, and for $z\ge1$ use the lower bound $\lambda z$. Summation gives TV at least $H_p(a+t)-e^{-t}H_p(a)$, $t=-\log\lambda$. For the Gaussian, integration within cells gives $H_p(a)\ge Q_{k+1}(a-C_D)$ and §4 gives $H_p(a)\le Q_{k+1}(a-C_D-2Dh^2)$. The checker uses $t=7.07$ at $L-1$. Padding rules out all smaller dyadic budgets.

The checker also exhausts all seeds for a small adaptive tree at four bit caps, with deliberately reversed approximate cuts, early stops and incomplete refills. It verifies all 544 terminal count identities. It tests the integer optimization of §4 on 972 rational instances and detects a strict gap if one silently relaxes counts to real values. These fixtures test algebra and boundary conventions. They do not sample the posterior.

## 4. A sequential alternative with integer budgets

The new decoder carries two different quantities. At a prefix of target probability $p$ let $v=Np$ be its **real target count** and $m$ its **integer seed count**. For next probabilities $q_i$, child targets are $vq_i$, regardless of the previous allocation. Assign nonnegative integers $m_i$ summing to $m$. Use contiguous seed blocks of those sizes and recurse only in the selected block. No suffix of the target distribution is queried in making this decision. The total deficit in count units is the sum of $(v-m)_+$ over terminal labels.

### A one-step comparison for caps

For any conditional partition in §1 and $u>0$,
$$
 \sum_i\min(q_i,hu)\ \le\ \int\min(\phi,ue^{2h^2}).
 \tag{1}
$$
This is the horizontal bound of [cap-review, §1](../cap-review/README.md#conditional-gaussian-comparison). To check it, write $\{\phi>u\}=(-r,r)$ if nonempty. For $r\le2h$ the right side is one. Otherwise, a bin intersecting the excess set in length at least $h$ covers the entire integral of $(\phi-u)_+$ on it through $(q_i-hu)_+$. At each of the two remaining crossings take a subinterval of length $h$ covering the excess part. At exterior distance $w$ the shortage is at most $u(rw+w^2/2)$ from $1-e^{-x}\le x$. The total lost excess is at most $u(rh^2+h^3/3)$. Raising the cap by the stated factor increases the integral by at least
$$
 2u\int_0^{2h^2}\sqrt{r^2-2t}\,dt\ \ge\ (8/3)urh^2
$$
using $\sqrt{r^2-2t}\ge r\sqrt{1-t/(2h^2)}$. This proves (1). For a regular Gaussian grid the lower comparison with cap $u$ follows by integrating the minimum within each cell. Iteration conditioned on the prefix gives the inequalities in §3. The continuous clipped mass is $Q_{D/2+1}(a-C_D)$ since the information $C_D+\|Z\|^2/2$ acquires an independent unit exponential in the identity $\min(1,e^{w-a})=\Pr(w+E\ge a)$.

### Pricing an integer seed

For any nonincreasing discretely convex cost $U(n)$ on the nonnegative integers, tending to zero with successive savings in $[0,1]$, put
$$
 T_U(\lambda)=\inf_{n\ge0,\ n\in\mathbb Z}\{U(n)+\lambda n\},\qquad 0\le\lambda\le1.
$$
For finitely many children the exact optimum satisfies
$$
 \min_{\sum_i m_i=m}\sum_i U_i(m_i)
   =\sup_{0\le\lambda\le1}\left\{\sum_i T_{U_i}(\lambda)-\lambda m\right\}.
 \tag{2}
$$
Select the $m$ largest successive savings, breaking ties in prefix order within each child's savings list. A price between the last taken and first omitted makes every selected count individually optimal at that price. Zero savings can pad an allocation. At $m=0$ use price one. The reverse bound follows by substitution. This is the single-budget case of [discrete marginal allocation](https://business.columbia.edu/sites/default/files-efs/pubfiles/4071/federgruen_greedy_procedure.pdf#page=1). Section 7 reduces to finite lists of groups.

With zero coordinates remaining take the actual cost $U_0(v,n)=(v-n)_+$. Its integer price is
$$
 T_{U_0}(\lambda)=\lambda\lfloor v\rfloor+\min(\{v\},\lambda)
 \ \le\ \min(v,\lambda(v+1)).
 \tag{3}
$$
For $d$ remaining coordinates let $S_d$ be an independent reference information sum, initially $S_d=C_d+\|Z_d\|^2/2$, and $S_0=0$. Define, for a shift $s\ge0$,
$$
 P_{d,s}(v,\lambda)=\mathbb E\min\{v,\lambda(v+e^{s+S_d})\},\qquad
 U_{d,s}(v,m)=\max_{0\le\lambda\le1}[P_{d,s}(v,\lambda)-\lambda m].
 \tag{4}
$$
Use (4) for $d\ge1$. It is convex nonincreasing in real $m$, with slopes in $[-1,0]$, $U(v,0)=v$ and limit zero. For the last property take $\lambda$ small using continuity at zero, and bound larger $\lambda$ by $v-\lambda m$. Also $P$ is increasing and 1-Lipschitz in $v$. The algorithm minimizes the sum of the **child** costs (4), or of the exact costs at the last split, using (2).

The identity
$$
 P_{d,s}(v,\lambda)=\lambda v+
 (1-\lambda)\mathbb E\min\{v,e^{s+S_d}\lambda/(1-\lambda)\}
 \tag{5}
$$
shows why this choice propagates. By applying (1) at each fixed $S_d$, with endpoint prices by continuity,
$$
 \sum_i P_{d,s}(vq_i,\lambda)\le P_{d+1,s+2h^2}(v,\lambda).
 \tag{6}
$$
In the integral the new exponential multiplier is $1/(h\phi(Z))$. Equation (3) gives the base at $d=0$. It remains to justify replacing the integer price of (4) by $P$ at each intermediate level. The inequality $T_U\ge P$ goes in the **wrong** direction for free replacement.

## 5. The price of rounding an internal count

With $S_d$ Gaussian as above and $d\ge1$, both bounds below hold for all $v\ge0$, $0\le\lambda\le1$ and $s\ge0$.
$$
 T_{U_{d,s}(v,\cdot)}(\lambda)\le
 \min\left\{P_{d,s+2dh^2}(v,\lambda),\
   P_{d,s}(v,\lambda)+v(h/\sqrt{2\pi})^d\right\}.
 \tag{7}
$$

**Additive bound.** For an interior price choose any supporting slope $m_*$ of the concave function $P$ in $\lambda$. Its real count attains $U(v,m_*)+\lambda m_*=P$. Rounding up costs at most $\lambda$, by monotonicity of $U$. If $P=v$ the count zero suffices. Otherwise $\lambda<ve^{-\inf S_d-s}\le v(h/\sqrt{2\pi})^d$. Endpoint prices follow directly. This part also holds for any $S_d\ge C_d$ almost surely.

**Horizontal bound.** Write $c=2dh^2$ and
$$
 x=\log\frac{v(1-\lambda)}{\lambda}-C_d-s,\qquad
 K(x)=V_d(x)/h^d .
$$
We may take $v>0$ and an interior price. If $x\le c$ the shifted price is $v$. For $x>c$, differentiating at the moving interface, where both integrands agree, gives
$$
 \partial_\lambda P=vF_d(x)+e^s K(x),\qquad
 \partial_s P=\lambda e^s K(x).
 \tag{8}
$$
The first expression is continuous, strictly increasing in $x>0$, and unbounded. Set $m=\lceil\partial_\lambda P\rceil$ and let $\lambda'\le\lambda$ yield derivative $m$ at $x'\ge x$ for the same shift. Concavity and the supporting line at $\lambda$ give
$$
 U(v,m)+\lambda m-P(v,\lambda)
 \le (m-\partial_\lambda P)(\lambda-\lambda')\le\lambda-\lambda'.
$$
Now $K(x')-K(x)\le e^{-s}\le1$. The ball contains a cube of side $2\sqrt{2x/d}$, so $K(c)\ge4^d$. Since $K(x)$ is proportional to $x^{d/2}$,
$$
 x'-x\le x[(1+1/K(x))^{2/d}-1]\le3x/K(x),\qquad
 \lambda-\lambda'\le\lambda(x'-x).
$$
The last inequality uses $|d\lambda/dx|=\lambda(1-\lambda)$. Integrating the second formula in (8) through the first half of the proposed shift gives a gain at least
$$
 (c/2)\lambda K(x)2^{-d/2}\ \ge\ 3\lambda x/K(x).
$$
Indeed $K(x)^2/x$ is nondecreasing and $K(c)^2\ge16^d$. This proves (7), including $d=1$ where a naive uniform charge of one seed per parent is costly. The price relaxation in (3) makes the shift derivative in (8) proportional to $\lambda$ even near price one.

**Adverse control with a Gaussian reference.** At $d=2,h=1/4,v=1,s=0$ take $\lambda=1/(1+64\pi)$ so $x=\log 2$. The real count is $1/2+32\pi\log2\in(70,71)$. By convexity only counts 70 and 71 can minimize the integer price. For each, the checker brackets the solution $x_n$ of $1-e^{-x_n}+32\pi x_n=n$ by 72 bisections on $[0,1]$ and evaluates $e^{-x_n}+\lambda n$. The better count is 70. Its excess over $P$ lies between $8.14464\,10^{-7}$ and $8.14466\,10^{-7}$ in count units. The shift $2dh^2$ covers it. This directly tests the distinction between (2) and its real relaxation.

### Finite consequence

Choose $0\le M\le D-1$. Use the horizontal bound for child dimensions $1,\ldots,M$, the additive bound thereafter and (6) at every step. Thus the shift for a $d$-coordinate cost is
$$
 s_d=2dh^2+h^2 j(j+1),\qquad j=\min(M,d-1).
$$
By induction in (2), per-prefix additive errors proportional to $v$ sum to the same coefficient times the parent $v$, since $\sum vq_i=v$. This includes prefixes with zero assigned seeds, whose exact deficit is $v$. Dividing the root cost by $N$ proves
$$
 \mathrm{TV}\le U_{D,s_D}(N,N)/N+\sum_{d=M+1}^{D-1}(h/\sqrt{2\pi})^d .
 \tag{9}
$$
Here and below exact reference profiles and exact conditional laws may be approximated as in §7 with arbitrarily small extra charges. At the root choose $y$ solving
$$
 Q_{D/2}(y)=e^{s_D}V_D(y)/(Nh^D).
$$
By (8) this is the maximizing interface for (4) with $m=v=N$. Its value divided by $N$ equals $Q_{D/2}(y)$, since $P=vQ_{d/2}(x)+\lambda\partial_\lambda P$ there. The equation has a unique positive root by monotonicity. Therefore any $x$ with the right side at most the left certifies error at most $Q_{D/2}(x)$ plus the sum in (9).

At the audited constants take $M=1$, so $s_D=(2D+2)h^2$ and the remaining additive charge is below $h^2/(1-h)$. The same $x$ passes, even allowing a **further** $2^{-46}$ of TV in total for approximate profiles and scalar laws. The resulting bound is below $9.998707\,10^{-7}$. This second certificate follows without proving any relative tail approximation for the scalar tables.

To see the last statement on forests, use the ideal $g$ of §2 separately at each prefix as the comparison conditional in (6). The unconditional table law is still compared to the full posterior by the joint bound in §2. For the scalar comparison alone the bins of $g$ and the normalized table differ in TV by at most
$$
 (1+d_i/4)h^2/4+2^{-120}+2^{-86}.
$$
The integrated derivative argument in §2 applies also to this $g$. Normalize the restricted midpoint vector after dropping the true outside mass, then use the uniform message and interpolation perturbations. Summed over the batch the displayed bound is below $2^{-54}$. In (6) the normalized discrepancy costs at most that TV times $v$, since $P$ is nondecreasing and 1-Lipschitz in the child target. This leaves ample room in $2^{-46}$, including the $2^{-50}$ joint charge. For example one can take reference approximation error $2^{-90}v$ per cost in §7 and use the finite scalar tables, with the block compression described there. The first algorithm in §2 has a much smaller query count on those tables.

## 6. Matching the unrestricted threshold on polynomial grids

**Theorem.** Fix $0<\epsilon<1$ and $\eta>0$. Suppose $h=2^{-b}=O(D^{-\eta})$. Put
$$
 g_h=\phi*\mathrm{Unif}[-h/2,h/2],\qquad
 W_h=-\log(hg_h(X_h)),\qquad X_h\sim g_h.
$$
Write $\mu_h,\sigma_h^2,\kappa_h$ for the mean, variance and third centered moment of $W_h$, and $z=\Phi^{-1}(1-\epsilon)$. With the §7 oracle a sequential decoder meets the tolerance for $\log N$ above
$$
 B_h=D\mu_h+\sigma_h\sqrt D\,z
 +\frac{\kappa_h}{6\sigma_h^2}(z^2-1)
 +\log\frac{\phi(z)}{\epsilon\sigma_h\sqrt D}
 \tag{10}
$$
by $K_{\epsilon,\eta}(h^2+\log D/\sqrt D)$, for sufficiently large $D$. Below it by the same margin even unrestricted simulation fails on the Gaussian. Thus the real threshold is localized to $o(1)$ nats. The exact dyadic ceiling remains undecided if that window straddles a multiple of $\log 2$. The moments, lower bound and width order are from [cap-review, §4](../cap-review/README.md#4-coarser-grids). The additional conclusion is attainability **online** with the same order of uncertainty and polynomial overhead. The independent random variables used to analyze the moments consume no seed addresses.

### Propagating the price at coarse resolution

Here are details of the smooth comparison used in the proof. Let $S_d$ now be a sum of $d$ independent copies of $W_h$, and set $K_d(y)=\mathbb E\min(1,e^{S_d-y})=\Pr(S_d+E\ge y)$ with independent unit exponential $E$. Fix integers $q>\max(2,3/(2\eta))$ and $m_0>2q+2$. One can also avoid supplying $\eta$ to the decoder by taking $q=3+\lceil 2\log D/\log(1/h)\rceil$ and $m_0=2q+3$ for $h<1$. Then $h^q\le D^{-2}$ and only a bounded set of derivative orders occurs along any of the stated sequences, so the proof below is uniform over these choices.

1. For a conditional preimage partition of §1 choose a length-$h$ subinterval containing zero within the bin at zero and extend to a regular grid on both sides. The $m$ largest regular masses can be chosen consecutive including that central interval by Gaussian symmetry and monotonicity. The corresponding consecutive $m$ original bins cover their union, since every step adds at least $h$. Thus the original probabilities majorize the regular ones. Consequently every sum of caps $\sum_i\min(q_i,u)$ is bounded above by the regular sum, by subtracting $\sup_m(\sum_{i\le m}q_i^\downarrow-mu)$ from one. The phase may change at every prefix. On a regular grid with midpoints $x_j=\theta+jh$, the masses are $h g_h(x_j)$. Averaging over one full phase interval gives $W_h$ as the information of a selected cell.

2. For $d\ge m_0$ and $1\le j\le q$, $\|K_d^{(j)}\|_\infty\le C_q d^{-j/2}$ uniformly for small $h$. To verify it, put $\ell=-\log g_h$. Differentiating the tilted integral $\phi(x)\mathbb E e^{xU-U^2/2}$ for uniform $|U|\le h/2$ gives $\ell'(0)=0$ and $1-h^2/4\le\ell''\le1$. Higher fixed derivatives are uniformly bounded by cumulants of the bounded tilted variable. The centered moments have uniform bounds, $\sigma_h^2\to1/2$, and the centered characteristic function has modulus at most $e^{-ct^2}$ near zero and uniformly below one on any compact annulus by convergence to the continuous centered Gaussian information law. For $|t|\ge1$, remove $|x|\le |t|^{-1/2}$ in the characteristic integral. The removed mass is $O(|t|^{-1/2})$. Integrating by parts on either remaining half-line costs the same, since $|g_h/\ell'|$ decreases away from zero and starts at $O(\sqrt{|t|})$. Fourier inversion against $|t|^{j-1}$ now gives the derivative estimate by splitting at a small and a sufficiently large fixed frequency.

3. Write $w(x)=-\log(hg_h(x))$. For each $y$ the regular-grid average of $K_d(y+\log q_i)$ with weights $q_i$ differs from $K_{d+1}(y)$ by at most $C_q h^q/\sqrt d$. Indeed use the shifted trapezoidal sum of
$$
 T(x)=g_h(x)\big[K_d(y-w(x))-K_d(y-w(0))\big].
$$
The constant term integrates and sums identically. The undifferentiated bracket is bounded by $C x^2/\sqrt d$. Its derivatives up to $q$ are bounded by polynomials in $|x|$ times $C_q/\sqrt d$ by step 2. Thus $\int |T^{(q)}|\le C_q/\sqrt d$ by the Gaussian envelopes of the other factors. Periodizing at spacing $h$ and integrating each nonconstant Fourier coefficient by parts $q$ times gives the claimed error, since $\sum_{j\ge1}j^{-q}<\infty$.

By (5), step 1 applies at every fixed reference value. Step 3 therefore proves
$$
 \sum_i P_{d,s}(vq_i,\lambda)\le P_{d+1,s}(v,\lambda)+C_q v h^q/\sqrt d.
 \tag{11}
$$
Indeed $y=\log v-s+\log((1-\lambda)/\lambda)$ in step 3. This is a uniform price comparison before optimizing the child budgets. A bound on unconditional clipped mass alone would not justify prefix allocation.

Use the Gaussian costs through dimension $m_0-1$. At dimension $m_0$ take the smoothed cost (4) with shift $s_*=[2m_0+(m_0-1)m_0]h^2$. The price bound remains valid since the product of independent regular grids, averaged over phases, has clipped mass at least the continuous Gaussian's by cellwise integration. For every larger dimension keep this shift. Use (11) and the additive bound of (7), valid since $g_h\le1/\sqrt{2\pi}$. Induction by (2) yields, with $a=\log N$ and $t=\log((1-\lambda)/\lambda)$,
$$
 \mathrm{TV}\le\sup_{t\in\mathbb R}
 \frac{K_D(a+t-s_*)}{1+e^{-t}}
 +O_q(\sqrt D\,h^q+h^{m_0})+O(D^{-2}).
 \tag{12}
$$
The last allowance is for §7. Ordinary Gaussian reporting satisfies
$$
 K_D(a+2m_0h^2)-O_q(\sqrt D\,h^q)
 \le H_{p^G}(a)\le
 K_D(a-2m_0h^2)+O_q(\sqrt D\,h^q).
 \tag{13}
$$
For the last $m_0$ factors both the regular Gaussian and phase average lie between the continuous lower curve and that curve shifted right $2m_0h^2$, by (1). For each earlier factor use the two-sided regular comparison in step 3. This proves (13) with no assumption that a translated Gaussian is a universal discrete maximizer.

### Inverting the bounds

Let $\sigma=\sigma_h\sqrt D$, $\beta=\kappa_h/(6\sigma_h^2)$, $x=D\mu_h+\sigma z+1+\beta(z^2-1)$, $r=\phi(z)/\sigma$, and $t_0=\log(\epsilon/r)$. Then $B_h=x-1-t_0$. For bounded $w$,
$$
 K_D(x+w)=\epsilon-rw+O_\epsilon(D^{-1}),\qquad
 -K_D'(x+w)=r+O_\epsilon(D^{-1}).
$$
For completeness, the standardized centered sum including $E-1$ has characteristic function on $|u|\le D^{1/12}$
$$
 e^{-u^2/2}\left(1+\frac{\kappa_h(iu)^3}{6\sigma_h^3\sqrt D}\right)
 +O(D^{-1}e^{-cu^2}(u^2+u^4+u^6)).
$$
Expand the log near zero to fourth-order remainder with the uniform moment bounds of step 2. The centered exponential contributes $O(u^2/D)$. Outside that range step 2 bounds both tail integrals, with and without weight $1/|u|$, by an exponentially small quantity in a power of $D$. Invert for the density and integrate the difference from the displayed approximation by dividing its transform by $-iu$, valid since the difference vanishes at zero and the quotient is integrable. The first survival correction at $z$ is $\kappa_h(z^2-1)\phi(z)/(6\sigma_h^3\sqrt D)$, giving the stated expansion. The derivative estimate is $r+O_\epsilon((1+|w|)/D)$ also for $|w|=O(\log D)$.

At $a=B_h+v$ with bounded $v$, absorbing the shift as $v'=v-s_*$, the expression in (12) at $t=t_0+u$ for bounded $u$ equals
$$
 \epsilon-r[v'+u+e^{-u}-1]+O_\epsilon(D^{-1}).
$$
The quadratic difference between $1/(1+e^{-t})$ and $1-e^{-t}$ is within this remainder. To locate the maximum, sufficiently negative $t$ give a value below $\epsilon/2$ by the denominator alone. From that fixed cutoff to $t_0-1$ the derivative is positive for large $D$, since $K_D=\epsilon+o(1)$, $-K_D'=r(1+o(1))$, and $K_D/(1+e^t)>-K_D'$. Above $t_0+2$ the numerator alone is below the central value. On the bounded remaining interval $u+e^{-u}-1\ge0$. This gives the upper estimate at $u=0$. The lower test of §3 at $t_0$ uses (13) and loses at most $O_{\epsilon,q}(rh^2+\sqrt D h^q+\log D/D)$ from $\epsilon-rv$. Divide by $r\asymp_\epsilon D^{-1/2}$ and use the choice of $q,m_0$. This proves (10). The upper curve is nonincreasing in $a$. The lower test extends to any smaller $a'$ by replacing $t$ by $t+a-a'$ and using $H_p(a')\le e^{a-a'}H_p(a)$.

## 7. Polynomial cost outside the probability oracle

Assume deterministic queries of the next true conditional CDF at grid boundaries to requested additive accuracy $2^{-p}$, at any realized prefix. Assume a known integer of bit length $A$ bounding the absolute median bin index at each such prefix. Exponential search can instead charge the needed location lengths along the path. This extra input matters because an arbitrary affine tilt can translate a distribution arbitrarily far. The arithmetic bound here is polynomial in $D,b,A,\log N$ for the fixed-error theorem, including the reference setup. It makes no claim that general strongly log-concave integration is easy.

### Compressing one conditional

Take $\xi=D^{-6}$ for large $D$. Locate a central cell by CDF bisection. A comparison within $1/16$ of $1/2$ can use that boundary as a central location, otherwise take the correct sign using error at most $1/64$ (test the computed value for closeness). By the scalar contraction the resulting location is within $1+h$ of the median in real units. Keeping all cells within $D+4$ suffices for tails below $\xi$ for large $D$. Let $B$ be the resulting number of cells, so $\log B=O(b+\log D)$. Each exact scalar bin sequence is unimodal by log concavity of its convolution with an interval indicator, again by Prékopa.

Here is a block construction avoiding $B$ separate queries. Set $\tau=\xi/B$. On a consecutive block $J$ compute its average probability $a_J$ and the smaller endpoint probability $u_J$ to absolute error at most $\tau/8$ using CDF differences. Let hats denote these estimates. Bisect a nonsingleton precisely when
$$
 \widehat a_J>(1+\xi)\widehat u_J+2\tau .
$$
Each split implies $\max_J q_i>(1+\xi)u_J+\tau$. It crosses a level in the geometric list $\tau(1+\xi)^j$, $j\ge0$, bounded by one, strictly above the minimum and at most the maximum. At each tree depth at most two disjoint blocks cross any one level by unimodality. Thus there are $O(\log(2B)(1+\xi^{-1}\log(1/\tau)))$ splits. At a stopped block, $a_J-u_J\le\xi u_J+3\tau$, also true for singletons. Since every mass is at least $u_J$, replacing by the block average costs at most $2|J|(a_J-u_J)$ in $\ell_1$. Using the nonnegative part of the computed average adds at most $|J|\tau/8$. Summing, dropping the tails and normalizing gives a rational piecewise constant law $\widehat q$ with TV $O(\xi)$. All queries use $O(b+\log D)$ accuracy bits and polynomial-length indices. A resolution comparable only to $\xi$ would be inadequate for tiny cells. The checker exercises the split rule on an implicit $2^{64}$-cell unimodal list with an off-center single-cell spike over a constant background. Checking just the two equal endpoints would miss half the probability mass.

Run the decoder using this new law at each visited prefix. At the next step it queries the true conditional at the selected physical prefix. Discard blocks of zero target weight before distributing any surplus seeds. Zero-count blocks are skipped. The target perturbation costs $O(D\xi)$ by sequential coupling, and applying (6) or (11) with the approximate probabilities costs a further $O(D\xi)$ by monotonicity and the 1-Lipschitz bound in $v$. Each error is proportional to the real target count of the approximate prefix before summing. The argument never assumes that the approximate sequence itself has exact Gaussian preimage widths.

**Forest variant.** The exact computed scalar law in [the tree tables](../tree/tree.py) can replace the CDF oracle in this second algorithm. The preceding unimodality need not survive interpolation, but within each panel the masses are positive values of a polynomial of degree at most 64 on consecutive indices. Split that sequence into monotone runs. To do so recursively find monotone runs of its forward difference, whose degree drops by one. On each such run locate both sign boundaries of the difference by binary search. Coalesce adjacent identical signs, giving $O(1+\text{degree})$ sign intervals by the real root bound unless the polynomial vanishes identically. These yield monotone runs of the original sequence, with shared extrema assigned to one side. This needs polynomial work in degree and log panel length. Forward differences at any index can also be formed from successive CDF differences using binomial coefficients. There are $48J_i$ panels at site $i$ and $\sum J_i=O(n)$ in a forest at the stated precision.

On each run perform the preceding bisection with **exact** block averages, $\xi=2^{-90}$ and $\tau=\xi/B$ for $B=48\cdot2^{40}$ over the whole site. No tail or normalization error occurs. The TV cost is at most $3\xi$ per site by the same sum, paid twice. Together with $2\xi$ for profile minimization this costs at most $8D\xi$ in addition to the two scalar comparisons of §5, still within $2^{-46}$. This gives a second route using only the original tree tables and universal rational calculations, without the changed radial CDF oracle. The worst-case block bound at these constants exceeds the number of cells. Its polynomial dependence on the grid bit count is a complexity statement, with no numerical savings promised here.

### Reference profiles and integer search

For each needed dimension construct a rational finite approximation to $e^{s+S_d}$. It suffices to approximate $P$ uniformly to $\xi v$. Indeed $\min(v,\lambda(v+e^w))$ is bounded by $v$ and $v$-Lipschitz in $w$, as its derivative on the nonconstant branch is at most $v$. A uniform cost error $\xi v$ also holds after taking the maximum in (4). Minimizing the sum of approximate child costs then loses at most $2\xi v$ per node relative to minimizing the exact costs, since the children have total real target count $v$. The resulting $O(D\xi)$ allowance fits (12).

For clarity, a deterministic polynomial construction is as follows.

* Approximate a single summand $w=-\log(hg(x))$ with $x$ of density $g=\phi$ or $g_h$. Restrict to $[-D,D]$ for large $D$. Its missed probability is $o(\xi/D)$ and $|w'|\le D+1$ on this interval. Use a uniform mesh of step at most $\xi/(100D^2)$, with positive normalized rational midpoint weights. For mesh width $\Delta$ the summed absolute weight error against the cell integrals is at most $\Delta\int|g'|\le2\Delta$, plus arithmetic errors. The coupling within each interval changes $w$ by at most $(D+1)$ times the step. The Gaussian term $b\log 2$ is a common shift.
* Use a common logarithmic mesh $\log(1+\rho)$, $\rho=\xi/(100D)$, rounding each remaining scalar value to within two steps. The mesh exponents up to $O((D^2+b+1)/\rho)$ suffice. Numerical weight errors may be kept below $\xi/(100D)$ in total per coordinate. These precisions are polynomial. For example $g_h$ is an average over $u\in[-1/2,1/2]$ of $\phi(x+hu)$, bounded below by $\phi(D+1)$ on the retained range. Expand the exponential in its nonpositive argument to absolute error smaller than this lower bound times the requested relative precision, then integrate the polynomial in $u$ exactly. The remainder on $[-R,0]$ is bounded by $R^{n+1}/(n+1)!$, requiring $O(R+\log(1/\text{error}))$ terms. The convergent series of §3 with precision increased accordingly give $\pi$ and range-reduced logarithms. Approximate comparisons within a mesh step suffice. The weights can be rounded to a common dyadic denominator before normalizing.
* Convolve the scalar mass vectors $d$ times on the integer exponent grid and incorporate $s$ on that grid within two steps. The support size and bit lengths remain polynomial, since exponents add and common denominators multiply. The values $(1+\rho)^j$ are rational. Summing the stated approximation costs over at most $D$ factors gives error below $\xi v$ for large $D$. At a fixed finite dimension one can enlarge the truncation radius and refine the mesh until the same bounds with any prescribed tolerance hold.
* With these values $R_j$ the price curve is a weighted sum of $\min(v,\lambda(v+R_j))$. Evaluate the maximum defining the rational cost at $0,1$ and the breakpoints $v/(v+R_j)$. Successive integer savings decrease. For each distinct child weight binary search its first $m$ savings to count how many exceed a trial price, multiplying by its block multiplicity. A second bisection finds the global marginal price. All possible savings have polynomial bit length because each is a difference of two evaluations of the displayed rational maximum with $n\le m\le N$. Thus distinct prices differ by at least $2^{-2P}$ for a polynomial denominator bit bound $P$ obtained from the input sizes by adding denominator lengths for products and sums. A shorter isolating interval and a neighboring list entry recover the exact price. Take all strictly greater savings, then ties in physical label order and within each label in count order. Contiguous blocks of identical labels' **counts** permit selection by integer division, including partial ties, without iterating over their multiplicities. At the final split the savings of $(v-n)_+$ are ones, at most one fractional entry, then zeros.

This implementation uses full seed-size integers and can have enormous polynomial costs. It is an existence proof with charged setup, precision, truncation and local optimization. No random phase, optimization over suffixes, pilot estimation or search for a favorable ordering enters the result.

## 8. Vanishing tolerance on fine grids

A second consequence of (9) removes the fixed-error assumption in a moderate-deviation regime. Write $\epsilon=\epsilon_D\to0$, $\log(1/\epsilon)=o(D)$ and suppose
$$
 Dh^2\to0,\qquad h\,\frac{\log(1/\epsilon)}{\log(1/h)}\to0 .
$$
For example $h=O(D^{-1})$ suffices throughout this error regime. Let $k=D/2$, $Q_k(y)=\epsilon$, $r=f_{k+1}(y)$, $\omega=r/\epsilon$, and $M=\lceil 2\log(1/r)/\log(1/h)\rceil$. Then a real log threshold, in nats, for both unrestricted and sequential simulation is
$$
 A=C_D+y+\log\omega,\qquad
 \text{uncertainty } O\!\left(Dh^2+M^2h^2+\omega\log(1/\omega)\right)=o(1).
 \tag{14}
$$
This extension uses the Gaussian reference only. The method of §7 is polynomial in the **inverse** error and other input sizes here. For superpolynomially small $\epsilon$ it need not have polynomial work in $D$ or $\log(1/\epsilon)$.

**Proof.** The gamma CLT and the exponential Markov bound give $(y-k)/\sqrt k\to\infty$ and $y/k\to1$. Put $u=(y-k)/k$. Then $\omega\asymp u\to0$. Indeed
$$
 \frac{Q_k(y)}{f_{k+1}(y)}
 =\frac{k}{y}\int_0^\infty (1+w/y)^{k-1}e^{-w}\,dw .
$$
Using $\log(1+t)\le t$ gives the upper bound $k/(y-k+1)$. Integrating only to $1/u$ with $\log(1+t)\ge t-t^2/2$ gives a lower bound $c/u$ since $ku^2\to\infty$. Thus $\log(1/\omega)=O(\log D)$, $M=o(D)$ and $Mh\to0$ under the hypotheses.

The threshold $A$ makes $V_D(y)/(Nh^D)=Q_k(y)$ exactly for real $N=e^A$. In (9) use the displayed $M$, giving additive error at most $2r^2$ for large $D$. Take $y'=y+8r$ instead. On that interval $f_k=(1+o(1))r$, so $\epsilon-Q_k(y')\ge4r^2$. The derivative in $y$ of $C_D+y+\log(f_{k+1}(y)/Q_k(y))$ is $k/y+f_k(y)/Q_k(y)=O(1)$ there. Thus $s_D+O(r)$ additional nats suffice, including scalar and profile errors totaling at most $r^2$. In §7 one can take $\xi$ of order $\epsilon^2 D^{-6}$ since $\omega\gg D^{-1/2}$ and the omitted Gaussian tails are exponentially smaller.

For the converse use $a=A+v$, $v=-K\omega\log(1/\omega)$ with $K$ a sufficiently large constant. At $t=-\log\omega-v$ the Gaussian lower test of §3 is at least
$$
 \epsilon+r-\omega e^v Q_{k+1}(y+\log\omega+v-2Dh^2).
$$
Over the interval from this last argument to $y$, $|(\log f_{k+1})'|=|k/x-1|=O(\omega)$, using $y-k\gg\sqrt k$. The density is at most $2r$ for large $D$. The survival on the right is therefore at most $\epsilon[1+O(\omega\log(1/\omega))]$. Choosing $K$ large makes the lower test strictly greater than $\epsilon$. The same monotonic extension as in §6 applies. This proves (14).

In particular, the real gap over the optimal support-only log budget is $\log(1/\epsilon)+o(1)$ even as the error vanishes in this regime. Indeed, arbitrary probabilities on at most $J$ labels have minimal error $\sup_a[H_p(a)-Je^{-a}]$, by choosing the $J$ heaviest labels. The continuous Gaussian analogue fills the ball of volume $Jh^D$ by decreasing density. Its log threshold is $C_D+y+\log r$. The two comparisons from (1) place the unrestricted minimax support threshold between that value and that value plus $2Dh^2$, up to rounding $J$ to an integer. The conclusion compares real thresholds before any dyadic ceiling.

## 9. Scope and publication assessment

**Correctness.** I found no counterexample to the submitted finite theorem under its scalar premises. The adaptive paths, one-sided floor, tail clipping and stopping rules survive the checks above. The interval argument requires an address-independent ordered partition at every prefix. The new integer construction needs only the one-step comparisons and its price profiles. It has a separate proof and larger arithmetic costs. Neither theorem certifies a particular special-function implementation, proves cheap conditional integration on general convex potentials or implies a speedup for practical Bayesian sampling.

**Closest results and priority.** [Böcherer and Geiger, Proposition 1](https://arxiv.org/pdf/1307.6843#page=5) settle optimal finite-denominator rounding given the law on a finite or countable alphabet. [Saad et al.](https://arxiv.org/abs/2001.04555) optimize sampling with finite probability precision and expected entropy use. [Draper and Saad](https://arxiv.org/abs/2505.18879) achieve online sampling with near-optimal amortized expected entropy by recycling bits. [Nomura and Han](https://arxiv.org/pdf/1106.1879#page=7) and [Nomura and Yagi](https://www.mdpi.com/1099-4300/26/9/766) treat first- and second-order source resolvability. [Melbourne and Roberto](https://arxiv.org/abs/2110.03641) give continuous Gaussian majorization. These papers provide close comparisons and earlier ingredients. The distinction here is simultaneous hard seed length, unconditional joint TV, adaptive conditional access and a threshold uncertainty tending to zero in nats. I have not established priority for that combination.

The [original table theorem](../tree/frontier.md) and [cap-review](../cap-review/README.md) already give the finite information optimum and the fixed-error threshold with unlimited deterministic work. The [submitted radial algorithm](../radial/README.md) attains the finite bit count with few scalar queries. The contributions beyond those are (7), the resulting prefix allocation with polynomial overhead in §§6–7, and (14). The center (10) and the smooth phase comparison are credited to cap-review. This work does not reproduce its finer Euler-constant correction sequentially, settle fixed nonzero width or handle errors exponentially small in $D$ in (14).

**Decisive falsifiers.** For the submitted argument, an allowed table and prefix with a clipped bin intersecting the inner window of width below $\delta$ despite the stated errors would break the eligibility proof. An empty-forest decoder meeting the tolerance at $L-1$ would refute the optimum itself. For the new construction, even a single $d,h,v,s,\lambda$ violating (7) would break the induction independently of posterior numerics. The strict positive gap in the checker shows why dropping integer rounding from this step is unsafe.

**Usefulness and decision.** **Pursue for a specialist venue**, with source simulation as the main topic. The bit savings at the example size are immaterial for runtime. The stronger reason to pursue this is that a scalar-query decoder can match a minimax threshold derived with unrestricted joint tables. The most useful next proof is to determine if such a decoder can match the [next rounding correction](../cap-review/README.md#5-the-next-rounding-term) to $o(D^{-1/2})$ nats on fine grids. That requires controlling the true fractional part in (3) after adaptive conditioning, where replacing it by a concave majorant loses information.
