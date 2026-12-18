# Referee report on [papers #16](https://github.com/Numenomics/papers/issues/16)

**Pursue for a specialist venue.** I would target *Random Structures & Algorithms*. The strongest result is a separation between independent sampling and the **target replica** of parallel tempering. It survives some disagreement among reports and fixed row sizes without replacement. The evidence supports a theorem on a specified random ensemble. There is a significant obstacle to the Bayesian pitch. In the example with 3.125% corrupted reports, coexistence uses a likelihood with about **27.06%** error. At the correctly specified noise level, a single configuration carries probability tending to one.

I reviewed the [issue text](../../../tensor-cuts/explorations/ISSUES.md), [proposed proof](../../../tensor-cuts/explorations/frontier/05/proof.md) and [earlier numerical certificate](../../../tensor-cuts/explorations/finite-checks/README.md). I found no fatal error in the original three claims with their stated quantifiers. Below are independent arguments and extensions for review. The computations verify specific identities and inequalities. No asymptotic proof has been machine checked.

[Finite proof](#independent-finite-proof) · [Ensemble](#why-the-ensemble-estimates-hold) · [Tempering](#tempering-and-the-reported-replica) · [Reference recovery](#how-much-information-about-the-center-is-needed) · [Adverse controls](#attempts-to-break-the-result) · [Judgment](#priority-and-publication-judgment) · [Reproduction](#reproduction)

## What changed in the finite comparison

At 512 bits on the original ensemble, one cancellation has mean total variation distance at most **0.01697913124**. Conditioning the thinned system on independent rows has error at least **0.70691635321**. Even an oracle mixing that rival with an arbitrary distribution within two flips of the center has error at least **0.05222545325**. The oracle can see the matrix and choose its mixture weight and local law separately for every input. The original upper and lower bounds were 0.02189611101 and 0.25417242506. I reproduced both, including their outward rounding, before tightening the inequalities.

The table reports bounds on expectations over matrices at unit center mass. Entries round outward. The last two columns give lower bounds. The two-flip oracle includes exact enumeration through radius two, a free choice of its phase probability and a rank-filtered or ordinary thinning branch. See [all 16 rows](bounds.csv) for product-only upper bounds, smaller radii, cutoffs, rejection costs and original endpoints.

| Bits | Checks | Fraction disagreeing | One cancellation, upper | Rank filter, lower | Two-flip oracle, lower |
|---:|:---|---:|---:|---:|---:|
| 256 | Original | 0 | 0.050551 | 0.694115 | 0.049112 |
| 512 | Original | 0 | 0.016980 | 0.706916 | 0.052225 |
| 2,048 | Original | 0 | 0.002354 | 0.713043 | 0.046689 |
| 512 | Random lengths | 1/32 | 0.031936 | 0.580194 | 0.018920 |
| 1,024 | Random lengths | 1/32 | 0.007964 | 0.597612 | 0.029792 |
| 1,024 | Five distinct bits | 0 | 0.256548 | 0.851207 | 0.285670 |
| 1,024 | Seven distinct bits | 1/32 | 0.000483 | 0.561974 | 0.003294 |
| 2,048 | Seven distinct bits | 1/32 | 0.000734 | 0.596811 | 0.019014 |

Some intervals overlap. At 1,024 bits, rounding the length down to five makes the aligned upper bound much worse. Comparing across rows changes the target. An upper bound cannot rank two samplers by itself.

## Model and precise scope

Work in coordinates relative to a reference word $x_*$, initially supplied. With $k$ bits, $m=2k$ and observed vector $Ax_*\oplus y$, write $e=|y|$ and $\delta=e/m$. The residual positions are fixed independently of the random rows. Uniformly choosing a set of $e$ positions gives the same results. Write $h=|x|$, $v=|Ax\oplus y|$ for a displacement $x$, $t=\tanh\beta$, $p=2t/(1+t)$ and $r=1-p$. For finite nonnegative $\beta$ the measure, center mass and partition function are

$$
\mu(x)=2^{-k}(1+t)^{m-v}(1-t)^v=\Lambda r^{v-e},\qquad
\Lambda=2^{-k}(1+t)^{m-e}(1-t)^e,\qquad Z=\sum_x\mu(x).
$$

Take fixed $0\le\delta<\log(1.5/\sqrt 2)/\log 3\simeq0.05360537$, rounding $e$ to an integer and using the resulting fraction in the formulas. The smaller root $t_c$ of $\Lambda=1$ lies below $1/2$ by substitution and monotonicity on $[0,1/2]$. Subscripts $c$ denote evaluation there. Define

$$
c=(1-r_c)(1-\delta-\delta/r_c)>0,\qquad d=(\log k+a)/(2c).
$$

Choose each row independently by either of two designs.

* **Raw.** Randomize between adjacent odd lengths to have mean $d$, draw positions independently with replacement and store the list as well as its parity mask.
* **Distinct.** Take the nearest odd length $\ell$ to $d$ and draw a uniform subset of that size for each check. This length grows with $k$. The theorem says nothing about a fixed degree of three at all sizes.

Write $\bar d$ for the actual mean length, $a_k=2c\bar d-\log k$ and $\eta_k=e^{-a_k}$. The distinct design can have oscillating $\eta_k$. In the window $\Lambda=e^b$ use the root within $O(k^{-1})$ of $t_c$, with fixed $a,b$. At $\delta=0$, $c=p_c=2-\sqrt2$ and the raw design is exactly the issue.

**Claims supported by the arguments below.**

1. With the reference given, for any fixed $J\ge0$, the signed algorithm has $\mathbb E_A\,\mathrm{TV}=O((\log^2 k/k)^{J+1})$ in this window. Its expected work is polynomial, including rejected trials. The mass of its accepted unnormalized measure has the same mean relative error. Computing that mass exactly for arbitrary signed data is a separate problem.
2. In probability over $A$, $Z=1+\exp(b+\eta_k)+o(1)$. For sufficiently small fixed $\epsilon>0$, $B=\{h\le\epsilon k\}$ has posterior probability $\exp(b+\eta_k)/(1+\exp(b+\eta_k))+o(1)$. Inside $B$ the flip count approaches a Poisson law with parameter $\eta_k$. Outside, $h/k$ concentrates at $1/2$.
3. With probability tending to one, a replica at this target has worst-start marginal TV above $1/4$ at every time through $\exp(\Omega(k))$ sweeps of the allowed tempering chain. This includes polynomial ladders chosen after seeing $A$ and an interpolation that turns every parity factor into single-bit costs at the window temperature. The initial state witnessing a marginal lower bound may depend on the time.
4. For the original aligned sampler, the stronger error bound $\mathbb E_A\sup_{0\le t<1}\mathrm{TV}=O((\log^2 k/k)^{J+1})$ also holds, including the original cutoff rule, and likewise for relative mass error. The signed result here concerns the window only.

## Signed algorithm

Mark checks with residual 0 by $+$ and residual 1 by $-$. Write $N_i$ for the raw hits of a word in row $i$, $H_\pm=\sum_{\pm}N_i$, $C_\pm=\sum_\pm\lfloor N_i/2\rfloor$. Then $v-e=H_+-H_--2C_++2C_-$. Use the following two measures.

* **Thinning.** Retain each row with probability $t$. Solve the retained affine system uniformly when consistent, even if dependent. On inconsistency output a uniform word. This gives a probability law $D'$. The full-row-rank part $D_F$ is a submeasure of $\mu$ by the lift
  $$
  \mu(x,S)=P_t(S)\,2^{|S|-k}\mathbf1\{A_Sx=y_S\}.
  $$
  Write $f_A$ for the probability of deficient rank. At zero disagreement the whole thinning law lies below $\mu$ and the failure penalty can be dropped.
* **Ordered branch.** Set $\gamma=r^{-2}-1$ and use
  $$
  V_J(x)=\Lambda r^{H_+-H_-}\sum_{j=0}^J\binom{C_+}{j}\gamma^j,\qquad
  O_J(x)=V_J(x)r^{2C_-}\le\mu(x).
  $$
  The inequality follows by completing the positive binomial expansion. Compute $V=\sum_xV_J(x)$ by expanding the marks over at most $J$ positive rows. For each term enumerate their union of $O(J\log k)$ distinct bits. Remaining bits are independent with odds $r^{d_j^+-d_j^-}$, where $d_j^\pm$ counts raw occurrences. The normalization and a draw cost $k^{O(J+1)}$ elementary operations in real arithmetic.

Choose thinning or the normalized $V_J$ in ratio $1:V$. Accept thinning directly. For the ordered draw accept with probability $r^{2C_-}$, and on rejection **restart the entire mixture**. The draw has law $(D'+O_J)/(1+M)$ where $M=\sum_xO_J(x)$. Retrying just the ordered branch would bias the phase odds. The mean attempts conditional on $A$ equal $(1+V)/(1+M)$. At $\Lambda=1$ this is at most $1+(V-M)/2$. For the raw signed 512-bit example its ensemble mean is at most 1.032141.

This implements a sampler without computing $M$. A single attempt's success indicator times $1+V$ estimates $1+M$ without bias. Repeated independent attempts give an estimate with conditional standard deviation at most $(1+V)/(2\sqrt n)$ for $n$ trials. This is separate from the approximation error in $1+M$ as an estimate of $Z$. There is no claim of an unbiased signed estimator of $Z$ from this procedure.

## Independent finite proof

All finite rows use $\Lambda=1$. Let $D$ denote the full thinning law if aligned, or its full-rank submeasure if signed. Write $f=0$ or $f_A$, respectively. Both $D,O_J$ lie below $\mu$. With $U=\sum_x\min(D(x),O_J(x))$, pointwise domination and the triangle inequality give

$$
\|\mu-D'-O_J\|_1\le Z-1-M+2U+2f .
$$

Indeed, $\mu-\max(D,O_J)$ and $\min(D,O_J)$ bound the absolute difference against $D+O_J$, then the discarded thinning mass costs another $f$. Normalizing gives TV at most this expression divided by $1+M\ge2$. Dividing by $Z\ge1$ bounds relative mass error.

### Sharper upper bound

For a fixed word of weight $h$, let $q_h=\Pr(N\ \text{odd})$. Compute the raw hit probabilities using binomial counts or hypergeometric counts, respectively. Put $n=m-e$, $g_\pm=1-q_h+q_h r^{\pm1}$, $u=\mathbb E r^N$ and $w=\gamma\mathbb E[r^N\lfloor N/2\rfloor]$. Then the expected true and one-mark ordered masses in shell $h$ are

$$
T_h=\binom kh g_+^n g_-^e,\qquad
W_h=\binom kh (u^n+nwu^{n-1})g_-^e .
$$

Replace $g_-$ by $\mathbb E r^{-N}$ to price the pre-rejection mass. Drop $nwu^{n-1}$ for order zero.

The original overlap bound uses $L_h=\mathbb E_{s\sim\mathrm{Bin}(m,t)}\min(1,\binom kh2^{s-k})$. A second ceiling keeps the probability that a fixed word solves the selected system. Conditional on $S$, the mass per solution is bounded by $2^{\min(s,k)-k}\le2^{(s-k)/2}$. Averaging over $A,S$ gives

$$
D_h^*=\min\left\{L_h,\binom kh2^{-k/2}
 (1-t+\sqrt2 t(1-q_h))^n (1-t+\sqrt2 t q_h)^e\right\}.
$$

Thus $\mathbb E U\le\sum_h\min(W_h,D_h^*)$. Using $2^{(s-k)/2}$ also explains why the overlap was overcharged at small weights where $s$ conditional on success is atypically large.

For the failure term define $b_j=2^{-k}\sum_h\binom kh[2(1-q_h)]^j-1$. Counting the kernel of $j$ independent rows gives $b_j=\mathbb E(2^{j-\mathrm{rank}}-1)$. Appending rows never reduces the deficiency. Divide $0\le s\le k$ into intervals ending at $j$, using the original cutoff and $k,k-1,k-2,k-4,\ldots,k-128$. Charge each bin its probability times $\min(1,b_j)$ and add $\Pr(s>k)$. Call this bound $F$. It also bounds the mean TV cost of conditioning on full rank. The original single-cutoff calculation is retained separately.

### Lower bound against a tuned rival

Let $U_h$ now denote the **actual** target mass of shell $h$, before normalization. Fix $3\le H\le32$, let $W=\sum_{h>H}U_h$, $d_H=\sum_{h\le H} D_h^*$, and let $\bar f=0$ if aligned and $F$ otherwise. Since $W$ dominates thinning outside the ball,

$$
\mathbb E(W-1)_+\le \sum_{h>H}T_h-1+d_H+\bar f=:E_H.
$$

Test the event $j\le h\le H$ for $j=0,1,2,3$. A thinning or rank-filtered rival assigns it mean probability at most $d_H+F$, even if it mixes adaptively with an arbitrary law on $h<j$. For any fixed matrix, conditioning or arbitrary fallback costs at most $f_A$ relative to the unrejected full-rank submeasure on that event. When $j=0$, the rival has no local branch.

Write $L=\sum_{i=j}^3 U_i$ and $P=\sum_{i=0}^3U_i$. The true event probability is at least $L/(P+W)$ since adding the remaining event mass to numerator and denominator only helps. Replacing $W$ by 1 costs at most $(W-1)_+/4$ for $j=0$, or $(W-1)_+/8$ when $P\ge1+L$. These constants bound $L/(P+1)^2$. Cauchy–Schwarz now gives the lower bound

$$
\mathbb E\,\mathrm{TV}_{\rm rival}\ \ge\
\frac{(\mathbb E L)^2}{\mathbb E[L(1+P)]}
-\frac{E_H}{4(1+\mathbf1_{j>0})}-d_H-F .
$$

For words with weights $i,j'$ and intersection size $a'$, their distance is $s=i+j'-2a'$. In one row both parities are odd with probability $b=(q_i+q_{j'}-q_s)/2$. Exactly one is odd with probability $q_s$. Put $g(z)=1-q_s-b+q_s z+bz^2$. The pair contributes $g(r)^n g(1/r)^e$ to the second moment, with multiplicity $\binom ki\binom i{a'}\binom{k-i}{j'-a'}$. This counts the diagonal too. I selected $H$ to maximize the rank lower bound from the 30 deterministic choices, then held it fixed for the others. All 30 are included in the computation time. No Monte Carlo selection enters the bound.

[finite.py](finite.py) uses 50-digit directed decimal operations, exact integer coefficients, repeated squaring, a forward retained-count recurrence and integer bisection of the center-mass equation. It brackets $\log2=\sum_{n\ge1}2^{-n}/n$ by 190 terms and a $2^{-190}$ tail. The prior [dyadic program](../../../tensor-cuts/explorations/finite-checks/phase.py) uses other root, logarithm and binomial calculations. Its split at $k-\lceil\log_2\binom kh\rceil$, signed rounding, endpoint choices and single rank cutoff check out. Recomputing those inequalities gives identical outward endpoints at all four sizes. This verifies arithmetic conditional on the mathematical model and exact random draws.


## Why the ensemble estimates hold

Here “negligible” means smaller than every inverse polynomial. All constants may depend on the fixed parameters. The following estimates give a common proof for raw and distinct rows.

**Exterior shells.** Let $\phi_h=1-2q_h$. For any selected set of rows $S$ of size $s$, the annealed unnormalized lift outside $B$ conditional on this selection is

$$
2^{-k}\sum_{h>\epsilon k}\binom kh
\prod_{i\in S}\big(1+(-1)^{y_i}\phi_h\big).
$$

It equals $1+$ a negligible error uniformly over the selection. For raw length $l$ the parity transform is $(1-2h/k)^l$. For distinct rows let $u_l$ be the expected product of $l$ sampled signs from $h$ negative and $k-h$ positive signs. Then $u_0=1$, $u_1=1-2h/k$ and

$$
(k-l)u_{l+1}=(k-2h)u_l-lu_{l-1}.
$$

Multiply the sampled product by the sum of remaining signs to see the recursion. Up to maximum length $L$, induction gives $|u_l|\le R^l$ for $R=|1-2h/k|/(1-L/k)+\sqrt{L/(k-L)}$. Indeed $R^2\ge R|1-2h/k|/(1-L/k)+L/(k-L)$.

Within $k^{-1/4}$ of $h/k=1/2$ this beats every power of $k$ since lengths grow as $\Theta(\log k)$. In a sufficiently small fixed neighborhood it beats $k^{-2}$, so binomial tails outside the central band suffice. In the rest of $[\epsilon,1-\epsilon]$ the product is at most $\exp(o(k))$ and the binomial cost exponential. On $h/k>1-\epsilon$, odd lengths and coupling distinct draws to raw draws at collision cost $O(L^2/k)$ give $\phi_h\le O(L^2/k)$. Positive rows contribute at most $\exp(o(k))$, negative ones at most $2^e$. Choose $\epsilon$ with binary entropy in nats below $(1-2\delta)\log 2$. The same calculation restricted to $\epsilon k/2\le h\le2\epsilon k$ gives an exponential upper bound.

For $s\le(1-\xi)k$ with fixed $\xi>0$, apply the exterior estimate with all signs positive. The inner kernel count is bounded by $|B|2^{s-k}$, exponentially small after reducing $\epsilon$. Thus $b_s$ is negligible uniformly in this range. Since $t_c<1/2$, binomial tails make $\mathbb E f_A$ negligible throughout the window. Likewise thinning puts negligible expected mass in $B$. The expected true mass outside $B$ is $1+$ negligible by averaging the displayed lift. Subtracting $D$ there leaves a nonnegative measure with negligible mean mass.

**Interior shells.** For $z=h/k$, $q_h=\bar d z+O(L^2z^2)$ by the first two factorial moments of $N$. Put $c(r)=(1-r)(1-\delta-\delta/r)$. Then

$$
T_h/\Lambda\le\binom kh\exp[-2kc(r)q_h].
$$

For $h\le k/\log^2 k$, Taylor expansion of both log factors gives
$T_h/\Lambda=\binom kh\exp[-2c(r)\bar d h+O(h^2\log^2 k/k)]\le C^h/h!$.
For larger $h\le\epsilon k$, $q_h\ge c_0\min(z\log k,1)$ for some $c_0>0$ by the raw formula and the same collision coupling. The coupling error $O(L^2/k)$ is smaller than the minimum here. Up to $k/\log k$, the log binomial coefficient is only $O(h\log\log k)$. Above it choose $\epsilon$ so the entropy is smaller than the constant exponential penalty. Hence all shells between $K=\lceil\log k\rceil$ and $\epsilon k$ have negligible total expected mass, including the factorial tail.

**Omitted marks and cost.** The fraction lost from $\mu$ by $O_J$ equals $\Pr(\mathrm{Bin}(C_+,1-r^2)>J)$. Bound it by $\binom{C_+}{J+1}$. At $h\le K$ the row law tilted by the true weight still factors over rows. Each positive row normalizes by at least $1/2$ eventually. For fixed $u\ge1$,

$$
\mathbb E_{\rm tilted}\binom{\lfloor N/2\rfloor}{u}
\le 2\mathbb E\binom N{2u}\le 2(Lh/k)^{2u}.
$$

Use a predetermined pairing of hits for the first inequality and the binomial or hypergeometric factorial moment for the second. Expanding across rows gives $O_J((h^2\log^2 k/k)^{J+1})$, summable against $C^h/h!$.

There is a separate cost issue because the negative factors are corrected only after proposing. For either sampling scheme $\mathbb E[s^N\mid l]\le(1+(s-1)z)^l$ for $s>0$. For distinct draws this follows by replacing any two positive population entries by their mean, which increases the elementary symmetric average. Consequently the expected shell mass of $\Lambda r^{H_+-H_-}$ is at most
$\Lambda\binom kh\exp[-2c(r)\bar d h+O(h)]\le C_1^h/h!$,
using the shortest positive and longest negative lengths. The fixed-degree mark polynomial costs at most a polynomial in $k$, so even $V_J$ has negligible tail above $K$. Below $K$, bound $V_J$ by completing the positive expansion, giving $\Lambda r^{v_+-H_-}$ with $v_+$ the number of violated positive rows. The same small-shell Taylor expansion applies because $\mathbb E r^{-N}=1+(r^{-1}-1)\bar d z+O(L^2z^2)$ there. Thus $\mathbb E V=O(1)$. Under this envelope the chance any negative row has at least two hits is $O(h^2\log^2 k/k)$ by the second factorial moment tilted by $r^{-N}$ (expand $(1+(r^{-1}-1))^N$ or sum the binomial moment bound). This gives $\mathbb E(V-M)=O(\log^2 k/k)$.

Splitting the absolute error over $B$ and its exterior now proves the window rate. In $B$ pay the missing ordered mass and the thinning leakage. Outside, pay the nonnegative remainder after $D$ and the ordered tail, with fallback cost at most $f_A$ overall. Both $1+M$ and $Z$ are bounded below by fixed positive constants. If a deterministic work cap is desired, use $k^{J+1}$ attempts and arbitrary fallback. Markov's inequality adds $O(k^{-J-1})$ in mean TV.

**Phase weights.** Let $w_i=r^{d_i^+-d_i^-}$ for bit $i$. For a fixed $u>0$ set $c_u=(1-r_c^u)(1-\delta-\delta/r_c^u)$. The one- and two-bit expansions over independent rows give
$\mathbb E w_i^u=\exp(-2\bar d c_u+o(1))$ and
$\mathbb E w_iw_j=(1+o(1))\eta_k^2/k^2$ for $i\ne j$. The row remainders are $O(L^2/k^2)$, including any repeated hits. In particular $k\mathbb E w_i=(1+o(1))\eta_k$.

A second-moment argument for the signed weights can fail near the upper end of the disagreement range. Instead $c'_1=-\log r_c[(1-\delta)r_c-\delta/r_c]>0$ since $r_c>1/3$. Choose fixed $u>1$ close to one with $c_u>c$. Then $\sum_i\mathbb E w_i^u=k^{1-c_u/c+o(1)}$. Discard terms above $k^{-\zeta}$ for sufficiently small $\zeta>0$. Their expected sum vanishes by this bound. The truncated sum has vanishing diagonal second moment and off-diagonal second moment at most $\eta_k^2+o(1)$. Thus $\sum_iw_i-\eta_k\to0$ and $\max_i w_i\to0$ in probability. The product mass $\Lambda\prod(1+w_i)$ approaches $e^{b+\eta_k}$ and its normalized flip-count generating function approaches $\exp(\eta_k(s-1))$ for $0\le s\le1$. The order-zero rejection and TV estimates transfer these conclusions to the posterior. All limits with varying $\eta_k$ can equivalently be taken along convergent subsequences.

### Uniformity audit for the original aligned sampler

Retain its original rule of dropping the ordered branch at $t\le t_c/2$. Let $N_t=\max(1,\Lambda)$ and choose $t_c<t_0<1/2$. On the exterior, for $t\le t_0$, the nonnegative difference $\mu-D$ is a binomial mixture indexed by $s$. For each $s\le(1-\xi)k$ its mean mass is negligible by the exterior estimate and the bound on thinning leakage. Taking a supremum costs at most a sum over $2k+1$ coefficients. For larger $s$ their expectations are uniformly bounded and the binomial tail remains exponential for $2t_0<1-\xi$. The identical argument controls $D(B)$. For $t>t_0$ all these costs divided by $N_t$ are negligible since $\Lambda$ is exponentially large and the exterior coefficients have bounded expectations. For all $t>t_c/2$, $O_J(B^c)/N_t$ is bounded by a fixed polynomial times the product tail at $r(t_c/2)$, of order $\exp(-\Omega(k\log k))$ in expectation. Below the cutoff $\mu(B)\le |B|\Lambda$ is exponentially small.

On $B$ the scaled mass for $t\ge t_c$ decreases in $t$ word by word. Below $t_c$ the shell expectation increases with $t$ since $\phi_h\ge0$ in the raw design. For $K<h\le\epsilon k$, take the supremum separately for each violation count $v=0,\ldots,m$. The maximizing temperature for a given $v$ is deterministic, so this costs a factor at most $m+1$ on a negligible tail. For $h\le K$, except when $v>m(1-t_c)/2$, the word mass increases up to $t_c$ as seen by differentiation. For each such small word, $v$ is binomial with mean $O(\log^2 k)$, so the exceptional event remains negligible even summed over $\exp(O(\log^2 k))$ words, each of scaled mass at most one. Bound the omitted fraction by $\binom{C_+}{J+1}$ uniformly and apply the small-shell estimate at $t_c$. This puts the supremum **inside** the expectation without losing a polynomial factor in the leading term.

The original fixed-temperature phase conclusions also follow. Below $t_c$, the first few shells decay exponentially from $\Lambda$ and the remaining interior shells are bounded by the negligible critical tail. Above $t_c$, exterior mass divided by $\Lambda$ vanishes. The proof uses fixed $J$ and exact real arithmetic. It provides neither a certificate for every matrix nor a fully polynomial scheme in arbitrary input accuracy.


## Tempering and the reported replica

Use Code Swendsen–Wang (CSW) with the affine conditional for disagreeing checks. Given a word, independently retain satisfied checks with probability $p$. Given $S$, redraw uniformly from their solutions. Both steps are conditionals of the lift. The selected system is always consistent in this chain. Allow invariant local moves with maximum Hamming displacement $o(k)$ per replica, and whole-replica exchanges or permutations preserving the product law. Each substep must itself preserve the stationary product. A sweep may have polynomially many substeps. No reversibility of the sweep is required.

### Uniform stationary flow

First establish two useful events. Take $t_1>t_c$ slightly higher, still below $1/2$, so $c(r(t_1))>c$ by the derivative above. At $t_1$ the interior shell calculation gives

$$
\mathbb E\sum_{0<h\le\epsilon k}r(t_1)^{v-e}=o(1).
$$

Indeed the small-shell estimate gains $k^{-\alpha h}$ for a fixed $\alpha>0$. Outside $B$, division by $\Lambda(t_1)$ gives an exponentially small mean. Hence with high probability every nonzero displacement has $v>e$, and $\sum_{x\notin B}r(t_1)^{v-e}$ is exponentially small. Both facts hold for the same matrix. Increasing $t$ further can only decrease these relative contributions, even where $\Lambda$ itself becomes tiny. For all $t\le t_1$, $Z$ is at least the probability of retaining a full-rank system, simultaneously $1-o(1)$ or larger by monotonicity of deficiency and the rank estimate at $t_1$.

For a fixed matrix let $G_s(A,C)$ be the average over uniform $s$-subsets of $2^{s-k}$ times the number of affine solutions in $C$. Its expectation for $C=B^c$ was bounded by the exterior estimate. For the boundary annulus it is exponentially small. Markov's inequality and a union bound over $s$ give $G_s(A,B^c)\le e^{\rho k}$ and exponentially small annulus coefficients simultaneously, for any fixed small $\rho>0$. This is a union bound over counts, **never over all row subsets or temperatures**.

Choose $\tau$ strictly between $t_c$ and $(1-\delta)p_c$. This is possible since $t_c<1-2\delta$. At stationarity bound a CSW crossing from inside to outside by two events.

* **Old word inside, $s\le\tau m$.** Since $v\ge e$, the probability is at most
  $$
  |B|\,\frac{\Lambda}{Z}\Pr(\mathrm{Bin}(m-e,p)\le\tau m).
  $$
  In fact $r^{v-e}\Pr(\mathrm{Bin}(m-v,p)\le\tau m)$ forces $v-e$ specified additional trials to be absent in the larger binomial. Below $t_c$ by a fixed small margin, $\Lambda/Z$ is exponentially small. From that margin upwards, the binomial tail is exponentially small. Shrink $\epsilon$ to absorb $|B|$.
* **New word outside, $s>\tau m$.** Up to a small fixed margin above $t_c$, this is at most $e^{\rho k}\Pr_t(s>\tau m)/Z$, exponentially small for sufficiently small $\rho$. Between that margin and $t_1$, $\Lambda$ is exponentially large. At $t\ge t_1$ use the exterior comparison at $t_1$.

The reverse stationary crossing has the same probability. Boundary mass controls all local moves by the annulus estimate below $t_1$ and the same comparison above it, using the exterior calculation with radius $\epsilon/2$. This gives a single high-probability event with exponential constants uniform in temperature.

**Changing the interactions.** The proof tolerates auxiliary replicas with row strengths $\beta_i\ge0$ satisfying $\sum_i|\beta_i-\beta|=o(k)$ for some common scalar $\beta$ per replica, uniformly along the ladder. Keep the signs and rows fixed and keep the target replica unchanged. The change in log unnormalized Gibbs weight is at most this sum in the exponential Hamiltonian parametrization. Normalized probabilities change by factors $e^{o(k)}$. Given a word, couple the two selections with common uniforms. The mean number of differences is at most twice the sum by the Lipschitz bound on $1-e^{-2\beta_i}$. The probability of a fixed positive fraction of $k$ changes is exponentially small by a Bernoulli tail bound. Apply the preceding two **stationary joint events** with cutoffs $\tau\pm\zeta$ still strictly in the gap. This avoids comparing the kernel redraws under different selected sets. It covers turning off $o(k)$ checks of bounded strength.

**A concrete change of Hamiltonian that also fails.** At the window temperature add a whole second ladder with unnormalized weights

$$
r^{(1-\theta)(v-e)+\theta(H_+-H_-)},\qquad 0\le\theta\le1 .
$$

This ends at the independent signed product law. Use affine CSW with the original parity checks at strength $(1-\theta)\beta$ and a singleton check for each raw incidence at strength $\theta\beta$, asking for 0 for positive incidences and 1 for negative ones. The singleton energy differs from $H_+-H_-$ only by a constant. Allow exact independent refreshes at the product endpoint.

For $0\le\theta\le\alpha/\log k$, the log weight changes by at most $C\alpha k$ uniformly in the word. Use the same two stationary joint events as above, counting **only retained parity checks**. Their conditional selection probabilities change by $O(\theta)$, so the count coupling is unchanged. The additional singleton constraints affect the conditional redraw, but the new word and the retained checks still have the stationary joint distribution. Choose $\alpha>0$ small enough that the density ratio $e^{2C\alpha k}$ fits within all the original exponential margins.

For larger $\theta$, with high probability every word outside $B$ has $H_+-H_-\ge c_2 k\log k$ for a fixed $c_2>0$. For a fixed such word, condition on the lengths. The mean is at least a constant times $\epsilon k\log k$ since $\delta<1/2$ and lengths differ by at most two. The exponential moment of each signed row count is bounded by the corresponding independent-hit moment by the elementary symmetric average argument above. A bounded Bernoulli sum tail therefore costs $\exp(-\Omega(k\log k))$ even for distinct rows. Union bound over $2^k$ words. As $v-e\le2k$, each exterior weight loses a factor at most $\exp(-\Omega(\alpha k))$ relative to $\theta=0$. The original exterior sum relative to the center is $O_{\Pr}(1)$, and the center still has weight one. Thus exterior probability is exponentially small, enough for any stationary single-replica update here. This establishes uniform small flow along the whole interpolation, as well as the ordinary ladder. It uses a fixed window temperature on the interpolation.

### Why monitoring one replica does not remove the obstruction

The original argument using parity of the number in $B$ gives a valid joint lower bound. Joint TV alone need not control a single replica. The following change of initial law closes that gap.

Let $\Pi=\bigotimes_i\pi_i$, $N=\sum_i\mathbf1_B(x_i)$ and start with density $f=M^N/\Pi[M^N]$ relative to $\Pi$, for fixed $M>0$. This is another product law $\nu$. Each single-replica density ratio is at most $\max(M,1/M)$ independent of the ladder size. Exchanges preserve $\nu$ exactly. For any stationary substep $K$, let $(X,Y)$ have joint law $\Pi(dx)K(x,dy)$. Then

$$
\|\nu K-\nu\|_{\rm TV}
\le\mathbb E[(f(X)-f(Y))_+]
\le\Pr_{\nu,K}\{N(X)\ne N(Y)\}.
$$

The first inequality follows by taking the supremum of the signed difference on events of $Y$. The second uses positivity and the fact that $f$ depends only on $N$. Under $\nu$, a local crossing still requires a boundary word. A CSW crossing has exponentially small probability by the **single-coordinate** density bound and the stationary flow just proved. This covers ordinary single-site scheduling, parallel CSW draws with the prescribed coordinate conditionals, and stationary selections dominated by a polynomial sum of such proposals. A polynomial union bound handles the coordinates. The full density ratio may be exponentially large in the number of replicas, which is why applying that ratio to the original joint bottleneck would fail.

TV contraction and telescoping keep the chain within $o(1)$ of $\nu$ for exponentially many sweeps. If the target's stationary ball probability is $u$, its tilted probability is $Mu/(1-u+Mu)$. In the window, $u$ stays bounded away from 0 and 1 with high probability. Choose fixed sufficiently large or small $M$ so the difference exceeds $1/4$ by a constant, choosing the direction according to $u$. By convexity some deterministic initial state witnesses this marginal error at each such time. The same proof applies to an average of the target marginal over those sweeps. This is a **worst-start** result. It does not show slow convergence from a correctly weighted initialization, rule out global proposals, or imply failure of every data-dependent algorithm.

## How much information about the center is needed?

Let a supplied word be independent of the random design given $x_*,y$, with at most $\zeta k\log\log k/\log k$ wrong bits for fixed $\zeta<c/2$. Two synchronous majority passes over the **same** rows recover $x_*$ with probability tending to one. In each pass discard raw rows with repeated indices for voting only. Each remaining check votes for the value of each participant implied by the report and the current values of the other bits. Ties keep the current bit. Restore all rows for sampling. This is a side-information theorem. The side word serves as computational advice, outside the likelihood.

Here is a dependence check for reusing all the rows.

1. For a bit $i$, sign its first vote sum $S_i$ positively towards its true value. A row is usable and hits $i$ with probability $q=(1+o(1))\bar d/k$. Conditional on a usable hit, the mean vote before corruption is at least $(\log k)^{-\zeta/c+o(1)}$. This follows from the raw formula for the remaining $l-1$ sites, with collision error $O(L^2/k)$, uniformly in the two possible lengths. The mean after averaging the fixed sign positions gains the factor $1-2\delta$. The variance is $O(\log k)$. A bounded-summand Bernstein bound gives $\Pr(S_i\le4)\le\exp(-(\log k)^{1-2\zeta/c+o(1)})$. Thus the weak set $T=\{i:S_i\le4\}$ has at most $k/\log^4 k$ bits with high probability by Markov.
2. With high probability the maximum usable degree is $O(\log k)$ and no two bits share more than two usable rows. For the latter, union bound over pairs gives $O(k^2(L^2/k)^3)=o(1)$. For each $i$, delete all its incident usable rows when computing first scores of the other bits, and let $T_i$ be those with deleted score at most two. On the preceding event every erroneous first estimate other than $i$ belongs to $T_i$, and $T_i\subseteq T$. Conditional on the incidence indicators, lengths, usability and the nonincident rows, $T_i$ is fixed. Other positions in incident usable rows are independent uniform subsets across rows. On $|T_i|\le k/\log^4 k$ the per-row chance of touching $T_i$ is $O(1/\log^3 k)$. With degree bounded by $C\log k$, the probability of $\epsilon'\log k$ or more such rows is $\exp(-\Omega(\log k\log\log k))$ for each fixed $\epsilon'>0$. Union bound over $i$. This calculation conditions on the size of the deleted set, avoiding conditioning the incident positions on $T$ or on the shared-row event.
3. With all other bits correct, each incident usable row votes correctly except at the fixed corrupt positions. For a positive Chernoff parameter $s$, the moment bound for the negative signed score is
   $$
   \exp\{-mq[1-(1-\delta)e^{-s}-\delta e^s]\}.
   $$
   Maximize the bracket to get $g=1-2\sqrt{\delta(1-\delta)}$. For $\delta=0$ take a finite large $s$. Crucially,
   $$
   g-c=(\sqrt{(1-\delta)r_c}-\sqrt{\delta/r_c})^2>0.
   $$
   Since $mq\sim\log k/c$, choose $\epsilon'$ small enough to give a minimum ideal score above $2\epsilon'\log k$ for all bits with high probability. Step 2 changes each score by at most $2\epsilon'\log k$. Hence every second-pass vote is correct.

The procedure uses linear work in the incidences with ordinary arrays. Cap sampling attempts on a potentially wrong center. The unconditional error adds the recovery failure probability, which is only proved $o(1)$ here. Do not attach the oracle-center finite rates to this pipeline.

**A decisive limitation.** For independent sensor errors of probability $\delta>0$ the matched likelihood uses $t=1-2\delta>t_1$. Conditional on a typical error count the relative-mass calculation at $t_1$ above still holds, with strict margins under small changes of the fraction. It implies $\sum_{x\ne0}r(t)^{v-e}=o_{\Pr}(1)$ and hence a posterior point mass tending to one at the generating word. This remains true for random error counts by concentration. For $1/32$ corruption, the coexistence value $t_c\simeq0.45871144$ instead assigns error probability $(1-t_c)/2\simeq0.27064428$. Such a tempered likelihood can be deliberate, but a general noise-calibrated decoding claim would be misleading.


## Attempts to break the result

**Changing odd lengths to even breaks the original algorithm.** In the aligned raw design at $a=b=0$, randomize instead between neighboring even lengths of the same mean. Then $\mu(x)=\mu(\mathbf1\oplus x)$ exactly. The interior estimates are unchanged, so each end ball carries mass $\exp(1)+o_{\Pr}(1)$ before normalization. The middle has mass $1+o_{\Pr}(1)$ by the central shell calculation and thinning domination. Thinning puts negligible mass in either ball by the rank-independent per-word bound, and the single ordered branch has negligible mass in the opposite ball by the product tail. Testing the opposite ball gives a TV lower limit of $\exp(1)/(1+2\exp(1))=0.422318798\ldots$ in probability. Adding a reflected ordered branch fixes this symmetry. This is a counterexample to dropping oddness, outside the stated ensemble.

**Exact small fixture.** [sample.py](sample.py) enumerates all 32 words and 1,024 retained sets of a deliberately inconsistent five-bit matrix with repeat hits. The [saved fixture](fixture.txt) gives TV 0.17486 against the posterior. Omitting negative rejection changes the law by 0.09955. Fifty thousand actual draws were 0.00804 from the intended approximation. There were 6,483 rejection restarts and 12,031 inconsistent solves, all charged. The check tests implementation fidelity on a hard small input.

**Time and failures.** The [24 runs](trials.csv) use four shared matrices per setting with 64 outputs each. Each matrix has 1/32 disagreement. The rank sampler retries deficient sets. The radius-two sampler uses exact unnormalized shell masses through two, and a mass-one ordinary thinning law with the same inconsistency fallback. All three get the true reference, temperature, signs and rows. No pilots or fitted phase weights were used. Totals include regenerated input, setup, all failed attempts, solves and output counts. The signed implementation enumerates marked-row tables, which makes setup expensive. These are small, single-process Python runs, separate from the error proofs.

| Setting | Arm | Setup s | Total s | Solves | Restarts | Draws 3–32 flips from center / 256 |
|:---|:---|---:|---:|---:|---:|---:|
| 512 raw | Rank | <0.001 | 3.30 | 257 | 1 | 0 |
| | Radius two | 0.415 | 1.55 | 87 | 0 | 0 |
| | Signed | 1.463 | 2.64 | 83 | 3 | 10 |
| 1,024 distinct | Rank | <0.001 | 13.58 | 256 | 0 | 0 |
| | Radius two | 1.133 | 5.83 | 93 | 0 | 0 |
| | Signed | 3.520 | 8.70 | 104 | 0 | 3 |

Radius two was fastest in both runs. At 1,024 distinct bits its TV lower bound exceeds the signed upper bound. At 512 signed raw bits the bounds overlap. The observed shell counts are diagnostics only. The interval calculation is the evidence for the large-instance accuracy comparison. There is no general speedup claim.

**Recovering the supplied reference.** In [384 seeded trials](anchors.csv) the same starting word was given to a 10%/90% split of the rows, one full pass and two full passes. With $\mathrm{round}(0.1k/\log k)$ wrong bits, exact recoveries were 1, 114 and 187 out of 192 across 512, 2,048 and 8,192 bits and both designs. With $k/4$ wrong bits all three scored 0/192. The three rules and the split were fixed for the runs. The stronger proof for reusing all rows was developed after seeing the poor split result. These are simulation outcomes, with no extrapolation to unsupplied centers. The comparison costs 63.91 seconds including input and failures. The previous timing table excludes this separate stage.

## Priority and publication judgment

* **Closest published conceptual rival.** [Helmuth, Jenssen and Perkins, *Annales de l'Institut Henri Poincaré B* 59 (2023), Theorems 4–6](https://arxiv.org/pdf/2006.11580#page=8) already combine critical phase weights, efficient sampling and slow Swendsen–Wang on random regular graphs for large $q$. Their [published paper](https://doi.org/10.1214/22-AIHP1263) makes the broad separation an established contribution. [Borgs et al.](https://arxiv.org/abs/1909.09298) give the related all-temperature Potts result on tori. [Galanis and Štefankovič](https://arxiv.org/pdf/2611.08416#page=8) develop within-phase dynamics and phase selection. The present algebraic thinning and signed correction exploit a different structure.
* **Direct algorithmic rivals.** [Zhou et al., Appendix B and Proposition B.2](https://arxiv.org/pdf/2609.40345#page=33) allow arbitrary output on rank failure. [Piveteau, Quek and Franco Garrido, §5.2, Algorithm 3](https://arxiv.org/pdf/2610.03566#page=33) repeat until full rank. The relevant approximation guarantees average over independent uniform signs. Our lower bounds concern deliberately biased residuals. They do not contradict those guarantees. [Goldberg and Jerrum](https://arxiv.org/abs/1006.5234) explain the worst-case complexity of binary matroid and code enumerator approximation. An average-case guarantee for a particular ensemble leaves that difficulty intact.
* **Mixing.** [Hangleiter, Ju and Vazirani, Theorem 3 and discussion](https://arxiv.org/pdf/2510.08446#page=8) establish a CSW bottleneck on the three-spin Curie–Weiss model and explicitly ask about tempering. [Bhatnagar and Randall](https://arxiv.org/abs/1508.04521) already establish schedule-independent torpid tempering on mean-field Potts and show that changing the distributions can help. [Woodard, Schmidler and Huber](https://www2.stat.duke.edu/homeweb/scs/Papers/TorpidMixingTemperEJP.pdf) give general spectral-gap obstructions. [Rudzis](https://arxiv.org/abs/2612.04551) obtains polynomial relaxation on mean-field Potts with an alternative Gibbs family. The case worth staking out is a target-marginal lower bound for this sparse code with global affine redraws, including the interpolation to the signed product law. Claiming all tempering fails would overreach.
* **Inference.** [Ahn, Lee and Suh, Theorems 2–3](https://arxiv.org/pdf/1709.03670#page=5) already relate logarithmic parity arity to constant-rate recovery in noisy hypergraphs. [Kim and Chung, Algorithms 1–2 and §V](https://arxiv.org/pdf/2001.11775#page=8) study majority refinement, including reuse of queries in simulations. Voting and the reliability factor $1-2\sqrt{\delta(1-\delta)}$ have strong precedents. Here the role of the two-pass argument is to make the sampler usable with a nearby external estimate on this exact design. I found no reason to attribute the mathematical ingredients to a formal-math lab collection.

**Correctness.** The original proof survives the audit under its assumptions. The stronger signed, fixed-length, uniformity and marginal arguments above are proposed deductions. Their numerical checks do not substitute for further mathematical review. **Priority.** The plausible contribution is the combination of signed local corrections, quantifiable errors against oracle local competitors and a CSW marginal obstruction on the same sparse ensemble. I would make no general first-in-literature claim. **Usefulness.** This is a controlled stress test for inference algorithms. Unknown modes with no accurate side information, independent finite guarantees on a supplied matrix, and other extensive changes of the tempering path remain unresolved. **Fit.** Pursue for a specialist venue, with *Random Structures & Algorithms* the first choice. I would decline a leading general Bayesian methods submission on this evidence.

**Single next proof.** Close the loop from the signed product endpoint back to uniform by lowering its inverse temperature to zero, with independent refreshes on this product leg and ordinary exchanges around the resulting ladder. The loop connects the uniform hot end of ordinary tempering to both phases at the target. The argument above cannot control this new leg because its Hamming weight passes continuously through the chosen boundary. Prove or disprove polynomial target-marginal mixing for an optimized loop. It is a constructive competitor using exactly the same reference information.

**Falsifiers.** A polynomial worst-start target-marginal mixing guarantee inside the stated move class and window would contradict the obstruction. For the finite comparison, finding a shell pair outside its purported interval, or any two-flip oracle with mean error below 0.05222545 at 512 aligned raw bits, would defeat a central quantitative claim. A poor single matrix cannot refute a mean bound.

## Reproduction

Run from this directory using the Python standard library. The recorded interpreter was Python 3.14.10. [check.py](check.py) recomputes all 16 directed rows and eight prior endpoints, independently enumerates 18 signed second moments, checks exact affine CSW and exchange arithmetic including five parity-to-product settings, replays the tiny draw fixture and audits saved trial summaries. See [check output](checks.txt) and [time](check-time.txt). The final run took 10.4 seconds.

```bash
python3 -B check.py
```

Full reproduction follows. These commands overwrite only the named evidence files. Wall times vary. The [interval calculation](finite-time.txt) took 11.5 seconds and the [sampling runs](sample-time.txt) peaked at about 110 MiB. All scripts are single-process. The sampler uses floating point, unlike the directed finite comparisons.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
{ time python3 -B finite.py > bounds.csv; } 2> finite-time.txt
{
  python3 -B sample.py > fixture.txt &&
  python3 -B sample.py benchmark > trials.csv &&
  python3 -B sample.py anchors > anchors.csv
} 2> sample-time.txt
{ time python3 -B check.py > checks.txt; } 2> check-time.txt
```

