# Independent audit of evidence and sampling on a signed logistic forest

**Verdict.** The two core guarantees survive review. I get absolute natural-log evidence error below $2^{-181}$ at the implemented radius 24, and joint total variation below $2^{-55}$ before the hard tape cutoff. The latter becomes less than $10^{-6}$ with the stated cutoff, conditional on the separate upper-tail lemma. A tighter mean bound also allows radius **17** for the original $2^{-95}$ evidence target. This last result is an analytic variant. I left the reference unchanged.

[Exact checks](check.py) · [Saved transcript](checks.txt) · [Claim reviewed](../tree/README.md) · [Arithmetic reviewed](../tree/arithmetic.md) · [Elimination](../tree/tree.py) · [Primitives](../tree/arith.py) · [Decoder](../tree/tape.py)

## Scope and units

There are $1\le n\le2^{20}$ independent standard normal effects. Each edge of a simple forest carries one conditionally independent Bernoulli response with logit $\gamma_e+\sigma_{ei}X_i+\sigma_{ej}X_j$, signs $\pm1$, and $|\gamma_e|\le2^{20}$ in multiples of $h=2^{-40}$. Write $p(t)=(1+e^{-t})^{-1}$. In the likelihood multiply **all three** coefficients by $2Y_e-1$, giving factors $p(u_e(x))$ with signed offset and design $v_e$. The normalizer $Z$ includes the Gaussian normalization. The input field `off` is $\gamma_e/h$, while `log_evidence_scaled` is in units $2^{-512}$. These two integer conventions differ.

The target $P$ is the whole array of $B\in[1,64]$ independent posterior draws reported as integer floors $\lfloor X_i/h\rfloor$, $D=Bn$. The guarantee concerns the unconditional law of all labels, with
$$
 L=\min(43D+128,\ 2\,821\,772\,556)
$$
independent fair bits at most. It permits dependence among the returned rows. The continuous unrounded law would have TV one from any finite-support output.

I assume correct unbounded integer operations, sufficient storage, exact trapped decimal multiplication and an ideal source returning the requested independent words. I use the [clipped-mass upper bound and its finite certificate](../tree/frontier.md) as a lemma. The independent minimax lower bound, all-marginals extension and the authors' test program are outside this review. In particular the 12-bit gap depends on the separate lower theorem.

## 1. A sharper window uniform in the exterior parent

Let $a$ be the full posterior mode. Consider any component or an entire side of an edge cut with the opposite endpoint fixed to **any real number**. Write $\mu$ for the mean on this side. I obtain
$$
                       |\mu_i-a_i|<3.79.                              \tag{1}
$$

The negative log density has Hessian at least $I$, even after a linear tilt or fixing the parent. The [Brascamp–Lieb variance inequality, equation (1.3)](https://arxiv.org/pdf/1106.0709#page=2) bounds the second derivative of the log moment generating function along $v$ by $\|v\|^2$. Integrating twice gives $E e^{v^T(X-\mu)}\le e^{\|v\|^2/2}$. For an internal edge, $U=v_e^T(X-\mu)$ therefore has $E e^{\pm U}\le e$. Jensen applied to $1/(1+s)$ for each sign gives
$$
 E p(t+U)=p(t+\epsilon_e),\qquad |\epsilon_e|\le1.
$$
The score is $-x+\sum v_e(1-p(u_e(x)))$. Its expectation vanishes by Gaussian tails. Subtract the score at $a$ and take internal sigmoid secants $0\le w_e\le1/4$. For $\Delta=\mu-a$ restricted to the side this gives
$$
 (I+\textstyle\sum w_ev_ev_e^T)\Delta
    =-\sum w_e\epsilon_ev_e+b e_o,\qquad |b|\le1.
$$
Only the boundary score at the exposed vertex $o$ can change independently. It is the difference of two numbers in the same interval of length one. Take $b=0$ on an intact component.

Flip vertex signs recursively so each internal design becomes a difference up to sign. This works for every signing on a forest. Take row $r$ at $i$ of $(I+L_w)^{-1}$ in these coordinates. It is nonnegative by the minimum principle and sums to one. Root at $i$, denote $r_i=\rho$, and for each child $c$ of $u$ put $F_c=\sum_{j\in T_c}r_j$. Summing the equations over $T_c$ gives $F_c=w_{uc}(r_u-r_c)$. Hence $r_o\le\rho$ and
$$
 |\Delta_i|\le W+\rho,\qquad W=\sum_c F_c=\sum_j r_j\operatorname{dist}(i,j).
$$
Zero-mass branches drop out. If $W=0$ the claim follows directly.

**The improvement comes from retaining the entire downstream mass.** For $F_c>0$ put $t_c=r_c/F_c$. Now $r_u/r_c\ge1+4/t_c$, and $g(t)=\log(1+4/t)$ is convex. Telescope log ratios along the paths, and maximize entropy on the remaining $n-1$ sites with $\rho$ fixed. The two bounds give
$$
 \sum_c F_c g(t_c)
 \le \sum_j r_j\log(\rho/r_j)
 \le (1-\rho)\log\frac{(n-1)\rho}{1-\rho}.                          \tag{2}
$$
In particular Jensen and $\sum F_ct_c=1-\rho$ imply $W\log(1+4W)\le\log n$, an $O(\log n/\log\log n)$ bound without the numerical size cap.

For the finite claim use the tangent at $1/4$, $g(t)\ge A-Kt$ where $A=\log17+16/17$, $K=64/17$. Set $s=\rho/(1-\rho)$, $c_0=21/2$. Substituting $\log s\le c_0s-1-\log c_0$ in (2) yields
$$
 A(W+\rho)\le (1-\rho)[20\log2-\log c_0-1+K]+\rho(A+c_0)<3.79A .
$$
Both endpoint inequalities follow from $\log2<0.69315$, $\log17>2.83$, $\log c_0>2.35$. This proves (1), including the parent charge.

**Computed centers.** Removing a minimum-degree vertex leaves at most one later neighbor. Each exact scalar mode lies in $[-d_i,d_i]$ and its score decreases at rate at least one. With adjacent coordinate errors $D_j$, displacing the trial root by $r$ loses $r$ in the prior score and gains at most $\sum_j\min(1,(D_j-r)_+/4)$ from the edges. This follows by absorbing the vertex sign into the direction of comparison and using monotonicity and the $1/4$ slope bound. The reverse displacement gives the other inequality. The scalar evaluation error below $2^{-476}$ justifies the bisection sign outside its $h$ stopping band and distance below $2h$ upon early exit. Otherwise the low bracket endpoint is within $h$.

Earlier vertices already within $r+2h$ contribute at most $d_{\max}h/2$. The later neighbor contributes at most one on the first sweep, then at most $(A_{\rm prev}-r)_+/4$. Thus take $r=1+d_{\max}h/2$ first and $r=A_{\rm prev}/5+d_{\max}h/2$ thereafter. Four sweeps and nearest-integer rounding give
$$
 |c_i-a_i|\le\tfrac12+5^{-3}+(2+d_{\max}/2)h\sum_{k=0}^3 5^{-k}<0.51 .
$$
Also $|c_i|\le d_i$. Every window of radius $R$ has mean margin exceeding $R-4.30$ uniformly in the one boundary value. None of these estimates assumes that the mean of an arbitrarily tilted law stays in that window.

## 2. A stronger bound on the mixed integrals

The coarse step is $1/m$ where $m$ is the least power of two at least $16+d/32$, with $d$ the original degree. The fine step is $h$, shifted to cell midpoints. Both start as full infinite lattices. All coarse endpoints in the box get full weight. For a single real coordinate, all others fixed, the Gaussian at imaginary height $b$ costs $e^{b^2/2}$ in modulus relative to the real integrand. A real tilt costs one. Each edge costs at most $\sec(b/2)$ because $|1+t e^{ib}|\ge(1+t)\cos(b/2)$ for $t\ge0$, $|b|<\pi$. Gaussian decay is uniform on the strip for the fixed tilt and neighbors.

Apply [Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16) to the translated scalar integrand. For reciprocal spacing $m'\ge m$ the relative error is at most
$$
 \frac{2 e^{b^2/2}\sec(b/2)^d}{e^{2\pi b m'}-1}<2^{-203}.             \tag{3}
$$
Use $b=2$ for isolated sites. Otherwise $b=5/4$, $m\ge32$, $d\le32(m-16)$ and $\log\sec(5/8)<0.211$ by the cubic truncation in $(5/8)^2$ of the cosine series. Thus $2\pi b m-b^2/2-d\log\sec(b/2)>205\log2$ at $m=32$ and its lower bound increases thereafter. Bounding the denominator below by half its leading exponential proves (3). The per-site log error is below $2^{-202}$.

Positivity lets one integrate or sum these comparisons in any order. For up to $n$ variables this costs $2^{-182}$ in log units, also with a real tilt. Apply the result to the ratio of a tilted integral to the untilted one, using the **continuous** means. For the untilted mixed law the union bound at margin $s=R-4.30$ gives outside mass
$$
             \tau\le 2n\exp(-s^2/2+2^{-181}).
$$
For $R=24$ this is below $2^{-258}$. For $R=17$ it is below $(7/8)2^{-95}$ since $s^2/2-2^{-180}>116.2\log2$ and $(8/7)^5<2$. The log charge is at most $\tau/(1-\tau)$. This is a relative integral statement even for an astronomically unlikely fixed parent. It applies also to a disjoint collection of cut subtrees with one boundary apiece, using their combined size. It gives no TV comparison of real and atomic measures.

## 3. What the messages actually approximate

For a nonroot $i$ and parent value $y$, let $P_i(x,y)$ be their sigmoid factor and $p_i^0=P_i(c_i,c_{\rm parent})$. At a root take both as one. Write $w_i(x)$ for the actual coarse integer weights divided by $S=2^{512}$, $W_i=\sum_x w_i(x)$, and $a_i^*$ for the computed peak log ordinate. Define exact functions of those **computed positive weights**
$$
 M_i(y)=\sum_x\frac{w_i(x)}{W_i}\frac{P_i(x,y)}{p_i^0},\qquad
 G_i(x)=e^{-x^2/2}\prod_{j\text{ child of }i}M_j(x).
$$
The following recursive scale makes the cancellation explicit,
$$
 C_i=\left(\prod_j C_j\right)\frac{e^{a_i^*}W_i p_i^0}{m_i\sqrt{2\pi}},
 \qquad
 C_iM_i(y)=\frac{\prod_j C_j}{m_i\sqrt{2\pi}}\sum_x e^{a_i^*} w_i(x)P_i(x,y). \tag{4}
$$
In the product of root scales, the logarithm includes exactly one vertex term and one log center factor per edge. An outgoing normalizer has disappeared before any error is propagated. This avoids charging its relative error twice at every generation.

### Integer and interpolation audit

* **Scalar values.** Put $\xi=1/S$. For nonnegative $x<400$ the 90 nested steps for $e^{-x/1024}$ stay in $[0,1]$, with fresh error at most $2\xi$ and contraction at most $1/2$. Squaring ten times bounds the error by $1024(2^{-91}/91!+4\xi)+1023\xi<2^{-498}$. Setting the answer to zero above the cutoff is also safe. The logarithm uses $2\operatorname{atanh}v$ for $0\le v\le1/3$. Flooring the square costs at most $2\xi$ including argument error. Odd powers stay within $5\xi$ by the $1/9$ contraction, so the 170 terms and remainder cost at most $2040\xi+2/(341\cdot3^{341}(1-1/9))<2^{-500}$. In `logint` all integer inputs are below $2^{1200}$. The sigmoid and its log use $e^{-|u|}$, exact complementation or $\min(u,0)$ and cost below $2^{-496}$ each. This proves the score bound above. The checker independently encloses $\log\sqrt{2\pi}$ using Machin's identity, alternating arctangents and $-\log(1-x)=\sum_{k\ge1}x^k/k$ with geometric remainder. The stored constant's absolute error is below $2^{-249}$.
* **Extreme logits.** With $p=p(u)$, $q=1-p$ and $t\ge0$, the relative factors at $u+t$ and $u-t$ are $1/(p+qe^{-t})$ and $e^{-t}/(pe^{-t}+q)$. The code implements both with the requisite powers of $S$. At most $2^{31}$ multiplications with flooring add less than $2^{-466}$ error to $e^{-t}$, including the step error. The exact denominators and nonconstant numerator are at least $e^{-48}>2^{-70}$. Perturbing them by at most $2^{-465}$ and flooring the ratio gives relative error below $2^{-390}$. Thus the knot logs after positive weighted summation and the two `logint` calls err by less than $2^{-387}$. No evaluation divides by an underflowed $p_i^0$.
* **Signs and indexing.** With $K=6144$, zero insertion in the packed branch puts every child weight at its index on the $1/128$ grid. Reversing the edge table in the packed integer product puts $\sum_l w_l v_{l+j}$ at high-to-low index $2K-j$. Each digit is below $6145\,2^{513+583}<10^{360}$. Precision and exponent limits exceed all $360(3K+1)$ digits, with rounding trapped. In the direct branch the parent index advances by $m/128$. Reversing weights changes the child sign and reversing the resulting vector changes the parent sign, both about the chosen centers. The center logit already includes the signed center contributions. The downward pass only reverses the child grid, with the signed parent value included in its new logit.
* **Log interpolation.** On $q+1$ equally spaced knots, $q=64$, the cardinal absolute sum is at most $2^q$. After omitting one node the sorted distances in knot units are at most $1,\ldots,q$, since at least $k+1$ nodes lie within $k$ of a point in the panel. The full product of distances on a panel of width $\delta$ is therefore at most $\delta^{q+1}q!/q^q$. The real remainder formula and Cauchy estimate give interpolation error at most $M(q!/q^q)(\delta/a)^{q+1}$ for a disk bound $M$ at radius $a$ about each point. For positive derivatives one may subtract the real center value.
* **Why the disk bound survives elimination.** At complex displacement $z$ with $|z|\le2$, each edge ratio relative to its real value has modulus between $e^{-2}$ and $e^2/\cos1$ by real log slope one and the strip estimate. Its argument lies between 0 and the signed imaginary displacement. For every summand of one outgoing message this sign is common. A projection onto the sector bisector bounds the modulus of the positive average from below by $e^{-2}\cos1>1/16$, and from above by 16. The continuous log branch from the center thus varies by less than $\log16+2<5$. Taking $\delta=1/2$, $a=2$ gives $5(q!/q^q)4^{-65}<2^{-215}$. Subsampling at coarser spacings costs no interpolation. The finer evaluations clear $64!$ and the rescaling denominator to power 64 exactly, then floor once. The Gaussian log term is dyadic and exact.

Consequently the uniform log error **against $G_i$ above** is bounded by
$$
     \eta_i=d_i(2^{-215}+2^{64}2^{-387})+\xi<2^{-194}.                  \tag{5}
$$
This bound never interpolates a recursive error estimate.

### Positive comparison and evidence

Before adding the floor, use the exact exponential of the locally evaluated log minus $a_i^*$. Its sum is at least one because a peak is present. The additional absolute error per entry, including the protective floor, is below $2^{-319}$. **At a common parent value**, $\max_x P_i(x,y)/\min_x P_i(x,y)\le e^{48}<2^{70}$ by the log slope over the child interval. This saves an entire factor $e^{48}$ over comparing two points with independently changing parents. With fewer than $2^{23}$ terms the relative sum error is below $2\cdot2^{23}2^{-319}2^{70}<2^{-224}$. This holds even for the conceptual sum with an exterior parent beyond the table. The program itself only queries a parent in its window.

Replace $e^{a_i^*}w_i$ in (4) by $G_i$. This costs at most $\eta_i+2\cdot2^{-224}$ in log units. The resulting sum integrates the actual child products $C_jM_j$ positively. By induction the log errors from their true coarse subtree integrals simply add, uniformly in $y$. Finally the elementary log scale errors cost below $2^{-240}$ per vertex including its possible edge. Using $\sum d_i\le2n$ instead of charging every vertex the maximum degree gives
$$
 E_{\rm arith}\le2n(2^{-215}+2^{64}2^{-387})+
 n(\xi+2\cdot2^{-224}+2^{-240})<2^{-192}.
$$
Combining with (3) and truncation at 24 proves
$$
 \left|\frac{\texttt{log\_evidence\_scaled}}{S}-\log Z\right|
    <2^{-182}+2^{-192}+2^{-257}<2^{-181}.                            \tag{6}
$$
At radius 17 the truncation term can be replaced by $(16/15)(7/8)2^{-95}$, still sufficient for $2^{-95}$ overall. The packing lengths and panel counts scale with the radius, and all magnitude bounds only improve. This is a sufficient radius, without an optimality claim.

## 4. From continuous samples to the actual labels

### Pay the reporting discrepancy once

Use the normalized **joint** fine midpoint model on the box as an intermediate law. For any one scalar density $f=e^\ell$ conditional on all other coordinates, $0\le-\ell''\le\Lambda=1+d/4$. Integration by parts gives $E_f(\ell')^2=E_f(-\ell'')$ and $\int|f''|\le2\Lambda$. The midpoint error on a cell is at most $h^2/8$ times the integral of $|f''|$ there, by integrating the second-order remainder on the two half-cells. Keep the integer label during each coordinate replacement. The bound is uniform given any other coordinates, including earlier midpoints. Telescoping the unnormalized label measures, each previous step has increased the total mass by at most a factor $1+\Lambda_i h^2/4$. Hence the full-lattice $L^1$ error relative to the true normalized batch is at most
$$
 \exp\!\left((D+B|E|/2)h^2/4\right)-1<\tfrac25\,2^{-54}.
$$
Remove the outside labels, charging the true outside probability below $2^{-252}$ by (1). The total mass of the retained fine measure differs from one by less than $2^{-174}$, by (3) and truncation applied to each row. This last estimate lets us halve the leading $L^1$ bound in TV, giving less than $2^{-54}/5+2^{-174}+2^{-252}$.

### Condition on the right point

Reverse removal order is parent-first, including when components interleave. In the exact **fine** reference a reported label $k$ fixes $y=(k+1/2)h$ exactly. All strict descendants of the current node are still unvisited. Given the prefix, its branch has just one boundary edge, or none at a root. At each candidate $x$, condition its child subtrees on $x$ and replace their fine sums by coarse sums. The two comparisons through the continuous subtree integrals cost together below $2^{-180}$ in log units by §2. The arithmetic comparison in (4) adds below $2^{-192}$. The scales $C_j$ multiply the entire conditional by a constant independent of $x$. This gives a pointwise comparison up to a common scale **before** introducing the current site's floor.

In `_Node.given`, the current parent factor is
$$
 E(x)=P_i(x,y)/P_i(c_i,y),
$$
or one at a root. The denominator here changes from the center-center constant in the upward message. It cancels under normalization at this particular $y$. In `Forest.draw`, $H=S/2^{40}$ and `H*row[parent]+H//2` represents exactly $Sy$, including for negative labels. The row is written at the original vertex index. No approximation to a true continuous conditional given previous **bins** is assumed.

### Polynomial positivity and its limit

Let $J$ be the least power of two at least $(d+16)/4$ and $\delta=1/J$. The stored downward knots have step $\delta/64$. Write $A$ for the computed maximum log $G_i$ there. The function to compare pointwise with the polynomial, up to scale, is
$$
                B_+(x)=\big(e^{-A}G_i(x)+2^{-320}\big) E(x).
$$
For real $x_*$ on the panel and $z$ within $2\delta$ of any panel point, the real displacement from $x_*$ is at most $3\delta$. The prior costs at most $e^{3\delta(d+24)+2\delta^2}$ in modulus. Each message or edge costs at most $e^{3\delta}\sec(\delta)$ by positivity of the real weights. Using $\log\sec\delta\le4\delta^2$ for $\delta\le1/4$ gives
$$
 |B_+(z)|/B_+(x_*)\le\exp(3\delta(2d+25)+4d\delta^2)\le e^{24}<2^{35}.
$$
Indeed $\delta\le4/(d+16)$ makes the exponent at most $24-84/(d+16)+64d/(d+16)^2$. The real panel ratio is at most $e^{\delta(2d+24)}<2^{12}$. Both comparisons hold term by term, including the floor.

The exponential input error from (5), the absolute exponential calculation error divided by the floor and the edge ratio error total below $2^{-176}$ relatively at a knot. With the looser circle factor $2^{42}$, the interpolation and perturbation estimates give
$$
   2^{42}(64!/64^{64})2^{-65}+2^{64+12}2^{-176}<2^{-99}
$$
relative to $B_+$ throughout. This proves positivity. A fine midpoint lies within $h$ of a maximizing knot. The real log slope bound $2d+24$ and (5) imply that $e^{-A}G_i$ has summed fine mass at least $1/2$ in grid units. Since $\max E/\min E<2^{70}$, the floor adds relative mass below $2\cdot2^{46-320+70}<2^{-200}$. Combining the three errors and normalizing costs below $2^{-97}$ in one-site TV. For example relative pointwise error $u<1$ costs at most $u/(1-u)$ in TV, and a nonnegative addition costs at most its relative total mass. Sequential coupling charges at most $D$ such errors.

**A stronger pointwise assertion is false.** At a single isolated Gaussian vertex, compare the last positive cell with the first nonnegative cell. The unfloored midpoint ratio is $\exp(-288+12h)<2^{-414}$. The computed ratio exceeds $2^{-321}$ by the exact cell sums in the checker. This exceeds the unfloored ratio by a factor above $2^{93}$. Any proof applying uniform relative interpolation error to the unfloored density in this step would fail. The stated algorithm survives because it charges the added mass separately.

### Exact sums and boundary conventions

Each panel contains $N=2^{40}/J$ cells with interpolation coordinates $(2l+1)/a_0$, $a_0=2N/64$. Put $S_j(k)=\sum_{l<k}(2l+1)^j$. Expanding $(2l+2)^{j+1}-(2l)^{j+1}$ about $2l+1$ and telescoping gives
$$
 (j+1)S_j(k)=2^j k^{j+1}-\sum_{r=j-2,j-4,\ldots\ge0}\binom{j+1}{r}S_r(k).
$$
By induction the coefficient denominators divide $(j+1)!$. Thus `cumulative` clears them with $65!$ and `at` divides exactly. Full and partial panel sums share the same $64!a_0^{64}$ multiplier in nodal units. The signed cardinal coefficients cause no sign risk after the positivity proof.

Let $T$ be total integer mass and $U$ a prefix mass. At address $a$ in range $r$, $rU\le(a+1)T-1$ is equivalent to $\lfloor rU/T\rfloor\le a$. Both binary searches take the **last** satisfying boundary, safely skipping zero-width parts. For local cell $l$ in panel $j$ the returned label is $(c_i-24)2^{40}+jN+l$. It denotes a cell's left endpoint in units of $h$. The upper endpoint of the box is excluded.

## 5. A single TV charge for tape padding

On an unlimited tape, conditional on a prefix, the local address is uniform and the range is determined by the prefix. Appending fresh low bits multiplies the range by a power of two to enter $[2^{128},2^{129})$. The code can also keep an already large range unchanged. Subtracting the left boundary in the selected part restores conditional uniformity. Each probability differs from the computed probability by less than $1/r$ since it is a difference of two floored boundaries. Half the sum of absolute errors costs at most $48\cdot2^{40}/2^{129}$ per site. For the unlimited-tape law $q$ we therefore have
$$
 \operatorname{TV}(q,P)<
 2^{-54}/5+2^{-174}+2^{-252}+D(2^{-97}+48\cdot2^{40-129})<2^{-55}.     \tag{7}
$$

Every output prefix identifies one consecutive set of binary addresses at a common depth. Appending bits refines that interval in order and each selected part is consecutive. A full label array determines the complete prefix history uniquely, even if some laws coincide. Thus each output has one half-open interval of length $q_j$, possibly empty. Padding with zeros in the middle of any refill is the uniform input grid $k/2^L$, $0\le k<2^L$, with terminating expansions. If $q_L$ is its output law, $(q_L)_j\ge q_j-2^{-L}$.

There is a direct comparison to the target, avoiding a second TV charge. For each label array,
$$
 (P_j-(q_L)_j)_+\le (P_j-q_j)_++\min(P_j,2^{-L}).
$$
Sum and apply (7). By the separate [upper-tail lemma](../tree/frontier.md) the second sum is at most $Q_{D/2+1}(L\log2-D\log(\sqrt{2\pi}/h))+Dh^2/4$, with $Q$ the unit-rate gamma survival function. Its hypotheses hold by the posterior Hessian bound and independent target rows. At the large cap this bound increases with $D$ by gamma addition and the decreasing argument. The [finite certificate](../tree/frontier.py) at $D=2^{26}$ gives less than $10^{-6}-10^{-10}$. At $43D+128$ the argument exceeds $D+88$. The exponential Markov bound at $1/2$ gives $2^{D/2+1}e^{-(D+88)/2}<10^{-17}$ for the gamma term. Adding $Dh^2/4$ and (7) suffices in either case. The cap applies to requested fair bits, including the first refill. Zero padding uses no additional randomness.

## 6. Independent attempts to falsify the result

Run the full audit in this directory with Python 3.11 or later and its standard library. The saved results are [checks.txt](checks.txt).

```bash
python3 -B check.py
```

The checker imports only the three reference implementation modules from the adjacent tree directory. It uses exact integers, rational enclosures and fixed inputs throughout. The finite checks exercise identities and fragile code paths. The analytic estimates above supply uniformity.

**A closed evidence bracket on a signed path.** Put $C=2^{20}$. The three signed logits after absorbing the middle observation of zero are
$$
 -C+X_0-X_1,\qquad 2+X_1+X_2,\qquad -C-X_2-X_3.
$$
Replace the outer sigmoids by their upper envelopes $e^u$. Completing the Gaussian square shifts the mean to $m=(1,-1,-1,-1)$ and contributes $e^{-2C+2}$. The middle logit is now centered symmetric and its sigmoid integrates to $1/2$. Relative to this tilted integral the two replacements lose at most $4e^{-C+3}$ in mass. Indeed the remaining factors are $1/(1+e^u)$, their product deficit is at most the sum of the two exponentials, each has shifted expectation $e^{-C+3}$, and the middle factor is bounded by one. Thus
$$
           0\le -2C+2-\log2-\log Z<2^{-300}.
$$
This bracket uses neither the grid nor the supplied logarithm routine. A scaled log evidence outside the bracket expanded by $2^{-95}$ would refute the original guarantee. The checker uses $2^{-181}$ instead.

The tilted root has mean $-1$ and variance one. The conditional at vertex 2 for a fixed root has weight proportional to $\phi(u)E p(u+V)$ after centering, with $V$ standard normal. Reflection shows that its probability on $[-1,1]$ in centered coordinates equals the standard Gaussian probability. The root and conditional checks square this integral and enclose it by the alternating exponential series and the independent $\pi$ bounds. For vertex 1 given a centered parent midpoint $y$, the two symmetric midpoints $\pm u$ with $u=(1+h)/2$ have odds
$$
             \frac{p(y+u)}{p(y-u)}=\frac{1+e^{-y+u}}{1+e^{-y-u}}.
$$
These are identities for the outer-exponential model. At the tested parent values and central child points the remaining rare-edge corrections are negligible. For vertex 2 the fixed root is $-1+h/2$, so the second outer exponential has mean at most $e^{-C+3}$ under the tilt. For vertex 1 the only remaining rare edge integrates against $X_0\sim N(1,1)$ at $|X_1+1|<1$, giving mean below $e^{-C+4}$. The same product-deficit argument suffices. At both tested parents replacing the midpoint by its left endpoint changes the reference odds by more than $2^{-50}$, well above the $2^{-80}$ tolerance. A separate call trace checks that the actual draw passes each returned parent's midpoint. The all-zero word forces a partial final refill of 44 bits and uses exactly 300 bits.

**Two incoming messages at moderate logits.** The second fixture uses a fork rooted at vertex 2. First observe success at $X_0+X_2-2$, then take the two possible outcomes at $X_1+X_2$. Their evidences must sum to the single-edge evidence $e^{-1}/2$. Indeed $p(t)=e^tp(-t)$ and tilting the Gaussian by $X_0+X_2$ shifts both endpoints by one. The remaining sigmoid then has a centered symmetric argument. The success branch must weigh more, since the two success probabilities after integrating the leaves are strictly increasing functions of the same root, giving positive covariance, and the second success alone has probability $1/2$. Weighting the branch root laws by their evidences restores the single-edge root law. After the same Gaussian tilt, reflection of both centered endpoints shows that its probability on $[0,2)$ equals the standard normal mass on $[-1,1]$. This checks the accumulated log scales and the root distribution separately.

**Other adversarial checks.** All 16 sign, response and endpoint encodings are tested, together with cycle and duplicate rejection. A single displaced nonzero weight at an extreme logit makes the direct strided message affine to far better than the checked $2^{-384}$ at all 6,145 outputs. The path exercises packed multiplication. The checker compares 650 first differences of prefix polynomials against individual monomial values and 14 selected boundary addresses against a closed quadratic sum on two panels. A separate construction partitions the **absolute** unit interval for four adaptive choices, including zero weights, without the decoder's local register. It compares all words at caps 0, 1, 5 and 10 and probes both sides of dyadic boundaries at five larger caps. All 2,269 comparisons passed.

A positive-width gap or overlap in the interval construction, an admissible prefix violating the local mass estimate or an eligible likelihood outside (6) would falsify the corresponding proof. Finding a sampler between the claimed minimax threshold and the implemented cap would improve this construction's budget. It would leave both core upper bounds intact.

## 7. Priority, utility and publication

**Correctness.** I found no fatal mathematical or indexing error in the five audited files. The floor counterexample limits the interpretation of pointwise accuracy. Compare actual positive subtree sums after restoring scales, and compare the final polynomial to the floored function. Only the joint reporting step connects the midpoint model to the posterior.

**Priority.** The closest statistical precedent I found is [Ogden's sequential reduction, especially §§3.4–3.5](https://arxiv.org/pdf/1312.1903#page=7), which already exploits sparse mixed-model dependence and stores interpolated functions after elimination. [Noorshams and Wainwright](https://www.jmlr.org/papers/v14/noorshams13a.html) give quantitative convergence guarantees for continuous-state messages using stochastic orthogonal expansions. For random-bit accounting, [Han and Hoshi](https://doi.org/10.1109/18.556116) use interval refinement and [Draper and Saad](https://www.cs.cmu.edu/~fsaad/assets/papers/2026-DraperEtAl-SODA.pdf#page=1) obtain near-entropy expected cost by online randomness recycling. [Saad et al.](https://arxiv.org/abs/2001.04555) address optimal approximation under a probability precision constraint. The credible distinction here is simultaneous uniform log evidence and joint reported-law control with a hard batch budget, for arbitrary degrees and extreme offsets in this specific model. These sources establish significant overlap. This search does not establish priority for the combined result.

**Usefulness.** The proof charges ordering, four mode sweeps, both grids, interpolation, message assembly and conditional evaluation. With fixed precision and the stated domain, sorting and centering take $O(n\log(2+n/h))$ heap or scalar operations. The two tables together have $O(n)$ entries because $m_i,J_i=O(1+d_i)$ and $\sum d_i<2n$. Each upward edge queries a fixed 6,145 parent values. The conditional pass uses $O(Bn)$ operations at the fixed degrees and precision including the label search. These counts suppress large integer costs. A degree-one vertex alone stores 49,153 downward ordinates. A maximal hub requires $48\cdot64\cdot2^{19}+1=1\,610\,612\,737$ ordinates. No maximum-size run or practical speed advantage is claimed. Cycles, repeated observations and unknown offsets require fresh proofs.

**Publication judgment — pursue for a specialist venue.** The strongest next proof would turn the fixed constants into a precision-dependent bit-complexity theorem for the same elimination and sampler. Bound deterministic time and peak storage jointly in $n,B$, requested log-evidence tolerance, reporting precision and joint TV tolerance while retaining a certified hard random-bit cap. That would make the contribution comparable to numerical mixed-model inference and online sampling methods on their own computational terms.
