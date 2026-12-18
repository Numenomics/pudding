# Exact crossed logistic draws on every response array

[Proof under review, §§2–3 and §§5–7](../rectangle-review/README.md) · [Gaussian extension, §§5–6](../continuous/gaussian.md) · [Exact checks](check.py) · [Output](checks.txt)

**Verdict.** The all-data safeguard works in the stated real arithmetic model. Each scalar update has the exact conditional law when averaged over its fresh randomness. Conditioning additionally on a failed certificate can change the law. The block has an input-independent successful subkernel. The Gaussian paper can use direct sums with no reliance on either multipoint evaluation or the accelerated coupling. I would make the randomness and return rules in §2 below explicit.

Three conclusions change how I would present the result.

* **Sparse graphs.** Updating in minimum-degree removal order gives expected work $\widetilde O((1+k)(n+|E|))$ for one exact vector on any simple comparison graph of degeneracy $k$. This covers forests with unbounded maximum degree in nearly linear work. It also covers signed pair predictors on nonbipartite graphs.
* **Dense graphs.** For some complete $g\times g$ arrays even a finite unpenalized maximum-likelihood fit and interior margins leave a slow contrast. A block with a common output of probability at least $1/2$ needs $\Omega(g/\log g)$ full sweeps' worth of updates in the family defined in §4. This includes the proposed independence step and unlimited global mean refreshes. The bound concerns those kernels. A sampler updating the slow contrast directly could evade it.
* **Gaussian extension.** Capping complete attempts at $\lceil\log^2(2+g)\rceil$ and using the compact safeguard improves the worst-array guarantee to $\widetilde O(g^2)$ per vector while preserving the joint $O(g^2+mg)$ claim under the fast-branch hypotheses. The written Gaussian constants force $g>10^{12000}$ just to pass (G3). The separate accelerated Gibbs certificate requires $\log\log(n+2)>25\,839\,009\,792$. Both are necessary conditions for these particular tests.

## 1. Scalar audit

Let $n$ count vertices. The input supplies a fixed observed mask and the successes at each row and column. Negate the column effects, so a row success means the row beat the column. With independent standard normal priors, at a vertex of degree $d$ and win count $s$ the log conditional, up to a constant, is
$$
 \ell_b(z)=-z^2/2+sz-\sum_{j=1}^d A(z-b_j),\qquad A(t)=\log(1+e^t).
$$
Here $s$ counts **failures** for an original column. This follows by complementing its Bernoulli response and reversing the logit. Write $p=A'$, $w=p'$, and $F_b,Q_b$ for the normalized CDF and quantile. The prior makes the posterior proper for every finite array, including complete or quasi-separation. If there are no observations, simply draw the independent priors. Remove isolated vertices the same way, undoing the sign on output. An empty parameter set returns the empty vector.

Count exact arithmetic, comparisons, exp, log, square roots, independent real uniforms and normals at unit cost. Tildes hide fixed powers of $\log N$, $N=n+2\ge4$. For an explicit construction put
$$
 h=N^{-9},\quad \xi=N^{-8},\quad H=100\log N,\quad \epsilon=N^{-200}.
$$

### 1.1 Construct a lower density

We have $1\le-\ell''\le1+d/4\le N$. The score crosses zero in $[-n,n]$, even at $s=0,d$. Bisect to $|\ell'(a)|\le1/8$ and let $f=\exp(\ell-\ell(a))$, $Z=\int f$. The interval of radius $1/N$ around $a$ gives $Z\ge1/N$ by Taylor's inequality. On each side bracket the first drop to $-H$ of $\log f$ by $a$ and $a\pm2H$. Strong concavity puts the outer point beyond this level. The superlevel set is an interval even if the initial slope points up. Bisect, retaining an outer point at log height in $[-H-1,-H]$. The bound $|\ell'|\le 2HN+1$ suffices for $O(\log N)$ queries. At the endpoints the outward derivative is at most $-1$ since strong concavity bounds the drop from the maximum by $\ell'^2/2$. Exponential tangents there integrate to at most $2N^{-100}$ together.

On the retained interval $\log f\in[-H-1,1]$. Divide it into $\lceil32H\rceil$ equal panels of length at most $1/8$. On each interpolate $\log f$ at $j\ge3$ distinct equally spaced points. Applying $p(1-p)\partial_p$ to a polynomial of degree $m$ multiplies the absolute coefficient sum by at most $2m$. Thus $|A^{(j)}|\le 2^{j-1}(j-1)!$ and the real interpolation error is at most $n4^{-j}$. Take it below $\epsilon/100$. Compose the interpolant with the exponential series through degree $r-1$ for $e^2(H+2)^r/r!\le\epsilon/2$. This extra error bound uses the **upper** argument bound $2$ in the exponential derivative. Both orders are $O(\log N)$ by the geometric interpolation bound and $r!\ge(r/e)^r$. The resulting polynomial $P$ satisfies $|P-f|\le\epsilon$. All degrees, panel counts and polynomial arithmetic costs are polylogarithmic.

Set $l=P-\epsilon$, $u=P+\epsilon$ on the panels, and zero and the tangents respectively outside. On the panels $l\ge f-2\epsilon\ge f/2$. Hence for $L=\int l$, $D=\int u$,
$$
 0\le 1-L/D \le N(8H\epsilon+2N^{-100})\le N^{-90}.
$$
The last inequality follows already with $\log N\le N$. These are exact polynomial and exponential integrals. Arbitrarily large neighbor values cause no extra oracle calls in this model.

### 1.2 Coupling without inverse-CDF arithmetic

In a trial use fresh independent $U,V$. If $V\le L/D$, select a panel and then a dyadic descendant by the $l/L$ CDF at the endpoints using $U$. Stop at width $\le h/2$ with a fixed subdivision rule on each panel. Use independent randomness to redraw from $l$ conditional on the selected cell. The probability of that cell is its exact normalized mass, so the mixture has density $l/L$. A uniform proposal with upper height $f(\text{left})\exp((2HN+1)h/2)$ has acceptance at least $\tfrac12\exp(-(2HN+1)h)$, uniformly positive. Fix any consistent boundary convention. Keep this output.

Otherwise draw from $(u-l)/(D-L)$ by uniform central pieces and exponential tails. Accept with probability $(f-l)/(u-l)$ wherever sampled. The two accepted subdensities are $l/D$ and $(f-l)/D$. Restart the **whole trial** on rejection. This proves density $f/Z$, uniform geometric bounds and expected scalar cost $\widetilde O(1+d)$ by direct neighbor sums. Using $f/u$ on the residual label double counts some of the lower part.

Designate the **first trial's** uniforms. On the input-independent event
$$
 \mathcal E=\{\xi\le U\le1-\xi,\ V\le1-\xi\}
$$
the lower branch is forced. Its normalized CDF is within $1-L/Z\le N^{-90}$ of $F_b$ by the mixture decomposition. On either side of the mode strong concavity bounds the corresponding outer tail by the normalized density there times $\int_0^\infty e^{-t^2/2}\,dt<2$. Thus the quantile derivative on $[\xi/2,1-\xi/2]$ is at most $4/\xi$. The lower quantile differs from $Q_b(U)$ by at most $4N^{-90}/\xi<h/2$. The redraw adds at most $h/2$. This proves the claimed distance on $\mathcal E$ for each fixed input. A generic approximation in total variation would leave this event unproved.

## 2. Coupling, conditioning and cost

### 2.1 Contract and force equality

Increasing any neighbor increases the score, hence gives a monotone density ratio and stochastic order. More generally, if $|b'_j-b_j|\le D_j$ then at shift $a\ge0$
$$
 \ell_{b'}'(z+a)-\ell_b'(z)
 \le -a+\tfrac14\sum_j(D_j-a)_+ .                                    \tag{1}
$$
A nonpositive right side bounds the quantile difference by $a$ in both directions, by comparison of the normalized densities and swapping inputs. Independently of $D_j$, $a=d$ suffices by the range of $p$. With common bound $D_j\le D$ use $a=dD/(d+4)$. These statements hold for all quantiles in $(0,1)$, including separated data. They also hold for modes.

Run an actual chain from the input and a reference freshly started at zero. Use independent seeds across sites and times. Share the designated pair between copies and give the reference private randomness independent of the actual input. On all the events $\mathcal E$, the first full sweep leaves sup distance at most $n+2h$. Alternating all rows and all columns then costs at most $\rho D+2h$ in each new half given opposite-side distance $D$, where $\rho=n/(n+4)$. After $t=\lceil N\log(8N^6)\rceil$ further sweeps each side has at least $t$ factors, so the distance is at most
$$
 (n+2h)/(8N^6)+2Nh \le r_0=N^{-4}.
$$

In a final sweep always sample $z$ from the current reference conditional and keep it for the reference. If the neighbor distances are at most $r_0$, use a fresh first coin for the actual update with probability
$$
 a(z)=\exp\{\ell_b(z)-\ell_{\rm ref}(z)-d r_0\}.
$$
Here one must use the **displayed unshifted** log densities from §1, without separately subtracting their mode heights. Since $|A'|\le1$, $e^{-2nr_0}\le a(z)\le1$. Given the joint past, the accepted subdensity is $e^{-dr_0} e^{\ell_b(z)}/\int e^{\ell_{\rm ref}}$, proportional to the actual law. On rejection use an independent fresh draw from the actual conditional. If the distance test fails, use the actual draw directly. This proves the actual Gibbs transition conditional on the past, before revealing the fresh reference proposal. Conditioning on that proposal or on the eventual flag would give a different claim. A simultaneous side uses separate coins and proposals for every site. Columns use the **updated** rows of each chain.

Require $\mathcal E$ at every contraction update and all final first coins at most $e^{-2nr_0}$. Allocate even unused coins independently. Preassign independent streams by block, site and stage, or generate them on demand with that law. On this flag the reference and actual outputs agree because each new pair agrees in the last sweep. The failure probability is at most
$$
 3\xi n(t+1)+2n^2r_0\le24N^{-5}+2N^{-2}<1/2,
$$
using $t+1\le8N^2$. The flag and reference output have a joint law independent of the block input. Only the statement “for every fixed input, equality holds almost surely on the flag” is required. Conditioning on the joint past extends it to random inputs independent of the new seeds. There is no uncountable intersection of null sets. In particular this argument never needs a global monotone version of the approximate redraw.

### 2.2 The return law

The complete kernel $K$ preserves $\pi$, since each actual update has its proper conditional law. For every measurable $B$ its flagged mass is $p_0\nu(B)$ independent of input, with $p_0\ge1/2$. For $p_0<1$ write $K=p_0\nu+(1-p_0)R$. Iterating stationarity gives
$$
 \pi=\sum_{j\ge0}p_0(1-p_0)^j\nu R^j ,
$$
since the discarded positive remainder has mass tending to zero. If $p_0=1$, $\nu=\pi$. Run fresh blocks up to the first flag, then from its output retain every failed block and return the input to the second flagged block. The number of intervening failures has exactly these geometric weights, and their conditional transitions are $R$. Restart independently for each vector. The mean number of calls is $2/p_0\le4$. Multiply a uniform conditional mean per call by the probability of reaching that call and sum. There is no runtime independence assumption within a block.

The stopping logic is [Wilson, Fig. 3 and pp. 7–8](https://arxiv.org/pdf/math/9910050#page=8). [Beskos and Roberts, §§2–6](https://discovery.ucl.ac.uk/id/eprint/10050410/1/Beskos_BeskosRoberts05.pdf) already use a bounding step, Gibbs contraction, one final coupling and read-once returns, and discuss extensions beyond Gaussian laws. A three-state control has flag probability $3/5$, flagged output zero, and deterministic increment modulo three on failure. The correct mass at zero is $25/39$. Returning either flagged output gives one.

### 2.3 Arithmetic

A sweep costs $\widetilde O(n+|E|)$ by adjacency lists and direct sums. This gives $\widetilde O(n(n+|E|))$ for a draw, or $\widetilde O(g^3)$ for the complete $g\times g$ square. Store two current states, a saved state, and polylogarithmic scalar scratch, giving $O(n)$ working words beyond the input. The geometric loops reuse scratch.

For a fixed number of complete group rectangles minus bounded-degree holes, form $P(t)=\prod_j(1+e^{-b_j}t)$ per opposite group. Log and score sums are $\log P(e^z)$ and $e^zP'(e^z)/P(e^z)$. Remove holes by direct subtraction. Balanced product trees, multipoint evaluation and linear-space batching give $\widetilde O(n)$ per batched query, including repeated arguments by remainder evaluation. See [Giorgi, Grenet and Roche, §3.1, Lemma 3.1](https://arxiv.org/pdf/2002.10304#page=9). Power-of-two convolution uses real pairs and half-angle square roots. The denominator is positive. Split sites into batches small enough to fit the polynomial scratch in $O(n)$ words, repeating group work only polylogarithmically often. Bisections and construction require polylogarithmically many rounds. Synchronized geometric loops have an expected maximum $O(\log N)$ by the union bound. The rare residual branch can instead finish by direct sums since its first-label probability is at most $N^{-90}$ and even conditional on taking it the remaining mean cost is uniformly $\widetilde O(n)$. This justifies $\widetilde O(n^2)$ per vector including the last sweep. A raw array still costs $O(g^2)$ to read. These estimates say nothing about cancellation or bit cost.

## 3. A stronger unconditional theorem for sparse graphs

**Theorem.** Take any finite simple graph on $n$ vertices with one independent Bernoulli response per edge conditional on $x$, independent standard normal priors, and logit
$$
 \gamma_e+\sigma_{ei} x_i+\sigma_{ej}x_j,\qquad \sigma_{ei},\sigma_{ej}\in\{-1,1\}
$$
for known finite offsets and signs. Given incidence lists, one can sample an exact independent posterior vector, uniformly in the data and offsets, in expected $\widetilde O((1+k)(n+|E|))$ work and $O(n)$ extra space. Here $k$ is the maximum minimum degree of an induced subgraph. No bipartiteness, good fit or success in a preliminary statistical test is required.

At the updated endpoint, complement the response and negate the predictor if its sign is negative. The conditional then has the form in §1. Each $b_j$ is a fixed offset plus a signed opposite value. Its change has the same absolute size as the opposite change. Comparison (1) suffices even for signs inconsistent around a cycle.

Repeatedly remove a current minimum-degree vertex and record it in removal order. Every vertex has at most $k$ later neighbors. This is the classical peeling construction of [Matula and Beck](https://doi.org/10.1145/2402.322385). An indexed heap with one entry per live vertex costs $O((n+|E|)\log N)$ and $O(n)$ scratch. Scan single sites in **removal order** in every sweep. Each full sweep still preserves the joint posterior.

Let $q=k/(k+4)$ and suppose a sweep starts within distance $D$. On the good coins, after updating site $i$ in the order, its distance is at most
$$
 qD+2ih.                                                               \tag{2}
$$
Indeed take $a=qD+2(i-1)h$ in (1). Earlier neighbors contribute zero by induction. At most $k$ remaining neighbors contribute at most $(D-a)_+$ each. Since $-a+k(D-a)_+/4\le0$, the only additional cost is the two scalar redraw errors. Large earlier degrees disappear from the contraction factor.

After one bounding sweep use $t_k=\lceil(1+k/4)\log(8N^6)\rceil\le t$ more. By (2) the final distance is at most
$$
 (n+2h)/(8N^6)+2nh/(1-q)\le 1/(8N^5)+2N^2h\le r_0 .
$$
The final sweep of §2 works sequentially, since a successful update replaces an already close pair by equal coordinates. The same failure bound and return proof apply. Direct per-sweep cost proves the theorem. Disconnected components can use separate orders, bounds and draws.

A double star with adjacent high-degree hubs on opposite sides has $k=1$ despite large degrees on both sides. A forest thus takes $\widetilde O(n)$ work even with hubs. For a general simple graph $k(k+1)\le2|E|$ by considering a subgraph attaining $k$. The theorem gives a corresponding $\widetilde O((1+\sqrt{|E|})(n+|E|))$ bound without any sparsity promise. Dense compact designs should retain §2.3's simultaneous side updates.

## 4. A limitation even with a finite maximum-likelihood fit

Here is a lower bound for the **block kernels** in the audit. It applies to any certificate or coupling realizing the same kernels. The distinction matters because a direct rejection sampler has other options.

### 4.1 A contrast the global shift cannot move

Fix even $b\ge4$, $g=2b$, $n=4b$. Divide rows and columns each into two tiers of size $b$ denoted $+$ and $-$. Within each same-tier rectangle use a balanced checkerboard. Across tiers the higher tier wins all comparisons, except reverse a perfect matching in each cross rectangle. Let $r=1$ count the reversals per vertex. Also consider $r=0$ for the separated version. Each high vertex wins $3b/2-r$ and each low vertex wins $b/2+r$. All original margins are interior in both cases. For $r=1$ the centered unpenalized maximum-likelihood fit is exactly $\pm\tfrac12\log(b-1)$. Fitted wins agree with every margin, and the Hessian is positive definite on the centered space since all logistic weights are positive and the graph is connected. For $r=0$ the likelihood strictly increases along the tier contrast toward its supremum.

Let $v_i=\pm1/\sqrt n$ according to tier, $F=v^\top(X-E_\pi X)$, and $V$ the negative log posterior. The likelihood depends only on the win counts and graph. In symmetric form, its log is
$$
 \sum_i(s_i-b)x_i-\sum_{ij\in E}\log(2\cosh((x_i-x_j)/2)).
$$
Permutations within side and tier, swapping both sides, and exchanging tiers while negating $x$ give means $\pm\mu$. The same-tier difference is symmetric, and all high-minus-low cross differences have one law, denoted by $D$. The mean score identity at a high vertex gives
$$
 \mu+r=b E_\pi p(-D).
$$

For any two vertices with difference $Y$,
$$
 E\exp(\pm(Y-EY))\le e.                                                 \tag{3}
$$
For example, the [Brascamp–Lieb variance inequality, equation (1.3)](https://arxiv.org/pdf/1106.0709#page=2) bounds the second derivative of the log moment generating function by $2$ under every exponential tilt, since $\nabla^2 V\succeq I$. Integrate twice. Here and below all tilts and integrations by parts are legitimate because a Gaussian times any fixed exponential linear tilt dominates the tails up to constants.

There is also a direct proof of (3) for this model. Couple the original law to its tilt by $tY$, $t\ge0$, initially independently at stationarity for their respective exact Gibbs sweeps. Use mathematical equal-uniform quantiles. Each score is perturbed by at most $t$. If the pre-sweep distance is $\le t+D_0$, the post-sweep distance is $\le t+\rho D_0$ by (1) with shift $t+\rho D_0$ and the extra $+t$ in the score comparison. Iterate with $D_0$ the initial excess, which has finite mean. Marginal stationarity then bounds the change in mean of $Y$ by $2t$. Integration from zero to one and reversing $Y$ prove (3).

Consequently $\mu+r\le b e^{1-2\mu}$. For $\mu\ge1$ this gives $2\mu\le1+\log b$, and the latter bound also holds when $\mu<1$. Same-tier likelihood edges have zero curvature along $v$. Across tiers $w(D)\le p(-D)$, and $2b^2$ edges each have squared contrast difference $4/n$. Thus
$$
 E_\pi\,v^\top\nabla^2 V\,v
 \le 1+2(\mu+r)\le4+\log b,\qquad
 \|F\|_{L^2(\pi)}^2\ge\frac1{4+\log b}.                                \tag{4}
$$
Indeed integration by parts gives $E[F\,\partial_v V]=1$ and $E[(\partial_v V)^2]=E[\partial_v^2 V]$. Apply Cauchy–Schwarz. This is a relative shift between tiers, orthogonal to the common mean.

### 4.2 Little movement per allowed step

Use the quadratic form $\mathcal D_P(F)=\langle F,(I-P)F\rangle_\pi$. Allow the following steps in any fixed sequence, with repetition.

1. **Gibbs resampling any subset $S$ of one side.** The step is a conditional expectation. Its form is the mean conditional variance of $F$. Conditional independence and the scalar variance inequality give
$$
 E_\pi\operatorname{Var}(X_i\mid X_{-i})
 \le E_\pi\frac1{1+\sum_{j\sim i}w(X_i-X_j)}
 \le \frac{1}{b^2}\sum_{\substack{j\sim i\\\text{same tier}}}
 E_\pi\frac1{w(X_i-X_j)}
 \le \frac{2+2e}{b}.
$$
The middle bound is the arithmetic-harmonic mean inequality on the $b$ same-tier edges. The last uses $1/w(t)=2+e^t+e^{-t}$ and (3). Therefore $\mathcal D_P(F)\le8|S|/(bn)$.

   For a self-contained scalar variance proof let $X$ have potential $\phi$ equal to the negative log conditional and mean $m$. Set $u(x)=e^{\phi(x)}\int_x^\infty(y-m)e^{-\phi(y)}dy$. Then $\phi'u-u'=x-m$. Integration by parts gives $E u=\operatorname{Var}X=E[(u')^2+\phi''u^2]$. The boundary terms vanish since $\phi'=x+O(1)$ and the two tail expressions for $u$ give $u=O(1)$ there. Weighted Cauchy–Schwarz on $Eu$ proves $\operatorname{Var}X\le E(1/\phi'')$.

2. **Any number of exact global mean refreshes.** They are conditional expectations since the global mean is independent normal. They fix $F$, so the form vanishes.

3. **Independence Metropolis on the centered space** with the pinned Laplace proposal in [§5.2 of the source](../rectangle-review/README.md#52-one-independence-metropolis-step), at any fixed center $c$. Leave the independent mean alone or refresh it separately. The proposal is $c+u-\bar u\mathbf1$, where one coordinate is pinned at zero and the remaining coordinates are independent Laplace of variance $2/n$. Its mean square along $v$ about $v^\top c$ is at most $2/n$. At stationarity the accepted pair measure is symmetric and either marginal is bounded by the proposal. Using $(a-b)^2\le2(a-c')^2+2(b-c')^2$ about $c'=v^\top c$ in half the expected squared move gives $\mathcal D_P(F)\le4/n$. This argument covers any independent centered proposal with the same second-moment bound about a fixed point.

All these operators are self-adjoint positive contractions. For independence Metropolis the accepted pair measure is $q(dx)q(dy)\min\{W(x),W(y)\}$ with $W=d\pi_{\rm centered}/dq$. Write the minimum as the integral of a product of two level indicators. The quadratic form of the accepted part becomes an integral of squares, and the holding part is nonnegative. See also [Rudolf and Ullrich, §3](https://arxiv.org/pdf/1212.4512).

### 4.3 From a deterministic scan to any common subkernel

Let $K=P_L\cdots P_1$ in operator application order and $G_0=F$, $G_j=P_jG_{j-1}$. Positivity and contractivity imply $I-P_j^2\succeq I-P_j$. With $S_*=\sum_j\mathcal D_{P_j}(F)$ and $\Delta=\|F\|^2-\|KF\|^2$,
$$
 \frac{\Delta}{2}
 \le \langle F,F-KF\rangle
 =\sum_j\langle F,(I-P_j)G_{j-1}\rangle
 \le\sqrt{S_*\sum_j\mathcal D_{P_j}(G_{j-1})}
 \le\sqrt{S_*\Delta}.
$$
The dissipation terms telescope. Thus $\Delta\le4S_*$ and $\langle F,F-KF\rangle\le2S_*$. The latter inequality averages over state-independent random choices of finite words, giving $\Delta\le4 E S_*$ for their mixture kernel as well. This is a product comparison of the type in [Kwon, §5.3](https://arxiv.org/pdf/2610.01121#page=13). Reversibility of the product is unnecessary.

If $K(x,\cdot)\ge p_0\nu(\cdot)$, then $\|KF\|^2\le(1-p_0)\|F\|^2$. Indeed $\operatorname{Var}_\pi(KF)=(1-p_0)^2\operatorname{Var}_\pi(RF)\le(1-p_0)^2\pi R(F^2)$ and $(1-p_0)\pi R\le\pi$. The case $p_0=1$ is immediate. Count $W_*$ resampled coordinates including the final Gibbs update, and $M_*$ independence steps. Since $n=4b$, (4) and the form estimates imply
$$
 \boxed{\quad E[W_*/n+M_*]\ \ge\ \frac{p_0 b}{32(4+\log b)} .\quad}        \tag{5}
$$
One full sweep counts one. For $b=2^{20}$ and $p_0\ge1/2$, the right side exceeds $8192/9$ since $\log2<7/10$. With one independence attempt this is $\Omega(g^2/\log g)$ site updates. Even making the flag rarer trades a proportional factor against the expected number of blocks when running complete independent blocks. The bound concerns the mathematical update count, with a vector move charged one sweep. It excludes state-dependent kernel selection, other proposals with wider contrast support, joint tier shifts and arbitrary perfect samplers from its scope. It poses no contradiction to a high-probability result under bounded or random true logits.

Without a mean refresh or other global move there is an even simpler obstruction. On a full balanced checkerboard take $v=\mathbf1/\sqrt n$. The variance is exactly one, every edge has mean-zero logit by symmetry, and the conditional variance bound above uses all $g$ neighbors. Hence $W_*/n\ge p_0g/32$ for deterministic words of these Gibbs updates. The global refresh removes this obstruction while leaving (5) intact.

## 5. The Gaussian wrapper

I audited the use of the fallback in [§§5–6](../continuous/gaussian.md#5-sampling-exact-decisions-and-worst-case-safeguards). The following argument isolates what is needed from the separate [tree envelope proof](../continuous/README.md). It does not certify every analytic inequality for that envelope.

**Composition theorem.** Given a complete binary array $y$, let deterministic setup cost $O(g^2)$ including raw input. It either selects the fallback or permits fresh independent attempts. Suppose on every permitted input one complete attempt has conditional expected cost $C_y\le Cg^2$ and accepted sublaw $a_y\pi_y$, meaning $\Pr(\text{accept},X\in B\mid y)=a_y\pi_y(B)$. Write $F_y$ for the mean cost of an independent exact fallback. For any positive integer cap $L$ chosen from the data before attempts, the return law is $\pi_y$ and the work per output after setup is
$$
 C_y\sum_{j=0}^{L-1}(1-a_y)^j+(1-a_y)^L F_y.                            \tag{6}
$$
On outright setup failure use $F_y$ directly. Indeed, charge an attempt whenever reached, irrespective of how much work successful and failed attempts take. The mass of a first acceptance at attempt $j+1$ on $B$ is $(1-a_y)^j a_y\pi_y(B)$. The remaining mass is supplied by the fresh fallback. This also handles $a_y=0$. Repeating with independent seeds gives the product posterior **conditional on the data**. Unconditionally, the vectors generally share dependence through the data.

In (G3) the inside-box density multiplier lies between $e^{-1}$ and $e$, $t_0\ge1$ and $|l_i|\le1/t_0$. The Gaussian envelope mass is at most $e^{3/2}$ and each tail mass at most $2e\phi(t_0)/t_0$ by the rate check. The target coordinate mass is at least $e^{-1}\int_{-1}^1\phi$. This gives a uniform expected cost per coordinate. There are at most $O(g^{1/3})$ refinements at $O(g)$ each and one exact $O(g^2)$ comparison. Thus the worst-attempt hypothesis is justified even when the acceptance constant deteriorates. The center search budget $O(g^{1+3/32}\log^2g)$ plus the cell pass fits setup.

* With the paper's $L=g$ and direct sums, (6) gives $\widetilde O(g^3)$ uniformly. On good arrays with $C_y=O(g)$ and $a_y\ge c>0$ the second term is at most $e^{-cg}\widetilde O(g^3)$. This confirms the proposed switching argument.
* With $L=\lceil\log^2(2+g)\rceil$ and the compact simultaneous sampler, (6) gives $\widetilde O(g^2)$ uniformly and $O(g)$ on those same good arrays since $e^{-cL}$ beats every fixed inverse power. The algorithm needs no value of $c$. If the exceptional probability is just $O(g^{-1-\delta})$ for some $\delta>0$, then the joint expected cost for $m$ outputs is $O(g^2+mg)$. The direct-sum version suffices under $O(g^{-2-\delta})$. The paper's stronger exceptional estimates have ample slack. Linearity handles all $m$ without a union bound.

The Gaussian data calculation uses within-family independence for the centered even moments of the original $e^{256|\theta_i|}$ and independent cells conditional on all effects for the score bound. Both give the stated inverse-power slack for fixed Gaussian variances. Dependence between the two families causes no problem if those hypotheses hold. The high-probability conclusion applies to arrays admitting the successful deterministic fit and bounded empirical weight, even though its proof uses latent generating values. The continuation rate $g^{3/4}/(g a_g^2)=O(g^{-1/8})$ with $a_g\gtrsim g^{-1/16}$ is sufficient. The conditional $O(g)$ assertion still depends on the envelope, mass and expected comparison estimates on that set. Gaussian generating variances may differ from the fixed standard normal inference priors. Unknown inference variances are a separate question.

**Unsafe switch.** If an exact fair-bit attempt always succeeds but costs one unit for zero and two for one, replacing it after one unit by a fresh fair bit gives probability $3/4$ of zero. Truncating by time, partial vector progress or an unresolved squeeze needs its own sublaw proof. A failed perfect block inside the fallback must also be retained. Its output given failure need not follow $\pi_y$.

### Why the given numerical certificate cannot help at ordinary dimensions

Use the constants actually specified in [Gaussian §§2–5](../continuous/gaussian.md#2-conditions-and-the-level-bands) with width-one bands. Write $D=D_*$. All $v_i\ge e$, so $D>e^{256}$ even at the zero center. From the displayed definitions, dropping only factors at least one,
$$
 C_f\ge D^{5/2},\quad C\ge D^6,\quad 1/d\ge D^4,\quad
 \Lambda\ge D^{16},\quad C_E\ge D^2,\quad C_z\ge2D^6 .
$$
Here $C$ includes $2C_{2,1,1}$ whose two feature factors contribute $D^5D$. Also $C_D\ge\Lambda$, $C_G\ge1$ and $1/b_0\ge\Lambda$. Hence $C_4'\ge4D^{28}$ and $C_*\ge D^{72}$. The quartic term of (G3) alone requires
$$
 g^{2/3}\ge C_*v_i^{40}\ge D^{72},\qquad \log g>108\cdot256=27648 .
$$
Since $e^{2.304}>10$, this forces $g>10^{12000}$. With the separate dyadic test variant $v_i\ge2$ the same argument gives $g>2^{27648}$. These are necessary conditions using those constants. Smaller bounds or another proof could change them.

## 6. Accelerated coupling audit

I found no contradiction in [§§5–7](../rectangle-review/README.md#5-removing-signal-levels-by-localizing-every-initial-state). This result is independent of §5 above. My checks of the main links follow.

* A connected component of the group graph has $K\ge2$ types. Given endpoints and an admissible type walk, internal choices lose at most the hole degree at each step and twice that at the last. Summing over ordered endpoints, an unoriented edge in a designated position has at most $2n^{l-1}$ choices for the other vertices of a length-$l$ walk. Averaging the length-$l$ Jensen bound and using centering proves (7) for both the square and the stated Huber loss. The deletion check is essential.
* The pin maps have equal Jacobians by permutation. Jensen over pins gives the lower proposal bound in (8) since $\sum_{ij}|z_i-z_j|\le2n\sum_i|z_i|$. The posterior lower bound follows by integrating logistic curvature out to distance one and then taking the tangent. The source's upper estimate for $\log W$ uses $3\sqrt n |t|-(\lambda n/2)t^2\le9/(2\lambda)$ and $\lambda n/2\ge3\sqrt n$ in the tails. For an old state beyond $R$, $\psi(R)=2R-1$ makes the upper bound strictly below $-20n$. A proposal of squared uncentered norm at most 16 has $\log W\ge-20n$ by the Hessian bound and is inside $R$. Such proposals have probability at least $7/8$. Thus all remote states accept on the same event. Include $\lambda n/2\ge3\sqrt n$ explicitly in the admission list, use every Metropolis decision off the event and reset the independent mean on both copies.
* In (10) the log derivative in neighbor $j$ is $p(x-b_j)$. Centering it in the CDF derivative yields the positive cross-cut integral. Replacing $w_j$ by $1+\sum w_j$ integrates the score difference, giving exactly $f(q)$ before division. On the compact interval (9) gives an integrated tail contribution at most $1/n$ after division by $f(q)\ge\xi/2$. Therefore each neighbor's coefficient is at least $w(2H)/(2n)$ and the missing row sum at most $(1+1/\kappa)/n$. Bounds along a segment apply since the neighbor box is convex.
* The baseline score bound of two, curvature and (9) confine the baseline central quantiles within $a_0$. A deviation interval containing zero expands at each end by at most $a_0+h$ per half-sweep. Mean resets preserve span, so (12) keeps the entire trajectory in the derivative box. For a pair starting a round with common mean and span of differences $S$, the ideal row-stochastic product stays within sup norm $S$. Filling the missing row mass adds at most $DS/n$ per half-sweep plus the redraw error $2h$. Product rows reaching initial columns have lengths $2K-1$ or $2K$ of the correct parity. The walk bound supplies common mass $\omega$. Doubling the sup error for span gives $(1-\omega/2)S+4L_0h$, justifying $J$ and the flag. The final state is exact through §2's unconditional kernel argument.
* For bounded true logits, bounded type-walk diameter controls the centered truths. On the score event the centered integrated Hessian up to first exit dominates a fixed positive multiple of $nI$ by (7). Thus the displacement has Euclidean norm $O(n^{1/4})$, and the degree lower bound in its coordinate equations gives maximum norm $O(n^{-1/4})$. This excludes exit. A gradient step has nonnegative Jacobian of row sum $1-1/N$, so the iterates stay bounded about the mode. Centered Euclidean contraction is then by a fixed factor. The capped iteration count and the uniform slow fallback justify the stated asymptotic mean.

**Hard lower limit for this test.** Here $N=n+2$, $\nu\le1/2$, $L_0=2K\ge4$. Formula (7) gives
$$
 C_G\ge 2(4\cdot4+9\cdot16+16\cdot64)=2368,\qquad
 \lambda\le1/(8 C_G)\le1/18944.
$$
Since $R>9/(2\lambda^2)$ and $H>2R$, the weight bound $w(2H)\le e^{-2H}$ gives $\omega\le e^{-8H}$. Consequently
$$
 8 e^{8H}\log N \le J \le \lceil(\log N)^2\rceil\le2(\log N)^2
 \quad\Longrightarrow\quad
 \log\log N>72(18944)^2=25\,839\,009\,792 .
$$
This holds even on the most favorable complete balanced component. Eventual admission for fixed fitted bounds is consistent with the estimate. A realistic dimension claim using this particular cap would be false.

## 7. Priority, recommendation and falsification

**Priority.** The closest algorithmic precedent is Beskos and Roberts as cited in §2. [Papaspiliopoulos, Roberts and Zanella, §5](https://arxiv.org/pdf/1803.09460#page=11) already establish slow directions and improvements by collapsing in crossed Gaussian models. [Fotakis, Kalavasis and Tzamos](https://papers.nips.cc/paper/2022/file/a4628e9fbd3002a554923642f74d5d6b-Paper-Conference.pdf) target a discrete winner distribution from fresh comparison access. The target here is a vector of continuous latent effects given a fixed array. The particular claims worth checking for priority are the executable common-quantile event with exact marginals, the removal-order perfect sampler and the tier-contrast lower bound for these logistic kernels. The cited works and a targeted search cannot establish a first.

**Publication judgment.** Pursue the all-data safeguard and scan results for a **specialist venue** on their own. The stronger combined Gaussian theorem merits **pursuit for a leading journal** as a theoretical complexity result if the fast envelope survives separate review. The comparator should include ordinary unaugmented Gibbs or gradient updates batching the same margins. The guarantee here is an independent joint draw without a mixing-time choice. No finite-dimensional speed advantage, verified floating-point implementation or bit-complexity guarantee follows.

**Strongest next proof.** Construct and analyze a block that updates the relative mean of two data-selected tiers jointly, with a dimension-dependent certificate that actually passes on the $r=1$ fixture. The analysis must cover failures and all inputs. This would test a specific way around (5), distinct from improving constants in the existing scan.

**Reproduction.** Run `python3 -B -W error check.py` here and compare with [checks.txt](checks.txt). [The checker](check.py) uses standard Python integer and rational operations only. It integrates a scalar fixture, tests the common correction with different normalizers, checks wrong returns, certifies one removal-order recurrence, verifies the tier score and curvature identities, tests the energy argument on noncommuting kernels and verifies arithmetic for both prohibitive admission bounds. It contains no timing, simulation or parameter search. The analytic proofs above carry the universal quantifiers. A block made of the allowed kernels with common mass violating (5), or an input with positive probability of violating the scalar distance on $\mathcal E$, would falsify the corresponding result.

