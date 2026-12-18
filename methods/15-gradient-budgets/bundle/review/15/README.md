# One draw from many blocks, with a deadline or an expected budget

**Review of [papers #15](https://github.com/Numenomics/papers/issues/15) · 16 December 2026 · Pursue for a leading journal.** I find the proposed hard-cap constants sound. I would lead with a broader distinction. For scalar factors the leading costs for an **exact** draw in expectation are 1 with gradients, 1 with gradients and the total potential, and 1/2 with gradients and factor potentials. The corresponding **fixed-TV deadlines** are 1/2, 1/2 and 1/4. Both comparisons use the same unit of cost. The gap persists even if a sampler correlates outputs or trades errors across stopping times.

The [original study](../../../tensor-cuts/explorations/frontier/01/README.md) proposed the hard-cap result, a compact-domain theorem, parity amplification, a pilot and a conditional cost bound. Below I reconstruct those arguments, replace the scalar cancellation proof, and give new arguments for expected cost, including an accuracy tradeoff. The extension is a research proof for review. The adaptive conditioning argument in §5 deserves the most scrutiny.

## 1. Precise claims

A known partition has $D$ blocks of fixed dimension $b$. The unknown $C^2$ potentials on $\mathbb R^b$ satisfy $V_i(0)=0$, $\nabla V_i(0)=0$ and $I\preceq\nabla^2V_i\preceq 2I$. The target has density proportional to $\exp(-\sum_i V_i)$. A call chooses one point per block simultaneously. G gives the full gradient, S adds one exact sum of potentials, F adds every potential. Randomized measurable adaptive strategies and exact real computation are allowed. The loss is worst-input TV of the **whole output law**, after averaging over all randomness. Write

$$
L_D=\frac{\log D}{\log\log D},\qquad
\alpha_G=\alpha_S=\min(1,2/b),\qquad \alpha_F=2/b .
$$

Each entry gives a minimax query cost divided by $L_D$, up to $o(1)$. Expected cost means the supremum over inputs of the mean stopping time of an almost surely terminating procedure. No algorithm must be exact conditional on its stopping time.

| Requirement | All three oracles using their respective $\alpha$ |
|---|---:|
| Hard cap, fixed $0<\epsilon<1$ | $1/(2\alpha)$ |
| Expected cost, same fixed $\epsilon$ | $(1-\epsilon)/(2\alpha)$ |
| Expected cost, $\epsilon_D=\exp(-D^\beta)$, fixed $0<\beta\le1$ | $(1+\beta)/(2\alpha)$ |
| Expected cost, exact law | $1/\alpha$ |

The factor $1-\epsilon$ comes from spending almost the whole tolerance on a random immediate fallback. For any $\epsilon_D\to0$ with $\log(1/\epsilon_D)=D^{o(1)}$, the expected coefficient is $1/(2\alpha)$ by squeezing. For $\beta>1$, squeeze between $\beta=1$ and exactness. There is no finite exact hard cap even at $D=1$ by the bump argument below.

For the compact claim, take the fixed positive-radius $C^r$ ball of **unnormalized** log densities on $[0,1]^b$ for integer $r\ge1$. With point values, one draw and $n$ calls on every execution, minimax TV satisfies

$$
\log e_n=-(r/b+o(1))n\log n .
$$

This also holds for $W_1$ and supremum log-density difference. The latter uses a bounded density version, with infinite loss for a singular output. For gradients alone and $r\ge2$ replace $r/b$ by $\min(r-1,r/b)$. For a single block S supplies its value.

## 2. Lower bounds with a deadline

### A common witness

Set $m=n+1$ for now. Hide $m$ independent uniform signs per block, write $\chi=\prod_j\sigma_j$, choose $0\le h\le1$ supported away from the changes, and seek

$$
\delta=\left|E[\chi E_{\pi}h]\right|\ge \exp(-\alpha m\log m-O(m)).
$$

With at most one sign read per query per block, a fixed tape and fixed revealed history leave a product of fair unread signs. Indeed every assignment agreeing on the revealed locations replays that history. Hence $E[\chi h(X_{\rm alg})]=0$ for one block with local information, even if its output uses all other blocks. TV lower bounds the discrepancy for this test.

**Disjoint bumps.** Fit $m$ smooth copies of a fixed nonnegative bump in a fixed region away from the origin and test, at radius comparable to $m^{-1/b}$. Add $a m^{-\alpha}\sigma_j$ times each bump to the base log density, with $\alpha=2/b$ on the quadratic base $-3\|x\|^2/4$ or $\alpha=r/b$ on the cube with zero base. A small fixed $a>0$ meets the derivative bounds. Grant the sign of any touched bump. Even F is then simulable. The test numerator is constant $A>0$ and the normalizer is exactly $z+\sum_j u_j\sigma_j$ by splitting each exponential into its even and odd parts. Here $z\asymp1$, $u_j\gtrsim m^{-1-\alpha}$, and $z>\sum u_j$. Integrate the reciprocal to get

$$
\delta=A\int_0^\infty e^{-zt}\prod_j\sinh(u_jt)\,dt
\ge A\,m!\prod_j u_j/z^{m+1}.
$$

The factorial supplies an entire power of $m$ per query. A fixed nonzero 1-Lipschitz test also works for $W_1$. Supremum log error $u$ implies TV at most $e^u-1$. This proves the compact value lower bounds.

### Scalar steps without a complex Taylor argument

This case matters when $b=1$. Put $r=2$ on the line. Use monotone smooth steps $H_j$ from zero to one on successive disjoint transitions of length comparable to $1/m$ in $[1,2]$. Use a fixed test in $[-1,0]$ and a nonzero smooth nonnegative bump $B_0$ in $[-3,-2]$. Set

$$
-V(x)=-3x^2/4-tB_0(x)+a m^{-r}\sum_j(\sigma_j+\xi_j)H_j(x).
$$

Take $\xi_j=0$ here. The proof also allows independent symmetric $|\xi_j|\le1$ independent of the signs, needed later. For small fixed $a,t_0>0$ and $0\le t\le t_0$ all bounds hold. Only one derivative of a step contributes at any location for each differentiation order. On the compact interval remove the quadratic, rescale the ordered supports into its interior and use $r\ge2$. The sum of plateau heights is $O(m^{1-r})$.

Write the normalizer as $z(t)+\Delta$ where $z(t)$ is the zero-step integral. The reciprocal $y=1/z(t)$ ranges over a fixed nondegenerate positive interval. $\Delta$ is independent of $t$ and $|\Delta|\le C m^{1-r}$. With $w$ the base weight at $t=0$, the key inequality is

$$
M_m=E[\chi\Delta^m]\ \ge\ m!(a m^{-r})^m\prod_j\int H_jw
\ \ge\ m!(c m^{-r})^m .
$$

Indeed $\Delta=\int w(\exp(a m^{-r}\sum_j(\sigma_j+\xi_j)H_j)-1)$ has an absolutely convergent expansion with **nonnegative coefficients** in the variables $\sigma_j,\xi_j$. After powering and multiplying by parity, all surviving terms have even total powers in each variable and nonnegative expectation. Keep just the $m!$ permutations of the linear sign terms. Each integral includes a right-hand region of fixed mass.

Now $E[\chi E_\pi h]=Ay E[\chi/(1+y\Delta)]$. Approximate the last expectation by $\sum_{k=0}^{2m}(-y)^k M_k$ with $M_k=E[\chi\Delta^k]$. The geometric remainder is $O((C' m^{1-r})^{2m+1})$. On any fixed interval $I$ a degree-$d$ coefficient in the monomial basis is bounded by $C_I^d$ times the maximum absolute value on $d+1$ equally spaced nodes. In Lagrange interpolation the numerator coefficient sum is at most $(1+\max_I|y|)^d$, the denominator at node $i$ has magnitude $(|I|/d)^d i!(d-i)!$, and $d^d/d!\le e^d$. Thus one real node gives magnitude at least $M_m/C_I^{2m}$ before subtracting the negligible remainder. This yields $\alpha=r-1$. It fixes the step amplitude in advance, varies only the baseline and works uniformly over the allowed perturbation laws. No sign assumption on the reciprocal's mixed derivatives is needed.

### Dependence, randomization and one total

Orient $h$ to make the mean positive, allowing $h$ to be nonpositive after this change. Independently generate the blocks. Under exact sampling the sum $S_*=\sum_i\chi_i h(X_i)$ has independent terms in $[-1,1]$ with mean $\delta$. Its probability of falling below $D\delta/2$ is at most $\exp(-D\delta^2/8)$. Under the local algorithm the probability of reaching that threshold is at most the same quantity by conditioning on the tape and touched signs. The test can use the signs because joint TV with the same prior is the average of conditional TVs.

For the step instance of S with $\xi=0$, grant each sign in the current transition. Subtract the known terms and the partly crossed steps. The remaining reply is an integer in $[-Dm,Dm]$ times a common known height. Arbitrary-precision choices of the transition coordinates do not change this count. Fix a guessed integer sequence before running a local decision tree, extending infeasible histories arbitrarily. Every real run is represented by at least one such simulation. A union bound gives

$$
\sup_V {\rm TV}\ \ge\
1-\left[1+(2Dm+1)^n\right]\exp(-D\delta^2/8).
$$

Use multiplier one in place of $(2Dm+1)^n$ for G or disjoint bumps. When $n\sim cL_D$ and $2\alpha c<1$, $D\delta^2\ge D^{1-2\alpha c+o(1)}$ dominates the log transcript count. This proves the strong converse. It also tolerates additional finite messages with total log alphabet size $D^{o(1)}$ on this hard family. Distinct superincreasing heights can encode all signs in one plateau sum, which is why the equal-height subclass matters.

**Attack that succeeds at small $D$.** In three scalar blocks $A,B,C$ with three signs apiece, query transitions $(1,2,2)$. The total reveals $B_1+C_1$. If nonzero, both are known and $(3,3,3)$ resolves all remaining signs. Otherwise query $(3,1,3)$. This reveals $B_1$ and thus $C_1$, and the second sum resolves $A_2$. Guess the missing $B_3$ fairly. Mean per-block parity accuracy is $11/12$. The best fixed two queries attain $7/8$. The unconditional fairness assertion after observing totals would be false.


## 3. Upper bounds and the cost of a deadline

Restrict each Euclidean block to $[-R,R]^b$, $R=K\sqrt{\log D}$ for a large fixed $K$. Write $p$ for the target in this box. The fixed-TV proof can omit the tails with error $O_b(D e^{-cR^2})$. Section 4 handles them exactly.

**Pilot.** At budget scale $n\asymp L_D$, take $M=2^{bJ}\asymp n/\log^4 n$ and build separate tables for dyadic radii $r_0$ from 1 to the first power of two covering the box. Use the smallest applicable radius, so $r_0^2\le4(1+\|x\|^2)$. F uses a first-order Taylor polynomial from the center of each of $M$ cells. One extra value supplies the exact residual, bounded by $C_b r_0^2 M^{-2/b}$.

For G, connect centers along the dyadic path from zero to a leaf. Split each level-$j$ edge into $k_j=2^{b(J-j)}$ equal pieces and store gradients at their starts and at leaves. Add a final segment to $x$. Sum left-endpoint gradient dot displacement to form $P(x)$. On a piece $(u,u+v)$ the mark
$$
Z_v=(\nabla V(u+Uv)-\nabla V(u))^\top v,\qquad U\sim{\rm Unif}[0,1],
$$
integrates its residual in expectation and has absolute bound $b_v=2\|v\|^2$. Select one piece with probability $b_v/\sum b_v$ and divide its mark by that probability, dropping zero terms. This one-query $Y$ has mean $V-P$ and absolute bound
$$
\sum b_v\le C_b r_0^2\left[2^{-2J}+M^{-1}\sum_{j=1}^J2^{(b-2)j}\right].
$$
There are $M$ starts per level per table plus leaves. Total pilot cost is $O_b(M\log^2 n)=o(n)$. Both methods therefore admit a known envelope $B(x)=\eta(1+\|x\|^2)$ with $\eta=n^{-\alpha+o(1)}$, for $|Y|$ and $|V-P|$. Mark locations do not depend on pilot responses.

For cube values use one table and tensor interpolation at $r$ nodes per axis in each cell. The univariate remainder and bounded fixed interpolation norms give $O(M^{-r/b})$. For cube scores anchor the potential at the center. Interpolate the directional integrand on each fixed piece at $r-1$ nodes and sample the residual at uniform $U$. Its bound is $C\|v\|^r$. Use tensor gradient interpolation on the final leaf before integrating along the variable segment. The path bound becomes $C[2^{-rJ}+M^{1-r}\sum_{j=1}^J2^{(b(r-1)-r)j}]$. This gives the stated compact exponents.

**Trials.** Put $L=P-B$, $\lambda=2B$, and $R_*=V-L$. Use $q\propto e^{-H}$ with $H=\|x\|^2/4-1\le L$ for large $n$, or a fixed sufficiently negative constant on the cube. For each proposal $x\sim q$ generate $N\sim{\rm Pois}(\lambda(x))$, a preliminary keep coin of probability $e^{H-L}$, and $N$ independent marks with veto probabilities $(B+Y)/\lambda$. Count every mark. The success probability given $x$ is $e^{H-V}$ by Poisson thinning. Thus the survivor has density $p$ and a trial succeeds with probability $\rho=Z_V/Z_H$ bounded below by a class constant. Here $Z_U=\int e^{-U}$ on the domain.

The first $k=n-o(n)$ marks can be scheduled in advance, aborting before any trial whose charge would exceed the cap. A zero-cost trial is guaranteed to succeed if its preliminary uniform is below the known $g_0(x)=\tfrac12\exp(H(x)-\|x\|^2)$, since $L\le V\le\|x\|^2$. Use a positive fixed lower bound on the cube. Stop preplanning at the first such guarantee. This index has a geometric law with known parameter bounded below, so one can also generate the finite list directly conditional on its length. This removes any issue with infinitely many zero-cost slots. An alternative hard cutoff at $n^2$ trials costs $e^{-\Omega(n^2)}$. Pack independent lists into full-vector calls, padding at zero. These observations justify the one-batch **deadline** claim.

**Conditional cost.** With no cap let $T$ count marks until the first success at $X$. Put $s=1+\gamma/\eta$ for a sufficiently small fixed $\gamma>0$. For $F_s=E[s^N1_{\rm fail}]$,
$$
F_s\le 1-\rho+E_q[\exp((s-1)\lambda)-1]\le1-\rho/2 .
$$
This follows uniformly by Gaussian integrability or compactness. At a success at $x$, the nonvetoed count is Poisson with mean $\lambda-R_*$, independent of the zero-veto event. Failed histories sum geometrically, giving
$$
E[s^T\mid X=x]=\frac{\rho}{1-F_s}\exp((s-1)(\lambda-R_*))
\le 2\exp(2\gamma(1+\|x\|^2)).
$$
The factor $\rho$ is required because the location density used for conditioning is normalized. Let $a(x)=\Pr(T>k\mid X=x)$. Replace overflows by a fresh draw from $g\propto e^{-\|x\|^2}$ or uniform on the cube. With $Q$ the capped law,
$$
Q/p-1=-a(x)+(E_p a)g(x)/p(x).
$$
The fallback ratio is uniformly bounded. The cost bound is uniformly in $L^2(p)$ and on the cube in $L^\infty$. Hence $\sqrt{\chi^2(Q\Vert p)}\le C s^{-k}=\exp(-(\alpha+o(1))n\log n)$, with the same bound on cube log error up to constants. Bounded diameter then gives the cube $W_1$ upper bound. Multiply $1+\chi^2$ across blocks and use $\mathrm{TV}\le\sqrt{\chi^2}/2$. For $c>1/(2\alpha)$ the joint error tends to zero. A singular fallback can lose this factor of two.

**Expected cost endpoints.** The strong converse for a cutoff at $n$ implies $\sup_V\Pr_V(T_{\rm calls}>n)\ge1-\epsilon-o(1)$ for any sampler with error $\epsilon$, since truncation changes TV by at most that probability. Random immediate fallback with probability just below $\epsilon$ and a slightly supercritical deadline match the fixed-error lower bound. For exact samples on the box, finish every lane. The unconditional bound $E s^T\le C$ gives $E\max_i T_i\le\log(CD)/\log s$ by Jensen and $s^{\max_i T_i}\le\sum_i s^{T_i}$. Add $o(L_D)$ pilots. The following tail construction completes the exact upper bound.

## 4. Expected cost at accuracy $\exp(-D^\beta)$

### Exact handling of the tails

First decide which blocks are outside the box without paying a target call on most runs. Independently plan an exact sampler for each full block using a standard Gaussian proposal, no pilot and $N\sim{\rm Pois}(\|x\|^2)$. Each mark uses a uniform-ray estimate $(\nabla V(Ux)-Ux)^\top x$ in $[0,\|x\|^2]$ of $V(x)-\|x\|^2/2$, divided by $\|x\|^2$ for the veto. A zero count guarantees acceptance. Plan through the first zero. If all planned locations are inside, the indicator is known. Otherwise evaluate the plan and retain any actual outside draw. Resample inside blocks independently from their box laws. This implements the exact inside/outside mixture.

The plan length is geometric with a constant success parameter. The expected number of exterior candidates is the Gaussian tail times the expected length by summing over reached trials. The total mark count has bounded second moment by the geometric renewal formula near $s=1$. Hence even summing over $D$ blocks, evaluating flagged plans costs $O_b(D e^{-cK^2\log D})=o(1)$ by Cauchy–Schwarz for large $K$. If any exterior draw is retained use exact box sampling for the rest, at negligible additional expected cost. In what follows condition on all blocks being inside and discard the indicator tapes.

### Estimating the capped density error at a chosen point

Fix $n\sim cL_D$ with $c>(1+\beta)/(2\alpha)$. For any small fixed $\nu>0$, I claim one can produce a random variable $Z(x)$ with

$$
E[Z(x)\mid x]=Q(x)/p(x)-1,\qquad |Z(x)|\le u=D^{-\alpha c+\nu}
$$

for all large $D$, using an expected $O(\log^2 D)$ full calls for $D$ parallel copies. A raw overflow indicator fails the uniform bound. The following change of measure is the key additional step.

Let $G_0$ be the known guarantee event in §3. Choose $\gamma$ smaller if needed so
$$
C=E[s^N1_{G_0^c}]=E_q e^{(s-1)\lambda}-\Pr(G_0)
$$
is strictly between zero and one with constant margins. Both terms involve known functions only. Draw $f$ with probability $(1-C)C^f$, $f\ge0$. Generate $f$ trials independently from the original trial measure multiplied by $s^N1_{G_0^c}/C$. This means proposing with density proportional to $q e^{(s-1)\lambda}$, using $\mathrm{Pois}(s\lambda)$ counts and conditioning away the known guarantee before evaluating any marks. Require that every trial actually fails. At the specified $x$ do two more independent operations.

1. Thin a $\mathrm{Pois}(s\lambda)$ count by the actual veto coins and let $J$ count the **nonvetoed** marks. Its law is $\mathrm{Pois}(s(\lambda-R_*))$.
2. Let $B_*$ indicate no veto from a fresh $\mathrm{Pois}((s-1)\lambda)$ count. Its mean is $e^{-(s-1)R_*}$.

Set $t=J+\sum_{\ell=1}^f N_\ell$ and take $B_\rho$ to be the success indicator of one independent ordinary trial. The estimator
$$
\widehat a(x)=
\frac{B_\rho}{1-C}\,1_{\{\text{all }f\text{ trials fail}\}}\,1_{\{t>k\}}\,
s^{-t} e^{(s-1)\lambda(x)}B_*
$$
has expectation $a(x)$. Indeed $(1-C)C^f$ cancels the history normalizers. Failure implies no guarantee. The factors $s^{-N_\ell}$ undo the failure tilts. The remaining $s^{-J}$ needs precisely the normalizing factor $e^{(s-1)(\lambda-R_*)}$, supplied in expectation by the last two factors. Finally $E B_\rho=\rho$ normalizes the successful location as in §3.

This estimator is bounded by $C' s^{-k}e^{2\gamma(1+bK^2\log D)}$. Independently sample $X'\sim p$ exactly and compute another $\widehat a(X')$. To estimate $g(x)/p(x)$ use $Z_H/Z_{\|\cdot\|^2}$ times a fresh $B_\rho$ times a coin of probability $e^{V(x)-\|x\|^2}$. The coin uses the same no-veto ray construction as above with integrand $(2Ux-\nabla V(Ux))^\top x$ in $[0,\|x\|^2]$. Subtract the first estimate from the product of the other two independent estimates. This gives $Z(x)$ by the capped density identity. Choose $\gamma$ sufficiently small after fixing $K,\nu$ to obtain the asserted bound.

All geometric lengths have continuation probabilities bounded away from one. The largest Poisson mean on this box, even after tilting, is $O(\log D)$. At argument $\theta/\log D$ each count has moment generating function at most $1+O(\theta)$ uniformly for small $\theta$. Conditioning off the guarantee preserves this estimate by applying it to the excess above 1 and using the constant lower bound on the conditioning probability. Summing over geometric lengths, or using the failed-trial series for exact sampling, gives a bounded moment generating function at that argument for each block's total cost. The maximum over $D$ therefore has expected cost $O(\log^2 D)$. Adaptive block programs can advance one paid call per unfinished lane per round. This accounting includes the pilots and unsuccessful trials.

### Correcting the joint law on an infrequent branch

Choose $a_0=D^{-\zeta}$ with $\zeta,\nu>0$ small enough that $2\alpha c-1-2\nu-2\zeta>\beta$. With probability $1-a_0$ return the independent capped draws. Otherwise repeat the following proposal until accepted. Draw the exact box product $X\sim\bigotimes_i p_i$, generate independent $Z_i(X_i)$, and form

$$
U=\prod_i(1+Z_i),\quad W=1-(1-a_0)U,\quad W'=\min(2a_0,\max(0,W)).
$$

Accept with probability $W'/(2a_0)$. Before clipping, $E[U\mid X]$ is the product density ratio and $E W=a_0$. Under the proposal the $Z_i$ are independent, centered and bounded by $u$. Since $|\log U-\sum_i Z_i|\le2Du^2=o(a_0)$, Hoeffding bounds the clipping probability by $2\exp(-\Omega(a_0^2/(Du^2)))$. Also $E U^2\le e^{Du^2}$. Thus $d=E|W'-W|$ is at most $\exp(-D^{\beta+\Omega(1)})$ by Cauchy–Schwarz. Acceptance tends to $1/2$. Replacing $W$ by $a_0 W'/E W'$ costs at most $2d$ in $L^1$, hence the final TV is at most $d$. Retries cost $O(a_0\log^2 D)=o(L_D)$ in expectation. This proves the claimed upper coefficient. It needs no exact evaluation of the capped law, its normalizer or a joint likelihood ratio.

## 5. Why even dependent exact samplers must wait

Let $0<\beta\le1$, $n\sim cL_D$ with $c<(1+\beta)/(2\alpha)$, $m=n+2$, and use the parity families in §2. For an exact sampler take $\beta=1$. Here we may use the indicator of a fixed test region in §2 and recode it as $h=\pm(2\mathbf1_{\rm region}-1)$, oriented for positive correlation. This doubles the parity signal since $E\chi=0$. Write $\delta$ for that new signal. Both output labels are now attainable. Let $E$ denote stopping by $n$ calls, pad early stops with null queries, and set
$$
t=\tfrac18 D^{(\beta-1)/2},\qquad
W=\prod_i(1-t\chi_i h(X_i)),\qquad
W_c=\min(W,e^{D^\beta/2}).
$$
The true product gives $E_{\rm true}W=(1-t\delta)^D$. By the common prior and the TV assumption,
$$
E_{\rm alg}W_c\le e^{-tD\delta}+e^{-D^\beta/2},
\qquad tD\delta\ge D^{(1+\beta)/2-\alpha c+o(1)}.
$$
Only exactness of the **marginal output law** or its stated tolerance has been used.

For local observations, conditional on an early tape and history, weighting the fair unread signs by $W$ defines a probability law, independent across blocks. Under that tilt $\log W$ has mean at most $Dt^2$ since $\log(1+z)\le z$, and variance at most $4Dt^2$. Thus the clip removes at most $o(1)$ of the tilted mass by Chebyshev. Consequently $E_{\rm alg} W_c\ge (1-o(1))\Pr(E)$ and $\Pr(E)=o(1)$. For exactness alone one can even use the unclipped product at constant $t$, obtaining $\Pr(E)\le(1-t\delta)^D$ immediately. This settles G and F in all dimensions, and S for $b\ge2$.

### Scalar S requires a different argument

Counting transcripts was enough to bound an upper tail in §2. It cannot ensure a **lower** bound on the conditional mean of a positive product. With one hidden sign per block, a central sum of the hidden signs and labels aligned with the read signs make this mean $(1-t^2)^{D/2}$, exponentially small. We leave two signs unread and smooth the **instances**. Oracle replies remain exact.

Let $N=Dm$, $\ell=\log(2N)$, $\tau=1/(10\sqrt\ell)$. In §2 take independent $\xi_j\sim N(0,\tau^2)$ conditioned on $|\xi_j|\le1$, one per sign in each block. Grant both $\sigma_j,\xi_j$ at each queried transition. Remove all eventually exposed contributions from each observed total, using the known common step amplitude. The remaining information is
$$
A(\sigma+\xi)=s
$$
on the unread coordinates, where $A$ has at most $n$ rows with entries 0 and 1. A previously queried partial transition never survives as an unknown coefficient.

**Adaptive conditioning.** Fix the tape. A path specifies the finite sequence of transition indices and plateau masks. For a fixed path the augmented observations are a fixed coordinate projection and linear sums. The condition that the strategy follows this path is measurable in those observations alone, by replay. Thus on a realized path the conditional distribution is ordinary conditioning of the independent prior on those coordinates and sums. There are finitely many masks for fixed $D,m,n$. This argument works for each prefix and for singular row sets after retaining independent rows. It avoids treating the continuum of possible numerical replies as a countable union.

**Remove high leverage.** After the last call, while the orthogonal projection $P$ onto the remaining row space has a diagonal entry above $\ell^{-4}$, expose and delete its entire block, updating the right-hand side. Choose deterministically from the matrix. At most $O(\ell^7)$ blocks are deleted. Indeed, while rank $r$ is fixed, retain $r$ independent rows $A_0$. The integer determinant of $A_0A_0^\top$ lies between 1 and $N^r$ by Hadamard. Removing column $j$ multiplies the determinant by $1-P_{jj}$ by the determinant lemma. Removing more columns can only lower it. Restart after each rank drop, of which there are at most $n=O(\ell)$. This proves the bound, including the case of rank zero. In what follows $A$ denotes the remaining independent rows and $P=A^\top(AA^\top)^{-1}A$, with zero projection for rank zero.

**Typical size of the observed projection.** With probability $1-o(1)$ the history determines
$$
v=A^\top(AA^\top)^{-1}s=P(\sigma+\xi),\qquad \|v\|\le C\ell .
$$
Here and below vectors on the right are restricted to the remaining coordinates. Two separate bounds justify this assertion despite adaptivity.

* Fix all noises and the tape for analysis. Guess the at most $n$ integer sums of the **signs** on fully crossed steps, as in §2. Noises and exposed pairs then simulate the real replies. Under any fixed guess, conditioning only on that simulation's exposed signs leaves the rest fair, even after the deterministic block deletions. For a fixed rank-$r$ projection, $E\exp(\|P\sigma\|^2/4)\le 2^{r/2}$. To see this introduce a standard Gaussian $g$ and average $\exp(g^\top P\sigma/\sqrt2)$ first over signs using $\cosh x\le e^{x^2/2}$. A union bound over $(2N+1)^n$ guesses gives $\|P\sigma\|=O(\sqrt{n\ell})$ with high probability. No conditioning on the correctness of a guess is involved.
* Fix all signs and the tape and temporarily use untruncated Gaussians. Extend the strategy on invalid replies arbitrarily. Before round $j$, the unread noise has conditional mean $P_{j-1}\xi$ and covariance $\tau^2(I-P_{j-1})$ in the old coordinates. The new query fixes which coordinates will disappear and the new masks **before** its answers arrive. Include the deterministic final block deletions in the last round. Restrict to the surviving coordinates and project on the new row space. The projected old mean has norm at most $\|P_{j-1}\xi\|$. The centered remainder has rank at most $n$ and covariance bounded by $\tau^2 I$, hence norm at most $C\tau\sqrt{n+\ell}$ except with probability $e^{-\Omega(\ell)}$ by the Gaussian square moment bound. The actual projection after the round is exactly this random vector including the projected mean. Iteration from zero gives $O(n\tau\sqrt{n+\ell})=O(\ell)$ with high probability. Conditioning all noises back into $[-1,1]$ changes the exceptional probability by $o(1)$ since $2N e^{-1/(2\tau^2)}=o(1)$.

**Likelihood comparison at a typical early history.** Given the tape, all granted pairs and residual sums, the weight of an unread sign vector relative to the fair prior, up to a common normalizer, is
$$
K(\sigma)=
e^{-\|v-P\sigma\|^2/(2\tau^2)}
\Pr\{\|v-P\sigma+\tau(I-P)g\|_\infty\le1\}.
$$
This is Gaussian projection onto the observed row space followed by conditioning on the allowed box. The Jacobian and the truncation normalizer cancel. In particular $E_{\rm fair}K\le1$.

Write $W_U$ for the factors of $W$ belonging to undeleted blocks. Under the fair prior tilted by $W_U$, blocks remain independent. Each unread sign has mean zero because each block has at least **two** unread signs. Covariance has operator norm at most 2, since only a two-sign block can have a nonzero pair correlation. Consequently $E_{\rm tilt}\|P\sigma\|^2\le2n$. With probability at least $1/2$, $\|P\sigma\|\le2\sqrt n$. Also $\log W_U\le D^\beta/4$ with probability $1-o(1)$ under this same tilt by the mean and variance bounds above.

On the intersection, $\|v-P\sigma\|\le C'\ell$, and each coordinate has magnitude at most $\sqrt{P_{jj}}C'\ell\le C'/\ell$ because the difference belongs to the row space. Thus the Gaussian box probability is at least $1-2N e^{-1/(8\tau^2)}=1-o(1)$ for large $D$. It follows that $K\ge\exp(-O(\ell^3))$ there. The deleted factors together lie between $\exp(-O(\ell^7))$ and $\exp(O(\ell^7))$, so the clip is inactive on this event. Integrating $W_cK$ under the fair prior and dividing by $E_{\rm fair}K$ now gives
$$
E[W_c\mid\text{typical early history}]\ \ge\ \exp(-O(\ell^7)).
$$

This bound is uniform in the strategy and in its chosen output. Comparing with the stretched-exponential upper bound on $E_{\rm alg}W_c$ gives $\Pr(E)=o(1)$ after adding the atypical-history probability. Hence some input costs at least $n(1-o(1))$ in expectation. Let $c$ approach the threshold from below. This completes the expected lower bounds, including the scalar total-value case.

## 6. What the experiments test

[Main experiment](experiment.py) · [saved results](results.json) · [correction experiment](correction.py) · [saved correction results](correction.json) · [audit](check.py).

**Adaptive adversary.** For $m=3,n=2$, enumerate all $2^{3D}$ worlds. The action in each block is a transition. It reveals the sign and adds the preceding Hamming weight to the total after subtracting known offsets and the partial step. A plateau query is dominated by a neighboring transition because the extra sign lets one reconstruct the plateau. Each leaf votes separately by posterior majority. For a fixed first vector (sorted by symmetry), maximize over second actions separately in each first-reply cell for the adaptive score, or outside the sum for the fixed score. Maximization already includes randomized mixtures by linearity in the tape law. This is a parity-prediction game, **not** a numerical estimate of minimax sampling TV.

| Blocks | G, either strategy | S fixed | S adaptive | F, either strategy |
|---:|---:|---:|---:|---:|
| 2 | 1/2 | 1 | 1 | 1 |
| 3 | 1/2 | 7/8 | 11/12 | 1 |
| 4 | 1/2 | 13/16 | 13/16 | 1 |

**Scalar cancellation.** The rational fixture uses a related compact $C^2$ family with density before normalization $(1+tB_0)\prod_j(1+\sigma_j a H_j)$, $a=1/(4096m^2)$. The bump $64u^3(1-u)^3$ fills $[0,1/4]$, the event is $[1/4,1/2]$, and adjacent quintic smoothsteps $10u^3-15u^4+6u^5$ fill $[1/2,3/4]$, each with average $1/2$ in its transition. The log density has the same local-score and common log-height properties. Vary $t$ so $y\in[1/2,1]$. The coefficient bound permits $C_I=22$. Using exact rational arithmetic through the geometric remainder test, at $m=10$ the selected node gives $\log_{10}\delta=-55.73$ against a conservative certificate of $-81.66$. This fixture checks the numerical cancellation mechanism in a family where every normalizer is rational. The analytic argument in §2 covers the exponential step family directly. Signals this small give no useful numerical minimum for ordinary datasets.

**Why perturb the instances.** For the unsmoothed central total and $t=1/2$, the conditional product mean at $D=256$ is $1.0182\times10^{-16}$ with one hidden sign per block, versus $1.41560$ with two hidden signs and that particular aggregate. This is an adverse control for transferring the local proof to S. In a separate rank-two prefix example with 12 hidden signs, direct Gaussian conditioning and an integer convolution of tilted sign counts give the same conditional ratio $1.1702003057$. The analytic bound on change from truncating the jitter is below $7\times10^{-25}$, excluding numerical rounding. For this bound multiply the conditional single-coordinate Gaussian tail by the projection likelihood. If the projection has norm $r$ and leverage $p_j$, its coordinate shift is at most $\sqrt{p_j}r$. The sum $r^2+(1-\sqrt{p_j}r)_+^2/(1-p_j)$ is at least 1, with endpoints by limits. A union bound gives the loss relative to peak density. This checks a fixed fiber of the conditioning argument. It cannot certify all adaptive paths.

**Capping and cost controls.** Three proposal states with masses $(.2,.3,.5)$ have heterogeneous preliminary keeps, Poisson means and residuals. Coefficients of the first-success law follow by solving the recurrence for failed attempts followed by success. I compared charging every mark to charging only through the first veto and skipping marks after a failed preliminary coin, with identical proposal information. At eight marks on $10^6$ independent copies, joint Hellinger distances with fallback $q$ are $0.01580$ and $0.000705$ respectively. Giving the fallback a separate atom instead makes TV at least $1-(1-p_{\rm overflow})^D$, about $0.937$ even for the early-veto arm. The conditional generating function agrees with the recurrence within $3\times10^{-16}$ here. Early veto uses sequential adaptivity. The finite trial model has no fitted pilot and measures only the correction stage.

**Expected cost correction.** Independently summing the tilted history law and solving the untilted renewal recurrence give conditional overflow probabilities agreeing to $2.5\times10^{-16}$ across three locations at budgets 2, 4 and 8. This is a floating calculation with series truncated at 52 marks per component and 100 history lengths in the tilted check. In a separate exact finite-sum model up to floating rounding, $D=192$ target signs are fair, the capped/target density ratio per block is $1+0.0015X_i$, and $Z_i=0.003Y_i$ with $\Pr(Y_i=X_i)=3/4$. The baseline gets the true ratios for free. Binomial convolution sums the entire output law by Hamming weight.

| Correction probability | TV with noisy estimate | TV with exact ratios | Mean extra proposal vectors with noisy estimate |
|---:|---:|---:|---:|
| 0 | 0.008287 | 0.008287 | 0 |
| 0.01 | 0.006580 | 0.004205 | 0.0197 |
| 0.10 | 0.0000504 | $5.18\times10^{-10}$ | 0.1999 |
| 0.20 | $1.53\times10^{-10}$ | below reliable precision | 0.4000 |

The common branch uses one capped vector with probability $1-a_0$. The last column charges all correction attempts including rejections, each with a fresh target vector and 192 noisy estimates. These are stipulated tests with no tuning, fitting or discarded failures. The table isolates the distributional identity. It establishes no full-oracle time advantage. All pilot costs for the actual construction are included in §§3–4. A tiny correction budget can leave most of the bias.

### Reproduction

Run in this directory with Python 3.14 and the standard library only. The audit regenerates every fixture except the largest and smallest exhaustive games, independently implements the constructive adaptive strategy, and checks hard numerical targets. It took about one second here. The full runs took about nine seconds combined on one CPU.

Fast audit

```bash
python3 -B check.py
```

Full reproduction

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
python3 -B experiment.py > results.json
python3 -B correction.py > correction.json
python3 -B check.py
```

## 7. Priority and decision

**Closest published work.** [Holzmüller and Bach, JMLR 2025, §2.2, Lemma 10, Theorems 11–12 and Proposition 13](https://www.jmlr.org/papers/volume26/24-1494/24-1494.pdf#page=11) give a capped rejection mixture and the compact upper bound with a half-budget split. They explicitly discuss increasing the exponent toward $n$. An $o(n)$ pilot of $n/\log n$ points already gives the leading value upper exponent from their argument. Their stochastic sampling lower bound requires a radius growing fast enough that $B n^{-r/b}\gtrsim 1+\log n$. The fixed-radius parity lower bound fills a different regime. Their one-evaluation exact result with a known normalizer on a smaller class explains why the unknown denominator matters. [Achddou et al., ALT 2019, definition of loss](https://proceedings.mlr.press/v98/achddou19a/achddou19a.pdf#page=6) optimize rejections within adaptive rejection sampling. [Chewi et al., COLT 2022](https://proceedings.mlr.press/v178/chewi22b.html) vary the one-dimensional condition number. Neither is the fixed-condition, many-block minimax experiment.

**Closest algorithms and preprints.** [Chen, Chewi, Daskalakis and Rakhlin, Algorithm 1 and §§3.1–3.2](https://arxiv.org/pdf/2602.01338#page=6) supply first-order rejection via bounded random marks, Poissonization and line integrals. [Ou and Wang, Corollary 5.1 and Appendix F](https://arxiv.org/pdf/2609.12590#page=13) establish gradient-only exact sampling with bounded expected cost in fixed dimension at fixed conditioning and discuss deterministic truncation. Their single-block mean does not give the sharp maximum over unrelated simultaneous lanes. [Zhang, 14 December 2026](https://arxiv.org/abs/2612.22215) explicitly exploits freedom to compensate across outcomes for exact sampling with interval weights. Its finite item acquisition model differs from evaluating smooth potentials. I would claim neither Poisson rejection nor the general idea of compensating across outcomes.

**Lab connection and scope.** The S oracle, real-operation convention and deadline are a direct restriction of the [OpenAI mathematical model and theorem, lines 15–68](https://github.com/openai/math/blob/main/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/introduction.tex#L15-L68). That work gives a subpolynomial upper bound in general dimension. [Zhou and Suzuki](https://arxiv.org/abs/2611.05813) give a general $\exp(\Omega(\log^{1/3}d))$ lower bound with interdependent hidden structure. It does not apply to a supplied fixed-dimensional factorization. The shared idea of a test depending on the instance is an analogy. The parity construction and expected-cost arguments here do not invoke those general results.

**Correctness.** I could break the tempting conditional-fairness shortcut and the one-unread-sign version of the expected-cost proof. The actual hard-cap argument survives. The one-variable moment proof in §2 and the bounded density-error estimator in §4 give independently checkable alternatives to more fragile steps. I see no remaining mathematical gap under the stated oracle conventions. In particular the continuous perturbations in §5 are bounded input parameters, never oracle noise. The extension has yet to receive independent proof review. Losing §5 would leave the original deadline result and the expected lower bounds for G and F intact.

**Usefulness.** This is a result about query complexity. Its concrete guidance is to expose per-factor values when available and to distinguish a deadline from exactness. One call still processes $Db$ coordinates. Effective constants can be severe, and repeated identical factors allow pooling. Unknown partitions, couplings, approximate arithmetic and wall-time superiority are outside this review. The computations test the proof mechanisms, with no end-to-end implementation of the asymptotic correction sampler.

**Publication fit.** Pursue for a leading journal in mathematical statistics or learning theory. The case rests on the sharp compact lower bound, the difference between S and F, and the change in leading constant with accuracy under expected cost. The literature comparison narrows these claims without establishing priority by absence. A systems paper would need separate evidence.

**Decisive falsifier.** A uniform TV-0.1 scalar S algorithm with a hard cap $(0.49+o(1))L_D$ defeats the original separation. An exact scalar S algorithm of worst-input mean $(0.99+o(1))L_D$ would defeat the new endpoint even if it had a much larger worst-case cap.

**Single next proof to commission.** Independently prove or refute the bound $E[W_c\mid\text{history}]\ge e^{-O(\ell^7)}$ outside an $o(1)$ exceptional set for arbitrary adaptive prefix sums and revealed coordinates in §5. Include histories where the last exposure collapses the rank of earlier sums. This is the least standard step and the one the fixed-matrix numerical test cannot settle.

