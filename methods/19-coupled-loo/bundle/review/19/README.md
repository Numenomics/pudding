# Can exact case deletions beat importance sampling?

**Verdict for [Numenomics/papers #19](https://github.com/Numenomics/papers/issues/19) — pursue for a specialist venue.** The strongest result concerns how much of a joint simulation can be shared. At every fixed degree $m\ge1$ a polynomial displacement, cut off in the tails, permits **all** the one-case deletions and the full fit to share a latent input except with probability $O(n^{-(m+2)/2})$ per frame. I get a matching lower bound for a natural scalar class, and the sharp affine constant. Two Taylor tests suffice for the upper bound. They avoid simulating Poisson lists even at low orders.

The numerical case for using these draws to estimate ordinary summaries is weak. On Wells the affine sample had RMS error $1.89\,10^{-4}$ in deletion effects. A fourth-order unbiased control using only the full fit gave $2.40\,10^{-6}$ and nine nodes per dimension of deterministic quadrature gave $3.12\,10^{-12}$. For a threshold probability I prove a worse variance order for **every** unweighted paired empirical difference, even with optimal coupling. The reusable unweighted draws and their exact marginal laws are the reason to keep the project.

[Source issue text](../../../tensor-cuts/explorations/ISSUES.md) · [Earlier construction](../../../tensor-cuts/explorations/frontier/06/README.md) · [Earlier higher orders](../../../tensor-cuts/explorations/deletions/README.md) · [Saved trials](trials.csv) · [Summary](summary.csv) · [Checks](checks.txt)

## What is actually supplied and returned

The input is the $n$ individual design rows $X_j$, binary labels $y_j$, a convex quadratic negative log prior and a regular center $c$, or sufficient conditions for finding it below. We have random access to the data, the analytic logit losses and their derivatives, and unit-cost real arithmetic, elementary functions, comparisons and random variates. A black box providing only full-posterior samples or a total log density is insufficient. Obtaining the row information, building the series and retaining the data costs at least a pass for this implementation. If the full input is an existing dense array of $nS$ log likelihoods, reading all of it already costs $\Omega(nS)$.

Let $\theta=c+Bz$, with $B^\top\nabla^2 V_{\rm raw}(c)B=I$, $u_j=B^\top X_j$, $t_j=X_j^\top c$, $\rho(t)=\log(1+\exp t)$ and $\ell_j(z)=\rho(t_j+u_j^\top z)-y_j(t_j+u_j^\top z)$. Write $V$ for the full potential with $V(0)=0$ and $W_i=V-\ell_i+\ell_i(0)$ for an omission, including $W_0=V$. Fix dimension $d$ and order throughout. Require, with $h=n^{-1/2}$,

$$
\max_j\|u_j\|\le C h,\qquad \|g\|=\|\nabla V(0)\|\le C h .
$$

No limiting design distribution is needed. Constants must be available or bounded from data. Statements hold for sufficiently large $n$. On any fixed ball the Hessian of $W_i$ is $I+O(h)$, uniformly, by the bounded third derivative and $n h^3=h$. On every ray the secant from zero to a sufficiently large **fixed** radius exceeds any chosen fixed slope for large $n$. Convexity then gives uniform exponential tails with that slope, including for polynomial moments. Normalizers are bounded above and away from zero. This also covers a flat prior when these conditions hold.

The output has $S$ independent frames. Within a frame each fit has its prescribed posterior marginal and different fits are dependent. Store a map per fold, one common input per frame and overrides for earlier winners, **including the full fit**. At fixed $d,m$ this costs $O(n+S)$ in expectation. Reading a named draw with indexed overrides takes constant time, expanding a fold costs $O(S)$, writing all samples costs $\Theta(nS)$. Worst-case dense overrides can occupy $O(nS)$. An arbitrary black-box function applied separately to each draw has no linear-time guarantee. For all coefficient averages, sum the common input monomials once, contract with each stored map and add override differences. The same works for fixed-degree polynomial summaries.

**Center and preprocessing.** The supplied-center calculation needs $O(nd^2+d^3)$ for whitening, plus fixed-order tensors. A dense derivative of order $p$ can cost $O(nd^p)$ and have $d^p$ entries. If raw rows are uniformly bounded, $X^\top X/n$ is bounded below, the prior is fixed and the mode lies in a known compact ball, the earlier randomized center argument works. On a slightly larger ball, $\lceil\sqrt n\rceil$ rows sampled with replacement give uniformly positive curvature and score at the full mode $O(n^{-1/4})$ for the average objective with constant probability, by fixed-dimensional second moments. Projected gradient with the uniform Lipschitz bound needs $O(\log n)$ steps for this accuracy. Two full Newton steps square that error twice, hence parameter error $O(n^{-1})$ and whitened gradient $O(h)$. Check the score and location, restart on failure. Expected work is linear. Actual timings below include the prototype's capped full Newton fit and residual score, not this randomized algorithm. The hypotheses on whitened rows alone do not supply a center-finding cost.

## A simpler exact simulator and its rates

Let $K=m+2$. For a constant translation take $m=0,K=2$ as well. On $\|z\|\le R=A\log n$ use

$$
T_i(z)=z+\sum_{j=1}^{K-1}h^j v_{ij}(z),\qquad \deg v_{ij}\le j-1,\qquad T_0(z)=z.
$$

Put $F_i=W_i(T_i)-\log\det DT_i$. There are constants $b_i$ aligning heights so that
$|F_i-b_i-V|\le C_1 h^K(1+\|z\|)^p$ on this ball. Here is the construction and the part of its proof that controls the rates.

1. Taylor expand $V$ through degree $K+1$. The order $h^j$ term has degree $j+2$, with the gradient also at order one. Each derivative bound follows from $n\max\|u_i\|^{j+2}=O(h^j)$. The corresponding omission term has degree $j$. Divide out these powers of $h$ so the coefficients are bounded, allowing them to depend on $n$.
2. Before inserting $v_{ij}$ the order-$j$ residual polynomial $P$ of $F_i-V$ has degree at most $j$. The common degree $j+2$ term cancels, replacing one variable by an order-$l$ displacement adds at most $l-2$ to its degree, and derivatives in the log Jacobian lower the degree further. The new field contributes $z^\top v-\operatorname{div}v$. For probabilists' Hermites $P=\sum a_\gamma H_\gamma$, set $v=-\sum_{|\gamma|>0}a_\gamma\nabla H_\gamma/|\gamma|$. The operator $z^\top\nabla-\Delta$ multiplies $H_\gamma$ by $|\gamma|$. Accumulate the remaining constants in $b_i$.
3. For $p_i=\rho'(t_i)$, $s_i=(p_i-y_i)u_i$, $H_i=p_i(1-p_i)u_i u_i^\top$ and $\mathcal T=\nabla^3V(0)$ the first two actual displacements are $s_i$ and $(H_i-\mathcal T[s_i])z/2$. Moving just the quadratic part of the full density misses $\mathcal T[s_i]$, generally of the same order as $H_i$.
4. Multiply the displacement by a smooth cutoff equal to one up to $R$ and zero beyond $2R$, with derivative $O(1/R)$. The displacement stays $O(h)$ and its derivative is $O(h^2+h/R)=o(1)$. The fixed point equation for the inverse is a contraction and the determinant is positive. Convexity is required only before mapping. Uniform Taylor remainders, terms of formal order at least $K$ from the finite compositions, and the log determinant series tail $2d\|DT_i-I\|^K/K$ for norm at most $1/2$ give the claimed bound. One may sum absolute polynomial coefficients and use derivative suprema and row norm power sums, taking maxima over fits in preprocessing.

**Two deterministic tests.** This is an alternative to the earlier Poisson thinning proof. Use a uniform direction and $\operatorname{Gamma}(d,\lambda)$ radius $r$ with fixed rate, so proposal density is proportional to $e^{-\lambda r}$. The secant argument and small displacement give $G_i=F_i-b_i+C'-\lambda r\ge0$ globally for a fixed common $C'$. Compare every $G_i$ with the **same** unit exponential $E$, accepting if $E\ge G_i$. The following tests determine exactly those decisions.

* Outside $R$, evaluate the exact gaps for all folds. Take $A$ large enough that this event has probability $O(h^{K+2})$ under the proposal, including its polynomial tail factor.
* Inside, compute the full Taylor polynomial of degree $K+1$ at $z$ plus $C'-\lambda r$. Every gap lies within $H=C_2h^K(1+r)^{p'}$ of this one number by the preceding bound and Taylor remainder. Outside this interval all decisions agree. Inside, scan the fits.
* In that scan compute the degree **$K+3$** full Taylor polynomial at each $T_i(z)$, subtract the exact omitted loss change, log determinant and $b_i$, and add $C'-\lambda r$. Each gap is now known to within $J=C_3h^{K+2}(1+r)^{K+4}$ since $n h^{K+4}=h^{K+2}$. Only for a fit whose own interval contains $E$ evaluate its $O(n)$ exact gap. There is no need to evaluate the other exact gaps.

The exponential density is bounded by one. Given $z$, the coarse scan probability is at most $2H$. **Unconditionally on the first test**, each exact evaluation inside the ball has probability at most $2J$. The expected work above a constant per proposal is therefore

$$
O(nh^K+n^2h^{K+2})=O(h^{K-2}).
$$

This accounts for all $n$ chances to need exact work and the full tail scan. Gamma moments absorb the radial polynomials. For $K\ge4$ even the original $O(n^2)$ direct scan at the first uncertain event suffices for constant expected cost. For small $K$ the second test is what makes this particular proof work. Its degree-five or higher tensors may cost more than thinning in practice.

Record first successes per fit. End the frame at the first inner proposal certified for universal acceptance by the coarse test, preserving every earlier winner. On a fixed annulus the probability of such a stop is bounded below, so geometric renewal gives bounded expected proposals and independent frames. Standard rejection and change of variables give the individual laws. Any disagreement requires a scan or tail visit, with probability $O(h^K)$ over the entire frame, without a union bound over folds. Storing even an entire vector of $n+1$ replacements per such frame has bounded expected cost. This proves the claimed $O(n+S)$ expected work and storage, including all coefficient averages. The shift, affine and quadratic split bounds are $O(n^{-1}), O(n^{-3/2}), O(n^{-2})$. These concern latent inputs, not equality of the transformed coefficients. The new tests are a proof construction. The empirical runs below use the original thinning implementation.


## A matching obstruction at every fixed degree

Consider the balanced one-intercept model with unit Gaussian prior. For this section and the threshold example only, use $h=(1+n/4)^{-1/2}$, a constant-factor change. Omit a failure. The standardized potentials are

$$
V(z)=h^2z^2/2+n\log\cosh(hz/2),\qquad W(z)=V(z)-hz/2-\log\cosh(hz/2).
$$

**Claim.** For $X$ drawn from the full law, take deterministic strictly increasing maps $T$ that agree with a polynomial of degree at most $m\ge1$ on $[-1,1]$, with arbitrary behavior subject to monotonicity elsewhere. The infimum of $\operatorname{TV}(\mathcal L(T(X)),\pi_{-i})$ is $\Theta(h^{m+2})$. The same order holds for the minimum possible probability of any exception in a representation using the full draw as reference and such maps for the omissions. This allows coefficients tuned separately at every $n$. Reflection of $X$ handles decreasing maps. For translations the order is $\Theta(h^2)$.

The upper bound follows from the construction above. For an actual global translation, removing the cutoff changes its law by at most the tail probability. To prove the lower bound we need the leading monomial of **every** formal transport term. Write $T_*(z)=z+\sum_{j\ge1}h^j v_j(z)$ formally, $\deg v_j\le j-1$. Put $t=hz$ and $l_{j-1}=[z^{j-1}]v_j$. The diagonal series is

$$
L(t)=\sum_{k\ge0}l_k t^k
     =\frac{t/2+\log\cosh(t/2)}{2\tanh(t/2)}.
$$

Indeed $V=h^{-2}\Psi(t)+t^2/2-\Psi(t)$ with $\Psi(t)=4\log\cosh(t/2)$. First eliminate $n$ by $n=4/h^2-4$ and collect like powers, so these scalar jet coefficients are independent of $h$. In the formal substitution $hT_*(t/h)=t+h^2 L(t)+O(h^3)$, terms of weight zero in $W(T_*)-V-\log T_*'$ are $\Psi'(t)L(t)-t/2-\log\cosh(t/2)$. The Jacobian and the other increments cost positive powers of $h$. The constant in $t$ is zero. This argument extracts one coefficient at a time, without evaluating an infinite transport at $z=t/h$.

**Why none vanishes.** Put $x=t/2$. The even part $x\coth(x)/2$ has all coefficients nonzero by the [partial fractions of coth, DLMF 4.36.3](https://dlmf.nist.gov/4.36.E3). At $x=iu$ the odd part is $i(-\log\cos u)\cot u/2$. Write $\tan u/u=\sum a_k u^{2k}$. By the [cosine product, DLMF 4.22.2](https://dlmf.nist.gov/4.22.E2), $a_k=2\sum_{j\ge0}[(j+1/2)\pi]^{-2k-2}$, a positive log-convex sequence by Cauchy–Schwarz. With $s=u^2$,

$$
\frac{(-\log\cos u)\cot u}{u}=
\frac{\sum a_k s^k/(2k+2)}{\sum a_k s^k}
=\sum b_k s^k.
$$

For $k>0$ subtract $r=a_k/a_{k-1}$ times the previous convolution equation from the current one. The left side is $a_k(1/(2k+2)-1/(2k))<0$. The right side is $a_0 b_k+\sum_{j=1}^{k-1}(a_{k-j}-r a_{k-j-1})b_j$. By induction the sum is nonnegative, so $b_k<0$ and $b_0=1/2$. This proves the nonvanishing needed at all degrees.

**From densities to maps.** Truncate the constructed transport after order $m+2$ and apply the cutoff. Its TV error is $O(h^{m+3})$. If some admissible $T$ has TV error $\epsilon$, monotonicity gives $|F_W(T(x))-F_V(x)|\le\epsilon$ at every $x$ for the normalized CDFs. For small $\epsilon$ and $|x|\le1$ the two maps have images in one compact interval by convergence to the normal and tail control. The deleted density is bounded below there. Thus the maps differ uniformly by at most $C(\epsilon+h^{m+3})$. Their difference on $[-1,1]$ is a polynomial of degree at most $m+1$ with leading coefficient $h^{m+2}l_{m+1}$. A fixed-order finite difference, or equivalence of polynomial norms, bounds that coefficient by a constant times the supremum. Hence $\epsilon\gtrsim h^{m+2}$. The translation version uses the missing linear term $h^2 z/8$. Any coupling must disagree at least by TV. The lower bound uses one omission, while the upper bound covers all omissions at once.

For affine maps an invertible full map can be composed out of the representation. For higher orders the restriction to the full draw as reference matters. Composing with an inverse may leave the polynomial class. This proof makes no claim for arbitrary codecs, nonmonotone rearrangements or a learned nonlinear reference.

### Optimal affine constant for one deletion

For $T(z)=a+bz$, use symmetry to take $b>0$. The two-point version of the CDF argument shows that any sequence with TV at most $O(h^3)$ must have $a=h/2+Ah^3$, $b=1+h^2/8+Bh^3$ for bounded $A,B$. With $Z\sim N(0,1)$,

$$
\operatorname{TV}/h^3=\tfrac12 E\left|(A-1/8)Z-Z^3/24+B(Z^2-1)\right|+o(1).
$$

To see this, expand $V=z^2/2-h^2 z^4/48+O(h^4(1+|z|)^6)$ and subtract $hz/2+h^2z^2/8$ for $W$ at this precision. The normalized log gap has the displayed cubic and linear terms, and subtracting the normalizing constant centers the quadratic. On a sufficiently large multiple of $\log(1/h)$ the integrated remainder is $O(h^4)$ by the exponential moment bound. The complementary tail is $o(h^3)$ uniformly in bounded $A,B$. Convexity and symmetry permit $B=0$. Under weighting by $|Z|$, $Z^2$ has exponential law with mean two and median $2\log 2$. The minimizing $A$ is $1/8+\log(2)/12$. The limiting infimum is

$$
\frac{\sqrt{2/\pi}\log 2}{24}=0.0230438097\ldots
$$

[Exact rational coefficient recursion and independent quadrature](sharp.py) agree with the diagonal series through 12 terms. At $n=65\,536$, TV divided by $h^3$ was 0.0831127 for the original affine map and 0.0230441 after the translation adjustment ([results](sharp.txt)). This constant is for pairwise TV, not the rejection algorithm's scan probability.

## A statistical counterexample even to perfect transport

Use the same model, $f(z)=1_{\{z>0\}}$ and the deletion change $\delta=E_{-i}f-E_0f$. The relative inverse likelihood is $w=(1+\exp(hz))/2$. Taylor expansion and symmetry give $\delta=h/(2\sqrt{2\pi})+o(h)$. For any joint draw $D=f(Y)-f(X)$ takes values in $\{-1,0,1\}$, so $ED^2\ge |ED|$. With $S$ independent frames the unweighted difference has MSE at least $\delta(1-\delta)/S=\Omega(h/S)$.

In contrast, the self-normalized estimate on $S$ full draws is $\widehat\delta=\overline{(f-\bar f)(w-1)}/\bar w$. Here $\bar w\ge1/2$, $\|w-1\|_2=O(h)$, $|f|\le1$. Replacing each of the sample means of $f(w-1)$ and $w-1$ by its expectation costs $O(h/\sqrt S)$ in RMS. The remaining replacements of $\bar f$ and the reciprocal denominator cost at most this much by boundedness and $|E(w-1)|=O(h)$. Thus MSE is $O(h^2/S)$ including bias. There are just two distinct omission types, so both estimators can use linear work. This comparison covers raw empirical differences. It leaves open weighting or variance reduction on a coupled sample.

At $n=1024$, $S=2048$, the unweighted RMSE floor is **0.002450**. Ordinary IS achieved **0.000216** over 512 repeats ([code](indicator.py), [results](indicator.csv)). The floor uses numerical half-line integrals truncated at 32. The independent full sampler uses a Laplace proposal, with $V\ge r^2/4\ge r-1$ to radius four and the convex secant thereafter. All candidates including batch excess are counted.


## An unbiased full-fit competitor for means and log scores

This targets all coefficient changes and log scores, with no deletion draws. Return to $h=n^{-1/2}$. Let $p_i=\rho'(t_i)$, $q_i=|p_i-y_i|$, $a_i=(1-2y_i)u_i$. Under the full posterior define

$$
w_i=1+q_i(\exp(a_i^\top z)-1),\quad u_i^*=E(w_i-1),\quad
v_i^*=E[z(w_i-1)],\quad \mu=Ez .
$$

Since $w_i$ is the ratio of the likelihood at the center to the likelihood at $z$, the exact standardized mean change and held-out log score are

$$
\Delta_i=\frac{\mu+v_i^*}{1+u_i^*}-\mu,\qquad
L_i=-\ell_i(0)-\log(1+u_i^*).
$$

**Claim.** For any fixed integer $k\ge1$, there is an exactly unbiased real-arithmetic estimator of every $\Delta_i,L_i$ from $M$ independent replicates, with uniform per-item MSE $O(h^{2k+2}/M)$, expected work $O(n+nM)$, and streaming storage $O(n)$. In an $O(n+S)$ work budget take $M=\lceil S/n\rceil$, giving $O(n^{-k}/S)$ MSE. Here $S$ is a budget parameter. Streaming is possible one replicate at a time. The experiment batches all replicates and therefore stores $O(n+M)$ numbers in expectation. Each replicate uses three independent full draws on average and a complete score pass for each. There are no $S$ independent deletion draws behind these estimates.

[Implementation](controls.py) uses the following polynomial control. For $f=z$, $w_i-1$ or $z(w_i-1)$ componentwise, subtract
$\mathcal A_V b=\nabla V^\top b-\operatorname{div} b$ from the exact $f$. Its expectation is zero by integration by parts for polynomial $b$ using the exponential tails. Construct $b$ through order $k$ so the controlled $f$ is a deterministic constant plus an $O_{L^2}(h^{k+1})$ remainder.

* Expand the exponential in $f$ through order $k$. Its remainder is bounded by $C h^{k+1}(1+r)^{k+2}\exp(C h r)$. Expand $\nabla V=z+\sum_{j=1}^k G_j+\mathrm{rem}$, with $G_j$ of order $h^j$, degree at most $j+1$, and $g$ included in $G_1$. The gradient remainder is bounded globally by $C n h^{k+3}r^{k+2}$. Both are uniform in $L^2$, even after multiplication by any fixed polynomial of bounded coefficients.
* At each order $j=0,\ldots,k$ take the remaining polynomial $P_j$ of $f-\mathcal A_V b$. Use the positive Gaussian inverse to solve $z^\top b_j-\operatorname{div}b_j=P_j-E_N P_j$. Keep the constant and subtract $G_l^\top b_j$ at later orders $j+l$. The degree is at most $j+1$ before the solve, at most $j$ for the field, so the induction closes. The code solves just once for $z$ and the common monomials $z^\alpha,z z^\alpha$ of initial order $|\alpha|$, then combines them with row coefficients $q_i a_i^\alpha/\alpha!$. The realized control uses the **exact** score. This proves unbiasedness of the primitive estimates $\widehat\mu,\widehat u_i,\widehat v_i$ and the remainder bound. Using only their constants gives the deterministic higher-order influence competitors in the tables.
* Write $b_i=1+u_{i,\mathrm{const}}=1+O(h)$ and $X_j=(u_{i,\mathrm{const}}-\widehat u_{ij})/b_i$ on fresh independent full draws, sharing each draw across all rows. For an independent depth with $P(N\ge l)=2^{1-l}$ for $l\ge1$, set
$$
P_l=2^{l-1}\prod_{j=1}^l X_j,\qquad R_i=1+\sum_{l=1}^N P_l,\qquad Q_i=\sum_{l=1}^N P_l/l.
$$
Then $ER_i=b_i/(1+u_i^*)$ and $EQ_i=-\log((1+u_i^*)/b_i)$. Indeed each included product has mean $(EX)^l$ after accounting for survival, and its $L^2$ norm including survival is $2^{(l-1)/2}\|X\|_2^l$. Since $\|X\|_2=O(h^{k+1})$, the series converge absolutely in $L^2$ for large $n$. On an independent numerator draw return
$$
(\widehat\mu+\widehat v_i)R_i/b_i-\widehat\mu,\qquad
-\ell_i(0)-\log b_i+Q_i .
$$
Independence gives exact means and the variance bound by the same norm estimates. Across rows the estimates are correlated. Total score MSE is bounded by $n^2$ times the maximum pointwise MSE, with no automatic factor-$n$ gain.

Finite samples need $b_i>0$ and, for this proof of finite variance, $E X^2<1/2$. The code checks positivity. [Numerical integration](moments.py) of the second moment is evidence only. For order four, the largest value was $2.49\,10^{-8}$ on Wells and **0.396** on the spike. The latter is close enough to the threshold that short runs can severely understate risk. On repeated blocks of 64 heterogeneous rows, doubling from 2,048 to 4,096 reduced RMS residuals in $v^*$ by factors 2.01, 2.85 and 5.70 at orders 1, 2 and 4, compared with $2^{(k+1)/2}$ of 2, 2.83 and 5.66 ([moments](moments.csv)). These are observed rates for primitive residuals. The theorem supplies upper bounds. The dense implementation grows quickly in dimension, already taking 183 ms median for deterministic order six at $d=3,n=800$.

## Experimental audit

[Study](study19.py) compares the same raw data and standardized estimands. The two real fixtures are the [Bangladesh wells model](../../../apin/models/wells_dist100_model.stan), 3,020 households, intercept and distance/100 with flat prior, and the [1992 US election data](../../../apin/upstream/posteriordb/posterior_database/data/info/nes_logit_data.info.json), 1,179 voters, intercept and income minus three with Gaussian precision 0.1. The latter regression is my choice. The three-dimensional simulation uses 800 rows from the earlier bounded synthetic generator. The adverse control uses the generator at 1,000 rows with one last feature set to ten and its label forced to zero. Maximum standardized row norms were 0.286, 0.137, 0.202 and 1.187.

For each method, error columns give RMS over independent runs and, as applicable, all folds and coordinates. “Total” is RMS of the signed sum of pointwise log-score errors **within each run**, preserving dependence. One-thread elapsed medians include fitting, construction, candidate excess, scans, scoring and failures. Common input load, Python imports and reference generation are excluded. There was no fitted tuning parameter. The fixed grid of orders and budgets is reported in full in [summary.csv](summary.csv), with setup, counts and extreme errors. [Trial records](trials.csv) include all failed attempts. Timings on a shared host compare these implementations. They do not predict production throughput.

* Shift and affine use 2,048 frames, the original exact-acceptance algorithm, patched means and the [randomized Taylor held-out probability](../../../tensor-cuts/explorations/frontier/06/predict.py), followed by a logarithm. This last score can have log bias. The 2,048-draw full competitors use self-normalized inverse likelihoods (SNIS), a quadratic moment contraction (IS2), or Pareto smoothing of the top $\lceil\min(S/5,3\sqrt S)\rceil$ weights with the Zhang–Stephens fit. PSIS averages the observed likelihood under the smoothed weights. Full PSIS and SNIS exploit repeated design-label pairs, with only ten distinct types for the election data. All observed maximum Pareto shape estimates were below 0.47. No moment-matching rescue was warranted by a high shape estimate. The vectorized PSIS calculation was independently compared to the [repository implementation](../../../papers/12-aegis-amortized-exact/code/python/aegis_abi/diagnostics.py) on six weight vectors.
* Det 1 is the mode influence shift and plug-in score. Det 2, 4 and 6 keep the indicated deterministic Stein orders. CV 4 and 6 add the unbiased correction, with the indicated number of replicates. GH uses tensor Gauss–Hermite quadrature centered and whitened at the full fit, evaluating all deletion ratios there, with cost $O(nq^d)$ for $q$ nodes per axis. The larger reference rules used 26, 24, 16 and 24 nodes per axis respectively. Lower orders agreed within $1.3\,10^{-11}$ in maximum effect error ([details](reference.txt)). Individual deletion refits with independent centers and ten nodes per axis agreed within $4\,10^{-13}$ RMS for both outputs on both real fixtures. Numerical agreement gives no interval guarantee.
* There were 20 shuffled runs per configuration, eight for PSIS and Det 6, and one for the independent refit check. Seeds begin at 95931. For the unweighted frames and full IS these are equal draw counts. The comparisons across families report measured costs together with errors. They are neither fixed-time races nor comparisons of methods with identical outputs.

### Wells

| Method | ms | Effect | Pointwise log score | Total |
|---|---:|---:|---:|---:|
| Shift | 58.7 | 1.03e-3 | 7.25e-4 | 2.24e-2 |
| Affine | 23.5 | 1.89e-4 | 6.27e-4 | 6.70e-3 |
| SNIS | 85.9 | 6.81e-4 | 6.82e-4 | 4.47e-2 |
| PSIS | 343 | 7.57e-4 | 6.79e-4 | 4.83e-2 |
| IS2 | 4.72 | 6.83e-4 | 6.80e-4 | 4.45e-2 |
| Det 1 | 1.85 | 7.06e-5 | 1.06e-3 | 2.00 |
| Det 4 | 3.80 | 1.63e-6 | 9.87e-8 | 3.21e-5 |
| Det 6 | 7.88 | 2.21e-8 | 1.07e-9 | 2.06e-7 |
| CV 4, 16 | 19.8 | 2.40e-6 | 7.64e-7 | 6.53e-5 |
| CV 6, 16 | 31.6 | 4.26e-8 | 1.02e-8 | 7.27e-7 |
| GH 5 | 2.68 | 4.84e-8 | 1.24e-8 | 1.45e-6 |
| GH 9 | 6.46 | 3.12e-12 | 3.59e-13 | 2.04e-10 |
| Refit 10 | 21,526 | 2.48e-13 | 1.93e-14 | 9.37e-13 |

Affine averaged 32.15 uncertain proposals but only 5.95 split frames. It improved on untransformed IS for total log scores as well as mean differences. An estimator can have small pointwise error and a systematic total error, as Det 1 shows. CV used 48.35 full draws on average for 16 replicates. At fixed order the deterministic approximation was often already more accurate than the unbiased result at these small budgets.

### Attempts to break the ranking

| Fixture | Method | ms | Effect | Pointwise log score | Total |
|---|---|---:|---:|---:|---:|
| Election | Affine | 7.79 | 4.91e-4 | 9.49e-4 | 1.28e-2 |
| Election | PSIS | 5.45 | 1.05e-3 | 1.50e-3 | 5.64e-2 |
| Election | CV 4, 16 | 11.2 | 4.01e-6 | 1.40e-6 | 2.56e-4 |
| Election | GH 9 | 2.56 | 4.52e-11 | 5.73e-12 | 1.76e-9 |
| Simulated | Affine | 27.3 | 7.10e-4 | 1.37e-3 | 8.69e-3 |
| Simulated | PSIS | 105 | 1.51e-3 | 1.71e-3 | 4.69e-2 |
| Simulated | CV 4, 16 | 24.5 | 2.28e-5 | 4.23e-6 | 4.58e-4 |
| Simulated | GH 9 | 12.2 | 4.53e-11 | 8.49e-12 | 2.28e-9 |
| Spike | Affine | 2.28 | 20/20 failed | — | — |
| Spike | PSIS | 138 | 2.27e-3 | 1.53e-3 | 7.23e-2 |
| Spike | CV 4, 16 | 28.4 | 1.65e-2 | 1.76e-3 | 5.78e-2 |
| Spike | GH 9 | 15.6 | 5.87e-8 | 1.28e-8 | 6.70e-7 |

On the spike both affine and shift declined the ray certificate in every trial although the posterior was proper. The control lost to PSIS on effect and pointwise error. GH wins here in two and three dimensions. Its tensor size makes extrapolation to moderate dimension unsafe. The CV alternative also requires high-order derivatives, independent full draws and reliable arithmetic. It gives no general escape from leverage.


## A real prototype failure and a separate tail certificate

In the [original sampler](../../../tensor-cuts/explorations/frontier/06/sampler.py), `Experiment.run` in `full` mode computes a patched mean but returns the **terminal reference** sequence as its second result. An earlier accepted tail proposal must take priority. IS calculations using that sequence can therefore target the wrong law. The [local wrapper](controls.py) requests the archive and restores each earlier winner. No other directory was edited.

With eight identical intercept rows, one success and precision 0.01, 645 out of 8,192 frames required that patch. The raw mean was $-0.2202$, the restored mean $-0.4383$, and direct integration in the original coordinates gave $-0.4483$. This fixture deliberately violates small-leverage asymptotics. The full-only runs recorded zero scans on the three regular fixtures. On the spike, seeds 95938 and 95940 each invoked one fallback for 2,048 draws, with no earlier winners on replay. The bug does not explain the ranking. The affine and shift paths already patch the archived values and reported means.

There is also a numerical question about the ray bound. [check.py](check.py) takes the actual binary64 slope, radius and intercept from the balanced 60-row affine fit. In that case $h_{\rm row}=1/4$, $\max\|s_i\|=1/8$, $\max\|H_i\|=1/64$, and $\mathcal T=0$. Reconstruct the earlier quartic lower bound $f$ with rational arithmetic, rounding $\sqrt3$ down in its denominator. On $[0,R]$ subdivide the exact degree-four Bernstein coefficients of $f(r)-\lambda r+C$ until every coefficient on every piece is positive. Convex-hull bounds give a minimum gap of at least $5.55\,10^{-13}$ at subdivision depth 19. The conservative secant $(f(R)+f(0))/R$ exceeds 3.69 versus required slope one, proving domination past $R$ as well. This certifies the real-valued envelope for one fixture. It does not certify floating-point acceptance tests, random numbers, general root searches or the other experiments.

## Priority and publication judgment

* **Correctness.** The rate and expected compressed-cost argument survives. The general upper bound has an independent two-test derivation and the scalar obstruction has a coefficient proof, including an explicit best pairwise affine constant. The statistical control has an independent expectation and variance argument. A working multivariate implementation of the higher-order exact transport, general interval-certified sampling, and finite-sample uniform bounds for the control's second moments are still missing. No claim extends to growing dimension, arbitrary priors, separation or general high leverage.
* **Priority.** The closest transport ingredients are [Davie's polynomial perturbations](https://webhomes.maths.ed.ac.uk/~sandy/polg.pdf), [Paananen et al. on implicitly adaptive IS](https://arxiv.org/abs/1906.08850), and [Chang et al. on perturbative LOO transformations](https://arxiv.org/pdf/2402.08151). The last two move proposals and reweight them. [Angel and Spinka](https://arxiv.org/abs/1903.00632) control simultaneous couplings through pairwise disagreement, [Corenflos and Särkkä](https://arxiv.org/abs/2201.09585) couple rejection samplers and [Phan et al.](https://arxiv.org/pdf/2605.12807) couple multiple MH transitions. [Cornish et al.](https://proceedings.mlr.press/v97/cornish19a.html) use Taylor bounds, factorization and thinning for scalable MH. The specific candidate contribution is the **uniform all-fold event with charged evaluation cost and a matching polynomial-degree obstruction**. Generic polynomial transports, common random numbers and exact subsampling are established ideas. No priority claim follows from the search.
* **Statistical competitors.** [Epifani, MacEachern and Peruggia](https://doi.org/10.1214/08-EJS259) analyze case-deletion IS. [Vehtari et al.](https://www.jmlr.org/papers/volume25/19-556/19-556.pdf) develop PSIS. [Nguyen et al.](https://arxiv.org/abs/2408.07240) analyze small-data removal from posterior samples. [Weng](https://doi.org/10.1214/10-BA526) uses Stein's identity and Hermites for posterior expansions, [Mira, Solgi and Imparato](https://arxiv.org/abs/1012.2983) apply polynomial controls to logit, and [Chopin, Crucinio and Singh](https://arxiv.org/abs/2403.20313) give randomized log and reciprocal series. [Rischard, Jacob and Pillai](https://arxiv.org/abs/1810.01382) already target unbiased log ratios in Bayesian cross-validation. The narrower synthesis here is a **single full-posterior polynomial solve** with a uniform order-dependent $L^2$ remainder for both deletion summaries. [Bilodeau, Stringer and Tang](https://doi.org/10.1080/01621459.2022.2141635) establish rates for adaptive quadrature, the strongest numerical rival in these fixtures.
* **Usefulness.** For low-dimensional smooth summaries use adaptive quadrature first. For posterior draws as an end product, the compressed exact construction supplies something the summary methods do not. For threshold changes use common-weight estimates before comparing raw empirical probabilities. Neither the indicator counterexample nor the timings establish that every downstream query is better served by a particular rival.
* **Publication fit.** Pursue for a specialist venue as a theorem about exact simultaneous simulation and limits of shared polynomial representations. The evidence does not justify a general-purpose LOO sampler paper or a leading-journal recommendation. The analytic ingredients here come from the statistical and mathematical sources linked above. No specific result from the suggested formal-math collections is needed.

**Decisive falsifier.** On the balanced sequence, a deterministic increasing map of degree at most $m$ on $[-1,1]$ attaining TV $o(h^{m+2})$ would refute the lower bound. Equivalently, the finite-difference argument identifies exactly where to look for an error, in the nonzero diagonal coefficient or the uniform quantile comparison. A declining empirical split count on a few seeds cannot establish or refute that rate.

**Single next experiment.** Implement the two-stage exact polynomial tests with outward-rounded bounds for the quadratic map on heterogeneous, bounded four- to eight-dimensional designs. Charge each derivative pass, scan, unresolved comparison, fallback and override. Compare multiple sizes to the affine algorithm at matched time for producing a reusable archive. Require stable $n^2$ times the probability of any quadratic split **and** an archive-cost crossover before claiming practical value for higher orders.

## Reproduction

Run inside this directory of the shared workspace. The scripts use the adjacent [original implementation](../../../tensor-cuts/explorations/frontier/06/), the two APIN archives ([Wells](../../../apin/upstream/posteriordb/posterior_database/data/data/wells_data.json.zip), [election](../../../apin/upstream/posteriordb/posterior_database/data/data/nes_logit_data.json.zip)) and the [independent PSIS check](../../../papers/12-aegis-amortized-exact/code/python/aegis_abi/diagnostics.py) read-only. Environment here was Python 3.14.10, NumPy 2.5.5 and SciPy 1.17.0. Thread limits are also set before numerical imports. Do not disable assertions.

Fast audit, about four seconds here, recomputes the certificate, failure, coefficient identities, population centering and selected trial and indicator results, and rebuilds all table aggregates.

```bash
python3 -B check.py
```

Full reproduction, overwriting the local result files, includes the slow real-data refits. Timings vary with machine load.

```bash
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 BLIS_NUM_THREADS=1
python3 -B study19.py > reference.txt
python3 -B summarize.py > summary.csv
python3 -B sharp.py > sharp.txt
python3 -B moments.py > moments.csv
python3 -B indicator.py > indicator.csv
python3 -B check.py > checks.txt
```

