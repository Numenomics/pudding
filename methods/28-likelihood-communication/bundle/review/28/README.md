# Referee report on [Numenomics/papers #28](https://github.com/Numenomics/papers/issues/28)

**Pursue for a specialist venue.** The leading constant survives a repair to the mass rounding argument. I obtain a stronger statement allowing arbitrary rank, narrowing or fixed log range and a cap on the number of distinct eigenvalues. The lower bound needs only independently switchable variances. It still allows the decoder to return any posterior. The main priority risk is classical work converting approximation widths into entropy. I would lead with the simultaneous limits and the variance-only lower bound.

In a separate numerical experiment, a signed vector representation used **1,394 bits** on the Boston fixture at requested TV $10^{-4}$, against 2,469 with the original polarization code and 1,924 with the same reconstructed values sent in scalar intervals. On Eight Schools the vector code lost to 48 exact bits. The calculations use shared floating-point bases. They do not certify a transport format.

[Original issue text](../../../tensor-cuts/explorations/ISSUES.md#28--sharp-communication-cost-of-a-likelihood-reusable-under-any-prior) · [Scalar proof](../../../tensor-cuts/explorations/methods/09/README.md) · [Mixed proof](../../../tensor-cuts/explorations/mixed/README.md) · [Experiment](experiment.py) · [Results and timings](results.json) · [Fast check](check.py) · [Audit output](audit.txt)

## Claim and scope

The public experiment has
$$
z\mid(t,\theta,C)\sim N(\sqrt E\,W\theta,\ I+t\,\mathrm{diag}(1/a_i)+WCW^\top).
$$
Take $E>0$, $1\le a_i\le e^L$, $t\ge0$, $W^\top W\preceq I_r$, $\|\theta\|_2\le1$, $0\preceq C\preceq I_r$. Only $z$ is private, with $\|z\|_2^2\le E$. This bound restricts the data over which we require accuracy. The likelihood remains Gaussian. Truncating the sampling distribution would add a public parameter-dependent normalizer. The encoder sends one deterministic finite string before learning the prior. For each string and each proper prior the decoder returns a distribution on the parameter space. Demand TV at most $0<\epsilon\le1/8$ for every response and prior, with TV defined by the supremum over events.

Let $B$ be the worst over finite public designs of the smallest maximum packet length in bits. Impose at most $N\ge1$ **distinct** $a_i$, allowing arbitrary multiplicities and $N=\infty$. Public computation, the design and agreed codebooks are free. All logarithms below are natural unless indicated.

**Extended theorem proposed here.** Put $T=\max(1,\min(N,L))$, $p=\log(E/(\epsilon T))$. For $w>0$ define
$$
R(w)=(e^{w/2}+\sqrt{e^w-1})^2,\qquad
\lambda(w)=2\pi\,\frac{\mathcal K(1/R(w))}
{\mathcal K(\sqrt{1-1/R(w)^2})},
$$
where $\mathcal K$ is the complete elliptic integral of the first kind in **modulus** convention. Then as $p\to\infty$,
$$
\boxed{ B\log 2=(1+o(1))(r+1)\,H,\qquad
H=\sum_{j=0}^{N-1}(p-j\lambda(L))_+. }
$$
At $L=0$ set $H=p$. No other relative growth restrictions are needed. The same formula holds with $\theta=0$ and $C$ restricted to diagonal entries in $\{0,1\}$. In that statement the allowed settings include **all subsets**, and the prior may couple $t$ and those switches. The changes $WCW^\top$ can fail to commute with the base diagonal covariance. The theorem concerns one unrestricted scalar scale and perturbations on one fixed public subspace. It does not give a dimension-free rate for several unrelated full-rank covariance pencils.

- By the [elliptic integral expansion](https://dlmf.nist.gov/19.12), $\lambda(w)\sim\pi^2/w$ at infinity and $\lambda(w)=\log(16/w)+o(1)$ at zero. Thus $N=\infty$, $L\to\infty$ gives exactly $(r+1)Lp^2/(2\pi^2\log 2)$ bits to leading order, removing the original $\log(1+r)=o(p)$ condition.
- At fixed $L>0$ with unlimited distinct scales the coefficient of $(r+1)p^2$ in nats is $1/(2\lambda(L))$. If $\lambda(L)\ge p$ the sum is just $p$. With $N\le L$ the answer is asymptotic to $(r+1)Np$ nats. The change to $T$ matters if there are very few eigenvalues in a very long interval.
- For a **fixed** public design there is a different local dimension formula below. Substituting its row count for $N$ in this worst-case theorem can badly overstate the cost.

## What survives scrutiny

For positive likelihoods with shared determinant term and energies $F,G$ appearing in the exponent with factor $-1/2$,
$$
\sup_P \mathrm{TV}(\pi_{F,P},\pi_{G,P})
=\tanh\big(\mathrm{osc}(F-G)/8\big).
$$
Indeed, the second posterior reweights the first by $Y=\exp((F-G)/2)$. If $m\le Y\le M$ and $u=\mathbb E Y$, the chord bound on $|Y-u|$ gives TV at most $(M-u)(u-m)/(u(M-m))$ for $M>m$, maximal at $u=\sqrt{mM}$. On any pair of parameter values choose prior masses proportional to the inverse geometric mean of the two likelihoods. This realizes the optimum for that pair. Take a supremum for unattained endpoints. See [Cohen and Fausti, Theorem 5.1 and Remark 15](https://arxiv.org/pdf/2309.02413#page=26) for the sharp Hilbert metric inequality, accounting for their doubled TV convention.

Any two responses sharing a packet have posterior distance at most $2\epsilon$ for each common prior by the triangle inequality. This remains true for a decoder unrelated to a synthetic likelihood. At $\theta=0$ both energies tend to zero as $t\to\infty$, so their pointwise difference is at most $8\operatorname{atanh}(2\epsilon)$. A limit suffices. No prior mass at infinity is required. Finite maximum length $B$ permits fewer than $2^{B+1}$ strings, and boxes covering the fibers suffice even for a nonmeasurable deterministic encoder. With measurable success, averaging a uniform distribution on the lower-bound box extends the converse to a fixed positive success probability per response **simultaneously for all priors**. It does not prove a converse for separate success probabilities per prior or average TV under model-generated data.

The original geometric-grid determinant is correct. With $h=L/(k-1)$, its logarithm is
$$
-k\log2-2\sum_{j=1}^{k-1}(k-j)g(jh),\quad
g(x)=-\log\tanh(x/2)=2\sum_{m\ {\rm odd}\ge1}e^{-mx}/m .
$$
The integral of $g$ on the positive half-line is $\pi^2/4$. Monotonicity gives the claimed lower bound $-k\log2-\pi^2 k(k-1)/(2L)$. The image volume loses $k\log k$ from the energy cube, which is why the accuracy scale in the unlimited large-range case contains $L$. The original positive anchors also work. Their coordinatewise argument loses $O(rk\log(1+r))$ nats. The subset argument below avoids that loss.

**Rounding error in the original upper proof.** Write $K(a,t)=a/(a+t)$. With masses $0.49,0.02$ in units of the rounding step, ascending rounded prefixes emit increments $(0,1)$. At lower endpoints $1,10000$ and $t=100$ the mass error is $0.9654455$ steps, above the claimed half-step. For ascending prefix errors $e_i$, summation by parts gives $e_bK_b+\sum_{i<b}e_i(K_i-K_{i+1})$, bounded by one step. The original theoretical budget still works for $w\ge2$ since $1/4+1+2/(1-e^{-2})<4$. Rounding **suffixes** restores the half-step and costs the same.

The [archived implementation](../../../tensor-cuts/explorations/methods/09/prototype.py#L107-L119) spends the half-step in its fallback budget. For its default multiple blocks $w\ge6$, one can also tighten the envelope sum from $1+2/(1-e^{-w})$ to $2/(1-e^{-w})$ by summing both tails at the worst block boundary. This saves $2\tau$, more than the missing half-step. Single blocks have no issue. Use suffixes if changing the width. The signed residual test on the SVD route is separate.

Unrestricted means really can preclude finite uniform communication. Two distinct scalar responses at known variance have a log likelihood ratio affine in the unrestricted mean with nonzero slope. Hence their supremum posterior TV is one. An error below $1/2$ rules out any collision. A choice of prior fixed in advance, a changing eigenbasis, or recovery of an eliminated field whose conditional depends on $z$ would each require a different analysis.

## Proof of the extension

### A lower bound with no logarithmic rank loss

Write $b=z/\sqrt E$, $H_t=\mathrm{diag}(K(a_i,t))$, $f=b^\top H_tb$, $v=W^\top H_tb$ and $G=W^\top H_tW$. The energy divided by $E$ is
$$
f-2\theta^\top v+\theta^\top G\theta-(v-G\theta)^\top M(v-G\theta),
\quad M=C^{1/2}(I+C^{1/2}GC^{1/2})^{-1}C^{1/2}.
$$
Woodbury gives this form even for singular $C$. All the displayed operators have norm at most one. A scalar error $s$ in $Ef$ and Euclidean error $u$ in $Ev$ cost at most $s+6u+u^2/E$ in energy. We will use the same formula in the code.

For any $k$ distinct $a_i$ and finite tests $t_l$ put $A_{li}=K(a_i,t_l)$ and $h_*=\min_l K(\max_i a_i,t_l)$. Repeat each scale $r+1$ times. At the maximum add $r$ anchor rows, keeping the count of distinct scales unchanged. Column $j$ has entry $1/\sqrt{2k}$ on its own row in every group and $1/\sqrt2$ at its anchor. These columns are orthonormal. Choose independent coordinates
$$
q_i\in[1/(4k),1/(2k)],\qquad u_{ij}\in[0,1/(8k\sqrt r)].
$$
Give $b$ entries $\sqrt{2k}\,u_{ij}$, using the extra row to bring each group energy to $q_i$, and assign every anchor $1/(2\sqrt r)$. These squares fit since $\sum_j2k u_{ij}^2\le1/(32k)$, and $\|b\|^2\le3/4$. For $r=0$ omit the $u$ and anchors throughout. At the tests $f$ and $v_j$ are $Aq$ and $Au_j$ plus fixed terms, and $v_j\ge h_*/\sqrt{8r}$.

With diagonal switches $S$ the normalized energy is $f-\sum_{j\in S}v_j^2/(1+G_{jj})$ because $G$ is diagonal here. Set $d=8\operatorname{atanh}(2\epsilon)/E$. For any pair in a message fiber,
$$
|\Delta f|\le d,\qquad
\sum_j\frac{|\Delta(v_j^2)|}{1+G_{jj}}\le 2d,\qquad
\|\Delta v\|_1\le 2\sqrt{8r}\,d/h_* .
$$
For the middle inequality subtract the outcomes for the positive and negative subsets. For the last, divide by the positive sum of each pair of $v_j$ values. Thus one test row in a fiber fits inside an interval of length $d$ and an $\ell_1$ ball of radius $2\sqrt{8r}d/h_*$ about a representative. The ball has volume $(4\sqrt{8r}d/h_*)^r/r!$ by splitting into orthants. Using $r!\ge(r/e)^r$ cancels the $r^{-r/2}$ in the input cube. The Jacobian has absolute determinant $|\det A|^{r+1}$. Consequently
$$
(B+1)\log 2\ \ge\ (r+1)\big[k\log(E/(k\epsilon))+\log|\det A|-O(k(1+\log(1/h_*)))\big].
\tag{1}
$$
This avoids the original rank restriction. Singleton probes alone can miss a factor $r$ in the sum of aligned changes, so one must retain the joint switch settings for this proof.

### Sharp determinants on short and long intervals

For $x\in[1,e^w]$, $y\ge0$, abbreviate $R=R(w)$, $c=(R+1)/2$. The transforms
$$
U=\frac{Rx-c}{c-x},\quad V=\frac{c+Ry}{c+y},\quad
K(x,y)=\frac{(U+1)(R-V)}{(U+V)(R-1)}
$$
map the two variables onto $[1,R]$ and $[1,R)$ respectively. Put $h_s(X)=(X-s)/(X+s)$. The needed external rational approximation result is
$$
\tfrac14 e^{-m\lambda(w)}\le
\min_{s_i\in[1,R]}\max_{X\in[1,R]}
\left|\prod_{i=1}^{m}h_{s_i}(X)\right|^2
\le4e^{-m\lambda(w)} .
\tag{2}
$$
This is the symmetric Zolotarev number. Reflection takes the product to its reciprocal. The symmetric minimizer and its Jacobi nodes are in [Moussa, equations 3.2–3.4](https://arxiv.org/pdf/1909.06911#page=7). The two-sided estimate follows from [Beckermann and Townsend, Corollary 3.2](https://arxiv.org/pdf/1609.09494#page=8) with $\rho=\exp(\lambda/2)$. In particular the square is already present in (2).

Take $w=L>0$ and $k=\min(N,\lceil p/\lambda(L)\rceil)$. Pick $s_1,\ldots,s_k$ successively to maximize the absolute product of the preceding factors on $[1,R]$. Each new squared product is at least the lower bound in (2) with $m=j-1$. These are distinct points. To avoid a test at infinity shrink the log coordinates by
$$
\alpha=1-\frac1{p(1+\log R)},\qquad S_j=s_j^\alpha.
$$
Use $U_i=V_i=S_i$ to define the scales and tests. The diagonal is bounded below by
$$
A_{ii}\ge \frac{1-e^{-(1-\alpha)\log R}}{2(1-e^{-\log R})}
\ge 1/(8p),
$$
using $1-e^{-x}\ge x/2$ for $0\le x\le1$. This also bounds $h_*$ below. The [Cauchy determinant identity, PaperLib `det_cauchyMatrix`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Determinant/Cauchy.lean#L245-L255) gives
$$
\det A=\prod_i A_{ii}\prod_{i<j}
\left|\frac{S_i-S_j}{S_i+S_j}\right|^2 .
$$
Each unsquared factor is the hyperbolic tangent of half the absolute log separation. Concavity on the positive half-line makes it at least $\alpha$ times the original factor. Thus
$$
\log\det A\ge-\lambda(L)k(k-1)/2-k\log(32p)+k(k-1)\log\alpha .
$$
Since $k=O(1+p(1+L))$, the last loss is $O(k)$ even if $\log L\gg p$. Also $k/T=O(1+p)$. Substitution in (1) gives at least $(r+1)(H-O(k\log p))$ nats up to a single bit. Here $H=kp-\lambda(L)k(k-1)/2\ge kp/2$. For $L=0$ use just $a=1,t=0$.

### Coding a vector without paying for a box

The following elementary bit code is useful because $r$ can exceed every exponential in $p$. For a vector in an ellipsoid with public principal radii $A_l$ and Euclidean tolerance $\delta$, omit axes $A_l\le\delta/2$. All omitted entries together have norm at most $\delta/2$. If $s$ axes remain, round them to step $\delta/\sqrt s$, causing another error at most $\delta/2$. Let $n_l$ be the rounded integers. Send the magnitude modulo $2^{b_l}$ in $b_l=\max(0,\lfloor\log_2(A_l/\delta)\rfloor)$ bits, with a unary quotient and a sign. The quotient sum is at most
$$
2\sqrt s\sum_{l\ {\rm active}}|x_l|/A_l+s/2\le 5s/2.
$$
Hence the length in nats is bounded by $\sum_l[\log(c_0 A_l/\delta)]_+$ for an absolute $c_0$, interpreting zero radii as zero cost. Each omitted axis is known to both ends. This also covers a scalar interval. A gamma quotient works with a different absolute constant. Fixed-length independent coordinates with their full extreme ranges can waste order $s\log s$ bits.

### Masses and localization

Set $\eta=\epsilon/64$. For a partition into $B_0$ ordered groups write $e_i=\|z_i\|^2$ for the group energy, $W_i$ for the rows of $W$ and $\sigma_{il}$ for its singular values padded to $r$. Round the scalar suffix totals in units of $\eta$, then difference them. The resulting increments are nonnegative integers of sum at most $\lceil E/\eta\rceil$. Index this weak composition in at most
$$
\left\lceil\log_2\binom{\lceil E/\eta\rceil+B_0}{B_0}\right\rceil
$$
bits. Let $\bar e_i$ be the increment plus one in energy units, so $e_i\le\bar e_i\le e_i+2\eta$. The group vector mass $\sqrt E W_i^\top z_i$ lies in an ellipsoid with radii $A_{il}=\sqrt{E\bar e_i}\,\sigma_{il}$. Add the true minus decoded suffix error of the groups above it before coding at tolerance $\eta$, working downward. This keeps every vector suffix error within $\eta$ by induction. The enlarged ellipsoid with radii $2(A_{il}+\eta)$ contains the adjusted vector by the triangle inequality after rescaling. If the masses multiply $K(\ell_i,t)$ with increasing representatives $\ell_i$, the total errors are bounded by the maximum suffix errors, since the nonnegative successive differences of these kernels sum to at most one.

Introduce $A_{i0}=\bar e_i$. When $B_0=O(E/\epsilon)$,
$$
\sum_{i=1}^{B_0}\sum_{l=0}^{r} A_{il}\le c_1(r+1)E
\tag{3}
$$
where the sum includes all groups. Indeed $\sum_{i=1}^{B_0}\sum_{l=1}^r\sigma_{il}^2\le r$ and $\sum_i\bar e_i\le E+2B_0\eta$. Apply Cauchy–Schwarz across all vector axes. Concavity of $\log$ and the binomial bound $\binom{n}{k}\le(en/k)^k$ give combined mass cost at most
$$
(r+1)B_0[\log(1+E/(\epsilon B_0))+O(1)]
$$
nats. For the vector term alone apply (3) just to its $rB_0$ axes when $r>0$.

If $N\le L$, take each distinct eigenvalue as a group. The masses are then sufficient. The cost is at most $(r+1)N[p+O(1)]$ by monotonicity in the group count, and $\lambda(L)N=O(1)$. This proves the matching upper bound in this case and the same single-group method covers $L=0$.

Otherwise take $B_0=\lceil L/\sqrt p\rceil$ equal log intervals, $w=L/B_0$. With one interval skip the mass message, use $\bar e_1=E$, and approximate $K$ directly. With multiple intervals $w\in[\sqrt p/2,\sqrt p]$. Send the masses at the left endpoints. For $x=a/\ell_i$ and $y=t/\ell_i$ the remaining kernel in group $i$ is
$$
K(x,y)-K(1,y)=(1-1/x)\,\frac{y}{1+y}K(x,y).
$$
It is bounded by $D_i(t)=\exp(-\mathrm{dist}(\log t,[\log\ell_i,\log\ell_i+w]))$ with the limiting value at zero. Put $D_1=1$ in the single-interval case. For large $p$, $\sum_iD_i(t)\le 1+2/(1-e^{-w})\le5$ in the multiple-interval case. The mass cost here is $O((r+1)B_0(p+\log p))=o((r+1)H)$ since $N>L$ and $H\gtrsim Lp$ when $B_0>1$.

### Separated expansion with a local cap

One elimination is the identity
$$
K=\frac{U+1}{U+s}\frac{2s(R-V)}{(V+s)(R-1)}+h_s(U)h_s(V)K .
$$
For the residual case attach $(1-1/x)$ on the left and $y/(1+y)$ on the right. The leading left factor is bounded by one and the right by $4D_i(t)$. For the latter, before multiplying by $y/(1+y)$ the expression is $2sc/((1+s)c+(R+s)y)\le\min(2,2c/y)$ and $2c\le4e^w$.

Put $\lambda=\lambda(w)$, $m=\lceil\sqrt p/\lambda\rceil$, $\kappa=\lambda-\log(4)/m$. Repeat the same $m$ optimal shifts from (2). After $h$ eliminations each side has accumulated a product bounded by $\exp[-m\kappa\lfloor h/m\rfloor/2]$. Thus we can rescale each separated term to left sup norm at most one with right magnitude at most $4D_i \exp[-m\kappa\lfloor h/m\rfloor]$. The residual after $h$ terms is bounded by $D_i \exp[-m\kappa\lfloor h/m\rfloor]$. These bounds include the initial $h=0$ term.

If group $i$ has $n_i\le p^3$ distinct eigenvalues, orthonormalize the left functions on just those $n_i$ points in order, skipping dependencies and completing the basis as needed. Its zero-based $h$th vector is orthogonal to the first $h$ original functions. Hence its right coefficient is an inner product with the residual after $h$ eliminations, bounded by $\sqrt{n_i}$ times that residual bound. Now the expansion is exact with $n_i$ terms, and each left entry still has magnitude at most one. For larger groups simply use the infinite expansion. In either case the right bounds are
$$
C_0p^2 D_i(t)\exp(\sqrt p-\kappa h)
$$
since $(m-1)\lambda\le\sqrt p$. Empty groups need no terms. The finite orthogonalization is what lets the converse with at most $N$ distinct eigenvalues be sharp even near the transition between the two rates.

For any such bounded left function $\phi$, its private scalar coefficient is $\sum \phi(a)z_a^2$ and the vector is $\sqrt E\,W_i^\top\mathrm{diag}(\phi)z_i$, including repetitions. The radii from (3) apply without change. Code each scalar and vector separately to tolerance
$$
\delta_h=\frac{\eta(1-e^{-\kappa/\sqrt p})}{C_0 p^2}
\exp[-\sqrt p+(1-1/\sqrt p)\kappa h].
$$
The weighted errors sum geometrically to at most $\eta D_i$ per channel. Eventually both codes emit zero bits and decode to zero, with the cutoff known to the decoder. Including masses gives at most $6\eta$ error per channel, hence less than $4\operatorname{atanh}\epsilon$ energy error for large $p$ by the Woodbury bound. No numerical diagonalization has to be approximated in this information model.

### Counting the bits when $\log L$ can dwarf $p$

Uniformly in $0<w\le\sqrt p$, $\lambda(w)\gtrsim p^{-1/2}$ and $\kappa/\lambda=1+O(p^{-1/2})$. Consequently $(1-e^{-\kappa/\sqrt p})^{-1}=O(p)$. The code length in nats on axis $l$ at index $h$ is charged at most
$$
[\log(A_{il}/\epsilon)+\sqrt p+O(\log p)-(1-1/\sqrt p)\kappa h]_+ .
$$
For the vector this is an aggregate bound summed over axes. Put $P=p+2\sqrt p+C_1\log p$ for a sufficiently large absolute $C_1$, $\gamma=(1-2/\sqrt p)\kappa$. Using $[x+y]_+\le[x]_++e^y$ bounds that charge by
$$
[P-\gamma h]_+ +
\frac{A_{il}}{\epsilon e^p}\exp(-\sqrt p-\kappa h/\sqrt p).
$$
Summing the second term even over all $h\ge0$ costs $O((r+1)Tp e^{-\sqrt p})$ by (3). This is negligible since $H\gtrsim Tp$. The argument charges high energy concentrated in a few groups or directions without any uniform $\log L$ or $\log r$ surcharge.

The first term vanishes by index $O(p^{3/2})$, so even a group left untruncated uses at most $n_i$ positive charges. Across groups the largest possible sum per axis is at most the $N$ largest terms of $B_0$ copies of this sequence, or
$$
\sum_{j=0}^{N-1}[P-\gamma\lfloor j/B_0\rfloor]_+ .
$$
When $B_0=1$, $\gamma/\lambda(L)\to1$. Otherwise $w\to\infty$ and $\gamma/(B_0\lambda(L))\to1$ by the large-width expansion. Rounding then changes the intercept by at most $\gamma=O(1/\sqrt p)$. In both cases this sum is at most $(1+o(1))H$. To see uniformity at a cutoff, the perturbed and original sequences have $O(k)$ positive terms in total. For these indices $j=O(p/\lambda(L))$ the change is $o(p)$ per term, and $H\ge kp/2$. This finishes the upper bound. The estimates never require $r$, $L$ or $N$ to be polynomial in $p$.

### What changes with a specified design

For fixed finite $a,W$ group the rows by equal eigenvalues. Write $n_i$ here for the **multiplicity**, and $d_i=\operatorname{rank}W_i$. With $E/\epsilon\to\infty$ the fixed-design answer in nats is
$$
\left(\sum_i\min(n_i,d_i+1)\right)\log(E/\epsilon)+O_{a,W}(1).
$$
This holds also for zero mean and full allowed $C$. Decompose each normalized response group into its projection on the column space of $W_i$ and its orthogonal complement. Store the projection coordinates and, if present, the squared length of the complement to accuracy proportional to $\epsilon/E$. These bounded coordinates determine both curves with the required Lipschitz bound.

Conversely, test at the distinct eigenvalues, giving an invertible Cauchy matrix. The $C=0$ tests recover group energies up to fixed multiples of $\epsilon/E$. If $W\ne0$, choose an interior response at which the vector $v$ is nonzero at every test and all available complementary lengths are positive. The excluded sets are a finite union of proper linear subspaces. At any test, $C=uu^\top$ for unit $u$ determines $(u^\top v)^2$ from the energy difference and the public $1+u^\top Gu$. Thus the tests control $vv^\top$ entrywise by polarization. In a neighborhood where a chosen nonzero coordinate keeps its sign and stays bounded away from zero, its square and the corresponding row of this matrix recover $v$ with bounded inverse Lipschitz constant. Invert the Cauchy matrix and the restricted maps $W_i^\top$ to recover each projection and then each extra energy. A small rectangular box in those free coordinates fits in the response ball. Its volume gives the matching lower bound. If $W=0$ only the energy argument is needed. The constants can deteriorate arbitrarily with the design. In particular with simple eigenvalues the coefficient is the row count, even for large $r$.

### A bound using just the public spectrum

There is also a finite alternative when multiplicities and $W$ are adversarial but the allowed distinct scales form a given finite set $\mathcal A$. Define $D_j$ to be the maximum absolute $j$-row determinant of $K$ with scales from $\mathcal A$ and arbitrary nonnegative test values. Put $D_0=1$, $D_j=0$ beyond the set size. With $\beta=64E/\epsilon\ge 2$ let $J=\max_j\log(\beta^jD_j)$ and $k$ be a maximizing index. Then
$$
B_{\mathcal A}\log2=(r+1)\{J+O(k\log(2k))\}.
$$
The error may overwhelm $J$ in a very long interval. This gives a design-sensitive bound, with no claim that the determinant search is efficient.

For the upper bound use a maximizing $k\times k$ submatrix $A=K(t_*,a_*)$. Maxima exist by adjoining $t=\infty$ with zero row. Cramer's rule bounds entries of $u(t)=K(t,a_*)A^{-1}$ and $c(a)=A^{-1}K(t_*,a)$ by one, using test-first indexing for matrices here. The error of $uAc$ is at most $D_{k+1}/D_k\le1/\beta$ by the bordered determinant identity. This is the [maximum-volume approximation principle of Goreinov, Tyrtyshnikov and Zamarashkin](https://www.sciencedirect.com/science/article/pii/S0024379596003011). With an SVD of $A$ the $j$th transformed coefficient including its singular value has scalar or vector radius at most $\sqrt k E\,\sigma_j(A)$ by Cauchy–Schwarz. Code it to $\epsilon/(64k)$, using $\|u\|_2\le\sqrt k$ on reconstruction. The kernel residual adds at most $\epsilon/64$ in each channel. By the ellipsoid code this costs per channel at most $\sum_j[\log(c_2 k^{3/2}\beta\sigma_j)]_+$. The product of the first $l$ singular values is at most $\binom{k}{l}D_l$ since the matrix of all order-$l$ minors has that operator norm before bounding by its Frobenius norm. Apply this at the number of positive charges to obtain the claim.

For the lower bound a maximizing test cannot have $y=K(\max a_*,t)$ too small. Holding other rows fixed, the determinant as a function of $y$ is $P(y)/Q(y)$, $P(0)=0$, $\deg P\le k$, $Q=\prod_i(1-(1-a_i/\max a_*)y)$. Over $[0,1/2]$, $|P|\le D_k$. Expanding in $T_j(4y-1)$, the Chebyshev coefficients are bounded by $2D_k$ by cosine orthogonality. Since $|T'_j|\le j^2$ on $[-1,1]$ by $|\sin(jx)|\le j|\sin x|$, $|P'|\le 8k^3D_k$. For $y\le1/(16k^3)$ we get $|P|\le D_k/2$ and $Q\ge1-ky>1/2$, contradicting maximality. Thus (1) loses only $O((r+1)k\log(2k))$ nats. The anchor uses one of the chosen eigenvalues.

## Independent experiment

[experiment.py](experiment.py) implements a practical variant for moderate spectra. It uses a grid SVD to choose modes and a separate analytic calculation to accept or reject a decoded packet. The asymptotic proof uses rational elimination. The experiment tests the value of the vector representation. Convergence to the minimax constant is a separate question.

Compute group statistics $\sum z_i^2$ and $\sqrt E\sum W_{i,:}z_i$ at each distinct scale. The SVD uses 1,027 public test values including zero and a large endpoint. For a right singular vector $u$, repeated back onto rows as $\tilde u$, the scalar mode radius is $E\|u\|_\infty$. The vector mode lies in the image of the unit ball by $E W^\top\mathrm{diag}(\tilde u)$. Diagonalize its small Gram matrix at setup. The code allocates tolerances inversely to each mode's maximum grid contribution, with a sixfold tighter vector tolerance. The decoder uses only the public plan and the packet.

**Comparators and costs.** The box and joint codes round to the same lattice in these public principal axes. Box sends a fixed-width index spanning each projected interval. Joint splits integer magnitudes into a gamma-coded quotient, a remainder and a sign when nonzero. There are 23 resolution choices from $2^{-9}$ to $2^2$ in half-octave steps, signaled in five bits. Joint tries eight offsets for remainder widths at each resolution and sends three more bits. These choices do not change the decoded values within a resolution. The sender checks every resolution and selects the shortest accepted packet. There is no general fallback in this prototype. The original issue comparator runs the [archived scalar search](../../../tensor-cuts/explorations/methods/09/prototype.py#L314-L341) on the $r+1$ polarized curves after grouping repeated scales, including its length prefixes, tolerances and internal search. Each codec is agreed in advance. We count bit strings, excluding framing, transport, shared design and basis transfer.

For acceptance, let $s(t),v_e(t)$ be the signed scalar and vector residual curves. On each interval centered at $c$ with half-width $h$, expand $a/(a+t)$ in $(t-c)/h$ with ratio $-h/(a+c)$. Use $[0,a_{\min}/4]$, successive endpoint ratios $1.25$ up to $T_0\ge8a_{\max}$, then the expansion in $T_0/t$ starting at coefficient $a/T_0$. Every absolute ratio is at most $1/8$. Sum absolute scalar and Euclidean vector norms **after combining like coefficients**. The first $m$ terms leave weighted tail at most
$$
8^{-m}\sum_i(|s_i|+6\|v_{e,i}\|),
$$
since the exact kernel is bounded by one and the residual is the kernel times the $m$th power of the expansion variable times its ratio. The program chooses $m$ so this term is at most $\epsilon/1024$. It adds the squared vector bound divided by $E$ and checks against $4\operatorname{atanh}\epsilon$. The bound is valid in exact arithmetic. Floating-point evaluation without outward rounding is a remaining gap.

**Recorded results at $\epsilon=10^{-4}$.** All lengths are bits. The TV column is the upper bound evaluated in double precision for the joint packet. The rejected count covers all 23 tested resolutions, including the ones that lost on accuracy.

| Public experiment | Issue | Box | Joint | TV bound | Rejected | Exact response benchmark |
|---|---:|---:|---:|---:|---:|---:|
| Eight Schools, rank 2 | 377 | 224 | 208 | $9.58\,10^{-5}$ | 3 | 48 |
| Boston, rank 3 | 2,469 | 1,924 | 1,394 | $8.51\,10^{-5}$ | 4 | 4,395 |
| 32 scales, rank 4 | 1,437 | 1,101 | 1,027 | $8.62\,10^{-5}$ | 4 | 10,496 |
| 32 scales, rank 32 | 10,851 | 8,576 | 7,216 | $6.78\,10^{-5}$ | 5 | 69,632 |
| 32 scales, rank 128 | 45,296 | 35,776 | 28,273 | $8.47\,10^{-5}$ | 5 | 272,384 |

[All timings, bit counts, grids and failure counts](results.json) are from one CPU run. Boston data preparation took 0.208 CPU seconds and public setup 0.808, followed by 0.749 encoding and 0.0064 decoding for joint. Box encoding took 0.229 seconds. With rank 128, joint setup took 0.214 seconds and its full search 1.65 seconds versus 0.301 seconds for box. Setup is charged once in these measurements. An independent receiver would also need setup or a shared stored basis. Decoding ends at curve reconstruction, before posterior integration. The old code often uses less of its error budget. Its grid-based energy bound for Boston translated to TV $3.87\,10^{-5}$ versus $7.06\,10^{-5}$ for joint on a separate audit grid. The cleanest coding comparison is box versus joint at identical reconstructions. There is no overall speed claim.

- [Eight Schools](../../../apin/models/data/eight_schools.json) and [Boston](../../../papers/13-single-pass-genbayes/code/python/data/boston.csv) use the issue's [whitening and public designs](../../../tensor-cuts/explorations/mixed/code.py#L8-L28) reconstructed independently. Schools uses six signed bits per response. For Boston, prices in tenths in $0,\ldots,500$ need 4,554 bits at nine per observation or 4,539 by mixed radix. The 4,395-bit lossless benchmark indexes the occupied-value count, subset, positive histogram composition and permutation within it. These are countable format sizes, without benchmarking an implementation. The historical data serve as a numerical fixture only.
- Synthetic data use log range 8, $E=64$, the anchor design above, random group directions scaled jointly to norm $0.8$ and anchor norm $0.5$. The last column uses original binary64 values for synthetic rows. It is a weak storage comparison. The other three columns exploit the exact same spectral information.
- On the three designs with fewer than 1,000 rows I compared eight full covariance solves each to the compressed algebra before quantization, including zero and singular changes. The largest absolute discrepancy was $2.19\,10^{-11}$ or less. The worst TV over priors supported on 41 separate test triples was $3.00\,10^{-5}$ on Boston. The two large designs used feature error bounds, avoiding large dense solves.

### Reproduce

From this directory, the fast command is

```bash
python3 -B -W error check.py
```

It needs Python, NumPy and mpmath, and uses the saved JSON plus an independent small packet. It checks the explicit rounding counterexample, the two-point prior, 105-digit determinants and elliptic products, the finite orthogonal expansion, large-range charge formulas, an exhaustive small maximum-volume calculation and the subset inequalities through rank eight. The [saved audit](audit.txt) reports 144 direct covariance checks and a maximum relative Cauchy determinant discrepancy of $6.03\,10^{-77}$ or less. The script also rejects a truncated stream and a zero reconstruction. The long-range check evaluates normalized analytic expressions in the large-$L$ limit. It does not allocate exponentially many groups or certify the asymptotic theorem.

For the full run in this workspace, with the archived study and data at the relative links above, use

```bash
python3 -B -W error experiment.py
python3 -B -W error check.py
```

The first command replaces [results.json](results.json). I used Python 3.14.10, NumPy 2.5.5, SciPy 1.17.0 for the archived comparator and mpmath 1.3.0 for the audit. Thread limits are set before numerical imports. In a standalone copy, `python3 -B -W error experiment.py --synthetic` runs the two new codes without SciPy, the earlier study or either external dataset, and writes `synthetic.json`. Different SVD and eigenspace conventions can change packet sizes, especially with repeated axes. The sender and receiver here share those conventions. An external receiver cannot verify the residual from the bits alone.

## Priority assessment and decision

**Closest approximation theory.** [Beckermann and Townsend](https://epubs.siam.org/doi/10.1137/16M1096426) already give the decisive exponential constant for Zolotarev numbers. [Moussa](https://arxiv.org/abs/1909.06911) solves the minimax relative separation problem, and [Webb](https://doi.org/10.1093/imanum/drag083) treats analytic kernels via Cauchy–Zolotarev approximation numbers. For fixed $L$ one can restrict $V$ to $[1,R']$ with $R'<R$, making the row and column weights and Cauchy kernel bounded away from zero. On such a rectangle a uniform rank-$m$ approximation and a width bound for the family of sections are equivalent up to taking infima. Passing to the absolutely convex hull preserves those widths. Hence a fixed-interval scalar rate is especially vulnerable to being a classical corollary.

[Zakharyuta, Theorem 5](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-44/issue-2/On-asymptotics-of-entropy-of-a-class-of-analytic-functions/10.7169/facm/1308749134.pdf#page=5) connects exponential width decay to sharp squared-log entropy for compact dense embeddings of complex Banach spaces. The complex constant counts two real coordinates. [Allard and Bölcskei, Theorem 10](https://arxiv.org/pdf/2405.11066#page=7) derive sharp strip-analytic periodic entropy via ellipsoids. The triangular cost of decreasing precisions is therefore weak as a priority claim on its own. These fixed-class results require additional work for positive measures, simultaneous moving intervals, a growing output rank and a finite support cap. The lower bound here works directly inside the real positive class. The [PaperLib determinant theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LinearAlgebra/Determinant/Cauchy.lean#L245-L255) is a genuine ingredient I checked at source level. No machine-checked proof is inherited. The memory and precision comparisons in the earlier notes are analogies.

**Closest statistics.** [Gao, Li and Wellner, Theorem 1.1 and Section 3](https://sites.stat.washington.edu/jaw/JAW-papers/jaw-gao-li.procAMS.10.pdf) already use a multiscale Cauchy determinant for entropy of Laplace transforms. Their sharp-order $L^2[0,1]$ result is cubic in log accuracy. Here the scalar function in log coordinates is a positive mixture of translates of the logistic CDF, with uniform error over the entire line. [Li, Zhang and Bing, Theorem 1](https://arxiv.org/pdf/2611.14445#page=9) give a sup-norm entropy upper bound for bounded logistic regression mixtures by Chebyshev approximation. On compact log-test ranges our translates sit inside a two-covariate version by fixing a slope and mixing an intercept. Their general sieve bound does not supply the sharp constant here.

[PASS-GLM](https://research.google/pubs/pass-glm-polynomial-approximate-sufficient-statistics-for-scalable-bayesian-glm-inference/) already uses polynomial summaries for Bayesian inference. [Ding et al., Section 3](https://link.springer.com/article/10.1007/s11634-024-00599-1) discuss preserving likelihoods with an arbitrary prior in coreset regression. A relative negative log likelihood guarantee alone cannot bound posterior TV uniformly over priors when absolute energies are large. [Campbell](https://arxiv.org/abs/2405.11780) bounds posterior KL for weighted subset methods. Here every deterministic encoder competes, all bits count and posterior TV must hold after an adversarial prior choice. I did not establish historical priority for the resulting entropy law.

**Correctness.** I would accept the original asymptotic claim after the suffix repair. The extension above is a proposed proof. Its key steps open to independent scrutiny are the uniform estimates at the support cutoff and the simultaneous coding of arbitrarily many directions. Separate randomized queries and moving full-rank covariance bases remain outside the result. A family satisfying these exact hypotheses with a strictly smaller leading rate would contradict (1) and (2). A practical falsifier is any exact-arithmetic residual larger than its accepted interval bound.

**Usefulness.** A stable public design and many future prior choices are essential. Very short response vectors, a fresh basis per packet, typical-data error criteria or a single posterior functional can reverse the comparison. The examples demonstrate a bit saving on selected problems. They leave the usefulness of the guarantee in actual distributed inference open.

**Publication fit.** Pursue for a specialist venue in approximation theory or information-based complexity, for example *Journal of Complexity*. The joint limits and diagonal lower bound make the strongest case. A leading general statistics submission would need a more compelling statistical use case.

**Single next proof.** Derive matching nonasymptotic bounds for a fixed public pair $(a,W)$ that track multiplicities and near-coincident scales together, interpolating between the determinant bound and the fixed-design dimension. That would turn a worst-case information theorem into a prediction for specific Gaussian designs.

