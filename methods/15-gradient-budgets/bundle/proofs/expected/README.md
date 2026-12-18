# Expected cost of a joint posterior draw under adaptive linear measurements

**Independent review of [study 15, §§1–5](../../review/15/README.md) and [paper 15](../../../tensor-cuts/explorations/ISSUES.md#15--sharp-gradient-budgets-for-a-joint-draw-from-many-small-posterior-blocks) · 16 December 2026**

**Verdict.** Pursue for a leading journal. I find the expected-cost theorem correct under the stated oracle convention. In particular a marginally exact scalar sampler needs twice the leading expected cost when given the total potential instead of separate factor values. The proof below extends this separation to **any subpolynomial number of adaptive real linear combinations of factor values per call**, with no bound on precision or coefficient sizes. This last assertion is my proposed strengthening. Its key step is the comparison of small-ball probabilities in §5. The proof for the ordinary total in §4 does not need that step.

A risk worth isolating is that conditioning on one total can make a positive product exponentially smaller even when each individual sign still looks fair. Merely bounding the information in a transcript does not prove the expected-cost result. I give an independent density argument for histories where revealing coordinates destroys the rank of earlier measurements. I also reconstruct the correction sampler, since a cap plus a union bound alone cannot attain the intermediate accuracies.

## 1. Statement

There are $D$ known blocks of fixed dimension $b$. Each unknown $C^2$ potential on $\mathbb R^b$ satisfies
$$
V_i(0)=0,\qquad \nabla V_i(0)=0,\qquad I\preceq\nabla^2 V_i\preceq 2I.
$$
The target is the product of the normalized densities proportional to $e^{-V_i}$. A call queries one point per block simultaneously and returns every gradient. G returns these alone, S adds the sum of the values and F adds every value. More generally, $S_q$ adds $q=q_D\le D^{o(1)}$ linear combinations of the $D$ values at those points. The sampler chooses the coefficients using past replies and its random tape. Even choosing successive rows after seeing earlier replies at the same points is allowed. All computations and randomness outside oracle calls are free, including sampling from known distributions. Strategies are measurable. Stopping is almost sure on every input.

Write $L_D=\log D/\log\log D$, and let $\alpha=\min(1,2/b)$ for G, S and $S_q$, or $\alpha=2/b$ for F. The error is worst-input TV of the entire joint output law averaged over the tape. The expected cost is the supremum of the mean number of calls over inputs. There is no conditional accuracy requirement given the stopping time. The following entries are optimal costs divided by $L_D$, up to $o(1)$.

| Accuracy | Cost convention | Leading coefficient |
|---|---|---:|
| Fixed $0<\epsilon<1$ | Every run | $1/(2\alpha)$ |
| Fixed $0<\epsilon<1$ | Expected | $(1-\epsilon)/(2\alpha)$ |
| $\epsilon=\exp(-D^\beta)$, fixed $0<\beta\le1$ | Expected | $(1+\beta)/(2\alpha)$ |
| Exact | Expected | $1/\alpha$ |

In particular the scalar exact coefficients are $1,1,1/2$ for G, S, F. The scalar fixed-error deadline coefficients are $1/2,1/2,1/4$. For $\beta>1$ squeeze between $\beta=1$ and exactness. For vanishing tolerance with $\log(1/\epsilon)=D^{o(1)}$ squeeze between arbitrarily small fixed error and arbitrarily small fixed $\beta>0$. No finite deadline permits exactness even for one block.

The lower bound below actually forces the probability of finishing before a strictly subcritical budget to tend to zero on some inputs at stretched-exponential accuracy or exactness. Thus averaging work across favorable and unfavorable outputs cannot improve the coefficient. Sections 2–6 prove the lower bounds. Sections 7–9 give matching algorithms.

## 2. A signal in the normalizer

Fix $n\sim cL_D$, $m=n+2$. Independently in each block hide $m$ fair signs $\sigma_j$ and write $\chi=\prod_j\sigma_j$. We need a single measurable $h$ taking values $\pm1$ such that a true draw $X$ in that block satisfies
$$
\delta=E[\chi h(X)]\ \ge\ \exp(-\alpha m\log m-O(m))=D^{-\alpha c+o(1)}.
\tag{1}
$$
In each construction choose a test region of fixed positive mass on which the unnormalized density is fixed. Twice its indicator minus one, up to orientation, works because $E\chi=0$.

**Local values.** Use the base log density $-3\|x\|^2/4$ plus $a m^{-2/b}\sum_j \sigma_j\phi_j(x)$, with smooth nonnegative copies of one nonzero bump, disjoint supports of radius comparable to $m^{-1/b}$ inside a fixed cube away from zero and the test region. A grid with $\lceil m^{1/b}\rceil$ cells per axis suffices. Small fixed $a>0$ preserves the curvature constraints. Each query depends on at most one sign per block, even with separate values. Splitting each exponential into its even and odd parts gives normalizer $z+\sum u_j\sigma_j$ with $z\asymp1$, $u_j\gtrsim m^{-1-2/b}$ and $z>\sum u_j$. For test numerator $A_*>0$ the absolute parity correlation of the indicator equals
$$
A_*\int_0^\infty e^{-zt}\prod_j\sinh(u_jt)\,dt
\ \ge\ A_*m!z^{-m-1}\prod_j u_j .
$$
This follows by integrating the reciprocal, averaging over signs, then using $\sinh u\ge u$ for $u\ge0$. This proves (1) for F and for every oracle when $b\ge2$. For any finite $n$, at least one sign remains unread under this prior, so the one-block algorithmic correlation is zero even on an adaptive tape. This proves impossibility of exact sampling under a finite cap.

**Scalar gradients and sums.** Put $N=Dm$, $\ell=\log(2N)$, $\tau=1/(10\sqrt\ell)$. Draw independent $\xi_j$ from $N(0,\tau^2)$ conditioned on $|\xi_j|\le1$, independently of the signs. The perturbations are frozen parts of the input. All replies are noiseless. Use
$$
-V(x)=-3x^2/4-\lambda B_0(x)+a m^{-2}\sum_{j=1}^m(\sigma_j+\xi_j)H_j(x).
$$
Here $B_0$ is a fixed nonnegative nonzero smooth bump inside $(-3,-2)$, the test is in $(-1,0)$ and the smooth steps $H_j$ rise from 0 to 1 in successive disjoint intervals of length comparable to $1/m$ in $(1,2)$. Only one step derivative contributes at a point. Small fixed $a>0$ and $0\le\lambda\le\lambda_0$ preserve all constraints even at the ends of the noise support.

The normalizer is $z(\lambda)+\Delta$ where $z$ is the zero-step integral. The increment $\Delta$ is independent of $\lambda$ and $|\Delta|\le C/m$. The variable $y=1/z(\lambda)$ ranges over a fixed nondegenerate positive interval. Write $M_k=E[\chi\Delta^k]$. In the absolutely convergent exponential expansion of $\Delta$, every coefficient in the signs and noises is nonnegative. Independence and symmetry kill odd powers after multiplication by $\chi$. Keeping only permutations of the $m$ linear sign terms yields
$$
M_m\ge m!(a m^{-2})^m\prod_j\int H_j(x)e^{-3x^2/4}\,dx
\ge m!(c_0m^{-2})^m .
$$
All steps are one to the right of 2. For the indicator the correlation is $A_* y E[\chi/(1+y\Delta)]$. Approximate the last expectation by $\sum_{k=0}^{2m}(-y)^k M_k$ with uniform remainder $O((C'/m)^{2m+1})$. On a fixed interval of length $l$ and maximum absolute coordinate $B$, any coefficient of a degree-$d$ polynomial is bounded by $[2e(1+B)/l]^d$ times its maximum on $d+1$ equally spaced nodes. Indeed the Lagrange numerator has coefficient sum in absolute value at most $(1+B)^d$, the denominator at node $i$ has magnitude $(l/d)^d i!(d-i)!$, and $d!\ge(d/e)^d$. Thus at some node the degree-$m$ coefficient forces magnitude at least $M_m e^{-O(m)}$, much larger than the remainder. Fix this same baseline for all blocks. This proves (1) with $\alpha=1$ without assuming a sign for a derivative of a reciprocal.

At a queried transition grant the entire pair $(\sigma_j,\xi_j)$. Past this grant, any remaining unknown contribution to a total comes from fully crossed steps. Upon every later exposure subtract that pair's contributions from **all** past rows. A single total has residual coefficients zero or one after known rescaling. With real weights they are arbitrary real numbers. At most $n$ pairs have been read per block. In particular each block has at least two unread signs.

## 3. A density bound for adaptive linear observations and exact coordinate reveals

This is the main replacement for the adaptive argument in the earlier review. Pad an early stop with null calls, and include the random tape in the history. First analyze independent **untruncated** Gaussian perturbations. Extend the decision rules measurably off valid histories, with a forced cutoff at $n$ for this analysis. Conditioning the entire prior on all noises lying in $[-1,1]$ will restore the input model. Its complement has probability at most $2Ne^{-1/(2\tau^2)}=o(1)$.

Use stages of two types. A stage may expose any predictable subset of remaining pairs, or append a predictable linear measurement of $\sigma+\xi$ on the unread coordinates. Predictable means fixed by the history before that stage. Simultaneous local queries can be one exposure stage, followed by separate row stages. At each step keep an orthonormal row basis $A$ of the residual observations on the current unread coordinates and their values $v=A(\sigma+\xi)$. Use deterministic measurable Gram–Schmidt with zero rows discarded. Let $J$ bound the number of stages and $R$ bound the ranks. We can take $J\le n(1+q)+1$, $R\le nq$ for $S_q$, including one optional final exposure stage. Write
$$
H=2+\ell+m+J+R=D^{o(1)}.
$$
For S, $H=O(\ell)$. For rank $r$ define
$$
K_d(\sigma)=e^{-\|v-A\sigma\|^2/(2\tau^2)}
\Pr\!\left(\left\|A^\top(v-A\sigma)+\tau(I-A^\top A)g\right\|_\infty\le d\right),
\qquad Z_d=E_0 K_d ,
\tag{2}
$$
where $g$ is standard Gaussian and $E_0$ uses fresh independent fair unread signs. Write $d=\infty$ when omitting the box constraint. Rank zero uses the empty observation. Under the untruncated prior the conditional sign density relative to fair signs is $K_\infty/Z_\infty$, and the displayed Gaussian is the conditional noise given the signs. Under the actual prior the sign density becomes $K_1/Z_1$.

**Why these formulas survive adaptivity.** They hold initially. Suppose they hold on the old unread set. With the next action fixed by the past, split those coordinates into newly revealed $B$ and surviving $C$. Denote the old orthonormal rows by $A=[A_B,A_C]$, and the new rows on $C$ by $A'$ of rank $r'$. The row space of $A'$ contains that of $A_C$, so $A_C=M A'$ with $M=A_C(A')^\top$. Hence
$$
v=A_B(\sigma_B+\xi_B)+M v',\quad v'=A'(\sigma_C+\xi_C),
\qquad A_B A_B^\top+MM^\top=I_r .
\tag{3}
$$
Under a fresh independent prior before conditioning on $v$, the pairs on $B$ and $v'$ are independent. After conditioning on them the old constraint is redundant. The conditional kernel on $C$ is exactly the projection formula for $A',v'$. In particular the past conditioning introduces no extra factor depending on the surviving signs after $v'$ is given. For precision, conditional on fixed signs one can rotate the Gaussian on $C$ into the $A'$ rows and their orthogonal complement. In the exposed-noise and $A'$ coordinates the constraint is the orthonormal map $[A_B,M]$. Rotate again so its first $r$ coordinates are the old observation. Integrating the joint densities over the other coordinates gives the conditional law pointwise for each $v$, divided by its strictly positive density. This proves the update even for dropped ranks and choices based on continuous replies. It uses no union bound over possible real-valued actions. Finally the bounded prior is obtained by conditioning on the global box. The exposed indicators cancel at valid histories, giving (2) with $d=1$.

**A typical history has appreciable density.** I claim that at the final stage, with probability $1-o(1)$ under the actual prior,
$$
Z_1\ge Z_{1/2}\ge\exp(-C H^3).
\tag{4}
$$
For the untruncated proof put $c_r=(2\pi\tau^2)^{-r/2}$. The density of the old projection under the fresh prior is $c_r Z_\infty$. At fixed old history, the density of $v'$ under the independent survivor prior is $c_{r'} Z'_\infty$. On the event $Z'_\infty<z$ and $\|v'\|\le2\sqrt N$, this latter subdensity is bounded pointwise by
$$
z e^2 (N/\tau^2)^{r'/2}\ \varphi_{NI_{r'}}(v'),
$$
where $\varphi_\Sigma$ denotes a centered Gaussian density. Integrate along (3), keeping the revealed pairs at their fresh prior. Replacing $v'$ by the indicated broad Gaussian gives, conditionally on the revealed signs, a Gaussian for the old observation with covariance
$$
\tau^2 A_B A_B^\top+N MM^\top\succeq\tau^2 I_r.
$$
Its density is at most $c_r$. The same pointwise comparison holds for the mixture over the revealed signs. Division by $c_r Z_\infty$ therefore gives
$$
\Pr\{Z'_\infty<z,\ \|v'\|\le2\sqrt N\mid\text{old history}\}
\le e^2 (N/\tau^2)^{r'/2} z/Z_\infty .
\tag{5}
$$
This is where a nearly singular restriction could have caused trouble. The orthonormal identity in (3) cancels any such loss, including when $M=0$. No determinant of a nearly singular submatrix is divided out.

Take $z=Z_\infty\exp[-2-(R/2)\log(N/\tau^2)-3\ell]$ stage by stage. Except with probability $Je^{-3\ell}+o(1)$ this lower bound propagates from $Z_\infty=1$, since all projected norms are at most $2\sqrt N$ whenever all noises are bounded by one. The final loss in log density is $O(J(R+1)\ell)=O(H^3)$. Under the untruncated prior $Z_{1/2}/Z_\infty$ is the conditional probability of all **unread** noises being bounded by $1/2$. Its mean is at least $1-2Ne^{-1/(8\tau^2)}=1-o(1)$. Thus it is at least $1/2$ with probability $1-o(1)$. Transferring this typical event to the actual prior proves (4). The transfer costs only $o(1)$ in history probability. We never replace a stretched-exponentially small sampling error by the truncation probability.

## 4. Positive products and the ordinary total

Fix any early history and output, so each $h_i=h(X_i)$ is fixed. For $0<\beta\le1$ let
$$
t=\tfrac18D^{(\beta-1)/2},\qquad
W=\prod_{i=1}^D(1-t\chi_i h_i),\qquad W_c=\min(W,e^{D^\beta/2}).
\tag{6}
$$
When all blocks have unread signs, $W$ has fair-sign expectation one. It defines a tilted sign law $Q$ relative to the fair prior, independent across blocks. Each block factor has mean one, and under this tilt the log factor has mean at most $t^2$ by $\log(1+z)\le z$. Its range has length at most $4t$. For any subset of the blocks, Hoeffding therefore gives
$$
Q\{\log W_{\rm subset}>D^\beta/4\}\le\exp(-c_1 D^\beta)
\tag{7}
$$
using $Dt^2=D^\beta/64$. At least two unread signs per block ensure that under the tilt each unread sign has mean zero. Only blocks with exactly two unread signs can have a nonzero pair covariance, of absolute value $t$. The covariance operator is bounded by $2I$. For local observations alone, the untouched signs are conditionally fair by replaying the adaptive queries. Thus (7) gives $E[W_c\mid\text{history}]\ge1-o(1)$ immediately.

**An independent proof of the specific bound in study 15.** For the ordinary scalar total we can expose a few additional blocks in one final stage, based on the residual matrix alone. Before orthonormalization its entries belong to $\{0,1\}$. While $P=A^\top A$ has a diagonal entry above $\ell^{-4}$ expose and delete that coordinate's entire block, recomputing the projection. For rank $r$ choose $r$ independent original rows $B$ and retain them until the rank drops. The integer $\det(BB^\top)$ lies in $[1,N^r]$. Deleting column $j$ multiplies it by $1-P_{jj}$ by the determinant lemma. Deleting the other columns in the block can only reduce it further. If these rows lose independence the full rank must have dropped, since all other rows were linear combinations. There are at most $n$ such drops and at most $O(r\ell^5)$ rank-preserving deletions per rank. Thus at most $O(\ell^7)$ blocks are deleted. Their factor product $W_B$ has $|\log W_B|=O(\ell^7)$. The entire deletion list is predictable before revealing those pairs.

Apply (4) **after** this stage. Then $\|v\|=O(\ell^{3/2})$. Indeed, if $v\ne0$, for a fair sign vector the scalar $(v/\|v\|)^\top A\sigma$ has sub-Gaussian parameter one by $\cosh x\le e^{x^2/2}$. Splitting at $\|v\|/2$ gives $Z_\infty\le e^{-\|v\|^2/8}+e^{-\|v\|^2/(8\tau^2)}$. Under the tilt by the remaining product $W_U$, $E_Q\|A\sigma\|^2\le2r$. With probability at least $1/2$ the squared norm $\|A\sigma\|^2$ is at most $4r$, including rank zero. On this set,
$$
\|A^\top(v-A\sigma)\|_\infty\le\ell^{-2}\|v-A\sigma\|=O(\ell^{-1/2}).
$$
The Gaussian box probability in $K_1$ is at least $1-2Ne^{-1/(8\tau^2)}$ for large $D$, and the exponential prefactor is at least $e^{-O(\ell^4)}$. By (7) the clip is inactive on all but $o(1)$ of this tilted mass, even after multiplying by $W_B$. Since $Z_1\le1$,
$$
E[W_c\mid\text{augmented history}]
=E_0[W_c K_1]/Z_1\ \ge\ \exp[-O(\ell^7)] .
\tag{8}
$$
This holds off a set of histories of probability $o(1)$, uniformly over strategies and the labels they select. This establishes the disputed estimate including final rank collapse. The remainder of the proof for G, S and F can skip §5.

## 5. Stronger oracle with arbitrary real weights

Integer determinants cannot control deletion for real weights. A single row with rapidly decreasing coefficients can keep producing a high-leverage coordinate as each preceding coordinate is removed. Instead leave the row space fixed, use (4) and compare nearby projections. Here there is no final deletion stage. All blocks retain at least two unread signs.

**Claim.** For every history satisfying (4) and every choice of the labels,
$$
E[W_c\mid\text{history}]\ge e^{-O(H^7)}.
\tag{9}
$$
This suffices since $H^7=D^{o(1)}$. If $r=0$ use the local result. Otherwise write $P_0$ for the fair unread signs and $Q=W P_0$ for (6). Put $L=C H^3$ large enough for (4).

**Find a set of feasible projections.** As $K_{1/2}\in[0,1]$ and $Z_{1/2}\ge e^{-L}$, the set $K_{1/2}\ge e^{-L}/2$ has fair probability at least $e^{-L}/2$. Partition $[-\sqrt N,\sqrt N]^r$ into cells of Euclidean diameter at most $1/16$, using a regular grid of side $1/(16\sqrt r)$ clipped at the boundary. There are at most $(C_2\sqrt{Nr})^r$ cells. In one cell of this partition of the projection $A\sigma$, the good signs have probability $p_*\ge e^{-O(H^3)}$. Call this set $E_*$. For any $\sigma_*\in E_*$ and any $\sigma$ with $\|A\sigma-A\sigma_*\|\le1/2$,
$$
K_1(\sigma)\ge e^{-O(H^3)}.
\tag{10}
$$
Indeed the two conditional Gaussians in (2) use the same centered part and their means differ by at most $1/2$ in sup norm. The smaller box thus fits the larger one. At $\sigma_*$ both factors of $K_{1/2}$ are at least $e^{-L}/2$, so $\|v-A\sigma_*\|\le\tau\sqrt{2(L+\log 2)}$. The changed exponential costs at most $O(L+1/\tau^2)$ in the negative log.

**Large blocks and a change of mean.** Let $A_i$ be the columns of the unread signs in block $i$. Freeze blocks with $\|A_i\|_F>H^{-3}$, where $\|\cdot\|_F$ is Frobenius norm. There are at most $rH^6\le H^7$ since $\sum_i\|A_i\|_F^2=r$. Do not reorthogonalize. A set of frozen assignments of fair mass at least $p_*/2$ has conditional fair probability of $E_*$ at least $p_*/2$. Their total $Q$-probability is at least $(1-t)^{H^7}p_*/2$. Fix any such assignment. On the other blocks let $b_i$ be the sign mean vector under the fair prior conditioned on $E_*$ and this assignment. Then
$$
\sum_i\|b_i\|^2\le 2\log(2/p_*) .
\tag{11}
$$
To see this take $b$ the concatenation. Jensen gives $e^{\|b\|^2}\le E_0[e^{b^\top\sigma}\mid E_*,\text{frozen}]$, which is at most $(2/p_*)e^{\|b\|^2/2}$ by independent fair signs before conditioning on $E_*$. The total projected mean, including the frozen contribution, lies in the same convex cell as $E_*$, up to its boundary.

We need independent blocks with these means and small change of measure from $Q$. For $d_i=\|b_i\|>0$ put $\lambda_i=\min(1,d_i)$, and let $P_i^b$ have independent signs with means $b_i/\lambda_i$. Use the block law
$$
R_i=(1-\lambda_i) Q_i+\lambda_i P_i^b .
$$
For $d_i=0$ keep $Q_i$ and omit the auxiliary product law. The mean is $b_i$ because $Q_i$ has zero coordinate means. Relative to fair signs the second moment of the density of $P_i^b$ equals $\prod_j(1+b_{ij}^2/\lambda_i^2)\le e^{d_i^2/\lambda_i^2}$. Since $dQ_i/dP_{0,i}\ge7/8$,
$$
1+\chi^2(R_i\Vert Q_i)
=1+\lambda_i^2\chi^2(P_i^b\Vert Q_i)
\le e^{C_3 d_i^2}.
$$
For $d_i\le1$ use $1+C d_i^2\le e^{C d_i^2}$, and for $d_i>1$ absorb the fixed factor into the exponent. By (11) the product $\mathcal R=\bigotimes_i R_i$ on unfrozen blocks has squared density integral at most $e^{O(H^3)}$ relative to their product $Q$.

**Small-ball estimate at the mean.** Under $\mathcal R$, put $Y_i=A_i(\sigma_i-b_i)$ on the unfrozen blocks. These independent centered vectors satisfy
$$
\|Y_i\|\le2\sqrt m H^{-3}\le2H^{-5/2},\qquad
\sum_i E\|Y_i\|^2\le m\sum_i\|A_i\|_F^2\le H^2 .
$$
The second bound uses $\operatorname{tr}\operatorname{Cov}(\sigma_i)\le m$. We prove
$$
\mathcal R\{\|\textstyle\sum_iY_i\|\le1/8\}\ge e^{-O(H\log H)} .
\tag{12}
$$
No local limit theorem or assumption on a lattice is needed. Write $a=H^{-1/2}/\log H$ and $T=H\log^2 H$. For $u\sim N(0,a^{-2}I_r)$ independent of the signs, the Gaussian characteristic function gives
$$
E_{\mathcal R} e^{-\|\sum_iY_i\|^2/(2a^2)}
=E_u\,\Re\prod_i E_{\mathcal R} e^{\mathrm i u^\top Y_i}.
$$
On $\|u\|\le T$, $|u^\top Y_i|\le h_0=2H^{-3/2}\log^2 H=o(1)$. Put $q_i=E_{\mathcal R}(u^\top Y_i)^2$, $q_*=\sum_i q_i$. Taylor's formula and the logarithm near 1 give
$$
\log E_{\mathcal R} e^{\mathrm i u^\top Y_i}=-q_i/2+O(h_0 q_i)
$$
with complex error, since the third absolute moment is at most $h_0q_i$ and $q_i^2\le h_0^2 q_i$. If $q_*\le H\log^2 H$, the summed error is $o(1)$ and the real part of the product is at least $\frac12 e^{-q_*/2}$. In particular on $\|u\|\le H^{-1}$, $q_*\le1$ and the Gaussian mass is at least $e^{-O(H\log H)}$ by integrating on the inscribed cube. On the rest of $\|u\|\le T$ with $q_*>H\log^2 H$, the absolute product is at most $e^{-H\log^2 H/4}$. The outside Gaussian mass is at most $2^{r/2}e^{-a^2T^2/4}$ by the square moment generating function. Both possible negative contributions are negligible. Finally the left kernel is at most $e^{-1/(128a^2)}$ outside radius $1/8$. This proves (12).

**Return to the posterior.** Cauchy–Schwarz and the squared density bound imply conditional $Q$-probability at least $e^{-O(H^3)}$ for (12) given each selected frozen assignment. Including those assignments gives $Q$-mass at least $e^{-O(H^7)}$. On this event the projection is within $1/8+1/16$ of a point of $A E_*$, so (10) holds. The clipping exception in (7) costs $e^{-\Omega(D^\beta)}$, negligible even relative to this mass. Integrate $W_cK_1$ under $P_0$ and use $Z_1\le1$ to obtain (9). In particular no bounded-coefficient, bounded-precision or fixed-path assumption entered the proof.

## 6. Turning the comparison into a lower bound

A TV bound holding on each input controls every bounded test of both the hidden parameters and the output, since the two joint laws use the same parameter prior. This remains true if parameters were to encode the same input in several ways.

**Fixed error.** Under true sampling $\sum_i\chi_i h(X_i)$ is a sum of independent signs of mean $\delta$ each. It misses $D\delta/2$ with probability at most $e^{-D\delta^2/8}$. Under a capped algorithm, given the tape and history, the labels are fixed. Under fair unread signs the summands are independent fair signs, and the chance to reach the threshold is at most $e^{-D\delta^2/8}$. For scalar sums apply (4) without extra deletions. The conditional density of the signs is at most $1/Z_1\le e^{O(H^3)}$ except on histories of probability $o(1)$. Thus for $c<1/(2\alpha)$ the worst TV tends to one, since $D\delta^2\ge D^{1-2\alpha c+o(1)}$. For a variable-cost sampler, replacing all runs beyond $n$ by a fixed output changes each law by at most $\Pr(T_{\rm calls}>n)$. Consequently $\sup_V E_V T_{\rm calls}\ge n(1-\epsilon-o(1))$.

**Higher accuracy.** Set $\beta=1$ also for exact sampling. Under the true joint law $EW=(1-t\delta)^D$. With TV at most $e^{-D^\beta}$, (6) gives
$$
E_{\rm alg}W_c\le e^{-tD\delta}+e^{-D^\beta/2},\qquad
tD\delta\ge D^{(1+\beta)/2-\alpha c+o(1)} .
$$
If $c<(1+\beta)/(2\alpha)$ the right side for the expectation is at most $\exp(-D^\eta)$ for some fixed $\eta>0$. On $T_{\rm calls}\le n$ the output and this event are determined by the padded history and tape. The local argument, (8) or (9) gives
$$
E_{\rm alg}W_c\ge
e^{-O(H^7)}\big(\Pr_{\rm prior,alg}\{T_{\rm calls}\le n\}-o(1)\big) .
$$
Late runs only add nonnegative mass. Hence the prior-averaged early probability tends to zero, forcing worst-input expected cost at least $(1-o(1))n$. Let $c$ approach its threshold. At no point did we require independence of algorithmic outputs, accuracy at a particular stopping time, or a typical prior input to be an estimator of an average posterior.

**Why two signs matter.** If one fair sign remains per block and a central total discloses $\sum_i\sigma_i=0$, align the labels with the known parity factors. Then $W=(1-t^2)^{D/2}$ identically on this fiber even though each coordinate is marginally fair. The same example works with continuous perturbations supported in $[-1/(4D),1/(4D)]$ and a total of absolute value below $1/2$, an event of positive probability for even $D$. This defeats the proposed shortcut using one sign. In §5 it would invalidate the zero-mean change of measure. With no perturbations, a row of weights $1,3,3^2,\ldots$ recovers every discrete sign from a single weighted sum. These are genuine obstructions to proofs using smaller hard families.

## 7. A common pilot, exact trials and a deadline

Here is a self-contained verification of the upper bounds. We can ignore all sums in $S_q$. For one block, first work in $[-R_0,R_0]^b$ with $R_0=K\sqrt{\log D}$ for a sufficiently large fixed $K$. Write $p$ for the conditional target density there. The curvature bounds give $\|x\|^2/2\le V(x)\le\|x\|^2$ by integration from zero.

**Pilot.** Fix $n\asymp L_D$, $M=2^{bJ_0}\asymp n/\log^4 n$. Use a table for each dyadic radius from 1 through the first covering the box. For $x$ use the smallest applicable radius $r_0$, so $r_0^2\le4(1+\|x\|^2)$. With F use the Taylor polynomial $P(x)$ from the center of the appropriate cell in a regular $M$-cell table and one additional call to obtain $Y=V(x)-P(x)$. Its absolute value is at most $C_b r_0^2 M^{-2/b}$.

With G, follow dyadic cell centers from zero to the leaf and then $x$. At level $j=1,\ldots,J_0$ split each center-to-center edge into $k_j=2^{b(J_0-j)}$ pieces. Store gradients at piece starts and leaves. The final segment from the leaf to $x$ is one piece. Sum the left endpoint products $\nabla V(u)^\top v$ for pieces from $u$ to $u+v$ to define $P(x)$. The random variable $(\nabla V(u+Uv)-\nabla V(u))^\top v$ with $U$ uniform on $[0,1]$ is unbiased for that piece's integral residual and bounded in absolute value by $2\|v\|^2$. Choose one nonzero piece proportionally to this bound, dividing its variable by the selection probability. Use zero if all lengths vanish. This gives one-call $Y$ with mean $V-P$ and absolute bound
$$
\sum 2\|v\|^2\le C_b r_0^2\left[2^{-2J_0}+M^{-1}\sum_{j=1}^{J_0}2^{(b-2)j}\right].
$$
There are $M$ starts per level, $O(\log n)$ levels and $O(\log n)$ tables. Thus the pilot costs $p_0=O_b(M\log^2 n)=o(n)$ simultaneous calls. Both methods have a known envelope
$$
|Y|,\ |V-P|\le B(x)=\eta(1+\|x\|^2),\qquad \eta=n^{-\alpha+o(1)} .
$$
Locations of all paid marks can be selected before seeing the gradients. Tables extending beyond the box are legitimate queries on $\mathbb R^b$.

**Trials.** Set $L=P-B$, $\lambda=2B$, $R_*=V-L\in[0,\lambda]$ and $H_0=\|x\|^2/4-1\le L$ for large $D$. Write $Z_f=\int_{\rm box} e^{-f}$, $q=e^{-H_0}/Z_{H_0}$. In one trial propose $x\sim q$ and independently given $x$ draw a preliminary keep coin of probability $e^{H_0-L}$ and a Poisson count $N_x$ of mean $\lambda(x)$. Charge all $N_x$ marks including those after a failure. Use independent copies of $Y$ and independent veto coins of probabilities $(B+Y)/\lambda$. A trial succeeds if the preliminary coin keeps and no veto occurs. Since the mean veto probability is $R_*/\lambda$, Poisson splitting gives success probability $e^{H_0-V}$ given $x$. Consequently the unconditional success probability $\rho=Z_V/Z_{H_0}$ is bounded below uniformly and the first success has law $p$. Denote total mark cost through that success by $T$.

A known event $G_0$ guaranteeing success is $N_x=0$ and preliminary uniform variate at most $\frac12 e^{H_0(x)-\|x\|^2}$. Its probability is bounded below by restricting $x$ to a fixed ball. A list planned up to the first $G_0$ is finite with geometric length. It can be generated by drawing the length and conditional trials directly. For a hard deadline take $k=n-p_0$ marks and replace a run by a fresh draw from $g=e^{-\|x\|^2}/Z_{\|\cdot\|^2}$ if the next trial exceeds the remaining budget before success. The first $k$ marks of a plan and all pilots can be queried as a single nonadaptive batch, padding at zero. This also handles arbitrarily many zero-count trials without unbounded paid work.

For a small fixed $\gamma>0$ put $s=1+\gamma/\eta$ and $F_s=E[s^{N_x}1_{\rm fail}]$. Gaussian integrability uniformly on these boxes gives
$$
F_s\le 1-\rho+E_q[\exp(2\gamma(1+\|x\|^2))-1]\le1-\rho/2 .
$$
At a successful location the count is Poisson of mean $\lambda-R_*$, since vetoed and nonvetoed counts are independent. Summing the histories of failed trials and normalizing the successful location gives
$$
E[s^T\mid X=x]=\frac{\rho}{1-F_s}\exp\big((s-1)(\lambda-R_*)\big)
\le 2e^{2\gamma(1+\|x\|^2)} .
\tag{13}
$$
In particular at $s=1$ the formula gives one. Omitting $\rho$ would fail this check. For small enough $\gamma$ the right side is bounded uniformly in $L^2(p)$.

Let $a(x)=\Pr(T>k\mid X=x)$ and $Q_k$ be the capped density. The exact decomposition
$$
Q_k/p-1=-a(x)+(E_p a)g(x)/p(x)
\tag{14}
$$
and bounded $g/p$ give $\sqrt{\chi^2(Q_k\Vert p)}\le C s^{-k}$ by (13). Here $s^{-k}=D^{-\alpha c+o(1)}$ for $n\sim cL_D$. Independence multiplies $1+\chi^2$ across blocks, and $\mathrm{TV}\le\sqrt{\chi^2}/2$. Thus the joint error vanishes if $c>1/(2\alpha)$. For the deadline we may discard the exterior with extra error $O_b(D e^{-c_b R_0^2})=o(1)$. For fixed-error expected cost, mix this construction with immediate fallback of probability tending to $\epsilon$ from below, reserving enough tolerance for the proven uniform error bound. This gives the fixed-error entries.

## 8. Exact sampling including the exterior

For exact box draws remove the cap. By (13), $E s^T\le C$ per block, uniformly. Pack one paid call per unfinished block in each round. Jensen and $s^{\max_i T_i}\le\sum_i s^{T_i}$ give
$$
E\max_i T_i\le\frac{\log(CD)}{\log s}=(1/\alpha+o(1))L_D .
$$
Add $p_0=o(L_D)$ for the pilots. This bound holds for every subset of blocks as well.

To handle tails without prejudging a rare exterior draw, independently plan a full-space rejection sampler per block. Propose a standard Gaussian $x$, take a Poisson count of mean $\|x\|^2$ and use independent veto probabilities
$$
\frac{(\nabla V(Ux)-Ux)^\top x}{\|x\|^2}
$$
with fresh uniform $U$ per mark. At zero take no marks. Curvature makes the ratio lie in $[0,1]$ and integrating its numerator gives $V(x)-\|x\|^2/2$. Thus the first accepted proposal has the full target law. Plan through the first zero count, which guarantees success. If all planned proposals are inside, the indicator of an exterior draw is known without a single paid mark. Otherwise evaluate the plan and retain the actual draw if exterior. Redraw all interior blocks with fresh independent box randomness. The indicators and retained exterior draws have exactly the desired joint law by coupling to the full plans.

The plan length is geometric with parameter $E e^{-\|x\|^2}>0$. By summing over reached trials, the probability of any exterior proposal in a plan is at most this mean length times the Gaussian tail. Its total mark count has bounded second moment, since $E[s^{N_x}1_{N_x>0}]<1$ for $s>1$ sufficiently close to one by Gaussian integrability and continuity. Cauchy–Schwarz bounds the expected **sum** of marks evaluated on flagged plans by $C_b D e^{-c_bR_0^2}=o(1)$ for large fixed $K$. Thus the exact coefficient is attainable. For the next section use exact interior sampling whenever any exterior draw was retained. This branch has probability $o(1)$ and fresh expected work $O(L_D)$ conditional on any indicator vector. It contributes $o(L_D)$. On the all-interior branch the required conditional law is exactly the box product.

## 9. Matching the entire accuracy range

Fix $0<\beta<1$, $c>(1+\beta)/(2\alpha)$ and $n\sim cL_D$. The endpoint $\beta=1$ already follows from exactness. Section 8 reduces the problem to the all-interior case. Two facts are needed. A pointwise estimate of (14) must be bounded on **every** realization, and the algorithm must be able to pay for all of its retries.

**Bounded estimate of the lost density.** Fix small $\nu>0$. For any chosen $x$ we will construct $Z(x)$ with
$$
E[Z(x)\mid x]=Q_k(x)/p(x)-1,\qquad |Z(x)|\le u=D^{-\alpha c+\nu}.
\tag{15}
$$
An ordinary simulated overflow indicator would have range one. Instead choose $\gamma$ in (13) small and define the known constant
$$
C=E[s^{N_x}1_{G_0^c}]=E_q e^{(s-1)\lambda(x)}-\Pr(G_0).
$$
This lies strictly between zero and one with constant margins. The guarantee, proposal and Poisson law are all known before any calls. Draw $f$ with probabilities $(1-C)C^f$, $f\ge0$. Generate $f$ independent trials tilted by $s^{N_x}1_{G_0^c}/C$ relative to their original law. Concretely, propose from $q$ tilted by $e^{(s-1)\lambda}$, draw a Poisson count of mean $s\lambda$, and condition away $G_0$ before paying for the marks. Flag whether all these trials actually fail, and let their counts be $N_1,\ldots,N_f$.

At the specified point $x$, take a fresh Poisson count of mean $s\lambda(x)$, pay for its marks and count its nonvetoes $J_*$. This has mean $s(\lambda-R_*)$ and a Poisson law. Independently let $B_*$ indicate no veto from a fresh Poisson count of mean $(s-1)\lambda(x)$. Also draw an independent ordinary trial and take its success indicator $B_\rho$. Set $t_*=J_*+\sum_{j=1}^f N_j$ and return
$$
\widehat a(x)=
\frac{B_\rho}{1-C}\,1_{\{\text{all }f\text{ trials fail}\}}\,1_{\{t_*>k\}}\,
s^{-t_*}e^{(s-1)\lambda(x)} B_* .
\tag{16}
$$
To verify this identity, conditional on a successful location $x$ the histories consist of $f\ge0$ ordinary failed trial submeasures, followed by an independent Poisson count of mean $\mu=\lambda-R_*$, with overall multiplier $\rho$. Their total mass is $\rho\sum_f(1-\rho)^f=1$. In (16) the geometric probabilities cancel the factors $1/(1-C)$ and $C^{-f}$. Each failure excludes $G_0$, and $s^{-N_j}$ restores that failed submeasure. For the last count the exact mass ratio of $\operatorname{Pois}(\mu)$ to $\operatorname{Pois}(s\mu)$ at $j$ is $e^{(s-1)\mu}s^{-j}$ on its support. The missing exponential is supplied in expectation by $e^{(s-1)\lambda}B_*$ because $E B_*=e^{-(s-1)R_*}$. Finally $E B_\rho=\rho$. Thus $E\widehat a(x)=a(x)$.

The value of (16) is at most $C' s^{-k} e^{2\gamma(1+bK^2\log D)}$. Independently sample $X'\sim p$ exactly and compute another $\widehat a(X')$. To obtain an independent bounded estimate of $g(x)/p(x)$, multiply $Z_{H_0}/Z_{\|\cdot\|^2}$, a fresh ordinary success indicator and a coin of probability $e^{V(x)-\|x\|^2}$. The coin is the no-veto event for a Poisson count of mean $\|x\|^2$ with mark probability $(2Ux-\nabla V(Ux))^\top x/\|x\|^2$. Curvature bounds this probability and integration gives $\|x\|^2-V(x)$ for the mean number of vetoes. All normalizers used directly are for known functions. Subtract the first estimate in (16) from the product of the other two estimates, as in (14). Choose $\gamma$ small after $K,\nu$ to get (15) uniformly for large $D$.

**Correcting the whole law.** Choose small $\nu,\zeta>0$ with $2\alpha c-1-2\nu-2\zeta>\beta$. Put $a_0=D^{-\zeta}$. With probability $1-a_0$ return the independent capped draws. Otherwise repeatedly propose the exact box product $X\sim p_\otimes$ and independent estimates $Z_i(X_i)$, fresh at each attempt. Define
$$
U=\prod_i(1+Z_i),\quad W'=1-(1-a_0)U,\qquad W''=\min(2a_0,\max(0,W')) .
$$
Accept with probability $W''/(2a_0)$. Here $E[U\mid X]$ is the product density ratio to $p_\otimes$ and $E W'=a_0$. Under the proposal the estimates are independent with unconditional mean zero. We have
$$
|\log U-\textstyle\sum_i Z_i|\le2Du^2=o(a_0),\qquad
E U^2\le e^{Du^2}.
$$
Clipping requires $|\log U|\ge c_2 a_0$ for large $D$. Hoeffding bounds its probability by $2\exp[-\Omega(a_0^2/(D u^2))]$. Thus by Cauchy–Schwarz $d=E|W''-W'|\le\exp(-D^{\beta+\Omega(1)})$ and $E W''=a_0+O(d)$. The acceptance probability tends to $1/2$. Relative to $p_\otimes$, the output error in density is the conditional expectation of $a_0 W''/E W''-W'$ given $X$. Its $L^1$ norm is at most $|a_0-E W''|+d\le2d$. Hence TV is at most $d$. This is a rare correction for approximate sampling. Exact sampling uses §8.

**Full cost.** Each Poisson mean on this box, including tilted and ray counts, is $O(\log D)$. At argument $\theta/\log D$ each count has exponential moment at most $1+O(\theta)$ uniformly for small fixed $\theta>0$. Conditioning away $G_0$ under the tilted proposal preserves this estimate by applying the bound to the excess above one and dividing by a probability bounded away from zero. Summing over the geometric number of trials in (16) gives bounded moment. For exact box draws use (13), or sum the failed-trial series at the same argument. The finite number of independent or sequential operations per block preserves a uniform bound by conditioning or Hölder. Pilots cost $O(L_D)$ deterministically. Thus the maximum of the $D$ per-block costs has expectation $O(\log^2 D)$ by Jensen as in §8. One call can advance each unfinished block by one paid evaluation. Across attempts, reaching attempt $j$ depends only on the past, so expected total cost is mean attempt cost divided by acceptance probability, even when acceptance and work on the same attempt are correlated. The unconditional correction overhead is $O(a_0\log^2 D)=o(L_D)$. Counting the usual capped work and §8 gives expected cost at most $(c+o(1))L_D$. Letting $c$ decrease to the claimed threshold completes the proof.

## 10. How far does the separation persist?

Here is a quantitative consequence beyond the matching regime. If $q\le D^{\theta+o(1)}$ for fixed $0\le\theta<1$, the scalar fixed-error deadline coefficient is at least $(1-\theta)/2$. The scalar exact expected coefficient is at least
$$
\max\{1/2,\ 1-5\theta\}.
$$
Thus even a small **polynomial** number of adaptively selected linear combinations per call is strictly weaker at exact sampling than separate values when $\theta<1/10$. These are lower bounds only outside the subpolynomial regime.

For the first bound, on pure row additions append the new unit row perpendicular to all old rows, skipping redundancies. At fixed history the new scalar coordinate $w$ has conditional density $c_1 Z'_\infty/Z_\infty$ by factoring the joint density of the orthonormal coordinates. Thus the probability that $Z'_\infty/Z_\infty<z$ and $|w|\le 2\sqrt N$ is bounded by $4\sqrt N c_1 z$. Charge $O(\ell)$ in negative log per row to give exception probability at most $e^{-3\ell}$ per addition. Use (5) only on the $n$ simultaneous exposure stages. The proof of (4) now gives a negative log cost bounded by $O((nq+n(nq+1))\ell)\le D^{\theta+o(1)}$, with exception probability still $o(1)$. The fixed-error proof in §6 applies whenever $1-2c>\theta$.

For exactness, tighten §5 by using the freezing cutoff
$$
\|A_i\|_F>H^{-2}m^{-1/2}(\log H)^{-5}
$$
in place of $H^{-3}$. Now at most $H^5m(\log H)^{10}$ blocks freeze. The new $h_0$ in (12) is at most $2H^{-1}(\log H)^{-3}$, still giving $h_0 H\log^2 H=o(1)$. All other losses in §5 are $O(H^3)$ in negative log. With $\beta=1$ the clipped tilted mass lost in (7) remains negligible whenever $5\theta<1$. Since $H\le D^{\theta+o(1)}$ and $m=O(\log D)$, the lower bound in (9) is now at least $\exp(-D^{5\theta+o(1)})$ in that range. The true product expectation is at most $\exp(-D^{1-c+o(1)})$. Comparing for $c<1-5\theta$ proves the assertion. The $1/2$ bound always follows from domination by F. This argument uses a different cutoff only for the quantitative corollary.

## 11. Priority, decision and decisive checks

**Provenance.** The [original study](../../../tensor-cuts/explorations/frontier/01/README.md) proposed the hard deadline, pilot and normalizer construction. [The later review](../../review/15/README.md) introduced the real-node moment proof, positive product, perturbations, expected coefficients, exact exterior handling and rare correction. This report independently proves the conditioning step using (3)–(5) and extends the result to adaptive real linear measurements by (9)–(12). The hard-deadline witness and matching upper arguments are included so the expected theorem stands alone.

**Closest primary results.**

* [Holzmüller and Bach, JMLR 2025, Lemma 10 and Theorems 11–12](https://www.jmlr.org/papers/volume26/24-1494/24-1494.pdf#page=11) give the closest smooth-function comparison. They use approximation followed by capped rejection and discuss increasing the exponent. Their Theorem 12 requires a sufficiently large radius relative to the query count. [Achddou et al., ALT 2019](https://proceedings.mlr.press/v98/achddou19a.html) study minimax rejection rates within adaptive rejection sampling. The lower bound here applies to every measurable output rule.
* [Chewi et al., COLT 2022, Theorem 3](https://proceedings.mlr.press/v178/chewi22b/chewi22b.pdf#page=6) explicitly distinguish expected exact sampling from fixed-budget approximation in one dimension. [Ou and Wang, Corollary 5.1 and Appendix F](https://arxiv.org/pdf/2609.12590) give exact gradient-only sampling in fixed dimension at finite expected cost. An upper bound on one mean cannot control the maximum over unrelated simultaneous blocks at the sharp scale.
* [Chen, Chewi, Daskalakis and Rakhlin, Algorithm 1 and Theorem 3.1](https://arxiv.org/pdf/2602.01338#page=5) give Poisson first-order rejection using bounded unbiased marks. [Zhang, December 2026](https://arxiv.org/abs/2612.22215) explicitly allows compensation across outcomes for exact sampling of discrete items with interval weights and requires acquisition of every returned item. Neither Poisson rejection nor the freedom to compensate is a priority claim here. The bounded estimate (16) and the matching joint accuracy coefficient are the aspects to emphasize.
* [OpenAI, model and theorem](https://github.com/openai/math/blob/main/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/introduction.tex#L15-L68) give the exact S convention for a general potential at fixed TV and a hard cap. The partition restricts that model. [Zhou and Suzuki, §§3.1–3.3 and Corollary 5.6](https://arxiv.org/pdf/2611.05813#page=17) are especially close on adaptive Gaussian conditioning. They compare transcripts from nearly orthogonal groups of measurements and prove a general-dimensional lower bound with coupled hidden structure. [Price and Woodruff, §4](https://arxiv.org/pdf/1205.3518#page=10) also use orthogonalized adaptive measurements of a Gaussian-perturbed signal in sparse recovery. The point needed here is a **lower** bound on a clipped parity product after exact coordinate disclosures, across arbitrary row-space changes. The proof supplies that step directly.

**Assessment.** I find no failure of the original expected coefficients. The new density bound also explains why fixing only a matrix and ignoring how it was selected is risky. The strongest publication case is the full sharp accuracy curve together with the separation for real linear information. This comparison with primary literature does not establish priority by absence. I recommend pursuing a leading mathematical statistics or learning theory venue. The practical implication concerns what an oracle should expose. A call still processes $Db$ coordinates. No conclusion follows about elapsed time, growing $b$, unknown partitions, couplings, approximate arithmetic or shared unknown functions that can be pooled. Arbitrary nonlinear aggregates are excluded. With unrestricted measurable coding a single real could encode an entire vector.

**Falsifier and next proof.** A uniform marginally exact scalar S sampler of worst-input mean $(0.99+o(1))L_D$ refutes the original endpoint. The same sampler using $\lceil\log D\rceil$ real-weighted values per call would refute the new extension. The most useful next independent proof is to check (5) and (9) together for a history-dependent sequence of real rows and coordinate reveals under a truncated sign–Gaussian prior, including nearly singular surviving rows. A positive-probability family of early histories, of mass bounded away from zero as $D$ grows, on which the conditional clipped mean is $\exp(-D^\eta)$ for fixed $\eta>0$ with $q=D^{o(1)}$, would disprove that argument. A single exceptional fiber would not. The polynomial-width transition between the two optimal scalar constants remains open here.

### Finite arithmetic audit

Run `python3 -B check.py` here and compare with [checks.txt](checks.txt). [The checker](check.py) uses only standard-library rational arithmetic and finite enumeration. It verifies the one-sign adverse control, a rank-two to rank-one covariance comparison at two exact slopes, and a continuous weighted sum with uniform perturbations. For the latter, inclusion–exclusion computes the density of a sum of independent uniforms via simplex volumes. Mixing over the four signs must agree with the density from four uniforms on $[-2,2]$ because a fair sign plus independent uniform $[-1,1]$ is uniform on $[-2,2]$. At weights $(2,-1,1,3)$ and observation $5/3$, the conditional product mean is $12289/12672$. This fixture illustrates the density calculation with rational inputs. It does not replace the Gaussian proof.

The other check enumerates the joint signed correction for three fair target signs, using noisy ratios $1+Y/4$ with $Y$ equal to the proposed sign with probability $3/4$. The corresponding capped ratio is $1+X/8$ per block. At branch probability $1/4$ the acceptance probability is $73/128$, so treating it as exactly $1/2$ would misnormalize the law. At branch probability $3/4$ the clip is inactive and TV vanishes exactly. These are finite identities with no simulation, empirical fit or oracle-speed claim.

