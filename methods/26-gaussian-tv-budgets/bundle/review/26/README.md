# How hard is a Gaussian draw with precision products?

**Independent audit of [Numenomics/papers #26](https://github.com/Numenomics/papers/issues/26). Pursue for a specialist venue.** The proposed leading constant for arbitrary adaptive samplers and the exact fixed-filter TV profile both survive. They answer different questions. A sharper real test of the hidden determinant almost triples the signal in one example, but even the best test using only those signs and the output loses a logarithmic term in the query bound. There is a second way to make progress.

**Priority changes the paper.** [Evan Dogariu, *Sharp Lower Bounds for Parallel Log-Concave Sampling*, November 2026, Lemma 5.4 and Proposition 5.5](https://arxiv.org/pdf/2611.15849#page=20) already gives the same odd Chebyshev inverse polynomial up to one scalar, the two-white-noise draw and the fixed-accuracy depth constant. Do not claim these discoveries. The case for a paper rests on the sharp TV results, with the vanishing-error converse as a separate contribution.

**Main extension.** Give the sampler the *entire matrix* before it chooses its polynomial filters. Let it randomize them jointly, use different filters across draws and even use covariance polynomials positive only on the actual spectrum. Require independent centered Gaussian draws conditional on the filters. For $n=2m+1=o(d)$ its minimax TV is **asymptotically the same to relative error** as that of the fixed two-noise rule, even when TV tends to zero. A single explicit spectrum works against every such mixture. The proof uses a bounded statistic with exactly zero expectation under the entire competing family. In finite dimension randomization can strictly improve on the fixed-filter formula.

The [original sampler](../../../tensor-cuts/explorations/methods/10/README.md), [comparison argument](../../../tensor-cuts/explorations/gaussian-tv/README.md) and [issue record](../../../tensor-cuts/explorations/ISSUES.md) supplied the starting claims. Sections 2 and 3 below give my extensions. These are mathematical arguments with numerical cross-checks, awaiting independent review.

## 1. What survives in the original problem

Rescale the precision so $I\preceq A\preceq \kappa I$, $\kappa>1$. The target is $N(0,A^{-1})^{\otimes S}$. Write $D=dS$, $\rho=(\sqrt\kappa-1)/(\sqrt\kappa+1)$, $\tau=-\log\rho$, $n=2m+1$, $e=\operatorname{sech}(n\tau)$ and $t_m=\operatorname{atanh}(e)=2\operatorname{atanh}(\rho^n)$. TV is the supremum of probability differences over events. One exact product acts on one real vector. The adaptive model permits any measurable computation and private randomization, with a deterministic cap on products for every input and seed.

### Fixed filters and the spectral box

Let $F_D$ be the chi-square CDF. For equal-mean Gaussians with relative covariance eigenvalues in $[e^{-t},e^t]$, the greatest possible TV is
$$
W_D(t)=F_D\left(\frac{Dt}{1-e^{-t}}\right)-F_D\left(\frac{Dt}{e^t-1}\right),\qquad W_D(0)=0.
$$
Whiten and diagonalize. Mixing one coordinate with an independent standard normal by $x\mapsto bx+\sqrt{1-b^2}z$ keeps the reference distribution fixed and moves the other variance toward one. Data processing reduces the maximum to endpoint signs $\sigma_i=\pm1$.

I rederived the delicate sign step. Under the normalized geometric mean of the densities, half the log likelihood ratio has law $\sum_i\sigma_i(aZ_i^2-h)/2$ for iid standard normals, $h=t/2>0$, $a=\tanh h$. The affinity is $\cosh(h)^{-D/2}$. Fourier inversion of $\exp(-|x|)$ therefore gives overlap divided by affinity as
$$
\frac2\pi\int_0^\infty \cos\!\left(\tfrac{k}{2}(hu-\arctan(au))\right)
\frac{(1+a^2u^2)^{-D/4}}{1+u^2}\,du,\qquad k=\left|\sum_i\sigma_i\right|.
$$
Set $v=au$, $c=h/a>1$, $y=cv-\arctan v$, $x=y^2$, $U=v^2$. Then $y=vF(U)$, $dy/dv=G(U)$ where
$$
F(U)=c-\int_0^1(1+s^2U)^{-1}ds,\qquad G(U)=c-(1+U)^{-1}.
$$
The inverse $U(x)$ extends smoothly to zero because $dx/dU=FG\ge(c-1)^2$. The reciprocals of $F,G$ are completely monotone by geometric expansion. For each fixed derivative order $j$ the differentiated terms are dominated on $U\ge0$ by a constant times $(1+\ell)^j c^{-\ell}$ at series index $\ell$. For $U'=H(U)$ with $H=1/(FG)$, induction gives $(-1)^{j-1}U^{(j)}\ge0$ for $j\ge1$. Each term in the $j$th derivative of $H(U)$ has sign $(-1)^\ell(-1)^{j-\ell}=(-1)^j$, where $\ell$ is the number of derivatives of $U$ multiplied together. The same calculation proves complete monotonicity of
$$
g(x)=\frac{(1+U(x))^{-D/4}}{aG(U(x))(1+U(x)/a^2)}.
$$
The [Hausdorff–Bernstein–Widder theorem, Thm 2.5.2](https://www.math.iit.edu/~fass/603_book.pdf#page=16) represents $g(y^2)$ as a positive mixture of $\exp(-s y^2)$. Integrability of $g(y^2)$ implies that the mixing measure integrates $s^{-1/2}$ and has no atom at zero. Thus swapping cosine integration and mixing is justified absolutely. Each contribution is proportional to $s^{-1/2}\exp(-k^2/(16s))$. Overlap **strictly** decreases with $k\ge0$ and is completely monotone in $k^2$. At $k=D$ the densities cross on one sphere, giving the displayed $W_D$. [The independent check](check.py) uses Erlang tails in place of Fourier inversion.

### Exact finite minimax for fixed white-noise filters

A draw $\sum_i P_i(A)z_i$ with fixed real polynomials of degree at most $m$ and independent standard normals has covariance $C(A)$, $C=\sum_iP_i^2$. Its relative variance is $r(x)=xC(x)$. If $|\log r|\le t$ on the whole interval then $|1-r/\cosh t|\le\tanh t$. The latter polynomial equals one at zero. Chebyshev alternation forces its norm to be at least $e$ by the $n+1$ alternating extrema and the additional zero of the difference at zero. Thus $t\ge t_m$. For a fixed rule repeat the worst eigenvalue $d$ times. A zero variance is singular and otherwise $W_D$ is increasing, also by the mixing channel. This proves the matching lower bound for $S$ iid draws with that rule.

Write $s(x)=(1+\kappa-2x)/(\kappa-1)$ and $R(x)=e T_n(s(x))$. Then
$$
C_*(x)=\frac{1-R(x)}{x\tanh(n\tau)}
$$
attains log errors $\pm t_m$. It is a polynomial because $R(0)=1$. On $x<0$ the numerator is negative, at zero the removable limit is positive, and on $x>0$ the numerator is positive by Chebyshev monotonicity outside the interval and odd parity. Factoring conjugate pairs gives $C_*=P^2+Q^2$ with degrees at most $m$. In one backward Chebyshev recurrence use vector coefficients $P_j z+Q_j w$ from the two noises. This costs $m$ products per draw, $O(md)$ extra arithmetic and $O(d+m)$ working space after the original $O(m^2)$ scalar setup. The preceding box theorem gives **exact worst TV $W_D(t_m)$**. When $n\tau-\tfrac12\log D\to c$ and $D\to\infty$ the limit is $\operatorname{erf}(e^{-c}/2)$. Integer rounding can prevent convergence without a subsequence.

**A genuine failure outside this class.** At $m=0,d=S=1,\kappa=10^8$ the optimal fixed variance has worst TV $0.973383$. Choose variance $\kappa^{-1/4}$ or $\kappa^{-3/4}$ by a fair coin. For every scalar precision one component has absolute log error at most $\tfrac14\log\kappa$. Convexity bounds the mixture TV by $(1+W_1(\tfrac14\log\kappa))/2=0.899108$. Both use zero products. One cannot apply the scalar converse to a randomized polynomial by conditioning on the polynomial and averaging lower bounds.

## 2. A spectrum that defeats even randomized, fully informed filters

**Claim.** At each $A$ allow *any mixture* of products of centered Gaussians with covariances $C_s(A)$, $s=1,\ldots,S$. Each real scalar polynomial $C_s$ has degree at most $2m$ and need only be nonnegative on the spectrum. The mixing distribution can depend on $A$ and couple all the polynomials arbitrarily. Given the tuple, the draws are independent. If $d\to\infty$ and $n=2m+1=o(d)$, the minimax TV over this class is
$$
(1+o(1)) W_D(t_m).
$$
This holds along arbitrary sequences of $S\ge1$ and $\kappa>1$. The upper bound is Section 1. Granting free spectral information here strengthens the lower bound. The assertion concerns the distributional class. It does not imply a way to implement every competitor in $m$ products. In particular a Lanczos polynomial selected using the same white vector that it transforms need not satisfy the conditional Gaussian assumption.

**Why the restriction matters.** [Dogariu, Lemma 5.6 and Proposition 5.7](https://arxiv.org/pdf/2611.15849#page=21) choose coefficients by tilting a sphere distribution using the very Gaussian probes being combined. That method falls outside the conditional Gaussian model. In fact it rules out extending the profile to arbitrary algorithms of the same *parallel depth*. At fixed $\kappa$, take $S=1$ and $m=\lceil \log d/(4\tau)\rceil$. Section 2's limiting lower envelope is at least $\operatorname{erf}(\rho^3/2)>0$ because $n\tau-\tfrac12\log d\le3\tau$. At that same depth the correction can achieve any smaller fixed tolerance $\delta>0$ using at most $4+96/(\rho^2\delta^2)$ queries per round for sufficiently large $d$. It uses more total products, a Gram matrix and an additional spherical sampling step. This directly separates exogenous filters from general parallel sampling and leaves the width-one question open.

### The interpolation constraint

Use $n+1$ nodes $x_j=1+(\kappa-1)\sin^2(j\pi/(2n))$, $0\le j\le n$. Let $\ell_j$ be the Lagrange cardinal polynomials on them. Then $\ell_j(0)$ has sign $\sigma_j=(-1)^j$, and interpolation of $T_n(s(x))$ gives $\sum|\ell_j(0)|=\cosh(n\tau)$. Set $w_j=e|\ell_j(0)|$. Equivalently $w_j$ is proportional to $1/x_j$ with endpoint weights halved, by differentiating the node polynomial $(1-s^2)T_n'(s)$. Thus
$$
\sum w_j=1,\qquad \sum \sigma_j w_j=e,\qquad
\sum\sigma_j w_j x_j C_s(x_j)=0
$$
for *every* competitor, since $x C_s(x)$ has degree at most $n$ and vanishes at zero.

Assign node $j$ multiplicity $N_j=h+\lfloor(d-(n+1)h)w_j\rfloor$ with $h=\lfloor\sqrt{d/(n+1)}\rfloor$. Distribute the leftover dimensions one each over the first nodes. Then $N_{\min}\to\infty$ and
$$
1\le d\sum_j w_j^2/N_j \le d/(d-(n+1)h)\longrightarrow1.
$$
The lower inequality is Cauchy–Schwarz. The reserve $h$ protects very small weights even if $\kappa$ grows.

Index each node and draw by $i=(j,s)$, set $N_i=N_j$, $\gamma_i=N_i/2$, $\sigma_i=\sigma_j$, $a_i=\sigma_jw_j/S$, and let $q_i$ be the energy of the output on that eigenspace times $x_j/N_i$. Conditionally,
$$
q_i\ \sim\ r_i \chi^2_{N_i}/N_i\quad\text{independently},\qquad
r_i=x_j C_s(x_j).
$$
The competing family has $\sum a_i r_i=0$. The target has $r_i=1$ and $\sum a_i=e$. A test on the unbounded energy contrast alone is unsafe against mixtures with arbitrarily large scales.

### An exactly centered bounded test

For a bounded smooth function $f$ of the energies, take independent $B_i\sim\mathrm{Beta}(\gamma_i,1)$. Write $q^{(i)}$ for $q$ with only coordinate $i$ multiplied by $B_i$. The gamma size-bias identity gives
$$
E_r[q_i f(q^{(i)})]=r_i E_r[f(q)].
$$
Weighting a gamma by its value increases its shape by one and contributes its mean. Multiplication by $B_i$ then restores the shape, as follows by splitting a gamma of shape $\gamma_i+1$ into independent gammas of shapes $\gamma_i$ and 1. At $r_i=0$ both sides vanish. This is the $\beta=1$ case of [Peköz, Röllin and Ross, Definitions 1.13–1.14 and Remark 1.15](https://arxiv.org/pdf/1309.4183#page=9). The application here is the signed sum of these operations.

Set
$$
b_i=\sqrt{D/N_i}|a_i|,\quad z_i=b_i q_i,\quad
Y=\sum_i\sigma_i\sqrt{\gamma_i}z_i=\sqrt{D/2}\sum_i a_i q_i,\quad U=\sum_i z_i^2,\quad \lambda=e\sqrt{D/2}.
$$
For fixed $\theta$ and $\eta>0$ define $g(y)=\Phi((y-\theta)/\eta)-p$ where $p=E\Phi((Z-\theta)/\eta)$ for $Z\sim N(0,1)$. Use the normal Stein solution
$$
H(y)=e^{y^2/2}\int_y^\infty g(v)e^{-v^2/2}dv,\qquad yH-H'=g.
$$
$H,H',H''$ are bounded. For $y\ge0$ substitute $v=y+t$ and differentiate under the integral with weight $\exp(-yt-t^2/2)$. For negative $y$ use the other tail by centering. Choose a smooth $0\le\chi\le1$ equal to one for $|U-1|\le\delta/2$, zero for $|U-1|\ge\delta$, where $0<\delta<1/2$. Apply the identity to $f(q)=H(Y)\chi(U)$ and form
$$
G(q)=\sum_i\sigma_i\sqrt{\gamma_i}z_i E_{B_i}[f(q^{(i)})].
$$
Then $E_rG=0$ for every competitor and $E_{\rm target}G=\lambda E_{\rm target}f$. The following uniform bound allows averaging over completely unrestricted mixing distributions and preserves the exact zero.

**Range calculation.** On $U\le4$ Taylor expand in $B_i$ about one. The first derivative of $f$ along this change at one is $\sigma_i\sqrt{\gamma_i}z_i H'\chi+2z_i^2H\chi'$. The second derivative on the segment is bounded by $C_{\theta,\eta,\delta}\gamma_i z_i^2$ for $\gamma_i\ge1$. Since $E(1-B_i)=1/(\gamma_i+1)$ and $E(1-B_i)^2=2/((\gamma_i+1)(\gamma_i+2))$, the summed remainder and the $\chi'$ term are $O_{\theta,\eta,\delta}(\sum |z_i|^3/\sqrt{\gamma_{\min}})=o(1)$. Replacing $\gamma_i/(\gamma_i+1)$ by one costs at most $O(U/\gamma_{\min})$. Uniformly there,
$$
G=\chi(U)\{YH(Y)-U H'(Y)\}+o(1)
=\chi(U)\{g(Y)+(1-U)H'(Y)\}+o(1).
$$
For $U>4$, a nonzero term requires $z_i^2\ge U-1-\delta>U/2$. There is at most one such term. It also requires $B_i^2\le(1+\delta)/U$, since the new squared norm is at least $B_i^2 U$. Its absolute contribution is at most $\|H\|_\infty\sqrt{\gamma_i U}((1+\delta)/U)^{\gamma_i/2}=o(1)$ uniformly. Consequently the range length of $G$ is at most $1+2\delta\|H'\|_\infty+o(1)$.

### Why the bound has the sharp constant even for very small errors

Under the target, $\sum b_i^2\to1$, $U\to1$ in $L^1$ since $E|q_i^2-1|=O(N_{\min}^{-1/2})$, and $Y-\lambda\Rightarrow Z$. For the last step expand into independent centered normal squares. The variance is $\sum b_i^2$ and the largest coefficient is at most $\max b_i/\sqrt{2N_{\min}}=o(1)$. TV dominates the expectation gap for $G$ divided by its range length.

* If $\lambda\to L\in(0,\infty)$ take $\theta=L/2$. The range expansion gives target expectation tending to $E g(Z+L)$. First send $\delta$ to zero after the dimension limit, then $\eta$ to zero. This yields $2\Phi(L/2)-1$.
* If $\lambda\to\infty$, fixed $\theta,\eta$ give limiting target expectation $1-p$. Then take $\delta\downarrow0$ and $\theta\to\infty$ to obtain one.
* If $\lambda\to0$, a CLT with additive error alone would be insufficient. Use **exactly** $E_{\rm target}G=\lambda E_{\rm target}f$ with $\theta=0$. The latter expectation of $f$ tends to $EH(Z)=E[Zg(Z)]$ by the integral solution or Gaussian integration by parts. As $\eta\downarrow0$ this tends to $1/\sqrt{2\pi}$. Thus the lower bound is $(1-o(1))\lambda/\sqrt{2\pi}$.

These match $W_D(t_m)$ in all three regimes. In the first, the two standardized chi-square endpoints tend to $\pm L/2$. In the second, they escape to opposite infinities. In the third, their unstandardized separation is exactly $Dt_m$ and the chi-square density is uniformly $(1+o(1))/\sqrt{4\pi D}$ between them by Stirling's formula. Subsequences cover all possibilities. This establishes relative sharpness without a lower limit on the size of the error.

The fixed-degree result is stronger than merely matching an exponent in this class. For example, at fixed $\kappa$, $S=1$, $L_0=\log(\sqrt d/\epsilon)=o(d)$ and $\epsilon\le\epsilon_0<1$, the optimal *polynomial degree budget* in the enlarged model is $L_0/(2\tau)+O_{\kappa,\epsilon_0}(1)$. The unrestricted adaptive result below still has a larger remainder.

## 3. Adaptive sampling and the limit of hidden determinant tests

### Can adaptive queries learn the signs?

For $m\ge1$, $n=2m+1\le d$ use $k=\lfloor d/n\rfloor$ independent Haar matrices $O_j$ of size $n$. On each block set
$$
A_j=\gamma(I-\rho O_j)(I-\rho O_j^\top),\qquad \gamma=(1-\rho)^{-2},\qquad S_j=\det O_j.
$$
Here $S_j$ denotes a sign, and we seek only one output. Pad with an identity. Singular values of $I-\rho O_j$ are in $[1-\rho,1+\rho]$, so the enclosure is correct.

A precision query can be simulated by **both** forward and transpose queries on every block. Condition first on any private seed. Given all exposed input–image pairs, the residual orthogonal map is Haar between the two complements with the prescribed orientation relative to the exposed frames. A query in the exposed span is deterministic. Otherwise its new unit component is mapped uniformly on the other sphere, independent of orientation when the remaining dimension is at least two. Reflection fixing the new image exchanges the two possible orientations and preserves the conditional measure. The same proof applies to preimages after swapping the frames. Disintegrating Haar measure leaves the same invariant conditional law on the smaller complements. Conditional independence across blocks is preserved because the next queried direction is fixed by history and only one map is exposed at each primitive step. The final primitive query in any block starts with at least $n-2m+1=2$ dimensions free. Thus the whole transcript, stopping decision and output are independent of the sign vector, including under cross-block adaptivity. This is the mechanism of [Zhou and Suzuki, Lemma 3.2 and Appendix B.1](https://arxiv.org/pdf/2610.20492#page=18). Existence of an alternative matrix giving the same replies alone would not prove independence.

The inference lower bound may compare the *joint* laws of signs and output. Draw the same prior on the matrices on both sides, then forget everything but the signs and sample. The TV can only decrease from the average conditional error, itself bounded by worst-case TV. The signs in this test are available to the analyst.

### An exact real representation of what survives

Suppress the block index and put $\alpha=1-\rho^2$. Let $V$ be the first coordinate of a uniform unit vector in $\mathbb R^n$, independently of $C\sim\chi_n$. Define
$$
B(v)=\sqrt{\alpha+\rho^2 v^2},\qquad w(v)=\operatorname{asinh}(\rho v/\sqrt\alpha),\qquad
Y=\log(\|X\|\sqrt{\gamma\alpha/n}).
$$
For a true draw averaged over the Haar block, the **joint sign and radius experiment** is exactly
$$
Y=\log(C/\sqrt n)+w(V),\qquad
E[S\mid V,C]=\rho^{n-1}V/B(V).
\tag{1}
$$
This specifies an auxiliary construction of the sign by a coin flip. The direction is uniform independent of this experiment.

**Derivation.** Rotate the density evaluation point onto the first axis and let $U=O_{11}$, $D(u)=1+\rho^2-2\rho u$. In the unsigned density the determinant factor is $\det(I-\rho O)>0$. In the signed density it is $\det(O-\rho I)$. Conditional on the first column, independent later column flips kill every multilinear term using such a column of $O$. The surviving factors are $1-\rho U$ and $(-\rho)^{n-1}(U-\rho)$, respectively, as in [Zhou and Suzuki, Appendix B.2](https://arxiv.org/pdf/2610.20492#page=22). The exponent is $-\gamma D(U)\|X\|^2/2$. Integrating the radius shows that the unsigned mixing law on the original spherical coordinate has weight $(1-\rho u)D(u)^{-n/2}$. Its conditional radius is $C/\sqrt{\gamma D(u)}$.

Change variable to $v=(u-\rho)/\sqrt{D(u)}$. Then $dv/du=(1-\rho u)D(u)^{-3/2}$ and $1-v^2=(1-u^2)/D(u)$. These exactly turn the weighted density proportional to $(1-u^2)^{(n-3)/2}(1-\rho u)D(u)^{-n/2}$ into the ordinary sphere density. Also $\sqrt{D(u)}=B(v)-\rho v=\sqrt\alpha\,e^{-w(v)}$, and $(u-\rho)/(1-\rho u)=v/B(v)$. This proves (1), including normalization and the sign for odd $n$.

The original complex transform is also valid. Before this substitution its signed expectation at $z$ is
$$
(-\rho)^{n-1}E[(U-\rho)(D(U)+2z/\gamma)^{-n/2}].
$$
For real $0<r<\rho$, $2z/\gamma=\rho(r+r^{-1})-(1+\rho^2)$, factoring $\rho/r$ and applying the sphere Poisson formula to $1,u$ gives
$$
(-\rho)^{n-1}(r/\rho)^{n/2}(r-\rho)/(1-r^2).
$$
For $r=\rho v_0 e^{i\theta}$, $v_0=1-1/n$, $0\le\theta\le\sqrt{\alpha/n}/2$, the real margin starts at $(1-v_0)(1/v_0-\rho^2)\ge\alpha/n$ and loses at most $(1/v_0+v_0\rho^2)\theta^2/2\le5\alpha/(16n)$. This gives an open connected continuation path with positive real $z$ and the branch from real $r>0$. No branch ambiguity or unbounded test is needed.

### Optimal one-block test and a near-optimal elementary substitute

Let $b(Y)=E[S\mid Y]$, $I_n=E b(Y)^2$, $\Delta_n=E|b(Y)|$. The latter equals TV between the two sign-conditioned sample laws. For $t=\rho\gamma\|X\|^2$, put $M(t)=E[U e^{tU}]/E[e^{tU}]$ with an ordinary sphere coordinate $U$. The density calculation before integrating the radius yields
$$
b(Y)=\rho^{n-1}\frac{M(t)-\rho}{1-\rho M(t)}.
$$
$M$ goes from zero to one and its derivative is a strictly positive tilted variance. Thus the best bounded sign predictor is a single threshold at $M(t)=\rho$. Expanding the tilted sphere integral in powers of $t$ gives $M=I_{n/2}(t)/I_{n/2-1}(t)$ with modified Bessel functions (distinct from the information $I_n$). [The experiment](experiment.py) computes that threshold and independently integrates the posterior score in (1).

The simple test $\operatorname{sign}(Y)$ already has correlation
$$
\delta=\rho^{n-1}E\left[\frac{|V|}{B(V)}
\{F_n(ne^{2|w(V)|})-F_n(ne^{-2|w(V)|})\}\right]
\gtrsim\frac{\rho^n}{\sqrt{1+n\alpha}}.
$$
Indeed $1/2\le\sqrt n |V|\le4$ has probability bounded below by an absolute constant using $EV^2=1/n$, $EV^4=3/(n(n+2))$, Paley–Zygmund and Markov. There $|V|/B(V)\gtrsim(1+n\alpha)^{-1/2}$ and $|w|\ge c\rho/\sqrt n$. The CDF interval contains $[n,n+c'\rho\sqrt n]$ where the chi-square density is at least $c''/\sqrt n$ by Stirling's formula and $\log(1+x)\ge x-x^2/2$. This gives the missing factor $\rho$ uniformly. The argument bypasses complex continuation entirely.

### A matching ceiling on this proof strategy

Let $P$ denote the joint target law of independent fair signs and samples. Let $\nu$ be the one-block unsigned sample law. Ignoring the independent padding, set
$$
J_{n,k}=\inf_R \mathrm{TV}(P,\mathrm{Unif}(\{\pm1\}^k)\otimes R)
$$
over **all** output laws independent of the signs. This relaxes what an algorithm can actually produce. I obtain universal constants in
$$
J_{n,k}\asymp\min\left(1,\frac{\sqrt k\,\rho^n}{\sqrt{1+n\alpha}}\right).
\tag{2}
$$

For the lower bound take $S_j\operatorname{sign}(Y_j)$, assigning an arbitrary sign to zero-radius samples. Under the null these are independent fair signs for any $R$. Under the target they are iid signs of mean $\delta$. For $\ell=2p+1$ the largest odd number at most $k$, the derivative of the positive-majority probability in the bias $z$ is $\ell\binom{2p}{p}4^{-p}(1-z^2)^p/2$. Integrating to $\min(\delta,1/\sqrt{2\ell})$ gives the lower bound. If $\sqrt k\,\delta\to\infty$, threshold the sum at $k\delta/2$. Chebyshev's inequality gives $J_{n,k}\to1$.

For the upper bound, use $R=\nu^{\otimes k}$. The density ratio is $\prod_j(1+S_j b(Y_j))$, so TV is at most $\tfrac12\sqrt{(1+I_n)^k-1}$. It remains to show
$$
I_n\lesssim \rho^{2n}/(1+n\alpha).
$$
By conditional Jensen in (1), $I_n\le\rho^{2n-2}\min(1,1/(n\alpha))$ since $B(v)\ge |v|$. This suffices for $\rho\ge1/2$. For smaller $\rho$ reveal $|V|$ too. Conditional on it, the two signs of $V$ select normals in $n$ dimensions scaled by $e^{\pm |w|}$ up to a common factor. Denote their densities by $p,q$. The squared posterior mean of $\operatorname{sign}(V)$ averaged over the data is
$$
\int\frac{(p-q)^2}{2(p+q)}\le\int(\sqrt p-\sqrt q)^2
=2[1-\cosh(2w)^{-n/2}]\le 2n w^2.
$$
Use $|w|\le \rho |V|/\sqrt\alpha$ and (1) to obtain $I_n\le6\rho^{2n}/((n+2)\alpha^2)$, sufficient here. Combining these estimates with the trivial TV bound proves (2). The upper argument also works for an arbitrary prior over signs with independent Haar blocks given the signs, by conditioning on any sign vector. Thus even a better statistic or correlating the signs cannot remove this loss while using only the sign-label comparison.

For fixed $\kappa$ the bound is of order $\min(1,\sqrt d\,\rho^n/n)$ when $n\le d$. Inverting the lower bound for successful algorithms gives
$$
n\tau\ge L_0-\tfrac12\log(n(1+n\alpha))-O_{\epsilon_0}(1).
$$
For small $\epsilon$ use the linear majority bound, and for $\epsilon$ bounded below use the threshold test to bound $\delta\sqrt k$ uniformly when $\epsilon\le\epsilon_0<1$. The upper sampler gives $m=O_\kappa(L_0)$ so $n\le d$ eventually if $L_0=o(d)$. Zero queries fail eventually by the one-query lower bound. Thus unrestricted one-output complexity is
$$
Q=\frac{L_0}{2\tau}+O_{\kappa,\epsilon_0}(\log L_0).
$$
**What remains open.** At the fixed-filter transition $\sqrt d\,\rho^n=\Theta(1)$, $J_{n,k}\to0$ for fixed $\kappa$. This proves a limitation of that reduction. It establishes neither an adaptive advantage nor a sharp adaptive transition.

### A sharp profile for the relaxed sign experiment

For fixed $0<\rho<1$ and odd $n\to\infty$ the one-block constants are
$$
\Delta_n\sim\frac{2\rho^n}{\sqrt{\pi n(1-\rho^4)}},
\qquad I_n\sim\frac{2\rho^{2n}}{n(1-\rho^4)}.
\tag{3}
$$
In fact the elementary threshold attains the first equivalent. For $k\to\infty$ as well,
$$
J_{n,k}\ \sim\ 2\Phi(\sqrt{kI_n}/2)-1.
\tag{4}
$$
These are statements about the hidden-sign experiment alone.

To see (3), write $Z_n=\sqrt n V$, $W_n=\sqrt n\log(C/\sqrt n)$. The pair $(Z_n,\sqrt nY)$ converges in TV to $(Z,T)$ where $Z\sim N(0,1)$, $W\sim N(0,1/2)$ independently and $T=W+\rho Z/\sqrt\alpha$. Indeed the first density is proportional to $(1-z^2/n)_+^{(n-3)/2}$ and the second noise density to $\exp(\sqrt n\,w-\tfrac n2 e^{2w/\sqrt n})$. Their normalizers follow from the sphere and chi-square densities. Stirling and Taylor expansion give pointwise convergence of the normalized densities, also after replacing the noise argument by $y-\sqrt n\,w(z/\sqrt n)$ with $w(\cdot)$ from (1). Scheffé's lemma gives TV convergence.

The scaled latent score $L_n=Z_n/(\rho B(V))$ converges locally uniformly as a function of $Z_n$ to $L=Z/(\rho\sqrt\alpha)$ and has uniformly bounded fourth moments. Thus the absolute first and second moments of $E[L_n\mid \sqrt nY]=\sqrt n\,b(Y)/\rho^n$ converge to those of $E[L\mid T]$. For clarity, truncate the latent scores to $[-M,M]$. For absolute first moments take the supremum of $E[L_n f(\sqrt nY)]$ over $|f|\le1$. For second moments take the supremum of $E[2 L_n f(\sqrt nY)-f(\sqrt nY)^2]$ over $|f|\le M$ using the truncated scores. The TV and local convergence give uniform convergence of each objective, with tails handled by tightness. Conditional $L^2$ contraction and the fourth moments remove the truncation. The limiting conditional mean is linear with positive slope and variance $2/(1-\rho^4)$. Its absolute first moment equals the limiting correlation with $\operatorname{sign}(T)$, proving both equivalents.

For (4) put $b_j=b(Y_j)$, $H_k=\sum b_j^2$, $B_k=\sum S_j b_j$ and $l_k=\sqrt{kI_n}$. Under either the target or uniform signs with output $\nu^{\otimes k}$ the unsigned variables are iid. The preceding fourth moment bound implies $E b_j^4=O(I_n^2)$, hence $H_k/l_k^2\to1$ and $\max |b_j|/l_k\to0$ in probability. Also $|b_j|\le\rho^{n-1}$ deterministically.

* If $l_k\to l\in(0,\infty)$, condition on the samples. The null sign sum $B_k$ tends to $N(0,l^2)$ and under the target it tends to $N(l^2,l^2)$ in conditional distribution in probability, by the bounded triangular-array CLT. The conditional target signs are independent with means $b_j$. For a lower bound, calibrate an upper-tail test of $B_k$ to exact conditional null probability $1-\Phi(l/2)$ for **every** output, randomizing ties. That probability holds under every independent $R$. Conditional null quantiles tend to $l^2/2$ and target rejection tends to $\Phi(l/2)$. For the matching upper bound take $R=\nu^{\otimes k}$. Its log likelihood ratio in favor of the target is $B_k-H_k/2+o_P(1)$ by Taylor expansion. Under the null it converges to $N(-l^2/2,l^2)$, so integrating the bounded continuous function $(1-\exp(x))_+$ gives the matching TV.
* If $l_k\to0$, under this same null the density ratio differs from $1+B_k$ by $O(l_k^2)$ in $L^2$, since the squared remainder is $(1+I_n)^k-1-kI_n$ in expectation by sign orthogonality. $B_k/l_k$ tends to a standard normal with bounded second moments. The upper TV equivalent is $l_k/\sqrt{2\pi}$. For a matching lower bound $\operatorname{sign}(B_k)$ with value zero at ties has mean zero for every independent $R$ by sign symmetry. Its target expectation is $E_{\rm null}|B_k|+O(l_k^2)$ by the same expansion. Divide by two for TV.
* If $l_k\to\infty$, (2) and the threshold test give convergence to one.

## 4. Independent evidence and competitive controls

Run from this directory. The [quick audit](check.py) reads [saved results](results.json) and rebuilds key quantities using different quadrature orders. The [full experiment](experiment.py) regenerates the JSON. Python 3.14, NumPy 2.5.5 and SciPy 1.17.0 were used. All calculations are deterministic, use one BLAS thread, and operate on sufficient statistics. The test replay uses a fixed seed. No downloads or build are required.

```bash
python3 -B -W error check.py
# Full reproduction, replacing results.json
python3 -B -W error experiment.py
python3 -B -W error check.py
```

**Hidden sign.** Each row of `signs` divides the four correlations by $\rho^n$ and the squared soft score by $\rho^{2n}$. The last two columns, `asym_tv` and `asym_info`, are ratios to (3). At $\kappa=25,n=33$ the actual correlations are as follows.

| Test using the same sample and sign label | $E[S f(X)]$ |
|---|---:|
| Real Laplace argument from the original proof | $4.842\times10^{-8}$ |
| Proposed complex argument with phase alignment | $1.118\times10^{-7}$ |
| Threshold at $Y=0$ | $3.310\times10^{-7}$ |
| Optimal likelihood threshold | $3.314\times10^{-7}$ |

On all 21 laws the simple threshold reached at least 98.6% of the optimal one-block correlation. This compares the specified Laplace arguments, with no numerical optimization of the complex family. The likelihood threshold uses a separate scalar Bessel-ratio root solve per law. The simple threshold needs none. These are tests of a lower bound, with zero precision queries beyond obtaining the output. They provide no timing claim about sampling. The calculation uses 256-node Jacobi quadrature for $V$ and integration of the log-radius density on $[-17,7]$, repeated at 384 nodes in the audit. The largest observed absolute mass defect was below $1.1\times10^{-14}$. A threshold integration using chi-square tails and the integral of the absolute score differed by under $2.4\times10^{-15}$ in normalized units. These two routes share (1).

The independent $n=3$ fixture avoids (1). For $O=\sigma R$ with a uniform proper rotation $R$, its rotation angle on $[0,\pi]$ has density $(1-\cos\theta)/\pi$ by writing a uniform unit quaternion as a point of the 3-sphere and identifying antipodes. Conditional on the angle,
$$
\gamma\|X\|^2\ \stackrel d=\ \chi_1^2/(1-\sigma\rho)^2+\chi_2^2/(1+\rho^2-2\sigma\rho\cos\theta)
$$
with independent terms. The check integrates over the axis normal and angle, tests both radial thresholds and independently factors the complex transform over these eigenvalues. In a separate replay, three blocks at $m=1,3,8$ receive nonlinear cross-block queries. Reflecting the single remaining domain direction flips every determinant while preserving the first $m$ replies to within $4\times10^{-10}$. One extra query distinguishes the pairs. This targets a possible off-by-one error in the indistinguishability proof.

**Direct prior-art control.** [Dogariu's Eq. (B.4)](https://arxiv.org/pdf/2611.15849#page=44) uses $C_{\rm D}(x)=(1-R(x))/x$. Our box calculation gives its exact worst TV $W_D(-\log(1-e))$ since the relative interval is $[1-e,1+e]$ and a scalar precision attains the lower endpoint. This converges to the same transition as $W_D(t_m)$, including relative agreement for small TV. At $d=16{,}384$, $S=1$, $\kappa=25$, $m=6$, the [Proposition 5.5](https://arxiv.org/pdf/2611.15849#page=20) bound is .467455, its actual worst TV is .359821, and the balanced rule gives .358111. On the weighted spectrum these become .358125 and .358103 for the two laws. Most of the apparent gain over the published bound is sharper analysis. As written, the rival uses $2m$ products in $m$ rounds. The same vector-coefficient recurrence evaluates it in $m$ total products with identical factor setup, so the fair comparison charges $m$ for both. Balancing is one scalar rescaling. All six rival evaluations are saved under the fields beginning with `dogariu`.

**Spectral competitor.** For one draw give the rival the hard spectrum and multiplicities for free. Minimize the Gaussian KL from approximation to target over all nonnegative relative variances $r_j$ satisfying $\sum a_j r_j=0$. Strict convexity of $\tfrac12\sum N_j(r_j-1-\log r_j)$ gives $r_j=(1+\xi d a_j/N_j)^{-1}$ by one scalar root solve. The constraint makes the degree-$n$ interpolant vanish at zero, hence this is a genuine degree-$2m$ covariance polynomial on this spectrum. Its global nonnegativity is not required in the enlarged class. It is an exact KL optimizer, with no claim of finite TV optimality. Compute TV of **both** laws by inverting the quadratic likelihood characteristic function under reference and alternative. This is separate from the chi-square box formula.

| $d$ | $m$ | Fixed worst $W_d$ | Fixed on hard spectrum | Informed KL optimizer | Balance evaluations |
|---:|---:|---:|---:|---:|---:|
| 64 | 2 | .544922 | .542251 | .521487 | 10 |
| 1,024 | 4 | .443882 | .443739 | .440994 | 8 |
| 16,384 | 6 | .358111 | .358103 | .357872 | 7 |
| 262,144 | 8 | .286720 | .286720 | .286704 | 7 |
| 4,194,304 | 10 | .228440 | .228440 | .228439 | 7 |
| 67,108,864 | 12 | .181442 | .181442 | .181442 | 6 |

All use $\kappa=25$. Each rival evaluation costs $O(n)$ scalar work after spectral access. Recovering a full unknown matrix by basis queries would cost $d$ products plus a dense eigensolve. The comparison grants those data and allows a larger distributional family, so it is a deliberately optimistic accuracy comparison at equal polynomial degree. The fixed rule only needs the enclosure. The largest dimension means 26 distinct eigenvalues with multiplicities, with no dense simulation. No spectrum or failed tuning case was discarded. The first implementation of complex logarithms triggered a roundoff warning for the TV integral. Splitting the centered characteristic exponent into $\log(1+z^2)$ and $\arctan z-z$ removed it. No interval arithmetic or certified rounding was used.

**Falsifiers.** Three independent tests attack different failure modes.

* For $2p$ positive and $2q$ negative signs with $p\ge q$, the likelihood event reduces to $G_p>a+bG_q$ with independent unit-rate gamma variables. The two pairs $(a,b)$ are $((p-q)t/(e^t-1),e^{-t})$ and $((p-q)t/(1-e^{-t}),e^t)$. Finite Erlang sums in the audit require strict ordering of all 128 tested allocations and agreement with $W_D$ at the endpoint. One reversal would break the corner lemma.
* A Fourier probe $f=\exp(-Y^2/2)$ in Section 2 checks the gamma identity for constant, singular and two-noise polynomials and the exact target. Gaussian Fourier and beta quadratures give absolute residuals below $10^{-13}$. **Deleting the beta correction** makes the two-noise null expectation $0.01229475$ instead of zero. This tests the exact centering step. The global range estimate uses the smooth cutoff and is a mathematical argument.
* The $d=1$ randomization counterexample above is checked explicitly. A mixture beating $W_D(t_m)$ by a fixed fraction along a sequence $n=o(d)$ on the listed hard spectra would disprove Section 2. A uniformly successful adaptive sampler with a fixed fractional saving over $L_0/(2\tau)$ would contradict Section 3. An additive saving of order $\log L_0$ would be compatible with it.

## 5. Priority, scope and verdict

**Comparison inequality.** [Devroye, Mehrabian and Reddad, Theorem 1.1](https://arxiv.org/pdf/1810.08693#page=2) give universal constant-factor bounds using the relative spectral Frobenius error. [Bhattacharyya, Feng and Srivastava, AISTATS 2025](https://proceedings.mlr.press/v258/bhattacharyya25a.html) approximate TV for a specified pair algorithmically. Neither statement supplies the extremal sign ordering in Section 1. [Barabesi and Pratelli, Statistics & Probability Letters 2024](https://www.sciencedirect.com/science/article/pii/S0167715224001172) explicitly seek sharper centered Gaussian inequalities. The public preview stops after diagonalization and [the Siena repository](https://usiena-air.unisi.it/handle/11365/1261017) marks the PDF restricted. I could not verify the theorem in full. Priority for the box inequality remains open. Even complete overlap on that lemma would leave the mixture argument and oracle results to assess separately.

**Closest overlap.** [Dogariu, Theorem 1.6](https://arxiv.org/pdf/2611.15849#page=4), [§§5.1–5.4](https://arxiv.org/pdf/2611.15849#page=19) and [Appendix B.1](https://arxiv.org/pdf/2611.15849#page=43) give the minimax relative covariance error, positivity on the entire real line, two-square factorization, exactly the two-noise formula (5.14), and threshold $c_\star=1/(4\tau)$ for constant width at fixed accuracy. In particular his lower bound already applies to width one and allows advance spectral knowledge. Fusing his two power recurrences is a short linear-algebra observation. Together with his converse it essentially gives the fixed-accuracy leading constant. His Lemma 5.11 uses equal multiplicities on the very same extremal nodes. The new ingredient of Section 2 is the *nonuniform* design matched to interpolation at zero and the bounded exactly centered test. It gives the entire transition and relative risk even at tiny errors for a smaller algorithm class. Dogariu's Lemma 5.9 allows polynomials depending on the Gaussian probes, so one cannot insert its canonical form into Section 2 by conditioning. The real-sign analysis gives a leading constant with the joint $\log(\sqrt d/\epsilon)$ dependence when the accuracy shrinks. That does not follow from a bound forcing TV near one strictly below the fixed-accuracy threshold.

**Earlier algorithms.** [Fox and Parker, Bernoulli 2017, equation (17), Theorem 5, Corollaries 6 and 8](https://math.montana.edu/parker/projects/documents/FoxParker_BEJ863_2017.pdf#page=17) already have Chebyshev acceleration and the **squared** convergence factor for covariance via matrix splitting and structured noise. [Vono, Dobigeon and Chainais, SIAM Review 2022, Algorithms 3.2–3.3](https://mvono.github.io/files/papers/Vono_SIREV_2022.pdf#page=15) cover Chebyshev and Krylov root actions. [Chow and Saad](https://faculty.cc.gatech.edu/~echow/pubs/sampling.pdf) develop preconditioned Krylov methods. The narrower candidate is an exact whole-law optimum at a counted number of products with just two ordinary white noises, plus relative sharpness under exogenous randomization. Spectral factorization itself is elementary. [DeepMind's real-quadratic factorization theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Algebra/Polynomial/RealNonnegative.lean#L780-L809) records the positive monic case used after dividing by the leading coefficient. I inspected the declaration and proof, without rebuilding Lean. It establishes no distributional or oracle conclusion.

**Lower bounds.** [Chewi et al., §5.3](https://arxiv.org/pdf/2304.02599#page=28) and [OpenAI's lower-bound section](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026/build/sections/lower.tex#L153-L177) provide adaptive rotation arguments and, in the latter, a quadratic statistic at frequency $2m+1$. Section 2 instead uses weighted interpolation on extrema, then exact centering against mixtures. [Zhou and Suzuki, Theorems 3.1 and 4.1 and Appendix B](https://arxiv.org/pdf/2610.20492) supply the closest hidden-determinant argument. They already establish the determinant construction and a precision-dependent lower bound, including the correct order in the fixed-condition regime. Their shared sign, real exponential witness and Hellinger amplification are explicit in [equations (20)–(25)](https://arxiv.org/pdf/2610.20492#page=22). The proposed leading constant uses independent labels and linear-in-bias amplification. Equations (1)–(4) here additionally identify the optimal one-block statistic and the best asymptotic separation obtainable from the reduced experiment. I have not established priority from the literature search.

**Correctness.** I found no defect in the two core claims with the stated quantifiers. Section 2 needs fresh conditionally independent Gaussian draws, and the bound in Section 3 is for a single unrestricted output. The original issue's conditioning application is separate. Applying a fixed linear residual map to both Gaussians preserves the spectral enclosure by congruence on its range, so using $D=(d-r)S$ for the residual is consistent with the classical [pathwise Gaussian conditioning rule](https://www.jmlr.org/papers/v22/20-1260.html). That argument presumes the correct conditional map and independent measured draws or an explicit joint error charge. I did not repeat the rare-event experiments.

**Usefulness.** An exact finite budget is useful when there is a trusted interval, known mean and a genuinely quadratic precision action. Sparse factorizations, known structure, colored noise, and low minimal polynomial can overturn the ranking. With two eigenvalues an adaptive root action can be exact after two products. An incorrect enclosure can make the odd residual grow exponentially beyond $1+\kappa$. All TV guarantees concern continuous laws in exact arithmetic. Neither floating-point certification nor an end-to-end speedup follows.

**Publication fit. Pursue for a specialist venue.** I would lead with sharp Gaussian approximation by randomized polynomial covariance filters and present the adaptive leading constant for shrinking tolerances separately. As a paper about discovering a two-noise sampler, stop in view of Dogariu. A computational probability or numerical linear algebra journal is a credible target after independent proof review and resolution of the restricted prior. The shared-sign lower bound, squared covariance rate, factorization and pathwise update all have clear antecedents. An unrestricted adaptive cutoff or a compelling real inverse-problem result would change the ambition.

**Single strongest next proof.** Decide whether the fixed-filter transition survives *endogenous* polynomial selection from the same noise used to generate the output under a cap of $m$ **total** products and one draw. Try a Haar-conjugated version of the weighted spectrum from Section 2 and condition on the adaptive Krylov Gram observations. The gamma identity currently fails at exactly that conditioning step. Either a bounded contrast with the same conditional cancellation or a sampler exploiting the resulting dependence would resolve a gap that better sign-only tests cannot.

