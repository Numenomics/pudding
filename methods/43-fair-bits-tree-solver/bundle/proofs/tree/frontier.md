# How many fair bits does a high-dimensional posterior require?

[Exact integer certificate](frontier.py) · [Study](README.md) · [Reproduction](check.py) · [Independent arithmetic and theory check](../cap-review/README.md) · [Finite duality in Lean](../../proof-assistant/Resolution.lean)

**The finite answer.** Let $D=2^{26}$, $b=40$, $h=2^{-b}$. Consider all positive posterior densities on $\mathbb R^D$ of the form
$$
      f(x)=Z^{-1}\exp\{-\|x\|^2/2-V(x)\},\qquad V\text{ convex and finite}.
$$
Report $\lfloor X_i/h\rfloor$ at every coordinate. Require total variation distance at most $10^{-6}$ from the law of the whole reported array. For each given target the sampler may depend on the target, but it can use at most $L$ independent fair bits, including all random choices. Allow unrestricted deterministic work and information. The smallest cap sufficient for every target is exactly

$$
                          \boxed{2\,821\,772\,544\ \text{bits}.}
$$

The result also holds for any subclass containing the standard Gaussian. This includes the ordered array of 64 independent posterior draws on a signed logistic forest with $2^{20}$ vertices under standard normal priors, allowing the empty forest. A smaller cap may suffice on a particular nonempty graph. There is no assumption that the algorithm emits independent vectors conditional on a successful run. The comparison is unconditional.

The proof has two parts. First it bounds a whole curve of clipped probabilities on a countable grid by the corresponding continuous Gaussian curve, with loss at most $Dh^2/4$ **uniformly** over the clipping threshold and posterior. Then it combines the curve with exact rounding of probabilities to multiples of $2^{-L}$. This second part matters. Counting cells in a typical ball misses the contribution of the fractional parts. A [separate construction](README.md) addresses arithmetic cost. The [Lean development](../../proof-assistant/Resolution.lean) checks exact attainment, both sides of (4), a finite weighted form of the conditional comparison, and the padded-tape charge. The univariate Gaussian calculation, analytic limits and numerical endpoints are separate arguments.

## 1. Clipped mass of the reported distribution

Use natural logarithms and $\mathrm{TV}(P,Q)=\sup_A|P(A)-Q(A)|$. For a countable law $p$, set
$$
 H_p(a)=\sum_j \min(p_j,e^{-a}).
$$
For the standard Gaussian density $\phi_D$ let
$$
 C=D\log(\sqrt{2\pi}/h),\qquad k=D/2,\qquad
 H_*(a)=\int\min(\phi_D(x),e^{-a}h^{-D})\,dx=Q_{k+1}(a-C),
 \tag{1}
$$
where $Q_v(x)=\Pr(\operatorname{Gamma}(v,1)>x)$, with $Q_v(x)=1$ when $x\le0$. Indeed under $\phi_D$ the negative logarithm of $h^D\phi_D$ is $C+Y$ for $Y\sim\operatorname{Gamma}(k,1)$. The clipped mass is $\mathbb E\min(1,e^{C+Y-a})=\Pr(C+Y+E\ge a)$ for an independent unit exponential $E$.

**Lemma.** For every real $a$ and every law $p$ of the reported vector in this class,
$$
          H_p(a)\le H_*(a)+Dh^2/4.
 \tag{2}
$$
For the reported standard Gaussian $p^G$, $H_{p^G}(a)\ge H_*(a)$.

*Conditional quantiles.* Condition on any previous reported coordinates. These constraints are intervals and therefore convex. The next real marginal $g$ still has $g(x)e^{x^2/2}$ log-concave by integrating a log-concave function. This is the marginalization theorem of [Prékopa, reviewed in Theorem 3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847755/). For a direct justification, eliminate any one variable by transporting its normalized densities at two parameter values by the increasing map $T$. Write $A_0,A_1$ for the integrals and $p_0,p_1$ for the normalized densities in that variable. At the interpolated parameters, change variable to $(1-t)x+tT(x)$ on the common interval. The integrand is at least $(A_0p_0)^{1-t}(A_1p_1(T))^t$. The Jacobian is at least $T'(x)^t=(p_0/p_1(T))^t$. Integration gives $A_0^{1-t}A_1^t$. The densities are positive and continuous inside the interval. Iterating proves the required assertion.

Write $\phi,\Phi$ for the standard normal density and cdf. If $x$ is the $\Phi(z)$ quantile of $g$, then $g(x)\ge\phi(z)$. To see this take a supporting slope $s$ so $g(x+u)\le g(x)e^{su-u^2/2}$. If $s\ge-z$, integration over $u\le0$ bounds $\Phi(z)/g(x)$ by $\Phi(z)/\phi(z)$. Otherwise integrate over $u\ge0$. This is the one-dimensional [Gaussian contraction principle](https://www.normalesup.org/~mfathi/docs/Caffarelli%20CT.pdf#page=1). Hence the conditional quantile map from the standard normal has derivative at most one. Every bin preimage is an interval of length at least $h$. This assertion concerns the quantile of the next coordinate *given earlier bins*, not a fixed map followed by an assumed independent rounding error.

*One dimension.* Partition the real line into intervals $I_j$ of length at least $h$ and put $p_j=\int_{I_j}\phi$. For any $u>0$,
$$
 \sum_j \min(p_j,uh)\le \int\min(\phi,u)+h^2/4.                    \tag{3}
$$
Subtract both sides from one. The open set $\{\phi>u\}$ is one interval or empty. If a bin contains at least length $h$ of this interval then $(p_j-uh)_+$ covers all of its excess integral $(\phi-u)_+$ there. Only the two bins meeting its endpoints can have positive intersection of length less than $h$. In each choose a subinterval of length $h$ containing the full intersection. On its outside portions the deficit of $\phi$ below $u$ is bounded by the distance to the closer crossing times $\sup|\phi'|=1/\sqrt{2\pi e}<1/4$. The lost integral is at most $h^2/8$, including the case that both endpoints are in the same bin. This proves (3).

*Iteration.* A precise way to apply (3) is to draw the reported labels by conditional quantile maps on independent normals. Write $p_i$ for each conditional label mass at the realized label. The clipped mass equals the expectation of $\min(1,e^{-a}/\prod_i p_i)$. Replace the last factor by $h\phi(Z_D)$ inside this expression with a new standard normal. Conditional on the prefix the expectation can decrease by at most $h^2/4$ by (3). Repeat in reverse order, conditioning also on the already replaced independent normals. This proves (2). For the Gaussian lower bound integrate $\min(\phi_D(x),e^{-a}/h^D)$ over each cell and compare to the smaller of the two separate integrals. These two bounds do not assert that every rounded Gaussian maximizes every clipped mass. Grid alignment can matter at a fixed width.

## 2. Optimal rounding with a hard bit cap

For $N=2^L$ any output law has masses in $N^{-1}\mathbb Z$ by padding the unused tape. Conversely such a law can be realized by a table. Given $p$, take $v_j=Np_j$, $f_j=v_j-\lfloor v_j\rfloor$, $K=\sum f_j$. Start with the integer floors and add one at each of the $K$ largest fractional parts. This is classical variational-distance quantization. See [Böcherer and Geiger](https://arxiv.org/abs/1307.6843) and [Saad et al.](https://arxiv.org/abs/2001.04555). For completeness the overlap $\sum\min(p_j,q_j)$ rewards each floor unit by $1/N$, the next by $f_j/N$, and any further ones by zero. The top positive remainders exist even on a countable set, since their sum is finite.

The minimum loss $R_N(p)$ is the sum of omitted fractions divided by $N$. The sum of the largest $K$ is $\min_{0\le\lambda\le1}[K\lambda+\sum(f_j-\lambda)_+]$ by a threshold between adjacent ordered fractions. Thus
$$
 R_N(p)=\sup_{0<\lambda\le1} N^{-1}\sum_j
       \{\min(f_j,\lambda)-\lambda f_j\}.
$$
Each summand lies between
$\min(v_j,\lambda)-\lambda\min(v_j,1)$ and $(1-\lambda)\min(v_j,\lambda)$.
For $v_j<1$ the first comparison is exact. For $v_j\ge1$ the lower term vanishes and the upper term bounds the maximum at $f_j=\lambda$. Writing $a=\log N$ gives
$$
 \sup_{t\ge0}\{H_p(a+t)-e^{-t}H_p(a)\}
 \ \le R_N(p)\le\
 \sup_{t\ge0}(1-e^{-t})H_p(a+t).                                   \tag{4}
$$
For the worst loss over the stated class it suffices to insert $H_*$ in both expressions and subtract $Dh^2/4$ on the left or add it on the right, by using the Gaussian for the lower bound. The sharper lower charge at an individual $t$ is $e^{-t}Dh^2/4$.

## 3. A certificate resolving a single bit

Set $L_*=2\,821\,772\,544$. At $L_*-1$ take $t=7.07$ on the left of (4). At $L_*$ maximize
$$
           (1-e^{-t}) Q_{k+1}(a-C+t).                                \tag{5}
$$
For $x=a-C+t>0$ write $f_{k+1}(x)=x^k e^{-x}/k!$. The sign of the derivative in (5) is the sign of $Q_{k+1}(x)/f_{k+1}(x)-(e^t-1)$. The first ratio is decreasing since it equals $\int_0^\infty(1+u/x)^k e^{-u}du$. At $L_*$ one has $a>C$ and the derivative changes sign between $7.05$ and $7.08$. Bound (5) by taking its two factors at opposite endpoints.

| Fair-bit budget | Certified statement about joint TV |
|---:|---|
| $L_*-1$ | More than $1.00040653\cdot10^{-6}$ even for the Gaussian |
| $L_*$ | Less than $0.99984540\cdot10^{-6}$ for every target in the class |

The [integer calculation](frontier.py) uses the Poisson formula for $Q_{k+1}/f_{k+1}$. Starting with one multiply successively by $(k+1-j)/x$ for $1\le j\le60000$. The remaining sum is bounded by the last term times $(k-60000)/(x-k+60000)$. For the density use
$$
 \log f_{k+1}(x)=k\log(x/k)-(x-k)-\tfrac12\log(2\pi k)-R_k,\qquad
 \frac1{12k+1}<R_k<\frac1{12k}.
$$
These are [Robbins's inequalities](https://heuklyd.github.io/papers/pdf/Robbins-1955.pdf#page=1). The checker uses $k=2^{25}$. Logs on $[1,3]$ use 110 terms in the odd series for twice the inverse hyperbolic tangent of $(x-1)/(x+1)$, with remainder at most $8/(3\cdot221\cdot2^{221})$. The shared [integer library](../envelope/check.py) encloses $\pi$ by Machin's identity and exp on $[0,32]$ by scaling by 32, 48 Taylor terms, a geometric remainder and five squarings. All arithmetic intervals round outwards. No fitted tail model or evaluation of a probability-library cdf enters the certificate.

## 4. Threshold to a vanishing fraction of one bit

There is a general reason the brackets in (4) are close. Fix $0<\epsilon<1$ as $D\to\infty$ and allow the grid to change, with $D^{3/2}h^2\to0$. Let $x_\epsilon$ solve $Q_{k+1}(x_\epsilon)=\epsilon$ and let $f_\epsilon$ be the corresponding gamma density, now defined for all real $k=D/2$ by the gamma function. Define
$$
 A_D=C+x_\epsilon-1+\log(f_\epsilon/\epsilon).
$$
The minimum bit cap is
$$
       \left\lceil
       \frac{A_D+O_\epsilon(D^{3/2}h^2+\log(D)/\sqrt D)}{\log2}
       \right\rceil.                                                    \tag{6}
$$
The ceiling must be retained. Equivalently all integer budgets with log size below $A_D$ minus the displayed allowance fail, and all above it plus the allowance succeed. The same result holds in any subclass containing the standard Gaussian.

**Proof.** By the central limit theorem $x_\epsilon=k+O_\epsilon(\sqrt k)$. For noninteger $k$ use a sum of unit exponentials and one bounded-shape gamma remainder. Stirling's formula gives $f_\epsilon\asymp_\epsilon k^{-1/2}$ and on any fixed-width neighborhood $f_{k+1}'(x)=(k/x-1) f_{k+1}(x)=O_\epsilon(k^{-1})$. At $a=A_D+v$ for $|v|\le1$ let $t_0=\log(\epsilon/f_\epsilon)$. Then $a-C+t_0=x_\epsilon-1+v$. On $t_0\pm1$ the derivative sign in Section 3 is determined by the sign of
$$
 \log(1+Q_{k+1}(x)/f_{k+1}(x))-t=t_0-t+O_\epsilon(1/\sqrt k).
$$
The unique maximum lies at $t=t_0+O_\epsilon(1/\sqrt k)$. Expanding (5) there gives $\epsilon-v f_\epsilon+O_\epsilon(1/k)$. The left side at $t=t_0$ differs from the same expansion by at most $O_\epsilon(\log k/k)$ because $e^{-t_0}=O_\epsilon(1/\sqrt k)$ and the gamma density has global supremum $O(1/\sqrt k)$. Add the clipping charges and divide by $f_\epsilon$. Both continuous bounding curves are nonincreasing in $a$ in the required neighborhood for the upper estimate. For the lower estimate, the value at any chosen $a$ and $t$ stays a valid lower test at $a'<a$ by keeping $a'+t'=a+t$ and using $H_p(a')\le e^{a-a'} H_p(a)$. This extends the two implications to all integer budgets. This is a fixed-error asymptotic. The finite table uses (4) directly.

Resolvability and its second-order limits have a substantial [information-spectrum literature](https://arxiv.org/abs/1106.1879). The proposed claim concerns a minimax class with a changing alphabet, a sub-bit error in the threshold, and an exact finite integer consequence. This comparison does not establish priority. A decisive refutation would be a member of this class requiring a larger hard cap, or a sampler for the reported standard Gaussian at $L_*-1$ bits meeting the stated error. All bounds concern entropy of the required output. They do not give a computational oracle for an arbitrary log-concave density.
