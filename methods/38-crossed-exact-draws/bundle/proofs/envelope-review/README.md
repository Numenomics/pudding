# Independent review of the crossed logistic envelope

[Manuscript](../envelope/README.md) · [Independent integer checker](check.py) · [Outward bounds](checks.txt)

## Verdict

**The theorem holds for each fixed order, conditional on the specified margins, in the stated real-arithmetic model. Pursue for a specialist venue.** I find no fatal error in §§1–7. The most important editorial omission in §8 is direct prior work on iid rejection for Bayesian logit models. The contribution worth defending is the simultaneous control of the proposal, evidence interval, actual generation cost and exact final test in a growing coupled model.

My strongest practical finding concerns the 8,192-dimensional balanced example. The scalar sampler in §5 of the manuscript needs **fewer than 0.426 extra trials on average across the entire vector** before the outer decision. An additional global comparison of degree ten reduces the expected number of dense evaluations per returned vector below $10^{-9}$. The comparison leaves the sampling law unchanged.

I also obtain a simpler upper polynomial, a weaker sufficient moment assumption and the following certificates at $g=4096$, $J=1$. Each row uses the same posterior. Counts are expectations including failures and restarts. A primitive here is one standard normal or rate-one exponential in the power-mixture generator. Uniform draws, polynomial arithmetic and setup are separate costs.

| Proposal | Outer acceptance exceeds | Scalar trials per return below | Normal or exponential draws per return below |
|---|---:|---:|---:|
| Manuscript, stronger lower certificate only | 0.99501637 | 8,233.46 | 8,238.76 |
| Even polynomial in §3 below, original $H$ | 0.99872497 | 8,202.55 | 8,206.78 |
| Even polynomial with the sharper $L=6$ product | **0.99902857** | **8,200.04** | **8,204.18** |

The last two rows change the proposal. Their first upper polynomial has the same degree as the original at $J=1$ and smaller degree at every higher order. These comparisons do not establish a CPU speedup. Coefficient arithmetic is a much more serious obstacle than scalar rejection, particularly beyond first order.

## 1. Target and global domination

I use the [manuscript's notation](../envelope/README.md#1-statement). The observations are conditionally independent Bernoulli with logits $\theta_i+\theta_{g+j}$ on a complete square array, and all $2g$ effects have independent standard normal priors. For $X_{ij}=e_i+e_{g+j}$, the matrix $X^\top X$ has diagonal blocks $gI$ and off-diagonal blocks of ones. Its eigenvalues on contrasts, common shift and opposite shift are $g,2g,0$. Thus $D=(I+X^\top X/4)^{-1/2}$, $R=XD/2$ satisfy $R^\top R+D^2=I$, and
$$
 (Rx)_{ij}=\frac{x_i+x_{g+j}-(1-\rho)(\bar x_A+\bar x_B)}{\sqrt{g+4}},
 \qquad \rho^2=\frac{g+4}{2g+4}.
$$
The opposite shift disappears from every cell. Each log likelihood term is $(y-1/2)X_{ij}^\top\theta-\log 2-\log\cosh(X_{ij}^\top\theta/2)$. With $\theta=Dx$, completing the square gives $Q=N(\eta,I)$, $\eta=DX^\top(y-1/2)$ and
$$
 dP=e^F dQ/Z,\qquad F=\sum_{ij} f((Rx)_{ij}),\qquad f(v)=v^2/2-\log\cosh v.
$$
The Jacobian and constant terms give $2^{-g^2}\det(D)e^{\|\eta\|^2/2}Z$ for a labeled array. Since $f''=\tanh^2$, $Z\ge1$. Independence of the row sums within their own family and of the column sums within theirs suffices for the stated data examples. For logits uniformly $O(g^{-1/2})$, each standardized signed sum has bounded mean and a centered log moment generating function at most $t^2/2$ by bounding the tilted sign variance by one. Chebyshev on each family and a union bound give the required fixed moments and maximum. The formula for $D$ preserves those bounds because the two totals agree.

**Fourth powers.** For independent $A,B$ of means $a,b$, put $l=(a+b)/\sqrt2$, $u=(a-b)/\sqrt2$. Write $p,q$ for the variances and $t_A,w_A$ for the third and fourth central moments of $A$, and likewise for $B$. Subtract the fourth moment of $A-a+B-b+l$ from $4E(A^4+B^4)$. The terms involving $A$ beyond the constant part and $-6pq$ are
$$
 3w_A+(16a-4l)t_A+(24a^2-6l^2)p
 \ \ge\ 3p^2+\left(\tfrac83a^2+\tfrac{32}3al-\tfrac{22}3l^2\right)p .
$$
This follows by projecting $(A-a)^2$ onto $1,A-a$ and completing the square, with zero variance immediate. Add the analogous bound for $B$. The constant part is $l^4+12l^2u^2+2u^4$. The cross term $(8+16\sqrt2)lu(p-q)/3$ is absorbed by $3(p-q)^2+12l^2u^2$, leaving nonnegative coefficients. For independent uniform row and column labels the increase in fourth norm from replacing $1/\sqrt2$ by $\rho$ is at most $2^{3/4}(\rho-1/\sqrt2)(EA^4+EB^4)^{1/4}$. Since $\rho-1/\sqrt2\le1/(\sqrt2(g+2))$, the manuscript's bound $4(1+1/g)^4\sum x_i^4/g$ on $\sum (Rx)_{ij}^4$ follows. Two independent fair signs attain equality in the limiting numerator inequality.

**Clipping and tails.** For $b_i$ clipped at $\pm L$, put $\zeta=9L^2/g<1$. Then $\|Rb\|_\infty\le\sqrt\zeta$. The conjugate $C$ of $\log\cosh$ has $C''(v)=(1-v^2)^{-1}$ and $C(0)=C'(0)=0$. Integrating the series twice gives
$$
 C(v)-v^2/2=\sum_{k\ge2}\frac{v^{2k}}{2k(2k-1)}
 \le \frac{v^4}{12}\left(1+\frac{2\zeta}{5(1-\zeta)}\right)
 \le \frac{v^4}{12(1-\zeta)} .
$$
The first bound is also in the [earlier exact review, §2](../exact-review/README.md#2-finite-certificate-and-a-tighter-choice). The tangent inequality at $Db$ and the conjugate inequality at $Rb$ yield
$$
 F\le\|x-b\|^2/2+\sum_{ij}[C((Rb)_{ij})-(Rb)_{ij}^2/2]
 \le E:=\|x-b\|^2/2+\lambda\sum_i b_i^4/g .
$$
Use $(1+1/g)^4/3$ times either parenthetical factor, $1+2\zeta/[5(1-\zeta)]$ or $1/(1-\zeta)$, for $\lambda$. Set $w=\lambda L^4/g$. A general version of (3) is
$$
 h(x)=1+c x^4+1_{\{|x|>L\}}\exp(w+(|x|-L)^2/2),\qquad
 c=(e^w-1)/L^4,\qquad H=\prod h .
$$
The chord on $[0,L^4]$ and the extra tail term give $H\ge e^E$. The tail density at sign $\epsilon$ has initial height $e^w\phi(\epsilon L-\eta_i)$ and rate $L-\epsilon\eta_i$, so $L>\|\eta\|_\infty$ is essential. The manuscript uses $L=g^{1/4}$, $w=\lambda$ and the larger factor. The last row of the table uses the smaller factor and $L=6$ **only for this finite example**.

## 2. A shorter concentration proof and weaker hypotheses

The global alternating brackets $V\le F\le U$ are correct. In [DLMF 4.36.2](https://dlmf.nist.gov/4.36.E2) the product factors are $1+c_jv^2$ with $\sum c_j<\infty$. Integrate the finite geometric identity for $1/(1+w)$ on $[0,c_jv^2]$. Every retained power is summable in $j$, the quadratic cancels, and the next term has known sign on the whole line. No convergence of a Taylor series at the observed $v$ is necessary. Write $4\ell$ for the upper degree, $U-V=d_\ell\sum(Rx)_{ij}^{4\ell+2}$, $\nu=E_QU$, $s=U-\nu$, $t=V-\nu$.

Here is an independent proof of (4). For every fixed $p\ge2$, put
$$
 b_{ij}=(1+|\eta_i|+|\eta_{g+j}|)/\sqrt g .
$$
Under a bounded average fourth moment, (2) of the manuscript implies $\|(Rx)_{ij}\|_{p,Q}\le C_p b_{ij}$. For an integer $r\ge4$ with $g^{-1}\sum|\eta_i|^r=O(1)$ we have
$\sum b_{ij}^r=O(g^{2-r/2})$ and $\max b_{ij}=O(g^{-1/2+1/r})$. Hence $\nu=O(1)$ and
$$
 \|U-V\|_{p,Q}\le C\sum b_{ij}^{4\ell+2},\qquad
 \|s\|_{p,Q}\le C\Big(\sum b_{ij}^6\Big)^{1/2}.
 \tag{A}
$$
For the second assertion, symmetrize with independent standard normals $G,G'$ and join the two inputs by $\eta+G\cos a+G'\sin a$, $0\le a\le\pi/2$. The velocity is standard normal independent of the current input. Integrating the derivative and applying Minkowski bounds $\|s\|_p$ by $(\pi/2)\|G_1\|_p\|\|\nabla U\|\|_p$. Contract $R^\top$ in the gradient and use Minkowski in $L^{p/2}$. The derivative begins at degree three and $\max b_{ij}$ is bounded. This proves (A).

For transfer to $Q_H=H Q/Z_H$, take $L\asymp g^{1/4}$ with $L-\|\eta\|_\infty\gtrsim g^{1/4}$. Then $c=O(1/g)$ and the summed log normalizers are bounded by $c\sum E_Q x_i^4+O(g e^{-c_0\sqrt g})=O(1)$. On the central box,
$$
 E_Q[H^2 1_{\rm box}]\le\prod_i(1+(2c+c^2L^4)E_Q x_i^4)=O(1).
$$
Cauchy–Schwarz transfers (A) at order $2p$ to order $p$ there. Outside the box the Gaussian polynomial tails and the two exponential masses give $Q_H({\rm box}^c)=O(g e^{-c_1\sqrt g})$. Every fixed polynomial used here has at most polynomially growing $2p$ moment under $Q_H$ by integrating its one-dimensional factors. A second Cauchy–Schwarz makes this part negligible. A global $E_QH^2$ bound would be false.

These estimates give three versions of the result. Write $K$ for the Taylor order parameter in the exponential envelope, equal to $J$ in the manuscript.

* With the original $\ell=\lceil(J+1)/2\rceil$ and $K=J$, the **single** averaged moment of order $4\ell+2$ suffices. It forces $\|\eta\|_\infty=O(g^{1/6})$ or better. The two rates in (A) are $O(g^{1-2\ell})$ and $O(g^{-1/2})$.
* A bounded averaged **sixth moment** suffices for all $J$ with $K=J$ and $\ell=\lceil(3J+1)/4\rceil$. Use $\sum b_{ij}^{4\ell+2}\le (\max b_{ij})^{4\ell-4}\sum b_{ij}^6=O(g^{-(4\ell-1)/3})$.
* A bounded averaged **fourth moment alone** suffices for all $J$ with $L=g^{1/4}+\|\eta\|_\infty$, the generalized chord above, $K=2J$ and $\ell=J+1$. Now $\sum b_{ij}^4=O(1)$ and $\max b_{ij}=O(g^{-1/4})$, so $\|s\|_p=O(g^{-1/4})$ and $\|U-V\|_p=O(g^{1/2-\ell})$. This pays for the slower fluctuation rate by increasing degree. The constants can be very large.

In each case $9L^2/g<1$ eventually and $\|s\|_{2K}^{2K}=O(g^{-J})$ under both laws. The weakened hypotheses here concern the complexity theorem. The sharper scalar asymptotics below use the original assumptions.

## 3. Checking the two squares and reducing degree

Write $T_j(z)=\sum_{d=0}^j z^d/d!$. The manuscript's odd lower polynomial is global by the signed remainder. For $s<0$, the first factor of
$$
 e^s-T_{2K-1}(s/2)^2=
 (e^{s/2}-T_{2K-1}(s/2))(e^{s/2}+T_{2K-1}(s/2))
$$
lies in $[0,|s/2|^{2K}/(2K)!]$, and the second is at most two, possibly negative. For $s\ge0$ the square covers one. If $b=F-\nu>0$, monotonicity on $[0,\infty)$ allows replacing $s$ by $b$ in the square, then the shortfall is at most $2^{1-2K}e^b b^{2K}/(2K)!$. Since $H\ge e^F\ge e^b$, (5) follows. Its two Taylor polynomials agree through degree $2K-1$ after squaring and rescaling. Equation (A), Hölder for the change from $s$ to $t$, and $Z_H=O(1)$ give the asserted integral gap. An uncorrected polynomial times $Q$ cannot be a global majorant because $F$ grows quadratically along a nonzero contrast ray.

**Alternative upper bound.** For every $K\ge1$ we can use
$$
 \boxed{e^F\le M_{\rm even}:=
 e^\nu T_{2K}(s)+\frac{H s^{2K}}{e\,(2K)(2K)!}.}
 \tag{B}
$$
For $s\le0$, even truncation dominates $e^s$ and is strictly positive. For $s>0$ and $F\le\nu$, it covers one. Otherwise $0<b=F-\nu\le s$. The integral remainder gives
$$
 \frac{e^b-T_{2K}(b)}{e^b b^{2K}}
 =\frac{1}{(2K)!}\int_0^1 b e^{-ub}u^{2K}\,du
 \le\frac{1}{e(2K)(2K)!},
$$
using $ub e^{-ub}\le1/e$. Monotonicity and $H\ge e^F$ prove (B). Both polynomials are globally nonnegative, so the same conditional generator applies. The gap to the same lower integral is $O(g^{-J})$ by §2. The main degree in $s$ falls from $4K-2$ to $2K$. This is an upper bound on degree and a finite improvement in the examples above. I do not claim universal pointwise or integrated superiority. At $K=1$, $T_2(s)=((1+s)^2+1)/2$.

## 4. Generating the proposal and charging every retry

### 4.1 Conditional densities

Let $P_0$ denote any nonnegative component polynomial in the two families' power sums, let $B=\prod B_i$ be its normalized base law, and let $m=E_BP_0>0$. The cell powers are polynomials in the sums by a multinomial expansion. Their number of variables and weighted degree are fixed given the requested order. Integrating a suffix one coordinate at a time therefore takes $O_J(g)$ operations using moments alone. Given a prefix, let $p_i(x_i)=E_B[P_0\mid x_1,\ldots,x_i]$ and $d_i=\int p_i\,dB_i$. The prefix density against $B_{<i}$ is $d_i/m$. This both excludes zero denominators almost surely and shows that drawing from $p_i B_i/d_i$ at each step gives exactly $P_0 B/m$. Use component masses including $Z_H$ and the scalar prefactors. Evaluation of the final test requires the **entire** mixture.

The checked scalar algorithm chooses the Gaussian or a signed tail **once by its exact tilted mass**, then repeats the absolute-coefficient rejection inside that branch until it succeeds. Choosing a fresh branch with the same probabilities after every scalar failure would generally bias the result. In a branch with reference $\mu$, let $p(u)=\sum p_j u^j$ and $D_\mu(p)=\sum |p_j|\int |u|^j\,d\mu$. The power mixture is exactly the absolute-coefficient envelope by the chi density with random sign or the integer-shape gamma density. The trial mean is $D_\mu(p)/\int p\,d\mu$. Its finiteness uniformly over prefixes follows from the manuscript's equivalence of norms.

**Explicit uniform constants.** Every branch here is a polynomial nonnegative on the whole real line, including its polynomial continuation off a tail. This follows by integration of a nonnegative function, affine substitution, and multiplication by $1+c x^4$ where applicable. Every such polynomial of degree $\le2d$ is a sum of squares of degree $\le d$ by pairing complex roots and halving the multiplicities of real roots. For orthonormal polynomials $\psi_j$ of $\mu$, let $\psi_j^\#$ use absolute coefficients. Expanding one square in this basis and applying pointwise Cauchy–Schwarz to its absolute coefficients gives
$$
 D_\mu(p)\le \left[\sum_{j=0}^d E_\mu\{\psi_j^\#(|u|)^2\}\right]\int p\,d\mu .
$$
No root finding is required by the generator. For the standard normal use probabilists' Hermite polynomials divided by $\sqrt{j!}$. For the exponential use ordinary Laguerre polynomials. Orthogonality follows by repeated integration by parts in their Rodrigues formulas. The summands for a given $j$ are integers. In the Gaussian case they are $j![t^ju^j]\exp(t^2+tu+u^2)$, from multiplying the two absolute-coefficient Hermite generating functions and integrating the Gaussian. In the exponential case they are $\sum_{r,s=0}^j\binom jr\binom js\binom{r+s}r$ by the explicit Laguerre coefficients and the factorial moments. At $J=1$, the checker obtains **31, 223 and 2,205** for the main normal, tilted normal and exponential branches (degrees $8,12,8$). These are worst-case upper bounds. The next calculation is much tighter on average.

### 4.2 Cancellation of the prefix denominators

For a branch indexed by $r$ write $b_r$ for its base mass in $B_i$, $\mu_r$ for its standardized reference, and $p_{ir}$ for the conditional polynomial including any polynomial part of the base tilt. Use $b_r$ to absorb normalization and the tail Jacobian. Thus $d_i=\sum_r b_r\int p_{ir}\,d\mu_r$. Averaging over the prefix and the exact branch choice cancels both denominators. In particular,
$$
 m\,E[\text{trials at }i]=E_{B_{<i}}\sum_r b_r D_{\mu_r}(p_{ir}).
 \tag{C}
$$
Replace $|p_j|$ by $(j+1)|p_j|$ to count standard normals or exponentials, since a power $j$ uses $j+1$ such draws. This identity charges failures even on very unlikely prefixes.

At balanced margins and $J=1$ write one squared polynomial as $P_0=(r+c_0s)^2$ and expand $r+c_0s=\sum_{a=0}^4 C_a(x_{-i})x_i^a$. Put $B_a^*=(E_{B_{-i}}C_a^2)^{1/2}$ and $m_k^*=E_{B_i}|x_i|^k$. For both bases,
$$
 m\,E[\text{trials at }i]\le
 \sum_{a,b=0}^4 B_a^*B_b^*m_{a+b}^* .
 \tag{D}
$$
Indeed, remove the conditional expectation from inside the absolute value by Jensen and use Cauchy–Schwarz on $C_aC_b$. On a tail, replacing $x_i$ by $\pm(L+u/L)$ sends the absolute monomial bound to $(L+u/L)^{a+b}$. On the Gaussian branch the additional $1+c x_i^4$ has nonnegative coefficients. These facts give exactly the absolute moment in (D). For primitive counts replace $m_k^*$ by
$$
 (k+1)m_k^*+4c\,E|G|^{k+4}/z ,
$$
where $z=E_Q h(x_i)$ and $G$ is standard normal. Set $c=0,z=1$ on the main component. The extra four occurs only in the quartic Gaussian part. The exponential branch after substitution has degree at most $k$.

The original components use $(r,c_0)=(1,1/2),(0,1/2)$ and relative multipliers $1,Z_H$. For the even main component use half the sum of $(1+s)^2$ and 1 and subadditivity of $D_\mu$. The $s^2/4$ correction then has multiplier $Z_H e^{-1-\nu}$. Sum the mass-weighted bounds, multiply by $2g$ by symmetry, and divide by $Z_+/e^\nu$ per attempt or a lower bound for $Z/e^\nu$ per return. This gives the opening table. The calculation conditions on a fixed data array.

In the original example the correction label has probability below $0.004600$. Conditional on the main label the whole vector needs fewer than $8192.038$ expected scalar trials, and conditional on the correction fewer than $8276.469$. The aggregate bounds per attempt are $8192.426$ trials and $8197.696$ normal or exponential draws. For a direct implementation one can charge one outer label uniform and one decision uniform, at most one base-branch uniform per coordinate, and at most three uniforms per scalar trial for the power, sign and test. For instance the original table thus implies fewer than $(2+8192)/0.99501637+3(8233.46)<32940$ uniforms per return when normals and exponentials are primitive. A sign can also come from the sign of the first normal used for a chi draw.

### 4.3 Asymptotic cost of the scalar generator

Under the original moment hypotheses the expected counts of scalar trials and of normal or exponential draws are both $2g+O_J(1)$ **per return**. At balanced margins, per outer attempt the sharper counts are
$$
 2g+O_J(g^{-1/2})\quad\text{trials},\qquad
 2g+4+O_J(g^{-1/2})\quad\text{normal or exponential draws}.
 \tag{E}
$$
For $J\ge2$ these sharper statements hold per return too. They apply to both upper polynomials with the original $H$.

To prove this, use (C). For a nonnegative polynomial the constant coefficient incurs zero excess trials after subtracting the signed mass. Every other coefficient contributes at most twice its absolute weighted size, and the extra primitive count is at most the degree times the nonconstant absolute sum. For the main polynomial, write $x_i=\eta_i+G_i$. Expanding any fixed empirical-moment monomial shows that terms containing a positive power of $G_i$ carry at least one $1/g$. The remaining empirical moments have bounded fixed norms by Jensen and the original hypotheses. Taking absolute expectations of these coefficients gives at most $C_J(1+|\eta_i|^{d_J})/g$ for a fixed degree $d_J$. Summing gives $O_J(1)$. The rare component contributes at most $O_J(g^{1-J})$ excess by its mixture probability and the uniform trial bound. Independent restarts preserve the $O_J(1)$ excess.

For the refinement at balance, expand $s=\sum c_k(x_{-i})x_i^k$ under either base. All positive-power coefficients have fixed $L^p$ norms $O_J(1/g)$ by the same expansion. For odd $k$ a remaining empirical power sum has odd index, because each cell power is even in total degree. Its normalized $L^p$ norm is $O_p(g^{-1/2})$ by symmetry, independence and expansion of an even moment. This improves the odd coefficient bound to $O_J(g^{-3/2})$. The constant term has norm $O_J(g^{-1/2})$ by (A) and subtraction of the positive powers. The terms of cell degree at least six have an additional prefactor $O_J(1/g)$.

Consequently, in the main polynomial $1+s+O_{\rm poly}(s^2)$, where the remainder is a fixed polynomial divisible by $s^2$, nonconstant coefficients from the remainder cost $O_J(g^{-3/2})$ each in $L^1$. The quartic part $U_4=\sum(Rx)^4/12$ has nonnegative quadratic and fourth-degree coefficients in $x_i$. These incur zero excess trials even after averaging the suffix. Their extra primitive count, summed over $i$, is
$\sum_i E_Q[x_i\partial_i U_4]=4E_Q U_4=4+O(g^{-1})$
by homogeneity and the vanishing of signed odd moments. For the correction $s^{2J}$, nonconstant coefficients are $O_J(g^{-J-1/2})$ in $L^1$. Their aggregate excess is $O_J(g^{1/2-J})$ by the same absolute-moment argument as (D). The constant term of this correction has no rejection cost after the base tilt and its extra Gaussian primitive cost is $O_J(g^{-J}/g)$ per coordinate. Dividing by $Z_+/e^\nu=1+O_J(1/g)$ proves (E). In particular even the probability of any scalar retry tends to zero at balance. The outer restart penalty at $J=1$ can still add a bounded number of draws to the mean.

### 4.4 Arithmetic and memory

Assign weight $j$ to the $j$th empirical power sum in each family. For upper degree $D=4\ell$ and weight cap $W$, a full basis has size
$$
 [z^{\le W}]\prod_{j=1}^D(1-z^j)^{-2}.
$$
Here the bracket sums coefficients through $W$. Replacing exponent $-2$ by $-3$ counts the terms in one coordinate translation before combining like terms, since a row multiplicity $m$ gives $m+1$ choices. For the original main square $W=(4J-2)D$, for (B) $W=2JD$. For tilted Gaussian moments allow up to four additional powers. Lower integrals can be processed separately without retaining suffixes.

| Upper component basis | Coefficient slots per suffix | Expansion terms per coordinate |
|---|---:|---:|
| $J=1$, full | 374 | 1,495 |
| $J=1$, submonomials of the quartic square and lower terms | 336 | 1,355 |
| Same, balanced suffixes of even total weight | 204 | 862 |
| $J=2$, original main, full | 107,837,409 | 10,026,857,001 |
| $J=2$, even main, full | 2,632,243 | 83,963,794 |

These are sizes of concrete representations, with no claim of minimality. At balance the integrated suffix contains only even total weights by simultaneous sign symmetry. The conditional coordinate polynomial can still contain odd powers. A stored pair of 204-slot suffix tables at $g=4096$ takes $2(8193)(204)$ real slots, about 25.5 MiB if each were eight bytes. The sampling pass can visit up to $8192(862)$ expansion terms for the chosen component before evaluating scalar mixtures and comparisons. A product sampler avoids these tables.

There is an exact memory trade. Each suffix update $A\mapsto E[A(y+v_i)]$ is unit triangular in total polynomial degree, so keeping only the initial integrated polynomial and undoing one update per coordinate by substitution in descending degree recovers every next suffix in fixed-order work. This uses $O_J(1)$ working coefficient storage alongside the margins and output. Repeated subtraction may be poorly conditioned, and a floating-point implementation needs its own error analysis.

## 5. Exact outer decision and independent finite certificate

### 5.1 The decision and two separate rates

With a fresh uniform $u$ the accepted submeasure is $e^FQ/Z_+$. Independent restarts yield iid returns, with mean cost per return equal to mean cost per attempt divided by $Z/Z_+$, including when a costly comparison predicts failure. Coupling to the first proposal gives TV at most $1-Z/Z_+$. For a lower polynomial $A\le e^F$, the probability of failing the early acceptance test is
$$
 1-E_Q[(A)_+]/Z_+\le 1-E_Q[A]/Z_+ .
$$
The positive part is inside the expectation. Full evaluation costs $O(g^2)$ even using only the margins. Thus the original proof of $O_J(g+g^{2-J})$ expected work after a raw $O(g^2)$ read is valid. In a finite implementation reject by the observed likelihood under the prior if the integrability preconditions fail, or explicitly restrict the algorithm to those inputs. The prior fallback can have extreme expected cost.

**A cheap additional test.** Compare $\log u+\log M$ with the lower and upper cell brackets of degrees $4k+2$ and $4k$. Below the lower bracket accept, above the upper reject, and evaluate all cells only for unresolved comparisons. Use the same uniform throughout. Since $\log u$ has density at most one, the full-evaluation probability is bounded by
$$
 E_{M Q/Z_+} W_k,\qquad W_k=d_k\sum_{ij}(Rx)_{ij}^{4k+2}.
 \tag{F}
$$
Under the original hypotheses, fixed moments of $W_k$ under both bases are $O_k(g^{1-2k})$ in norm by the argument for (A). The polynomial weights have bounded second moments under their respective bases. Hence the full-evaluation probability can have **any fixed inverse-power rate even with the first-order proposal**. This changes neither its outer rejection probability nor its coefficient table. The calculation of $W_k$ and the two brackets requires only power sums. The same final comparison is available to the [earlier product sampler](../moment-design/README.md#33-linear-expected-work-after-the-margins), so this resource alone gives no advantage over a well-implemented rival.

### 5.2 Arithmetic independent of the cell-pair calculation

I checked the manuscript's multiplicity counts. In each doublet the row and column selections are two sets of size two with intersection $h$, leaving $2g-4+h$ positions in neither. Ordered pairs sharing one index have multiplicity $2g^2(g-1)$. The factorial and variance factors in §7 are correct.

The [checker](check.py) takes a different route throughout. For raw family sums $S_j,T_j$ with $S_0=T_0=g$, let $\delta=(1-\rho)/g$. It builds
$$
 C_h=\sum_{ij}(Rx)_{ij}^h=
 \frac{1}{(g+4)^{h/2}}\sum_{a+b+c=h}\binom{h}{a,b,c}
 S_aT_b[-\delta(S_1+T_1)]^c .
$$
For one family of size $N$ and a list $I$ of labeled powers put $D_N(I)=E\prod_{j\in I}S_j$. Fix the index used by one distinguished sum of power $k$. Precisely the subset $A$ of the other sums can reuse that index, giving
$$
 D_N(k,I)=N\sum_{A\subseteq I}\mu_{k+\sum_{j\in A}j}\,D_{N-1}(I\setminus A),\qquad D_N(\varnothing)=1.
$$
The algorithm groups equal labels by binomial coefficients. It multiplies the two family expectations and integrates polynomials in $C_4,C_6,C_{10}$ through weighted degree 18. For (D) extract one row using $S_j=S'_j+x_i^j$, then integrate over sizes $g-1,g$. The code also reconstructs each component mass from its signed coefficient products as a check on the split.

For each choice of $L$, put $\tau=2e^w\phi(L)/L$ and $z=1+3c+\tau$. Under the tilted product absolute moments are
$$
 \frac{E|G|^r+cE|G|^{r+4}+
 \tau\sum_{j=0}^r\binom rj L^{r-j}j!/L^j}{z}.
$$
Both laws are symmetric. The checker uses outward integer arithmetic in units of $10^{-124}$, integer square roots, $\pi/4=\arctan(1/2)+\arctan(1/3)$ and positive exponential series at $x/64\le1/2$ with a geometric remainder. It never uses floating point, stochastic draws, the author's code or the author's intermediate moments as inputs to the computation. Reported digits from the manuscript are tested after the independent calculation.

For $g=4096$, $\nu\in(0.997806201593,0.997806201594)$, $E_Qs^2\in(0.001053523612,0.001053523613)$ and $E_{Q_H}s^2\in(0.001073683598,0.001073683599)$. The two-square upper integral divided by $e^\nu$ is $1+(E_Qs^2+Z_HE_{Q_H}s^2)/4$. The original lower integral divided by $e^\nu$ is $1-E_Q C_6/45$. Their ratio lies in **$(0.994492910877,0.994492910878)$**. Thus the stated floor holds. The original upper bound on the mean number of full checks per return is below $0.005538$. The acceptance ratio relative to the original product is $E_Qe^E/Z_+$. Jensen and $E[G^4 1_{\{|G|>L\}}]\le10395/L^8$ give the author's factor bound, which exceeds **3.76740247**.

Three stronger certificates follow from the same recurrence.

1. With $t=s-C_6/45$, use $T_3(t)\le e^{F-\nu}$. Its integral exceeds $0.9998771162$. It improves the lower bound without changing either proposal or any decision. It needs one higher-degree integral for certification, with no additional proposal suffix arrays. It can be omitted from runtime setup.
2. Formula (B) has normalized upper integral $1+E_Qs^2/2+Z_H E_{Q_H}s^2/(4e^{1+\nu})$. This and the preceding integral give the two improved rows. With $L=6$ and the sharper conjugate factor the acceptance ratio against the [stronger $L=6$ product](../exact-review/README.md#2-finite-certificate-and-a-tighter-choice) exceeds **2.9090**, by the same Jensen argument at six.
3. For $k=2$, $W_2=31C_{10}/14175$ by expanding $\tanh$. The checker integrates $M W_2$ directly. The original sampler equipped with (F) requires fewer than $9.658\times10^{-10}$ expected dense evaluations per return using even the original acceptance floor. The sharper $L=6$ even variant requires fewer than $9.612\times10^{-10}$ using the stronger floor. Both bounds account for all outer failures. These are counts of the optional dense fallback. The power sums and polynomial tests still run.

**Adverse control.** If the first row is all successes, the common-mean correction in $\eta_1$ leaves $\eta_1\ge g/\sqrt{2g+4}>g^{1/4}$ at $4096$. One exponential rate is negative. Even a low-probability input can invalidate the unqualified algorithm. For independent fair observations and the specific prior fallback, the contribution to unconditional expected attempts from those arrays is at least $2^{g^2-2g}$. Indeed each array $y$ costs $1/m(y)$ under prior rejection, where $m$ is the prior predictive mass, and Cauchy–Schwarz over the $2^{g^2-g}$ such arrays proves the bound. This is the [earlier review's obstruction](../exact-review/README.md#14-a-counterexample-to-an-unconditional-reading). It concerns that fallback. The conditional theorem survives.

## 6. Priority, limitations and publication

* **Closest published direct rival.** [Nygren and Nygren, JASA 2006](https://doi.org/10.1198/016214506000000357) already construct rejection envelopes for Bayesian generalized linear models including logit. [Nygren's implementation account](https://cran.r-project.org/web/packages/glmbayes/vignettes/Chapter-A05.html) describes standardization and one- or three-point grids per dimension. Such grids can have exponentially many combinations. This is a material comparator for the manuscript's §8. An exponential upper bound for a particular construction does not prove a lower bound against all competing envelopes.
* **Closest structural rival.** [Dolgov et al.](https://link.springer.com/article/10.1007/s11222-019-09910-z) use sequential conditional sampling from tensor trains, and [Cui and Dolgov](https://link.springer.com/article/10.1007/s10208-021-09537-5) use squared tensor trains and inverse Rosenblatt transports. The manuscript's exact contraction is a polynomial case of this technology. Here the global inequality supplies the missing rejection constant for iid correction. [Chan's 2026 preprint](https://arxiv.org/abs/2608.21619) gives exact independent rejection draws for non-Gaussian scalar state-space models with accumulated error $O(T/G^2)$ at $G$ nodes per date. Maintaining acceptance as dimension grows is an established goal.
* **Closest high-order approximation.** [Alexander and Anya Katsevich](https://arxiv.org/pdf/2602.23151#page=1) give growing-dimensional log-integral expansions and polynomial Gaussian pushforwards with TV order $d^{L+1}/\lambda^L$ under regularity conditions. The preprint is a direct rival to the approximation and evidence claims. Their conclusion alone supplies neither a pointwise rejection majorant nor this arithmetic count. The scaling of derivatives in the crossed model also needs checking before importing their rate.
* **Closest model and cost comparisons.** [Ghosh, Hastie and Owen](https://arxiv.org/abs/2105.13747) use backfitting and penalized quasi-likelihood for crossed logistic effects. [Papaspiliopoulos, Stumpf-Fétizon and Zanella](https://arxiv.org/abs/2103.10875) give scalable crossed hierarchical Gibbs algorithms. [Ceriani, Pandolfi and Zanella](https://arxiv.org/abs/2410.08939) obtain linear-cost unbiased posterior estimates by coupling. [Polson, Scott and Windle](https://arxiv.org/abs/1205.0310) provide Gaussian conditional simulation via Pólya–Gamma augmentation. Standard cellwise augmentation here uses $g^2$ latent variables per sweep. [Cornish et al.](https://proceedings.mlr.press/v97/cornish19a.html) use control variates and factorized decisions to reduce likelihood work for an exact-invariant Markov chain. None of these different output guarantees establishes comparable time per independent vector in this design.

I found no direct match for the joint theorem in these primary sources. A scoped search cannot prove priority. Within the project the [original sampler](../moment-design/README.md) already gives iid linear expected work, and the [nonzero-anchor extension](../exact-review/README.md#3-extension-to-nonzero-anchors-and-incomplete-rectangles) tackles a broader model class. The distinctive result here is the **arbitrary fixed-order bound on excess proposal mass with a computable two-sided evidence interval**. A fixed proposal budget consequence is $\mathrm{TV}\le m(1-Z/Z_+)$ for $m$ independent proposals without the outer decision, by product coupling. Scalar work remains random.

**Publication judgment.** For the complete weak-signal model alone I would target a specialist computational statistics venue such as *Statistics and Computing*. The assumptions exclude typical persistent random effects drawn from the stated prior, and the raw data pass dominates when few vectors are needed. Large higher-order tables and cancellation in signed coefficient arrays make leading-journal practical claims premature. The single most useful next result is a numerically certified first- or second-order implementation with an end-to-end work bound against the sharper product sampler using the same final squeeze. Include setup, increasing precision for uncertain comparisons, and the cost of generating branch probabilities. A counterexample to (B) or an independent violation of (C) under exact conditional branch selection would directly disprove the proposed improvements.

**Formalization scope.** I inspected the statements in the [linked Lean source](../../proof-assistant/Envelope.lean). They cover a finite fourth-moment inequality, the first-order scalar bounds and finite-weight consequences. In particular the numerical corollary assumes its decimal bounds as hypotheses. It does not derive the Gaussian and tilted moments, the general-order theorem or the runtime estimates. I did not run a Lean build.

## 7. Reproduction

From this directory run **python3 -B -W error check.py** and compare stdout to [checks.txt](checks.txt). The checker uses only the Python standard library. It checks finite inequalities, resource bounds, polynomial counts, an adverse input and the agreement of independent identities for the Gaussian and conditional moments. It does not formally verify the limiting proof, time a sampler or certify finite-precision simulation.
