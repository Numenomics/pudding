# Generating a sum correction and paying for every attempt

[Proposal and theorem](README.md) · [Block lower bound](blocks.md) · [Integer checks](check.py) · [Full interval output](checks.txt)

## 1. Conditional computation

Normalize $G\,dQ$ or $H\,dQ$ from the main note to a product $\mathcal B=\bigotimes_i \mathcal B_i$. For a label with $S=\sum q_i(X_i)$ and $p=2,4$, the desired conditional-on-label law is $S^p\mathcal B/E_{\mathcal B}S^p$. Compute moments of the suffix $T_{>i}=\sum_{l>i}q_l(X_l)$ up to $p$. Adding a term from the left sends its moment list $(m_k)$ to
$$
 m'_k=\sum_{l=0}^k\binom{k}{l}m_{k-l}\,E_{\mathcal B_i}q_i^l .
$$
This operation is unit triangular, so the inverse also needs at most the $p+1$ entries. Either save suffix lists or start with the full list and remove the current coordinate. Given the prefix sum $b$, use
$$
 P_i(x)=E_{\mathcal B}[(b+q_i(x)+T_{>i})^p].
$$
Draw from $P_i\,\mathcal B_i$ normalized by its scalar integral. The normalizer is exactly the conditional expectation of $S^p$ given the preceding prefix. The successive factors telescope, proving the law. Zero denominators occur only at null prefixes. A single-coordinate label $A_i^3$ or $A_i^6$ needs just the same one-variable tilts.

For all margins in the theorem the scalar measures are polynomial times a shifted Gaussian and, for $H$, two polynomial times exponential terms on half-lines. Every polynomial so used is nonnegative on the support. All degrees are bounded by 32 inclusive of the underlying tilt. Select the Gaussian or tail branch with its integrated tilted mass. After an affine transformation to a standard normal or rate-one exponential, the absolute-monomial envelope of the polynomial yields a positive finite mixture of powers. A degree $k$ power of the absolute normal uses the Euclidean length of $k+1$ standard normals and an independent fair sign. A degree $k$ power of the exponential uses a sum of $k+1$ independent exponentials. Accept with the ratio of the actual polynomial to its absolute-coefficient envelope on that branch. If rejected, repeat **on the same branch**. This gives a uniformly bounded mean number of trials by equivalence of the integral $L^1$ norm to the weighted coefficient norm on the fixed finite-dimensional polynomial space. The standardization makes the bound independent of the mean and tail rate. This general argument is only used for the complexity theorem.

## 2. Finite examples without the norm-equivalence constant

Both sides have the same symmetric set of shifts. Here $G_i=1+A_i+A_i^2/2$ with $A_i=r(x_i^4+6p_0 x_i^2)/(12g)$, where $p_0=1+g^{-1}\sum_{i\in A}\eta_i^2$. The full $G$ also has the constant factor $e^{-r p_0^2/2}$. The symbol $p$ below is the even exponent of a correction. Choose $L=7$ and $g=4096$. The ordinary labels and the single-coordinate tilts have nonnegative coefficients in even powers of the physical variable $x$. This gives a generator without scalar rejection.

* For a Gaussian times such a polynomial $P$, write $x=\eta_i+z$. The folded polynomial $\{P(\eta_i+z)+P(\eta_i-z)\}/2$ has nonnegative coefficients in $z^2$. Select a power by its integrated mass, generate its chi radius, then choose the sign in proportion to $P(\eta_i+z)$ and $P(\eta_i-z)$. This recovers the original tilted distribution with a single scalar trial.
* On an exponential tail write $x=\pm(L+v/(L\mp\eta_i))$. The polynomial has nonnegative coefficients in $v$, and we again have exact power sampling. For both branches include the polynomial of the base law in $P$. The number of normal or exponential primitives is at most one more than the combined degree.

The four remaining squared sums use $q(x)=2x+x^3/2$, $\pm(2x-x^3/2)$ or $x^2-p_0$. Let $q^\#=2|x|+|x|^3/2$ for the odd sums or $x^2+p_0$ for the even ones. For each even $p$, $(q^\#)^p$ is an even polynomial with nonnegative coefficients. For $\gamma=1/\sqrt g$ use the envelope, on each active coordinate,
$$
 P_i(x)\le (1+\gamma)^{p-1} E[(b+T_{>i})^p]
                    +(1+1/\gamma)^{p-1}q_i^\#(x)^p.                      \tag{C1}
$$
This is convexity with weights $1/(1+\gamma)$ and $\gamma/(1+\gamma)$. Generate from the **entire right hand side** by its nonnegative components times the base. Accept with $P_i$ over that right side, redrawing the entire scalar proposal on each failure. This differs from selecting an exact branch before using the general rejection routine of Section 1. The accepted scalar law is unchanged.

## 3. Averaging over the prefix

Put $M=E_{\mathcal B} S^p$, $A=\sum_{\rm active} E_{\mathcal B}(q_i^\#)^p$, and let $d$ be the number of active variables. Denote by $P_i^+$ the envelope in (C1). The density of the prefix before $i$ relative to $\mathcal B_{<i}$ equals $\int P_i\,d\mathcal B_i/M$. This factor cancels the local acceptance denominator when averaging over prefixes. Hence
$$
 M E[\text{trials at }i]=E_{\mathcal B} P_i^+(X_i).
$$
For primitive counts, weight the right side instead by the degree plus one of each selected power. The same cancellation holds by the renewal identity for the first trial, with no independence assumption on its cost and success.

For either power, apply the same convexity bound to $S-q_i$ before averaging over the other variables. Then
$$
 e_p=[(1+\gamma)^{2p-2}-1]dM+
       [1+(1+\gamma)^{p-1}](1+1/\gamma)^{p-1} A.                    \tag{C2}
$$
This valid upper bound includes all cross terms. Use (C2) for both powers.

Let $n=2g$. Write $C_G,C_H$ for upper bounds on the base counts of extra normal or exponential primitives in addition to $n$. The checker uses
$$
 C_G=\sum_i \frac{4 E_Q A_i+4E_Q A_i^2}{E_Q G_i},\qquad
 C_H=\sum_i\frac{4\alpha E_Q x_i^4+8 b_8 E_Q x_i^8}{E_Q h_i}.
$$
Each follows by charging the full degree for a polynomial component. A plain tail costs one exponential. For the square or fourth-power labels, the total primitive count after multiplying by $M$ is at most
$$
 M(n+C_{\mathcal B})+9 e_p + d_p (1+1/\gamma)^{p-1} A,\qquad
 d_2=14,\quad d_4=20.                                                  \tag{C3}
$$
Indeed, charge a base drawing cost to every trial at each coordinate, at most nine primitives. The second component in (C1) needs at most $1+d_p$ primitives, by the combined degree. Replacing the nominal cost in that component adds at most $d_p$. The actual excess trial counts at each coordinate are nonnegative, so nine times an upper bound on their sum suffices. For a univariate label one trial per coordinate and at most $20$ or $32$ additional primitives for the affected coordinate suffice.

The program sums these costs multiplied by the unnormalized component weights in (5), then divides by a lower bound for $Z$. This accounts for all outer and scalar failures. Uniform variates, square roots, polynomial operations, setup and data reads are additional costs. For example (C1) needs at most a constant number of uniforms per scalar attempt since the tilted power and branch can be jointly selected with one uniform, a second selects a sign and a third tests acceptance. The arithmetic bound assumes independent real primitives. The computed expected scalar counts are separate from computing time.

## 4. Checking the finite numbers

The input lists are specified directly by success counts. In (1), a zero sum of deviations on each side gives $\eta_i=2s_i/\sqrt{g+4}$ for deviations $s_i$. The [block proof](blocks.md#4-feasibility-of-the-finite-inputs) verifies feasibility. The three arrays require respectively 1, 64 and 64 distinct margins. They need no fitted pilot.

The lower normalizer bound is $\exp(E_Q C_4/12-E_Q C_6/45)$ by Jensen. Each logit argument $(Rx)_{ij}$ is normal with mean $(\eta_i+\eta_{g+j})/\sqrt{g+4}$ and variance $2\{1-(1-\rho^2)/g\}/(g+4)$. Use the binomial theorem and the Gaussian moments for the indicated powers. The upper mass $Z_2$ uses (5) with no unknown normalizer. Each base moment of order through 24 uses Gaussian moments through order 32 and elementary shifted exponential integrals. Tilted sums require just the first four cumulants under the normalized base product. For an odd summand symmetry of shifts cancels the first and third cumulants. The second moment is $k_2+k_1^2$ and the fourth is $k_4+3k_2^2+4k_1k_3+6k_1^2k_2+k_1^4$. For a single-coordinate correction add $\sqrt{E_H A_i^6}/6$ to $\beta$. The program additionally computes the first-order proposal, the uncorrected product $H$, and a lower bound on $E_Q e^E$ by Jensen using $x^4 1_{|x|>L}\le x^{12}/L^8$.

For the optional early test, the gap between the degree-eight upper and degree-ten lower log bounds is $31 C_{10}/14175$ by the [alternating expansion](../envelope-review/README.md#51-the-decision-and-two-separate-rates). The triangle and convexity inequalities in (1) give
$$
 C_{10}\le\frac{512(1+D)^{10}g}{(g+4)^5}\sum_i|x_i|^{10}.
$$
Indeed a single cell uses absolute coefficients totaling at most $2(1+D)$ before the division by $\sqrt{g+4}$, and their unnormalized sum incident to one coordinate over all cells is at most $g(1+D)$. The density of the log uniform is at most one. Charge a dense check to every other label and this last bound times $31/14175$ in expectation on the main label. Use the same uniform throughout the decision. Divide by the lower bound on $Z$ after weighting by the component integrals.

Run `python3 -B -W error check.py` and compare stdout to [checks.txt](checks.txt). This uses the integer interval class, Gaussian moments, exponential enclosure and Machin identity in [the earlier checker](../envelope/check.py). Numeric intervals are enclosures of the **bounds**. They are not estimates of actual acceptance. The polynomial identities of (3) are checked by symbolic coefficient comparison. Analytic steps remain written arguments.
