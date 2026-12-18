# Referee report on [Numenomics/papers #22](https://github.com/Numenomics/papers/issues/22)

**Pursue for a specialist venue.** I would ask for a substantial revision. The weak-coupling comparison and its transfer to stationary complete Gibbs sweeps survive. The strongest result is a hierarchy of approximation errors for the exact optimal control. Even arbitrary one-field functions leave variance of order $\epsilon^8$ under the original assumptions. Even after adding **all** quadratic products, a generic variance of order $\epsilon^{10}$ remains. Two more explicit products after the proposed square achieve $O(\epsilon^{12})$. I give a rank test for both separations, including singular designs, and a separate impossibility result at fixed coupling.

For practice, start with two powers, two sine/cosine pairs and the proposed square. On the broad-prior Orchard problem, this reduced pooled mean squared error times CPU cost by **1.79×** versus the same Fourier fit without the square, and **5.31×** versus five powers, with frequencies frozen. Charging the entire exploratory frequency search to 16 batches cuts the latter ratio to **1.14×**. At this size direct enumeration is competitive. The extra cubic work paid off only on the weak case.

I used the [issue text](../../../tensor-cuts/explorations/ISSUES.md#22--a-conditional-moment-control-that-changes-the-variance-order-of-gibbs-estimates), [original study](../../../tensor-cuts/explorations/frontier/10/README.md) and [stationary argument](../../../tensor-cuts/explorations/sweep/README.md). The proofs below use a different reduction. The empirical comparison uses fresh chains, a new oracle calculation and new code. Orchard sufficient statistics come from the [prior implementation](../../../tensor-cuts/explorations/frontier/10/moments.py).

## Set-up and scope of the comparison

Partition the sites into colors $A,B$, write $X=(a,b')$ when block coordinates are needed, and take

$$
 \pi(dx)\propto \exp(h^\top x+x^\top Jx/2)
 \prod_i\{\delta_0(dx_i)+e^{b_i}\phi(dx_i)\},\qquad
 J=\epsilon K=\begin{pmatrix}0&D\\D^\top&0\end{pmatrix}.
$$

Here $\phi$ is standard normal measure, $b_i,h_i$ are finite, dimension and $K$ are fixed and $\|D\|<1$ in operator norm. The per-site inclusion probability given the other color is $p_i(t)=\operatorname{logistic}(b_i+t^2/2)$ at $t_i=h_i+(Jx)_i$. Given inclusion the site has law $N(t_i,1)$. Write $m_i(t)=p_i(t)t$, $v_i=m_i'$, $c_i=v_i'$. We estimate $E_\pi p_i(t_i)$. A raw feature $w_A(X_A)$ supplies the control $w_A-E[w_A\mid X_B]$, and likewise for the other color. In particular a field at a site of color $A$ is a function of $X_B$.

An **additive** raw feature sums arbitrary square-integrable univariate functions of individual fields $(Kx)_j$ on its block. Center shifts and nonzero rescalings are allowed. I take closures, so even degree, dictionary size and coefficients depending on $\epsilon$ are allowed. This class excludes arbitrary projections mixing fields, features multiplied by state-dependent coefficients, and use of additional past states. The target and controls are evaluated at the same complete state. The results concern deterministic population coefficients. Regression on a finite sample is a separate experiment.

## The exact long-run optimization

Work on the direct sum of the two centered marginal $L^2$ spaces, with sum-of-squares norm. Put

$$
 Tu=(E[u_B\mid X_A], E[u_A\mid X_B]),\quad Su=u_A+u_B,\quad
 Z(u)=S(I-T)u .
$$

$T$ is self-adjoint with norm equal to maximal correlation $r$. The block representation is unique when $r<1$, since $\|Su\|^2=\langle u,(I+T)u\rangle$. Write the centered target as $Sf$, with one nonzero entry for a single inclusion probability.

**Lemma.** For every finite proper model above $r<1$, and $r=O(|\epsilon|)$ near zero. For stationary deterministic complete sweeps define $\sigma^2(g)=\lim_{N\to\infty}N\operatorname{Var}(\bar g_N)$. Then

$$
 u_*=(I-T)^{-1}f,\qquad
 \sigma^2(Sf-Z(u))=\langle u_*-u,(I-T^2)(u_*-u)\rangle.                 \tag{1}
$$

To see the strict gap, use product reference measure $\prod_i(\delta_0+dx_i)$ with Lebesgue measure on each active mask. Denote the joint and marginal densities by $q,q_A,q_B$. For coordinates $x,y$ of the two colors, bound each marginal below by integrating the **entire opposite slab**. Up to constants and terms at most linear in $(x,y)$, the log of $q^2/(q_Aq_B)$ is bounded above by

$$
 -\tfrac12\{\|x-Dy\|^2+\|y-D^\top x\|^2\}.
$$

This follows by completing the two Gaussian squares. The bound is coercive on every mask. Thus the conditional kernel $q/\sqrt{q_Aq_B}$ is Hilbert–Schmidt after isometric transport to fixed reference spaces. Its centered version subtracts $\sqrt{q_Aq_B}$. Norm one on centered functions would be attained by compactness, forcing equal nonconstant functions of the two blocks almost surely. Strict positivity relative to product measure excludes this. Near zero, derivatives in $\epsilon$ of log densities are bounded by a constant times $1+\|x\|^2+\|y\|^2$ by the explicit conditional means. Uniform Gaussian domination on a small interval permits differentiation of the centered kernel in Hilbert–Schmidt norm. It vanishes at zero, proving the rate. This argument gives no useful dimension-uniform constant near criticality.

For (1), update $A$ and then $B$. In the sum of $Z(w)$ replace $E[w_A\mid B_t]$ by $E[w_A\mid B_{t-1}]$. Only two endpoint terms change. The two successive differences per sweep are now martingale differences with total variance per sweep $E\operatorname{Var}(w_A\mid B)+E\operatorname{Var}(w_B\mid A)$. Endpoints vanish after division by $\sqrt N$ in $L^2$. Substitute $w=u_*-u$. At lag zero $\|Z(w)\|^2=\langle w,(I-T^2)(I-T)w\rangle$. This proves the issue's factors $1/(1+r)$ and $1/(1-r)$ uniformly over all coefficients. For a general centered observable, its orthogonal remainder off the closed range of $S$ is killed by both conditional projections. It contributes its variance with no serial or cross terms. No appeal to reversibility of a complete sweep is needed.

I also checked the issue's dimension-free route. With the diagonal shift, $C_A^\top C_A=C_B^\top C_B=\lambda I$ and $\|C\|^2=2\lambda$. For bounded $u(X_A)$, $\|\nabla E[u\mid Y]\|^2\le\lambda v_* \operatorname{Var}(u\mid Y)$ by differentiating the tilted product. The auxiliary Hessian is bounded below by $(1-2\lambda v_*)I$. The strongly log-concave Poincaré inequality followed by total variance gives $\operatorname{Var}(E[u\mid Y])/\operatorname{Var}(u)\le\lambda v_* /(1-\lambda v_*)$. Truncation, conditional independence and Cauchy–Schwarz finish the argument. Using the full norm in the gradient step would lose the constant. This sufficient condition is dispensable at fixed size by the preceding compactness proof.

**Consequence for fitting.** For raw columns $\phi_j$ and $z_j=Z(\phi_j)$, the long-run Gram matrix is block diagonal by raw color, with each diagonal block $E[z_jz_k]$. The right side for $Sf$ is $\operatorname{Cov}(S\phi_j,Sf)$, by (1) and $(I-T^2)u_*=(I+T)f$. These are standard Gibbs control equations in this representation. Estimating both sides separately can destroy cancellation when residuals are tiny. A pilot least-squares fit followed by solving the same equations on its residual is consistent under fixed dimension, ergodicity and nonsingular population Gram. The direct and residual versions differ considerably in finite samples below.

## Two successive obstructions

Use a deterministic center $a_0$ solving $a_0=m(h+Ja_0)$ to error $O(|\epsilon|^6)$, for example 24 iterations from zero at small coupling since $m'$ is bounded. A poor center elsewhere preserves the control identities. Subscript 0 denotes evaluation at $t_0=h+Ja_0$. Use componentwise products, $J_2=J^{\circ2}$, and define

$$
 d=J(x-a_0),\qquad L=J(v_0d),\qquad M=J(c_0d^2),\qquad N=J_2(c_0d).
$$

The proposal's $B$ is precisely $Z(L^2)$ row by row. Add $Z(LM)$ and $Z(LN)$, evaluated on the same color as $L$. The sizes of $L,M,N$ are respectively $O(\epsilon^2),O(\epsilon^3),O(\epsilon^3)$ in every fixed finite $L^s$ norm. Moment bounds follow from the finite Gaussian mixture or conditional Gaussian domination.

**Expansion.** Modulo constants and sums of individual field powers through five, the potential for target $i$ has the following terms through order five. Its first line belongs to the color containing $i$, and the second to the opposite color.

$$
\begin{aligned}
 &(p_i''(t_{0i})/2)(L_i^2+L_i M_i)+(p_i'''(t_{0i})/2)L_i N_i,\\
 &(p_i'(t_{0i})/2)\sum_j J_{ij}c_{0j} L_j^2.                       \tag{2}
\end{aligned}
$$

The remainder is $O(|\epsilon|^6)$ in $L^2$. In particular the cubic correction needs the variation of conditional **variance** as well as mean for the full upper bound.

Here is a derivation. Use $u_*=\sum_{k=0}^4T^k f+O(|\epsilon|^6)$ from $r=O(|\epsilon|)$ and $\|f\|=O(|\epsilon|)$. Drop constants throughout, recentering at the end. Expand $p_i(t_{0i}+d_i)$ through five. Conditional on the color of $i$, the first two cumulants of $d_i$ are components of
$$
 u=J(m-a_0)=L+M/2+O(\epsilon^4),\qquad
 w=J_2v=J_2v_0+N+O(\epsilon^4).
$$
All higher cumulants are additive across individual fields, of order at least their index, with constant leading coefficient. In $Tf$, $u^2$ contributes $L^2+LM$ and the third moment contributes $3LN$ through $3uw$. In the fourth moment, products $ug_3$ and $w^2$ have only additive variations through order five, where $g_3$ denotes the third cumulant. The fifth moment is constant to this precision. These facts give the first line.

For the next conditional expectation, write the random terms of $Tf$ through order three explicitly as $p_i'(t_{0i})(L_i+M_i/2)+p_i''(t_{0i})N_i/2$. Linear terms remain additive on conditioning. The quadratic $M_i$ contributes the second line of (2) through $u_j^2$. Every order-four polynomial under one further conditional integration has just a constant and a linear first variation through order five, since the conditional law is independently tilted at each site. Order-five terms give constants. In $T^2 f$ the only possible random term of order three is linear, so $T^3 f$ and $T^4 f$ give no further mixed terms through order five. All Taylor remainders have the claimed norm by polynomial bounds on derivatives, uniform moments and contractivity of conditional expectation. This calculation avoids solving for any unknown centering constants.

**Sharp tests.** Let $k_j$ be row $j$ of $K$ restricted to the block on which it acts. On each block form
$\mathcal H_q=\operatorname{span}\{(k_j x)^q\}$, using all rows on that block. For a site $i$ set
$$
 \ell_i=\sum_j K_{ij}v_j(h_j)(k_jx),\qquad
 m_i^{[2]}=\sum_j K_{ij}c_j(h_j)(k_jx)^2 .
$$
Here $x$ is restricted to the color containing $i$. Translation of $x$ affects only lower-degree terms in the following tests.

1. For arbitrary additive controls, the optimal variance is $\Theta(\epsilon^8)$ **iff** $p_i''(h_i)\ell_i^2\notin\mathcal H_2$. Otherwise it is $O(\epsilon^{10})$. Degree four alone suffices for the additive upper bounds here. For invertible $K$, two neighbors and nonzero curvature guarantee the obstruction.
2. Allow all quadratic polynomials on both blocks in addition to the arbitrary additive functions. The optimum is $\Theta(\epsilon^{10})$ **iff** $p_i''(h_i)\ell_i m_i^{[2]}\notin\mathcal H_3$. Otherwise it is $O(\epsilon^{12})$. When $K$ is invertible, it suffices to have two neighbors, nonzero curvature and at least one neighbor with $c_j(h_j)\ne0$. At zero fields the third cumulants vanish. There is no generic fifth-order obstruction there.
3. Under the second obstruction, five additive powers and the issue's square at every site already achieve the sharp $\Theta(\epsilon^{10})$ order of the larger quadratic class. The three products in (2) together with five powers achieve $O(\epsilon^{12})$ without a nondegeneracy requirement. This last assertion is an upper bound.

For the upper bounds, apply (2) and (1). When the cubic test vanishes, lower degrees are covered by the allowed quadratics. For the quadratic test the lower linear part of $\ell_i^2$ after translation is in the field span. In the first test use the expansion only through order four.

For necessity take a symmetric tensor $R$ orthogonal to the pure powers $k_j^{\otimes q}$ with nonzero pairing against the offending leading homogeneous tensor. Integrate the potential against $R(\partial)\psi(x)\,dx$ for a smooth compactly supported test function with integral one on the all-slab component. This defines a functional bounded uniformly on the changing marginal $L^2$ spaces, since on the compact support the slab density stays uniformly positive. The functional annihilates each univariate ridge by distributional differentiation, even for merely locally integrable functions, and all polynomials of degree below $q$. On the obstruction it gives the nonzero tensor pairing times $(-1)^q q!$. For $q=3$ it also kills every varying quadratic from (2). Thus the potential distance is at least a constant times $|\epsilon|^4$ or $|\epsilon|^5$ respectively, regardless of exploding coefficients or dictionary size. Equation (1) transfers the bounds to long-run variance and the lag-zero comparison transfers them to independent draws. This removes the issue's reliance on a finite Gram matrix.

**How many extra columns?** For all outputs at once, the minimum number of additional scalar block controls needed to attain $O(\epsilon^{10})$ for every site is the sum over blocks of the ranks of the quadratic obstructions modulo $\mathcal H_2$. To see necessity, stack a basis of the preceding derivative tests and use the exact potentials as columns. The resulting matrix divided by $\epsilon^4$ converges to the obstruction matrix up to a nonzero scalar. Each extra shared column buys at most one rank, even if it depends on $\epsilon$. Matrices of smaller rank cannot approach this limit. For sufficiency, supply a basis of the leading squares modulo the pure ones and use (2) through order four. A scalar column here has a single coefficient per output. Different functions computed separately for each output count separately.

In the invertible case, apart from nonzero column factors the block matrix has entries $p_i''(h_i) K_{ij}K_{ik}$ for pairs $j<k$. The [rank check](check.py) finds $8+8=16$ in both Orchard regimes. Numerical smallness of some curvatures can still make a lower numerical rank adequate in practice. For rank-one $D$, all fields on a block are proportional and the entire conditional law of the other color depends only on that scalar. The potential is then in the additive closure at **every** proper coupling. An unrestricted additive oracle has zero infimum. This is a genuine failure of any degree-free lower bound based only on neighbor count.

## A fixed-coupling obstruction from the spike

Here is a distinct, qualitative result that does not use a series expansion. Suppose $D$ is square and invertible and row $i$ has at least two neighbors. Fix **any** proper nonzero coupling. For estimating the inclusion probability at $i$, every space consisting of the full additive class plus all within-color polynomials of any **fixed** finite degree has **strictly positive infimum** long-run variance. This holds even at zero curvature. There is no quantitative lower bound here that is uniform in degree or coupling.

Take $i$ in $A$ and write $u_*=(U,V)$. In the two blocks use the natural coordinates
$\eta=h_B+D^\top x_A$ and $\theta=h_A+D x_B$, respectively. Both changes are invertible. Let $F(\theta_i)=p_i(\theta_i)-E p_i$. The equations are
$$
 U(\eta)=E_\eta V(X_B),\qquad V(\theta)-F(\theta_i)=E_\theta U(X_A),
$$
using coordinate labels on the left and the same functions on raw observations on the right. Expectations on the right integrate independent spike-and-normal laws with the indicated tilt. They have analytic versions on the entire real space. Indeed the marginal of each block dominates a positive constant times its own uncoupled tilted product law, by retaining the opposite all-spike mask. Cauchy–Schwarz gives absolute exponential moments of the integrands on every bounded complex set of tilt parameters. The denominators are positive for real tilts. These versions agree on all masks.

If the infimum were zero, (1) would place both functions in the additive closure plus a polynomial. The sum is closed because the added space is finite dimensional. On each compact subset of full-dimensional slab coordinates, $L^2$ convergence implies local distributional convergence. Every mixed derivative $\partial_j\partial_k$ of an additive limit vanishes for $j\ne k$. Subtracting the polynomial leaves smooth functions, hence actual sums of univariate functions by integrating these identities. The same holds for $V-F$.

In fact **all mixed polynomial parts disappear**. For either conditional expectation, vary a single tilt $t$ and subtract the values obtained at two different vectors of the remaining tilts. By that decomposition the difference is a polynomial $P(t)$. Multiplying by $1+e^{b_j+t^2/2}$ gives the bilateral Laplace transform of a finite signed measure with every exponential moment. On the imaginary axis this transform is bounded and the multiplier tends to one. Analytic continuation forces $P$ to be constant. This works for every coordinate, so both conditional expectations are additive in natural coordinates.

Additivity of $E_\eta V$ forces $V$ to be additive in **raw** block variables as well. Under the product law at zero tilt, form $V_0=\sum_j E_0[V\mid X_j]-(|B|-1)E_0 V$. The conditional transform of $V_0$ equals the sum of the one-coordinate sections of $E_\eta V$ with the repeated constant removed. By additivity it equals $E_\eta V$ everywhere. Multiplication by the product normalizer and uniqueness of the Fourier transform give $V=V_0$ almost surely. The same argument for $E_\theta U$ gives raw additivity of $U$. These raw components can be chosen continuous by evaluating the analytic versions on coordinate axes. The other coordinates simultaneously equal zero with positive product mass, so the resulting sections agree almost surely with the additive components up to constants.

Write $V=\sum_j v_j^\dagger(\theta_j)$. For different raw coordinates $k,l$ in $B$, raw additivity implies
$$
 \sum_j D_{jk}D_{jl}(v_j^\dagger)''(\theta_j)=0 .
$$
Choose $k,l$ neighboring $i$. Varying $\theta_i$ alone forces $v_i^\dagger$ to be a quadratic or lower polynomial. Thus the transform of the continuous raw component of $U$ at $i$, with constants absorbed, equals $Q(t)-p_i(t)$ for a polynomial $Q$. Multiply by $1+e^{b_i+t^2/2}$ and use the same imaginary-axis argument. $Q$ is constant. Transform uniqueness now forces this raw component to equal $Q-\mathbf1_{\{x_i\ne0\}}$ almost everywhere under spike plus slab. This contradicts continuity at the atom, proving the result.

**What can beat that class?** At a fixed coupling there exists a single additional sine or cosine of some mixed linear projection that strictly reduces its optimal variance. Indeed the residual of orthogonal projection in the positive definite inner product (1) is nonzero. All real Fourier modes together are dense on either marginal by uniqueness of the Fourier transform of a finite signed measure. Some mode has nonzero pairing, and a single-field mode is already included. This is an existence argument. It does not choose the frequency, bound the gain or justify a particular training procedure. The experiment below takes a cheaper step by improving only the one-field basis and keeping the analytic mixed square.

## Independent calculation

[oracle.py](oracle.py) replaces each Gaussian slab by a four- or six-node normal Gauss–Hermite law and retains the spike. On a new signed $3+3$ graph, the six-node calculation has $343$ configurations per color. It forms the joint table $P$, computes inclusion probabilities by summing masks, solves the centered block equations, then minimizes (1) using the positive part of $\operatorname{diag}(p_A)-P\operatorname{diag}(p_B)^{-1}P^\top$ and its counterpart. One constant is removed by pinning the first state on each block. This is exact population optimization up to floating point for the finite-support model. Finite support can admit interpolation by unrestricted functions, so this test addresses only the specific finite dictionaries. It supplies no quadrature error guarantee for the continuous model.

The quantity in [oracle.csv](oracle.csv) is the square root of the mean of the six optimal asymptotic variances. The last halving is from $1/16$ to $1/32$.

| Six-node dictionary | Value at $1/32$ | SD slope | Rank-one slope |
|---|---:|---:|---:|
| Six field powers | 3.748e−9 | 3.962 | 6.984 |
| Plus the proposed square | 6.788e−11 | 4.950 | 6.984 |
| Plus all quadratic pairs instead | 6.788e−11 | 4.950 | 6.984 |
| Plus the square and both new products | 1.127e−12 | 5.978 | 6.984 |

Here three mixed field pairs per color already exhaust the quadratic quotient. The equality of the two middle rows is expected. On the adverse rank-one graph even the power-only fit matches the expanded fit, with the last result close to the roundoff floor. At the preceding halving its slope was 6.964. Independently, [check.py](check.py) constructs a nonreversible 20-state transition, solves its full Poisson equation and checks the long-run Gram and right side. It also integrates the implemented controls against both conditional product laws by direct tensor quadrature and requires rejection of a triangle.

## Can this be used at stronger coupling?

**Cheap change of basis.** For a real direction $r$ on one block the exact conditional characteristic function of its centered projection is

$$
 E[\exp(i\omega r^\top(X-a_0))\mid X_{\rm other}]
 =e^{-i\omega r^\top a_0}\prod_j
 [1-p_j+p_j\exp(i\omega r_j t_j-\omega^2r_j^2/2)] .
$$

Here the product runs over that block. Take real and imaginary parts and subtract from observed cosines and sines. Use the rows of $J$ as directions. The added features remain bounded in the tails. For weak coupling, the two distinct nonzero frequencies together with the linear and quadratic terms also match the Taylor jets through degree six by solving two two-by-two Vandermonde systems for degrees $3,5$ and $4,6$. This formal span statement offers no protection against ill-conditioning of the fitted coefficients.

For the new products [model.py](model.py) uses the conditional cross moment
$$
 E[L_i d_j^2\mid X_{\rm other}]=
 \widehat L_i(\widehat d_j^2+w_j)+
 2\widehat d_j\sum_k H_{ik}J_{jk}v_k+
 \sum_k H_{ik}J_{jk}^2 c_k,\qquad H=J\operatorname{diag}(v_0)J .
$$
Hats denote conditional means. Multiply by $J_{ij}c_{0j}$ and sum for $L_i M_i$. The other two controls use only conditional means and covariances. These formulas require conditional independence. No claims extend to a triangle or to stale, asynchronous updates.

**Protocol.** [experiment.py](experiment.py) compares 18 procedures across 16 independent batches per target, with 64 independent chains started at zero, 64 warmup and 128 kept complete sweeps. Within each batch all procedures share states and run in shuffled order. Half the chains train and half evaluate, then swap. Fits center training columns and outcomes, scale columns by training SD with a $10^{-15}$ floor, and add $10^{-7}I$ to the unnormalized Gram matrix. Held-out controls are uncentered. Results can fall outside $[0,1]$. Every batch and site enters. Separate training protects stationarity-based mean identities, but warmup is finite and shared training induces dependence within a batch.

Orchard uses the same incomplete $8\times8$ design from [OrchardSprays](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/OrchardSprays.html) and illustrative spike prior as the [earlier study](../../../tensor-cuts/explorations/frontier/10/README.md). For each row or treatment, $s_i$ sums $\log(\mathrm{decrease}/32)$ in columns 1–6. With $q=24+\tau^{-2}$ take $h_i=4s_i/\sqrt q$, $b_i=\log(2/(3\tau\sqrt q))$ and edges $-4/q$. The weak and broad settings use $\tau=.15,1$ giving norms $.351,.96$. Transfer uses a separate synthetic incomplete circular design with four or five positive edges per group, norm $.96$, centered random fields and heterogeneous log odds, fixed before examining its results. [Reference probabilities](reference.csv) integrate all $2^{16}$ masks by padded Cholesky solves.

- **P** followed by a number uses that many powers. **F** uses powers 1, 2 and sine/cosine pairs at 1.6 and 3.2. **RB** averages the conditional inclusion probabilities.
- Suffix **B** adds the issue's square. **C** adds all three products in (2). **Q** adds every within-block field pair, with the diagonal already in the basis. **L** fits Q on training states, keeps the largest absolute eigenmode of the fitted quadratic matrix per same-color output, and refits with those rank-one features. This is one trained low-rank competitor. Its cost includes both fits. Its decomposition depends on the basis, especially for F, and need not optimize over directions.
- **FBdirect** estimates the two long-run systems directly. **FBupdate** starts with ordinary least squares and applies the long-run systems to its residual. Other methods use ordinary least squares. Direct fitting is an adverse control for estimation error.

I use the pooled estimator that averages all 64 chain estimates in a batch. Let $R$ be mean batch CPU seconds times mean across-batch pooled MSE, averaging sites equally. A ratio above one favors the method in the denominator. This charges generation, warmup, storage, calculation of the center, features, all regression and evaluation. Exact reference calculations are reported separately. [Raw records](results.csv), [summary including chain-level losses](summary.csv) and [paired comparisons](pairs.csv) include both loss definitions.

| Method | Broad pooled RMSE | Broad CPU s | Broad $R$ | Weak $R$ | Transfer $R$ |
|---|---:|---:|---:|---:|---:|
| RB | 3.145e−3 | .028 | 2.80e−7 | 2.95e−9 | 4.68e−8 |
| P4B | 1.473e−4 | .124 | 2.68e−9 | 1.74e−15 | 1.04e−10 |
| P5 | 1.092e−4 | .116 | 1.39e−9 | 1.70e−14 | 1.22e−10 |
| P6B | 1.675e−4 | .165 | 4.62e−9 | 1.33e−16 | 3.85e−10 |
| P6Q | 1.688e−4 | .246 | 7.02e−9 | 2.24e−16 | 5.39e−10 |
| P6C | 1.648e−4 | .262 | 7.10e−9 | 2.73e−17 | 5.50e−10 |
| F | 5.501e−5 | .155 | 4.69e−10 | 2.12e−14 | 2.59e−11 |
| FB | 3.914e−5 | .171 | 2.61e−10 | 1.40e−16 | 1.51e−11 |
| FQ | 3.906e−5 | .254 | 3.88e−10 | 1.82e−16 | 2.10e−11 |
| FL | 4.207e−5 | .343 | 6.07e−10 | 6.73e−15 | 3.63e−11 |
| FC | 3.474e−5 | .280 | 3.38e−10 | 2.52e−17 | 1.84e−11 |
| FBdirect | 6.148e−4 | .168 | 6.33e−8 | 4.94e−10 | 7.07e−8 |
| FBupdate | 3.852e−5 | .232 | 3.44e−10 | 1.90e−16 | 1.98e−11 |

**Interpretation.** The original P4B loses to P5 on broad Orchard, with ratio 0.52. Replacing the high powers already helps considerably. On the same target the pooled $R$ ratios for F, FQ and FL versus FB are 1.79, 1.48 and 2.32. Their descriptive 95% paired bootstrap intervals from 10,000 resamples of the 16 batches are [1.35, 2.35], [1.39, 1.58] and [1.95, 2.95]. FQ and FB have almost identical raw errors. The narrower design saves fitting cost. The F to FB ratio on transfer is 1.72 [1.07, 2.71]. P6C beats P6Q on weak Orchard by 8.22 [6.06, 11.2], but their broad ratio is 0.99 [0.85, 1.16]. One transfer batch accounts for 35% of the FB chain loss. These are small, selected comparisons with shared timing conditions, no multiplicity correction and limited information about rare events.

**Tuning and failures.** I picked the frequencies after inspecting an exploratory broad Orchard batch with seed 408, excluded from every evaluation. A preliminary implementation failed on the full quadratic Fourier branch due to an uninitialized conditional mean. I repaired it and charged a full replay including that configuration. The 56-configuration expanded search in [experiment.py](experiment.py) costs 9.981 CPU seconds counting common sampling once. This is a conservative replay budget for frequency selection, using exact pilot truth for inspection. It is not a deployable method for selecting frequencies when truth is unavailable. The fixed table treats each specified method as reusable and excludes search. The tuned columns in [summary.csv](summary.csv) add the entire search divided by 16 to each Fourier method on each target, with no tuning charge to its polynomial rivals. P5 versus FB on broad data then falls from 5.31 [3.25, 8.82] to about 1.14, or about 1.10 if the pilot's exact reference CPU is charged too. On a single batch a fresh search would swamp this advantage. Direct enumeration itself cost just 0.37–0.54 seconds for a complete answer in these small examples.

The high-degree fits were unreliable. For example P8 had broad pooled RMSE $6.23\cdot10^{-4}$. Long-run sample equations were particularly poor when the true residual was tiny. The residual update restored accuracy with extra cost. This does not argue against the population optimum. It shows why its identity alone is an inadequate recipe for fitting. The dense implementation uses order $Np^2+p^3$ arithmetic for regression with $p$ columns, plus feature construction, and stores the designs. There is no demonstration of a large sparse fit or of a generic improvement in mixing or accuracy per second.

## Priority and publication judgment

- **Correctness.** Accept the scoped population result. The block proof, derivative tests, two successive orders and fixed-coupling argument above are the claims I would submit for independent proof review. Nothing establishes uniform constants as dimension grows or $\|D\|\uparrow1$, usable rates for learned coefficients, a burn-in guarantee, or a method for selecting good mixed frequencies. A direct falsifier is a full-rank example with the stated nonzero cubic tensor projection where deterministic additive plus quadratic controls give $o(\epsilon^{10})$ variance. A fitted slope over a short range is insufficient.
- **Priority.** The closest control calculation is [Berg, Zhu and Clayton, Theorem 1 and Corollary 1, pp. 12–13](https://arxiv.org/pdf/1912.06926#page=12). Their deterministic-sweep theory gives a quadratic objective, optimal weights and a raw-feature covariance right side. For one-block features, summing over the two substeps leaves one nontrivial control per column, and the unchanged block repeats the target up to endpoint terms. Rescaling coefficients reconciles the normalization. I would concede priority for that apparatus. For published rivals, [Dellaportas and Kontoyiannis](https://www.dpmms.cam.ac.uk/~ik355/PAPERS/cvmcmcJ.pdf) already derive optimal finite coefficients via the Poisson equation for reversible MCMC, and [Qin, §§2–3](https://arxiv.org/pdf/2201.12500#page=6) analyzes two-component Gibbs variance by projections. Scan and observation conventions matter. Neither result by itself identifies which individual field interactions obstruct the optimum. [Pal, Khare and Hobert](https://doi.org/10.1111/sjos.12254) supply a related trace-class strategy in another Bayesian shrinkage model.
- **Other close ideas.** [Yasuda and Uchizawa](https://doi.org/10.1162/neco_a_01365) integrate conditional neighborhoods and [Sekimoto and Yasuda](https://doi.org/10.7566/JPSJ.91.114003) combine spatial estimators by generalized least squares. These can access richer functions than single-field controls. The lower bound does not compare against them. [Bhattacharya, Lawrence and Yoo](https://doi.org/10.1103/PhysRevD.109.L031505) use field-theory identities, and [Lawrence, §§IV–V](https://arxiv.org/pdf/2404.10707) already uses perturbation to reduce the number of learned parameters. The derivative annihilator is an application of classical [ridge-function approximation theory](https://doi.org/10.1006/jath.1993.1104). [Carrasco, Chernov, Florens and Ghysels, §4.1](https://publications.ut-capitole.fr/id/eprint/1857/1/ccfg.pdf#page=25) use conditional characteristic functions as martingale moment conditions in econometrics. The plausible contribution is the combination of sharp orders, minimum shared dimension and the spike obstruction for this posterior. Priority remains subject to further review.
- **Usefulness.** A compact dictionary can avoid a large quadratic fit, but the broad-prior gain depended chiefly on replacing high powers. The transferable part of the evidence is one additional small design. At these sizes enumeration should always be quoted. The wider question is whether sparse fitting remains efficient when enumeration becomes infeasible.
- **Publication fit.** **Pursue for a specialist venue**, with the approximation theory as the main result and a limited computational claim. The single most informative next experiment is a blinded, equal-budget comparison on larger irregular crossed designs with heterogeneous weights. Freeze frequencies before evaluation, account for every training and sampling second, compare FB against a tuned mixed-Fourier and full or locally optimized quadratic fit, use independent reference runs and replicate whole fitted pipelines. Loss of the error-times-cost advantage there would end the case for a general practical recommendation.

## Reproduction

In this directory, the fast audit uses the saved files and reruns the small oracle, independent transition and moment fixtures, references and selected fits. It requires Python and NumPy only. I used Python 3.14.10 and NumPy 2.5.5 on Linux.

~~~bash
python3 -B check.py
~~~

For full reproduction run the following in order. The second command takes several minutes on a busy host. CPU times and their bootstrap intervals vary. Each entry point imports [model.py](model.py) before NumPy to set BLAS and OpenMP thread counts to one.

~~~bash
python3 -B oracle.py
python3 -B experiment.py
python3 -B summarize.py
python3 -B check.py
~~~

The main experiment sets a 384 MiB Linux address-space cap. An earlier uncapped run reported an anomalously large peak RSS of about 1.4 GiB. I could not reproduce it in the individual calculations. I repeated the complete run with the cap, obtaining a peak of 145,148 KiB and matching all 920 error records including pilots. The saved files and timing claims use the capped run only. [summarize.py](summarize.py) reaggregates all batches and checks completeness.
