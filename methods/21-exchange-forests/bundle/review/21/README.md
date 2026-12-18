# Referee report on [Numenomics/papers #21](https://github.com/Numenomics/papers/issues/21)

**Pursue for a specialist venue.** Make the paper about estimating all local responses from posterior draws and known interactions. I would drop the claim that stopping at a forest is generally the best way to do it.

* **Theory.** The proposed operator inequality is sound. Below I prove its cluster hypothesis for every fixed subcritical nearest-neighbor ferromagnet on a lattice, uniformly over mixed-sign fields. A matching lower bound holds on a connected box even if only responses *between distinct sites* are requested. Full exchange attains the rate too. So does fitting the unknown site fields and computing the covariance under that fitted law, if exact inference is available.
* **A limitation of pairing.** Any uniformly unbiased two-draw estimator with hidden site fields has a variance floor. This includes exact averaging over all exchange labels. Methods pooling draws across pairs can beat this bound.
* **A new test.** On a synthetic spatial count map, a district-wide exposure change affects beliefs outside that district. At coupling 0.28 the relative squared error was **0.04252** for four forests per pair, **0.05872** for sixteen exchanges and **0.00368** for estimating fields and solving the fitted model from the same draws. The last method cost less than either replicated method here. The exact solver scales exponentially in strip width. A cheaper Bethe approximation beat the forest twice and failed badly at 0.38.

The [experiment](experiment.cpp), [reference](reference.csv), [raw losses and costs](blocks.csv), [summary](summary.txt) and [independent audit](check.py) are local. Run `python3 -B check.py` here. The inputs to this review were the [archived issue](../../../tensor-cuts/explorations/ISSUES.md#21--estimating-all-posterior-sensitivities-by-integrating-exchange-forests), [original study](../../../tensor-cuts/explorations/frontier/08/README.md), [proof](../../../tensor-cuts/explorations/frontier/08/theory.md) and [diagonal follow-up](../../../tensor-cuts/explorations/covariance/README.md).

## What the estimator actually guarantees

For a tilt by $h^\top f(X)$, the Jacobian of $E_h f(X)$ is $C=\operatorname{Cov}_h f(X)$, whenever differentiation is justified. See [Giordano, Broderick and Jordan, Theorem 1](https://jmlr.org/papers/volume19/17-670/17-670.pdf). For independent draws $X,Y$, write $w_i=f_i(X_i)-f_i(Y_i)$ and $H=ww^\top/2$. Then $EH=C$. One pair of consecutive chain states can have an extra negative symmetrized lag covariance in this expectation.

### Conditioning and variance

Order the two values at each site by a fixed rule and record only the unordered pairs $U$. The signs indicating which draw got which value have zero-field Ising couplings equal to half the log cross-ratios of the positive pair potentials. Unary factors cancel. Ties can have independent dummy signs. For a coupling $K$, open the edge on satisfaction with probability $1-e^{-2|K|}$, using independent uniforms. The factor splits into a constant $e^{-|K|}$ and a term $(e^{|K|}-e^{-|K|})$ times the satisfaction indicator. Consequently all relative signs within an open component are fixed and different components have independent fair signs. Thus the full exchange estimate is
$$
B_{ij}=E[H_{ij}\mid U,\text{bonds}]
      =w_iw_j\,{\bf1}\{i\leftrightarrow j\}/2.
$$

Draw-independent priorities may be included in the conditioning. An adaptive transcript $\mathcal T$ that selects each queried bond from $U$, priorities and earlier answers leaves the unqueried factors intact. On the final contracted forest the edge sign products are independent with means $\tanh K'_e$, after adjusting the couplings for contraction signs. This gives the path product formula and $F=E[B\mid U,\mathcal T]$. Removing unsatisfied edges **before** choosing the forest would reveal hidden signs and spoil the proof. The supplied [implementation](forest.hpp) keeps those edges. Its use of draw order changes coordinates by vertex signs and preserves path products with their endpoint factors.

Both matrices are positive semidefinite. For any fixed linear readout $A$, including a vector response with Euclidean squared loss,
$$
E\|A(B-C)\|^2-E\|A(F-C)\|^2=E\|A(B-F)\|^2.
$$
Convexity also orders expected operator loss for independent matched pairs. There is no corresponding ordering of exceedance probabilities from Jensen alone. Repeating the auxiliary computation $k$ times on a pair gives variance $V_\infty+(V_1-V_\infty)/k$ for independent repetitions conditional on that pair. The two methods can have different $V_\infty$.

**The chain calculation holds.** With spin features, zero field, $t=\tanh J>0$ and distance $\ell>0$, set $O=E[B_{ij}\mid X,Y]$. A disagreement starts with probability $1/2$. To persist it needs identical flip decisions in both chains, probability $(1+t^2)/2$ per edge. For all bonds to be possible both spins must instead stay, probability $(1+t)^2/4$ per edge. The nonzero values are $2\tanh(2J)^\ell$ for $F_{ij}$ and $2(1-e^{-4J})^\ell$ for $O$. Hence the second moments are $2[2t^2/(1+t^2)]^\ell$ and $2[4t^2/(1+t)^2]^\ell$. Subtracting the same $t^{2\ell}$ only decreases their ratio. The bridge version against a *single* exchange follows because original bridges stay unqueried and each surviving path edge opens with marginal probability $|\tanh K'_e|$ independently under the forest law.

**Two counterexamples to stronger readings.** [The audit](check.py) enumerates all ordered draws.

1. For a zero-field triangle with $J=.05$, take edge $02$ as the chord and estimate $C_{02}$. On three disagreements the forest returns 2 if the chord opens and $2\tanh^2(2J)$ otherwise. Conditional on the original draws, bond averaging gives twice the probability of a direct connection or an indirect path with the direct bond closed. Variances are **0.017201** for infinite exchange, **0.052941** for one forest and **0.102145** for one exchange. A chain advantage over unlimited replication does not extend to an arbitrary cycle.
2. On two spins with $J=.6$ and zero field, the conditional diagonal $1-\tanh^2(J)X_2Y_2$ at site 1 reduces squared Frobenius risk by the conditional variance identity. Yet for $e_1^\top C(1,-2)^\top$ it increases variance from **1.279824 to 1.891621**. Cross terms matter. The all-plus versus all-minus pair also gives a negative eigenvalue $1+\tanh^2 J-2\tanh(2J)$. The corrected mean still concentrates by adding a bounded, centered diagonal error and applying scalar Hoeffding plus a union bound.

### Operator bound, including constants

Suppose features have range at most $D$, every fixed site's full-component size satisfies $E e^{aS_i}\le L$, and $b=D^2/(2a)$. Each block of $B$ has rank at most one. For powers $k\ge1$ the absolute row sum at $i$ is at most $(D^2S_i/2)^k$. Therefore $\|EB^k\|_{\rm op}\le Lk!b^k$. For an independent fair sign $\epsilon$ and $0\le\theta\le 1/(4b)$, the even terms give
$$
E e^{2\theta\epsilon B}\preceq
\left(1+L(2\theta b)^2/(1-(2\theta b)^2)\right)I
\preceq e^{8L\theta^2b^2}I.
$$

Let $T$ be $B$ or a conditional expectation of $B$ for each of $m$ independent pairs. With $\Phi=\operatorname{tr}\exp$ and independent copies $B'_k$, conditional Jensen, ordinary Jensen and sign symmetry give
$$
E\Phi\left(\theta\sum_k(T_k-C)\right)
\le E\Phi\left(\theta\sum_k\epsilon_k(B_k-B'_k)\right)
\le E\Phi\left(2\theta\sum_k\epsilon_k B_k\right).
$$
The second step splits the argument as a midpoint. Apply [Golden–Thompson, Tropp equation 2.6](https://arxiv.org/pdf/1004.4389#page=8) to the last summand and condition on the past. The displayed scalar multiple of the identity bounds the multiplier of the preceding expected trace. Iteration gives $d e^{8mL\theta^2b^2}$. The same proof works with negative sign. Markov at $e^{m\theta t}$ with $\theta=\min(t/(16Lb^2),1/(4b))$ yields exactly
$$
P\{\|\bar T-C\|_{\rm op}\ge t\}
\le 2d\exp[-m\min(t^2/(32Lb^2),t/(8b))].
$$
The proof uses trace convexity. It needs neither matrix monotonicity of the exponential nor a tail bound for the largest component over all vertices. A fixed average of auxiliary repetitions on the same pair also satisfies the bound by convexity over a random choice of repetition. Only independent pairs count toward $m$.

## Extension 1. The full subcritical lattice regime

**Claim.** Use spin features on a finite subgraph of $\mathbb Z^r$ with nearest-neighbor couplings $0\le J_e\le J<J_c(\mathbb Z^r)$, $r\ge2$ fixed, and any finite fields of either sign. This includes arbitrary fixed boundary spins folded into the fields. There are $a>0,L<\infty$ depending only on $r,J$ such that $\sup_i E e^{aS_i}\le L$. The conclusion also holds uniformly for cubic tori. Hence both original estimators attain the stated operator rate without changing the estimator, clipping, or testing disagreement probabilities. This argument applies to the disagreement bonds of two independent copies. A mere exponential bound on their *radius* would give only a stretched exponential in volume.

**Ingredients.** For any finite lattice subgraph and all common fields,
$$
0\le C_{xy}(h)\le C_{xy}(0)\le A e^{-c\|x-y\|_\infty}.
\tag{1}
$$
The middle inequality is [Ding, Song and Sun, Corollary 1.3](https://arxiv.org/pdf/2107.09243#page=2). For the last inequality enlarge the graph and raise the zero-field couplings by the [ferromagnetic correlation inequalities](https://doi.org/10.1063/1.1664600), then use [Duminil-Copin and Tassion, Theorem 2.1(3)](https://arxiv.org/pdf/1502.03050#page=9). Their result includes the earlier Ising sharpness theorem. On any degree-six grid the elementary zero-field path bound already suffices at the issue's $J=.18$. Paths of length $n\ge1$ have total weight at most $6\tanh J(5\tanh J)^{n-1}$, with $5\tanh(.18)=0.8904<1$. See [Saade, Krzakala and Zdeborová, Theorem 2.2](https://arxiv.org/pdf/1609.08269#page=6). The earlier $5pq$ test gave 2.021 there.

**Step 1. Control a local crossing under arbitrary exterior spins.** Set $D_x=(X_x-Y_x)/2$. An open bond requires the same nonzero $D$ at both ends and a uniform below $1-e^{-4J_e}$. These are precisely the light-blue bonds of [Chayes, Machta and Redner, pp. 27–30](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/old_publications_folder/cmr_ising.pdf#page=11). For common fields, $P(x,y\text{ in one active cluster})=E D_xD_y=C_{xy}/2$ by conditioning on cluster signs. The normalization follows directly from spins in $\{-1,+1\}$.

Let a core cube have side between $R$ and $2R$ in each coordinate, and let $V$ be its closed $\ell_\infty$ neighborhood of radius $R$, intersected with the graph. Conditional on both exterior configurations, internal spin laws are independent but may have **different** fields. The common-field identity cannot be applied directly.

For a fixed $x$ in the core and $y$ at distance $R$ from the core, a path inside $V$ with $D=+1$ is increasing in $X$ and decreasing in $Y$ for fixed uniforms. Thus its probability is maximized by all plus outside for $X$ and all minus for $Y$, by monotone coupling of ferromagnetic heat-bath updates. The negative orientation has the reverse maximizer. This is the opposing-boundary idea in [Chayes, Machta and Redner, proof of Theorem 3](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/old_publications_folder/cmr_ising.pdf#page=13).

Under those opposing boundaries write $b_z=\sum_{w\notin V}J_{zw}$ for the exterior coupling sum and $\Delta_z=m_z(h+b)-m_z(h-b)$. Conditional on unordered pairs and all internal bonds, active components have independent orientations of means $\tanh(2\sum_{z\in A} b_z)\ge0$. Consequently different components contribute nonnegatively to $ED_xD_y$. With $C^\pm=C(h\pm b)$,
$$
P_{\pm}(x,y\text{ in one active component in }V)
\le E_{\pm}D_xD_y
=\tfrac14(C^+_{xy}+C^-_{xy}+\Delta_x\Delta_y).
$$
By interpolating $h+s b$ for $-1\le s\le1$ and using (1),
$$
0\le\Delta_x\le 2\sum_z b_z C_{xz}(0)
\le 4rJ(4R)^r A e^{-c R}.
$$
Only sites at least $R$ from the core carry a nonzero exterior sum. Use $\Delta_y\le2$. Sum over both orientations and at most $(4R)^{2r}$ pairs of endpoints. The conditional probability of any core-to-shell path is at most $q_R=K(1+R)^{3r}e^{-cR}$ for a fixed $K$. This is uniform in the exterior spins and exterior uniforms. [The finite cycle check](check.py) tests the two orientation bounds separately over 16 pairs of boundary conditions.

**Step 2. Upgrade crossings to a volume tail.** Tile space by cores of side $R$. For a cubic torus of side $>6R$ divide each cyclic coordinate into intervals of lengths from $R$ through $2R-1$. Each enlarged core then lifts to a lattice box. Smaller tori have bounded volume at this fixed $R$. Call a core bad if the above path exists. Among $k$ cores at least $k/5^r$ have pairwise disjoint enlargements, by greedily discarding all cores within two index steps in every coordinate. Iterating the conditional bound gives probability at most $q_R^{k/5^r}$ that all $k$ are bad. The other selected events use only exterior spins and uniforms at each step. No independence of adjacent boxes is assumed.

A component larger than $(4R)^r$ forces every core it meets to be bad by following an internal path up to first contact with the shell. Those cores form a connected set and each contains at most $(2R)^r$ sites. There are at most $(2r)^{2(k-1)}$ connected $k$-sets containing the root core, by walking a spanning tree out and back. If $S_i\ge s>(4R)^r$, take a connected subset of $k=\lceil s/(2R)^r\rceil$ such cores containing the root. Choose $R$ once so that $(2r)^2 q_R^{1/5^r}<1$. The union bound now decays exponentially in $s$, which gives the claimed moment at sufficiently small $a$. Constants from this proof are conservative and deteriorate as $J$ approaches criticality. There is no conclusion here for frustrated couplings, arbitrary sparse graphs, correlated draws or criticality.

## Extension 2. Sharp sample complexity beyond the diagonal

Consider growing free cubic boxes with $d$ sites, a fixed known homogeneous $0<J<J_c$, and unknown site fields. The estimator receives the graph, couplings (equivalently all cross-ratios) and $2m$ independent spin configurations. There is no oracle for the unaries. Write $\operatorname{off}(C)$ for $C$ with zero diagonal. For small $t>0$, $0<\delta\le1/4$ and sufficiently large boxes, the minimax number of pairs for operator error at most $t$ with probability at least $1-\delta$ is
$$
\Theta_{r,J}\big(t^{-2}\log(d/\delta)\big)
$$
for either $C$ or $\operatorname{off}(C)$. The upper bound follows from Extension 1 and $\|\operatorname{off}(A)\|\le2\|A\|$. The issue's independent-site lower bound is correct for the full matrix with an unknown unary law. It becomes vacuous for the off-diagonal problem. The following proof uses a single connected graph throughout.

**Separation.** Start with all fields equal to 1. In alternative $i$ increase one field $h_i$ by $\eta\in(0,1]$. For any neighbor $j$,
$$
\partial_{h_i} C_{ij}=-2m_i C_{ij},\qquad m_i=EX_i.
$$
This follows by differentiating and using $X_i^2=1$. Along the interpolation $m_i\ge\tanh 1$ by monotonicity from zero field at the other sites. Also $C_{ij}\ge c_0>0$ uniformly. To see this, condition on all other sites. The conditional two-spin covariance is $4(e^{2J}-e^{-2J})/Z_{\rm pair}^2$, bounded below because both effective fields have magnitude at most $2+2rJ$. The two conditional means are increasing in the remaining spins and hence have nonnegative covariance by ferromagnetic positive association. The total covariance formula proves the bound. Alternative $i$ changes $C_{ij}$ by at least $a_0\eta$, with $a_0=2c_0\tanh 1$.

For a competing site $k$, monotone coupling conditional on $X_k=\pm1$ gives $|\operatorname{Cov}(X_iX_j,X_k)|\le C_{ik}+C_{jk}$ by $|xy-x'y'|\le|x-x'|+|y-y'|$. Differentiating $m_i m_j$ then gives $|\partial_{h_k}C_{ij}|\le2(C_{ik}+C_{jk})$. By (1), a packing of $M\ge c_1 d$ sites at a fixed sufficiently large mutual distance makes this at most $a_0/2$ for the other alternatives. Thus their off-diagonal covariances have pairwise operator distance at least $a_0\eta/2$, witnessed by a single entry. Take $\eta=6t/a_0$.

**Testing.** The log partition function has second derivative $\operatorname{Var}(X_i)\le1$ in the perturbed coordinate. KL divergence to the baseline for all observations is at most $m\eta^2$ by Taylor's formula. Decoding the nearest covariance and applying [Fano's inequality with a reference law](https://arxiv.org/abs/1901.00555) gives $m\eta^2\ge(1-\delta)\log M-\log 2$. Testing just the baseline against one alternative gives $m\eta^2\ge(1-2\delta)\log((1-\delta)/\delta)$ by binary KL data processing. Combining proves the rate. The hard subfamily uses fields in $[1,2]$. If all fields are supplied, even the exact covariance is a deterministic function of the input, so this statistical lower bound has no force.

### A rival matches the rate with the same information

Here is a constructive comparison including **unbounded** fields on the free subgraphs of Extension 1. With $n=2m$, parameterize each field by $z_i=\tanh h_i$. Estimate it by the scalar root
$$
0=\sum_{\nu=1}^n
\left[\frac{z_i+a_i^\nu}{1+z_i a_i^\nu}-X_i^\nu\right]+z_i,
\qquad
a_i^\nu=\tanh\left(\sum_{j\sim i}J_{ij}X_j^\nu\right).
$$
This is the conditional likelihood score in the field with one neutral pseudo-observation. The last term ensures an interior root. Let $B_0=2rJ$. Each fractional term has derivative in $z_i$ at least $e^{-2B_0}$. At the true $z_i$ the bracket is centered and bounded by 2 in magnitude. Hoeffding, a union bound and monotonicity give, with probability at least $1-\delta$,
$$
\|\hat z-z\|_\infty\le e^{2B_0}\left(\sqrt{8\log(2d/\delta)/n}+1/n\right).
$$

**Why this controls the whole matrix.** In this model $\|C(z')-C(z)\|_{\rm op}\le K\|z'-z\|_\infty$ for a dimension-independent $K$. Here are details since merely bounding each entry would lose a power of $d$.

* Pinning $X_k$ to either sign changes $m_i$ between the two laws by at most $K_1e^{-c\,{\rm dist}(i,k)}$. Use (1) on the graph with $k$ removed, interpolating the shifts on its neighbors. Enlarge $K_1$ to cover $i=k$. Distance here is ambient lattice distance.
* Put $H_\pm=E[(X_i-m_i)(X_j-m_j)\mid X_k=\pm1]$ using the unconditional means inside the product. Then
$$
\partial_{z_k}C_{ij}=\frac{1-m_k^2}{2(1-z_k^2)}(H_+-H_-).
$$
The marginal field at $k$ differs from $h_k$ by at most $B_0$, by comparing the two pinned partition functions term by term. The prefactor is at most $e^{2B_0}/2$ even as $|z_k|\to1$.
* Let $R$ be the diameter of $i,j,k$. If both $i,j$ are at distance at least $R/2$ from $k$, monotone coupling and the Lipschitz bound for the centered product give $|H_+-H_-|\le4K_1 e^{-cR/2}$. Otherwise $i,j$ are at least $R/2$ apart and at least one is at distance $\ge R/2$ from $k$. Each $H_\pm$ is a pinned covariance plus the product of the shifts of the two means. Apply (1) to the covariance (zero if either site is pinned) and the preceding pinning bound to the more distant mean. This gives the same exponential order, including repeated indices.
* Thus $\sup_i\sum_{j,k}|\partial_{z_k}C_{ij}|$ is finite uniformly, since the number of ordered pairs within diameter $R$ is at most $(2R+1)^{2r}$. Integrate on a line segment and bound operator norm by maximum absolute row sum.

It follows that the fitted covariance, computed exactly, achieves the same sample rate. The root calculation is local. Computing the fitted response to all directions may be expensive. In particular the experiment's transfer solution is exponential in width. The theorem concerns exact roots, with numerical root and solver errors to be added in applications.

**What banding already supplies.** [Cai and Yuan, Theorem 5](https://www.columbia.edu/~my2550/papers/latticecov.pdf#page=14) study operator risk on lattices with exponential decay, whereas [Bien, Theorems 1 and 5](https://arxiv.org/pdf/1606.00451#page=7) study Frobenius bounds under graph banding. A direct argument shows why the dimension dependence alone is weak evidence of a discovery. By (1), $\sup_h\|C(h)\|_{\rm op}$ is uniformly bounded, so integrating the second derivative of the log moment generating function along any tilt gives uniformly sub-Gaussian centered projections. Tile into cubes of side $l$ and retain sample covariance blocks for equal or adjacent cubes in the $\ell_\infty$ sense. Omitted entries have row sum $O(e^{-c'l})$ by (1). On each union of two adjacent cubes take a $1/4$-net of size at most $9^{2l^r}$. Squared projections of $w/\sqrt2$ have exponential tails. Scalar Bernstein and the net give operator accuracy $O(t)$ on all retained blocks with $m=O(t^{-2}(l^r+\log(d/\delta)))$ for $t<1$. A block row has at most $3^r$ retained blocks, so the same order of accuracy holds globally. Choosing $l$ proportional to $1+\log(1/t)$ matches logarithmic dimension dependence at fixed accuracy using geometry alone. The extra accuracy term in this argument is not a lower bound for all regularizers.

## Extension 3. A variance floor even for exact label integration

Fix the couplings and a deterministic direction $v$. Let $T_i$ be any estimator of $\mu_i=(Cv)_i$ using two independent spin configurations and parameter-independent auxiliary randomness, unbiased for **every** field in an open set. Then
$$
\operatorname{Var}T_i\ \ge\ \mu_i^2\left(\frac{2}{1-m_i^2}-1\right).
\tag{2}
$$

For binary spins the unordered pairs are equivalent to $S=X+Y$. The conditional law given $S$ is field-free, and $P_h(S=s)\propto c_s e^{h^\top s}$ with $c_s>0$. If a function of $S$ has zero expectation throughout an open set, multiply by the normalizer and $e^{2\sum_i h_i}$ to obtain a polynomial in $e^{2h_i}$ vanishing on an open set. Every coefficient must vanish. This proves completeness directly. The [Lehmann–Scheffé argument](https://people.math.ethz.ch/~geer/mathstat.pdf#page=59) now forces $E[T_i\mid S]=E[(Hv)_i\mid S]$ for every such estimator. This common projection vanishes when $X_i=Y_i$. Its nonzero event has probability at most $(1-m_i^2)/2$. Cauchy–Schwarz and the variance decomposition prove (2).

The same proof works for a fixed subset of readouts, and for averages over disjoint independent pairs divide the bound by $m$. In particular, away from the support of $v$ a diagonal replacement is irrelevant. With the full response vector of interest restricted to sites $A$ having a nonzero total signal, the relative squared risk has lower bound
$$
\frac{\sum_{i\in A}\mu_i^2(2/(1-m_i^2)-1)}
     {m\sum_{i\in A}\mu_i^2}\ge 1/m .
$$
This rules out rescuing a poor fixed-draw result just by tuning repeat counts or integrating larger subgraphs within each pair. The bound assumes unbiasedness over fields and disjoint independent pair contributions. It does not cover biased methods, pooling draws, using the unaries, or selecting the readout from the same data. The fitted estimator below both pools and incurs finite-sample bias. At fixed finite dimension and true zero fields, the exact fitted covariance even has squared risk $O(n^{-2})$ as $n$ increases. Global spin reversal makes its first derivative at zero vanish, analyticity gives a quadratic local error, and the root tail bound gives a fourth moment $O(n^{-2})$ with exponentially small probability of leaving a fixed neighborhood. No dimension-uniform constant is asserted for this last illustration.

## Downstream test on a spatial count map

**Query.** A district's estimated exposure is revised uniformly on the log scale. How does each *other* cell's posterior probability of being in the high-rate class change? Use a free $10\times32$ grid of spins with interaction $Jx_i x_j$. Given a spin, the count is Poisson with mean $E_i\lambda_{x_i}$, with $\lambda_-=2,\lambda_+=3$. For zero-based coordinates, $E_i=.75+.05((3x+5y)\bmod 11)$. One fixed synthetic map uses two high-rate regions defined in [the generator](experiment.cpp) and independent Poisson noise. The posterior field is
$$
h_i=\tfrac12\big(y_i\log(3/2)-E_i\big).
$$
For $2\le x\le6,\ 9\le y\le18$ set $v_i=-E_i/2$, and zero elsewhere. This is the derivative of the field with respect to the district log exposure. The answer is $Cv/2$ for high-class probabilities. We score $\|(\widehat{Cv}-Cv)_A\|^2/\|(Cv)_A\|^2$ over the 270 sites outside the district. The factor of two cancels. Full-vector results are also saved. With $J=0$ the outside signal vanishes and we check absolute error.

**Design.** For each coupling generate 64 independent blocks of 256 posterior draws, shared within a block. Factor the row transfer into ten binary kernels. The forward pass saves the conditional probability of each previous bit given the other current bits at that stage. Sampling the last row then undoing the kernels in reverse order gives independent posterior draws in ideal arithmetic. The exact reference differentiates the two scaled transfer passes in direction $v$ and uses the quotient rule for row marginals. [The audit](check.py) also checks all 1,280 coordinates by centered differences and recomputes an outside weighted response from scratch by propagating four moments in a single forward pass with Walsh transforms. The latter uses the eigenvalues $(2\cosh J)^{10}\tanh(J)^{|s|}$ of the row kernel.

A separate [exhaustive fixture](tiny.txt) compares all 512 states of a $3\times3$ model against directly normalized Boltzmann weights. Its columns give the coupling, maximum sampling probability error and maximum response error. Across four couplings the respective maxima were below $3.5\times10^{-17}$ and $1.2\times10^{-15}$. It evaluates the probabilities of the backward sampling decisions directly.

**Information and tuning.** Only the sampling and reference code and the separately labeled exact comparator see true fields. All statistical methods receive the same draws, graph, couplings and specified $v$. No pilot searches or tuned selections were made. Single passes and the original study's four-forest and sixteen-exchange settings are reported separately. Bond repetitions use fresh auxiliary draws, fixed row order and a common graph within each pair. The graph methods all use the unbiased pooled sample variance on the diagonal, which requires no fields and has no effect on the primary query. The [original code for exchange and forest](forest.hpp) is copied unchanged from the earlier study.

* **Score** uses the conditional equations in Extension 2, one neutral pseudo-observation and 32 bisections on $h_i\in[-8,8]$. The bracket contains the root at these couplings and sample size. It differentiates the transfer solution at the fitted fields with $v$ fixed. The score derives from [Besag's pseudolikelihood](https://doi.org/10.2307/2987782). The fields are estimated jointly from the entire sample with separate equations per site.
* **Bethe** plugs the empirical means $m_i$ into [Nguyen and Berg, equations 8–12](https://arxiv.org/pdf/1112.3501#page=4). Write $d_i=\sqrt{1-m_i^2}$, $u=1-\tanh(2J)m_im_j$, $b=\tanh(2J)d_i d_j$ and $\rho=b/(u+\sqrt{u^2-b^2})$ per edge. This solves the edge odds ratio at the specified means. Start $A=I$, add $\rho^2/(1-\rho^2)$ to both diagonal entries and $-\rho/(1-\rho^2)$ to both off-diagonals. Return $\operatorname{diag}(d) A^{-1}\operatorname{diag}(d)v$ by banded Cholesky. A pivot at most $10^{-12}$ triggers the score method with both costs charged. No fallback fired.
* **Exact** directly solves the known-field problem. It is the strongest practical control here. Such an oracle would invalidate the unknown-field minimax question.

### Results and costs

Mean relative squared loss, with a block standard error in parentheses. The variance floor is evaluated at exact means and responses with $m=128$. It applies to the graph rows on the outside region. A zero value for Exact is by construction, with separate verification of the reference.

| Estimator | $J=.12$ | $J=.28$ | $J=.38$ |
|---|---:|---:|---:|
| Exchange ×1 | .18765 (.00673) | .10456 (.00343) | .08183 (.00280) |
| Forest ×1 | .05506 (.00265) | .05305 (.00235) | .05112 (.00218) |
| Exchange ×16 | .05834 (.00185) | .05872 (.00283) | .06084 (.00253) |
| Forest ×4 | .03649 (.00140) | .04252 (.00172) | .04731 (.00240) |
| Two-draw floor | .00948 | .00972 | .01027 |
| Bethe | .00283 (.00012) | .01283 (.00043) | 1.12873 (.03103) |
| Score | .00278 (.00012) | .00368 (.00016) | .00571 (.00028) |
| Exact, fields supplied | 0 | 0 | 0 |

At $J=.28$ paired differences were $.01620\pm.00178$ for exchange ×16 minus forest ×4, and $.03883\pm.00169$ for forest ×4 minus score. Score's observed mean lies below the floor by more than three block standard errors at every interacting setting. This is sampling evidence on one count map. Equation (2) is an exact statement about expected risk in its stated class. The simulation does not establish a general risk bound for score. With *exact* means Bethe's outside error at .38 was 1.240, so successful factorization can hide severe approximation error. The zero-coupling control gave outside squared errors below $10^{-10}$ throughout.

| Mean milliseconds per response, including input and any sampling | .12 | .28 | .38 |
|---|---:|---:|---:|
| Exchange ×1 | 3.44 | 3.41 | 2.41 |
| Forest ×1 | 4.07 | 4.16 | 3.17 |
| Exchange ×16 | 7.82 | 8.94 | 7.94 |
| Forest ×4 | 6.30 | 7.11 | 6.23 |
| Bethe | 2.75 | 2.69 | 1.70 |
| Score | 5.69 | 5.66 | 4.74 |
| Exact, fields supplied | 1.87 | 1.89 | 1.99 |

Timing charges input construction once per method at its measured cost, sampler setup and all 256 draws to every statistical method, then its actual estimation including fitting. Execution order rotates. Scoring, output, compilation, random-engine initialization for shared draws and destruction of shared data are excluded. [The summary](summary.txt) separates the stages. For instance with cached draws at .28, Bethe took 58 µs, score 3,034 µs and forest ×4 4,485 µs. This is a fixed-draw comparison with measured costs on a shared machine. A full rebuild and rerun reproduced all recorded losses and the reference exactly, with timing columns excluded. No equal-time extrapolation or general speedup is claimed. At each tested coupling Score had both smaller mean loss and lower measured total cost than forest ×4. Single-pass forest was cheaper than Score.

**Scaling matters.** For $d$ sites and $M$ edges, a full exchange product costs $O((d+M)\alpha(d))$ using union-find. For a forest the same bound applies per pass, followed by two linear tree sweeps. With conditional opening probabilities bounded by $p<1$, after each pass only contracted chords can reintroduce cycles. The expected residual cycle rank is at most $M p^k$ after $k$ passes. Summing $\min(1,Mp^k)$ plus the final pass gives $O(1+\log(1+M)/(1-p))$ expected passes. The transfer and sampler setup cost $O(d\,2^W)$ at width $W$, with $O(d\,2^W)$ storage here for the reverse kernels. Each additional draw costs $O(d)$. For bounded degree, Score adds $O(nd)$ fitting work at fixed precision to the exponential solve. Bethe costs $O(nd+dW^2)$ with the implemented banded factorization. The strip deliberately allows a gold standard and a strong same-information rival. A full-size three-dimensional volume could reverse the computational ranking.

## Priority and decision

* **Correctness.** Accept the conditional projection and concentration proof under the stated independence, boundedness and tail hypotheses. The lattice extension supplies a nontrivial setting in which the tail hypothesis follows. Neither the finite simulation nor its one direction measures the operator tail. Near criticality this proof offers no practical numerical sample size.
* **Priority.** [Chayes, Machta and Redner](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/old_publications_folder/cmr_ising.pdf) already give the two-copy field representation, light bonds and boundary comparison. [Hasenbusch, equations 2–5](https://arxiv.org/pdf/1512.02491#page=3) gives the direct connected-correlation estimator and [Assaraf and Chevreau](https://arxiv.org/abs/2502.06578) generalize exchange estimation. [Yasuda and Uchizawa](https://arxiv.org/abs/2009.02165) integrate regions conditional on neighboring spins, a related route requiring conditional model access. The more defensible contributions are the stopping rule, the uniform light-cluster volume argument tied to operator risk, the connected off-diagonal lower bound and the limit of disjoint pairing. Their ingredients are classical. I did not establish priority for the combination, particularly the step from conditional crossings to a volume tail.
* **Usefulness.** Forest integration preserves unbiasedness and can save bond noise when posterior draws are expensive and exact inference is infeasible. It loses here to using the draws jointly. The issue's practical criterion of a 10% risk reduction over the strongest competitor fails on this count experiment. This is a synthetic strip with independent draws, no mixed variables, and no real-model validation.
* **Publication fit.** Pursue for a specialist venue in Monte Carlo or computational statistics, centered on the sample complexity and the pairing limitation. A leading-journal argument would need evidence of a practically meaningful advantage on hard graphs or a stronger complexity result separating feasible methods. The sharp sample rate alone is shared by the existing exchange estimator.
* **Single next experiment and falsifier.** On a held-out wide three-dimensional spatial count volume where transfer is infeasible, predefine an exposure change, establish an independently validated response, and compare optimally allocated forests with repeated exchange and a fitted-field solver using the same elapsed budget, including tuning, sampling and failed solves. Use independent replicas and account for serial dependence. If the upper confidence limit for the forest-to-best-rival risk ratio cannot be brought below 0.90, retire the practical superiority claim. Keep the statistical results separate.

## Reproduction

The saved audit took about 2.4 seconds here with Python 3.14 and uses only the standard library. It raises on a broken reference, incorrect finite examples, missing blocks, reversed paired conclusions or loss of the observed separation from (2). For full reproduction, run in this directory with a C++17 compiler and Python 3.10 or later. The recorded compiler was GCC 16.2.1. The program is single-threaded. It stores one block of samples and row messages at a time. Pseudorandom seeds are in [the program](experiment.cpp).

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$PWD"
g++ -std=c++17 -O3 -Wall -Wextra -pedantic -DTINY_CHECK experiment.cpp -o tiny21
./tiny21 > tiny.txt
g++ -std=c++17 -O3 -Wall -Wextra -pedantic experiment.cpp -o run21
./run21 audit > reference.csv
./run21 > blocks.csv
python3 -B check.py > summary.txt
```
