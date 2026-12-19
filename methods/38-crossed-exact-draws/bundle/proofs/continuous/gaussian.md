# Exact crossed logistic draws under Gaussian-generated effects

[Core construction](README.md) · [All-outcome safeguard](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes) · [Band operations](bands.py) · [Checks](checks.txt)

**Scope after review.** The [band analysis](../bands-review/README.md) proves the stated tests require $\log g>30396$ and the original acceptance is below $\exp(-e^{7464})$. This is an existence and growth-rate result. The [perfect Gibbs review](../perfect-review/README.md) addresses exactness on the exceptional inputs. For restricted data with finite acceptance bounds see the [rare corrections](../sums/README.md).

## 1. Statement

The [complete-array proof](README.md) assumed a fixed bound on every fitted effect. Independent normal effects violate that condition as the array grows. The extension below replaces one tree on each side by a separate tree on each occupied interval of width one. The envelope becomes less restrictive for large effects. Crucially, large-effect directions cost little *in total volume* even when the most extreme observation moves outwards.

Use the same model with standard normal priors, complete observation, independent Bernoulli responses given the effects and sign reversed on the column coefficients. One binary observation per cell suffices. There is a single algorithm with these properties in ideal real arithmetic.

1. For **every** binary response array it returns independent draws from the full posterior. All data enter via margins. It need not know the generating coefficient distribution.
2. Suppose the generating effects are independent within each of the two populations, each population consisting of iid centered normals of any fixed finite variance. Alternatively take fixed effects with uniformly bounded logits. Starting with the raw array, **expected** work for $m$ independent outputs, over data and the sampler, is $O(g^2+mg)$. Working space after the data are streamed is $O(g)$. Constants may depend on the generating laws. The posterior model is unchanged, including if its specified prior differs from the generating law.
3. On a set of data of probability $1-O_A(g^{-A})$ for each fixed $A$, the main sampler passes its deterministic tests, has conditional acceptance bounded away from zero and costs $O(g)$ expected work per returned vector after setup. It makes a full likelihood comparison with probability $O(1/g)$ per outer attempt. Different fixed constants in the proofs can be used for different $A$.

The proof of claim 1 on exceptional data uses only the slow all-data perfect sampler in [Sections 2–3 of the independent study](../rectangle-review/README.md#2-a-scalar-update-that-is-exact-and-almost-a-common-quantile). The accelerated continuous-signal theorem from that study is unnecessary. The slow algorithm can use **direct** neighbor sums in every scalar step, with expected work $O(g^3\operatorname{polylog}g)$ per vector, for all data. Its unconditional contribution here is small. A naive exact fallback such as prior rejection would not suffice.

This is an asymptotic result about the amount of arithmetic. The numerical size of the constants in this written construction is a serious limitation.

## 2. Conditions and the level bands

Use the notation of the core proof. Given a mean-zero center $c$ with $\|\nabla V(c)\|_\infty\le1$, split each family by sign and the integer $b_i=\lfloor|c_i|\rfloor$. Use either side consistently at zero. Put
$$
 v_i=e^{b_i+1},\qquad D_* = 2+\frac1g\sum_i v_i^{256}.
$$
We will require $D_*=O(1)$ in the analysis. **Compute the actual value** for all envelope constants in the algorithm. It need not be bounded by a fixed input parameter. The integer bands can be found by successive comparisons to integers since the center search below is confined to a logarithmic box.

On each nonempty band of size $n_b$ and weight $v_b$ apply the operator (3) of the [core proof](README.md#3-a-bounded-trace-operator-on-a-sorted-list) on this band alone, replacing $g$ by $n_b$, using the band interval of width one, and multiplying the entire operator by $1/v_b$. Take $B$ to be the block sum of the resulting operators, $\mathcal B(y)=y^\top B y$. Then
$$
 0\prec B\preceq I,\qquad \operatorname{tr} B\le 20/(e-1)<20,\qquad
 B|_b\succeq \frac{1}{4 v_b n_b}I .
$$
Each block before scaling has trace at most five, and at most four blocks occur at each absolute level. The norm bounds by five for the block projection operators and $(I+\Lambda B)^{-1}$ still hold in each $\ell^q$ norm, even with arbitrary constant positive norm weights per band. This follows by the same telescoping proof separately on each block. Total traversal cost is linear because $\sum_b n_b=2g$.

In the rest of the proof all constants that depend on $D_*$ alone are bounded for $D_*$ in a bounded interval. A bandwise function $f$ of the individual center value with absolute and Lipschitz bounds $A_b,L_b$ within each occupied band satisfies
$$
 \left|\sum_i f(c_i)y_i/\sqrt g\right|
 \le \left(\sum_b\frac{n_b v_b}{g}(A_b+3 L_b)^2\right)^{1/2}
      \sqrt{\mathcal B(y)} .                                             \tag{G1}
$$
This is (4) of the core proof with half-width $1/2$, rescaled and combined by Cauchy–Schwarz. Within each family the function may depend on the other family.

## 3. Conditioning and smooth factors

The diagonal entries $h_i=D_{ii}/g$ now satisfy
$$
 \frac{\alpha}{v_i}\le h_i\le \frac{\beta}{v_i},
 \qquad \alpha=(4D_*)^{-1},\quad\beta=e D_* .
$$
Indeed $w_{ij}=p'(c_i-c_{g+j})$ lies between $1/(4v_i v_{g+j})$ and $e\,v_{g+j}/v_i$, and obeys the reversed upper bound as well. In each family the average of $1/v_i$ is at least $1/D_*$. These estimates hold for the function $h(t)$ on the entire band if one center in that family is varied, since the opposite family is fixed. Also $|h'|\le h$.

In the notation of (2) we still have $M\succeq d I$ with $d=\alpha/(4D_*\beta^2)$. In fact $w_{ij}\ge h_i h_{g+j}/(4\beta^2)$. Both sums $\sum_{\rm row}h_i=\sum_{\rm col}h_i=H$ are equal and $H\ge g\alpha/D_*$. For $z\perp u$ write $t_i=z_i/\sqrt{g h_i}$. Then $\sum h_i t_i=0$. Expanding the quadratic gives
$$
 \sum_{ij} h_i h_{g+j}(t_i-t_{g+j})^2
  = H\sum_i h_i t_i^2 +2\left(\sum_{\rm row} h_i t_i\right)^2
 \ge (H/g)\|z\|^2.
$$
The null coordinate is still given curvature one by the prior.

### A summable separable expansion with no common logit bound

Put $s_i=\tanh(c_i/2)$ and $M_{q,r}(z)=g^{-1}\sum_i v_i^r |z_i|^q$. Write $J_1(z)=\sqrt{\mathcal B(z)}$ and $J_q(z)=M_{q,20}(z)$ for $q\ge2$. For the exact kernel expansion (5) in the core proof we now have (6) with a different constant and the tail factor
$$
 \tau^{d'}\quad\text{replaced by}\quad (1+d')^{-3}.                    \tag{G2}
$$
In particular the sum over refinements is still finite independently of the most extreme fitted logit.

Here are explicit bounds. With power $j\le5$, predictor degree $q\le5$ and expansion order $l\ge0$, the individual factor is
$$
 (1\pm s)^j s^l h^{-q/2}.
$$
Throughout a band $|s|\le1-1/v_b$, and $|ds/dc|\le1/2$. For all $l\ge0$,
$$
 (1-1/v_b)^{\max(l-1,0)}
 \le C_{12}\frac{v_b^{12}}{(1+l)^{12}},\qquad C_{12}=3\cdot 12!.
$$
For example $(1-\xi)^l\le e^{-l\xi}$, and for $l\ge1$ use $e^{(l+1)/v_b}\ge ((l+1)/v_b)^{12}/12!$. The multiplier $e^{2/v_b}$ is less than three since $v_b\ge e$. By the product rule both the absolute and the first derivative bounds are at most
$$
 C_f v_b^{15}(1+l)^{-11},\qquad C_f=2^5\cdot12\cdot\alpha^{-5/2} C_{12}.
$$
For $q=1$ the weighted sum is bounded by (G1) with factor $4C_f\sqrt{D_*}(1+l)^{-11}$. For $q\ge2$ directly sum in absolute value using $g^{1-q/2}\le1$ and the weight $v_i^{20}$. The powers of $v_b$ in (G1) cost at most 31. Finally $\binom{l+j-1}{j-1}\le5^4(l+1)^4$ and $\sum_{l\ge d'}(1+l)^{-18}\le2(1+d')^{-17}$. Thus in (6) one may take
$$
 C_{r,e,f}=2\cdot5^4 C_r(4C_f\sqrt{D_*})^2
$$
for $2\le r\le5$, and use (G2). No uniform power series expansion at $|s|=1$ is assumed.

## 4. Inverse bounds and the cubic

We give details because taking maxima over all $2g$ coordinates in the old proof would give a divergent volume bound. All symbols in (7)–(10) below refer to the core proof. We continue to use $\alpha,\beta,d$ above instead of a uniform positive lower bound on $h_i$.

* **Tree energy.** The $T$ part of (7) follows from (G2) at $d'=0$. The part $uu^\top$ follows from (G1) since $\sqrt g\,u_i=\sqrt{h_i}/\sqrt{2H/g}$ has function and derivative bounds at most $\sqrt{D_*/\alpha}$ on both families. Finally $G\preceq\operatorname{diag}(v_i/(g\alpha))\preceq(4D_*/\alpha)B$ by $n_b v_b^2/g\le D_*$. In (7) take $C=2 C_{2,1,1}+16 D_*^2/\alpha+4D_*/\alpha$. The choices $\Lambda=1+C+C^2/d$, $S=I+\Lambda B$, $b_0=\Lambda/(1+\Lambda)^2$ of the core proof still give (8) with $\log\det S\le20\Lambda$ and the second estimate of (9) with $C_D=\Lambda+C/d$.
* **Coordinatewise inverse.** Every entry of $M-I$ is bounded in absolute value by $C_E\sqrt{v_i v_j}/g$ with $C_E=4D_*/\alpha$. This follows separately for $T,uu^\top,G$. Thus
$$
 |(M^{-1}t-t)_i|\le C_E\sqrt{D_*}\sqrt{v_i}\|t\|_2/(d\sqrt g).
$$
For $z=M^{-1}S^{-1}b$ with $b$ clipped at $t_0=g^{1/12}$ this implies $|z_i|\le C_\infty\sqrt{v_i}t_0$, $C_\infty=5+2C_E\sqrt{D_*}/d$. It also gives
$$
 M_{4,40}(z)^{1/4}\le C_z M_{4,40}(b)^{1/4},\qquad C_z=5+2C_E D_*^{3/4}/d .
$$
Indeed $S^{-1}$ is contractive in Euclidean norm and has norm at most five for the weighted fourth norm. Also $\|b\|_2/\sqrt g\le2^{1/4}M_{4,40}(b)^{1/4}$, and the coordinatewise error uses at most the average of $v_i^{42}$.
* **Gradient.** Let $U=M_{4,40}(b)$. For any $x$,
$$
 |\partial_i C^{(3)}(x)|\le
 \frac{C_3\sqrt{v_i}}{\alpha^{3/2}\sqrt g}\left(v_i|x_i|^2+M_{2,1}(x)\right).
$$
Squaring and summing gives a norm bound $C_G M_{4,40}(x)^{1/2}$ with $C_G=C_3\sqrt{2+4D_*}/\alpha^{3/2}$ since $M_{2,1}^2\le2M_{4,40}$. Consequently replacing $z$ by $b$ in the cubic costs at most $C_G C_z^2 C_D\sqrt{\mathcal B(b)U}$. The mixed cubic at $b$ has the same bound as before with $M_4(b)$ replaced by $U$, using $M_{2,20}^2\le2U$. The fourth-power term is at most $8\alpha^{-2} C_z^4 U$.

For the conjugate Taylor remainder use the **uniform** constant $C_0=2$. In the fourth derivative expression $w^4[2/r^3+2/(1-r)^3]$ at the intermediate probability $r$, we have $r\ge p/2$, $1-r\ge(1-p)/2$ for a shift of absolute size at most $w/2$. Multiplication by $w^4=p^4(1-p)^4$ cancels both singularities, giving a bound of $32$ before division by $24$. Require the finite test $2C_\infty(\max_i v_i)t_0/\sqrt{g\alpha}\le1/2$. By (9) in the modified form it ensures the dual shifts satisfy this condition. It holds eventually since $\max v_i\le(gD_*)^{1/256}$.

The same Young inequality now gives (10) with quartic term $C_* U$. Use $C_4'=C_G C_z^2 C_D+C_{3,2,1}+C_{3,1,2}$ and $C_*=8 C_0 \alpha^{-2}C_z^4+(C_4')^2/(2b_0)$. The sign and value of $\kappa_i$ are unchanged. The tail cross term is still absent because $z$ is chosen in the dual quadratic form.

## 5. Sampling, exact decisions and worst-case safeguards

The scalar envelope is (11) in the core proof, with quartic coefficient $C_* v_i^{40}/g$. The score tilt satisfies $|l_i|\le(1+5\Lambda)\sqrt{v_i/(\alpha g)}$ because the transformation $S$ acts on one band at a time. Also $|\kappa_i|\le C_3 v_i^{3/2}/(6\alpha^{3/2})$. Require the finite tests
$$
 |l_i|\le t_0/2,\qquad
 |l_i|t_0+|\kappa_i|t_0^3/\sqrt g+C_*v_i^{40}t_0^4/g\le1
 \quad\text{for all }i .                                                  \tag{G3}
$$
They hold eventually for bounded $D_*$ by the maximum bound above. They ensure all coordinate generation costs are uniformly bounded, including conditional on difficult data whenever the tests pass. Indeed on the box the factor relative to the standard normal is between $e^{-1}$ and $e$, and the Gaussian proposal mass and the two exponential-tail masses are bounded absolutely.

For bounded $D_*$ and fixed moment order $q$, integration of the same central expansion and tails as in Section 7 of the core proof gives
$$
 Z_i=1+O(v_i^{40}/g),\qquad |E y_i|=O(v_i^{3/2}/\sqrt g),\qquad
 E|y_i|^q=O_q(1).
$$
For the mean bound, pair $t$ and $-t$ on the central interval. The even term cancels, leaving the two odd terms times a bounded exponential. Tail contributions are exponentially small in $g^{1/6}$. The mass product stays bounded above and the mean vector has bounded Euclidean norm. The target Jensen argument now uses $\operatorname{tr} B\le 20$ and $\operatorname{Var}(\Delta_{ij}(SY))\le C(v_i+v_{g+j})/g$ under standard normal $Y$. The sum of the squares of these variances is bounded. This proves positive constant outer acceptance conditional on bounded $D_*$ and the deterministic tests.

For the comparison (13), replace $a$ by $\alpha$, $M_6$ by $M_{6,3}$, $\tau^{d'}$ by $(1+d')^{-3}$ and the other constants and $J_e$ as in Section 3 above. The first replacement uses $(g h_i)^{-3}\le v_i^3/(\alpha g)^3$. On each band $S$ has bounded $\ell^q$ norm, so under the product proposal
$$
 E M_{6,3}(Sy)=O(1),\qquad E M_{e,20}(Sy)^2=O_e(1)
$$
by Jensen and the average bound for $v_i^{40}$. Also $E\mathcal B(Sy)=O(1)$. Take $d_*$ to be the first integer with $(1+d_*)^3\ge g$. Since $\sum (1+d')^{-3}$ converges, the proof of expected linear arithmetic is unchanged. For all passing inputs, regardless of $D_*$, one attempt takes at most $O(g^2)$ work in expectation by the deterministic refinement limit and (G3). No estimate of the acceptance constant enters the algorithm.

**Safeguard.** For each output allow at most $g$ complete vector attempts. If all fail, or setup fails any check, invoke the independent all-data sampler. The division is by complete attempts, never by time spent. At each attempt the accepted sublaw is a constant times the posterior, so conditioning on its being the first success does not bias the value. Failure leads to the same target via fresh randomness. For bounded $D_*$ satisfying the tests, all failures together have probability at most $(1-c_*)^g$ for a fixed $c_*>0$. For every array the combined expected work per output is $O(g^3\operatorname{polylog}g)$.

### Why the slow safeguard can be polynomial

Here is the specific input used from [the perfect sampler proof](../rectangle-review/README.md#3-perfect-sampling-for-all-outcomes). Each single-site conditional has log density $-z^2/2+kz-\sum A(z-b_j)$ with curvature between 1 and $1+g/4$ in magnitude. Its quantile changes by at most $g$ over arbitrary neighbor vectors, and by at most $\rho \|b-b'\|_\infty$, $\rho=2g/(2g+4)$, for finite perturbations. The latter follows by comparing log derivatives after a shift, using $p'\le1/4$. The scalar construction brackets a central interval by polynomial upper and lower densities with explicit tail tangents. It uses exact conditional draws, with an input-independent common event putting them within $(2g+2)^{-9}$ of the same-uniform quantiles. The [full scalar proof](../rectangle-review/README.md#21-a-computable-sandwich) needs only direct neighbor sums and elementary calculations.

A block of $O(g\log g)$ systematic bipartite Gibbs sweeps couples an arbitrary starting point and a zero-started reference to within $(2g+2)^{-4}$ on the common event. A final exact common-part step makes the two outputs equal on a flag of probability at least $1/2$ independent of the starting point. The failed blocks are retained. The successful kernel is $p\nu$ and the remaining kernel is $(1-p)R$, so invariance gives $\pi=\sum_{j\ge0}p(1-p)^j\nu R^j$. Return the state immediately **before** the second flagged block. The mean number of blocks is at most four. Each uses $O(g^3\operatorname{polylog}g)$ arithmetic in expectation by direct sums. This argument needs exact block transitions and the common-event construction. It cannot be replaced by simply stopping two numerical chains when a distance is small.

## 6. Center search and probability of a failed test

Use $K_g=\max(1,\log(g)/32)$ and run the center algorithm of Section 9 of the [core proof](README.md#9-finding-a-center-from-the-data) on this box. Stop and use the safeguard if (1) fails with $H_0=1$, if the dual shift test fails or if (G3) fails. The minimum weight on the box is at least $e^{-2K_g}/4$, of order $g^{-1/16}$. The geometric factor $\tau=\tanh(K_g/2)$ **in the center search only** satisfies $1-\tau^2\ge e^{-K_g}$. Thus the number of gradient iterations is $O(g^{1/16}\log g)$, the expansion cost in terms per gradient is $O(g^{1/32}\log g)$ and the center stage takes $O(g^{1+3/32}\log^2g)$ operations. Store only current series powers, the gradient, the centers and the projected vector. The setup including the exact cell pass costs $O(g^2)$ for every input.

To bound failure probability take the true mean-zero representative $\theta^0$. For a Gaussian generator the maximum of the original absolute effects exceeds $K_g/4$ with probability smaller than every inverse polynomial for sufficiently large $g$, by the Gaussian tail and a union bound. Mean removal then gives $\|\theta^0\|_\infty\le K_g/2$. For fixed bounded true logits this holds for all large $g$. Also
$$
   \frac1g\sum_i e^{256|\theta_i^0|}\le C_0
$$
except with probability $O_A(g^{-A})$ for each fixed $A$, for a fixed finite $C_0$ depending on the generating distributions. Before centering the summands have finite moments of every fixed order. Expand an even centered moment of the average within each family. Singleton terms vanish, so the $2q$th moment is $O_q(g^{-q})$. Apply Markov at a fixed positive distance from the mean. Centering costs at most a constant factor since the sample means are bounded with the same probability. No independence across the two family averages is required.

Conditional on these generating values, Hoeffding's inequality and a union bound give $H=\|\nabla V(\theta^0)\|_\infty\le g^{3/4}$ except with probability $O_A(g^{-A})$. The continuation estimate in the core proof, now with the box lower weight $a_g=(e^{K_g}+e^{-K_g})^{-2}$, gives
$$
 \|\theta^*-\theta^0\|_\infty
 \le C H/(g a_g^2)=O(g^{-1/8}).
$$
This excludes a first exit, as before. The approximate gradient iteration gives Euclidean error at most $g^{-2}+O(g^{-5/2}/a_g)$ to the mode. Consequently $\|\nabla V(c)\|_\infty\le1$ eventually and $\|c-\theta^0\|_\infty\le1$. This implies $D_*\le 2+C_0 e^{512}$. Although extremely loose, this bound is independent of dimension. It ensures the remaining tests eventually pass.

On those data the expected cost per output is $O(g)$ including the exponentially unlikely safeguard. On the complement take the worst-data polynomial expectation proved above, multiplied by $O_A(g^{-A})$ with $A=5$, for example. This proves the claimed unconditional arithmetic bound. Linearity of expectation suffices for $m$ outputs sharing the same margins.

### Exact checks of the tree operations

The [operator code](bands.py) uses the variant of band width $\log 2$ and $v_b=2^{b+1}$. These weights are rational, so the filtering and inverse identities are exact for rational inputs in these units. Every bound above remains valid with $\operatorname{tr} B\le20$ in place of $20/(e-1)$, since $\sum_{b\ge0}2^{-b-1}=1$, $\log 2<1$, and $e^{2/v_b}\le e<3$. The [checker](check.py) verifies the weighted domination, trace and exact forward and inverse actions on finite lists. It is not a full implementation of the perfect sampler.

## 7. What remains

The most sensitive arguments are the summable feature expansion in the tails, the fourth-norm bound for the inverse under band weights, and the exactness and work of the all-data safeguard. No independence of the response margins is needed. The method is a theorem for a known fixed model and exact arithmetic. The rough exponential moments in its constants rule out a useful numerical dimension threshold for routine data. Neither a practical implementation nor a variable-precision cost bound follows.

A proof with smaller constants, efficient verified arithmetic or more general sparse designs would materially strengthen the project. The references and original ingredients are described in [the core proof](README.md) and [the all-data sampler](../rectangle-review/README.md). Independent proof and publication priority checks are still appropriate.
