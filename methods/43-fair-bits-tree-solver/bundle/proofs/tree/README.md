# A deterministic calculation and a sampler within twelve bits of the limit

[Bit lower and upper proofs](frontier.md) · [Integer implementation](tree.py) · [Arithmetic analysis](arithmetic.md) · [Check program](check.py) · [Saved transcript](checks.txt)

**Later results.** A [second decoder](../radial/README.md) reaches the exact cap. The [independent review](../tree-review/README.md) tightens the evidence bound. The [continuous extension](continuous.md) computes all univariate distributions without any random tape. The [information review](../cap-review/README.md) independently checks the lower limit.

## 1. What the calculation delivers

An effect at each vertex has an independent standard normal prior. A conditionally independent Bernoulli observation on each edge $e=ij$ of a **forest** has log odds
$$
     \gamma_e+\sigma_{ei}X_i+\sigma_{ej}X_j,\qquad\sigma_{ei},\sigma_{ej}\in\{-1,1\}.
$$
Known offsets can differ by edge. Every response vector is allowed. Set $h=2^{-40}$ and report $R(X)_i=\lfloor X_i/h\rfloor$. The implemented domain is $1\le n\le2^{20}$, offset multiples of $h$ with absolute value at most $2^{20}$, and $1\le B\le64$ requested independent draws. Let $D=Bn$. The large finite example has $D=67\,108\,864$ scalar outputs.

**Proposed finite theorem.** In exact integer arithmetic the reference computes the log probability of the observations with absolute error below $2^{-95}$, with no simulation. It also generates a reported batch with unconditional joint TV below $10^{-6}$ from $(R_\#\pi)^{\otimes B}$, using at most
$$
                 \min\{43D+128,\ 2\,821\,772\,556\}
$$
independent fair bits. At full size this is **12 bits above the minimum**, measured over the entire output, even allowing a separate unlimited table for each forest. The minimum follows from [a separate theorem](frontier.md) for all strongly log-concave densities, since this class includes the empty forest. The information lower bound does not apply to every particular input. The output comparison is with equally reported independent draws. The continuous unrounded law is singular to a finite-bit report.

There is one deterministic elimination followed by one conditional draw per coordinate in parent-first order. No mixing estimate enters. Arithmetic and memory constants in this proof program are large. We have **not** run the maximum input size. A near-optimal bit count says little about elapsed time. The [ordered Gibbs alternative](../sweep-review/README.md) takes a larger bit budget and uses much cheaper scalar calculations. The [perfect sampler](../digits-review/README.md) has a different promise, with an exact law and unbounded random cost.

## 2. Why a fixed window covers each coordinate

Write $p(u)=1/(1+e^{-u})$ and absorb each observed sign $2Y_e-1$ into the offset and both edge signs. The density is proportional to the product of the standard normal densities and $p$ of these modified logits. Its negative log Hessian is at least the identity. Under any linear tilt, every unit projection has variance at most one by the [Brascamp–Lieb inequality, (1.3)](https://arxiv.org/pdf/1106.0709#page=2). Integrating the second derivative of the log moment generating function yields
$$
                E\exp\{v^T(X-E X)\}\le \exp(\|v\|^2/2).             \tag{1}
$$
The same proof applies to a subtree after fixing the exterior parent, using the boundary edge as one additional unary likelihood.

Let $a$ be the full posterior mode. For any connected component, or any of the subtrees cut off by a single edge with **any** parent value fixed, write $\mu$ for the vector of means on that subtree. Then
$$
                 |\mu_i-a_i|\le \log_5 n+1 .                         \tag{2}
$$
Without a boundary edge omit the one. The following argument handles hubs and arbitrarily unfavorable observations.

For a centered fluctuation $Z$ of an internal signed pair, $E e^{\pm Z}\le e$ by (1). Jensen on $1/(1+u)$, then the same argument for $1-p$, gives
$p(t-1)\le E p(t+Z)\le p(t+1)$. Write the middle value as $p(t+\epsilon_e)$ with $|\epsilon_e|\le1$. Subtract the score equation at $a$ from the zero expected posterior score. With $v_e$ the signed design column supported at the endpoints and $\Delta=\mu-a$ restricted to the subtree, there are $0\le w_e\le1/4$ such that
$$
   \left(I+\sum_e w_e v_e v_e^T\right)\Delta
     =-\sum_e w_e\epsilon_e v_e+b e_o,\qquad |b|\le1.
$$
Only internal edges are summed. The omitted boundary changes one score by at most one at its endpoint $o$. The weights are secant slopes of $p$. Flipping signs down a tree makes all internal designs differences up to an edge sign. This turns the matrix into $I+L_w$ for the weighted graph Laplacian.

Let $r$ be the row of its inverse at $i$. It is a probability vector by the minimum principle and constant row sums. Root this tree at $i$. For a child $c$ of $u$, sum the equations over the descendants $T_c$ including $c$. They give
$$
            w_{uc}(r_u-r_c)=\sum_{j\in T_c}r_j\ge r_c.
$$
Thus $r_c\le r_u/5$, even when the weight is zero. It follows that
$$
 \sum_{uc}w_{uc}|r_u-r_c|=\sum_j r_j\operatorname{dist}(i,j)
 \le-\sum_{j:r_j>0} r_j\log_5 r_j\le\log_5 n.
$$
Using this row in the score comparison proves (2). The bound on a sum of edge influences uses the direction of flow on a tree. Bounding each coordinate by its degree instead would enlarge the grids at high-degree vertices.

**Deterministic centering.** Remove a minimum-degree vertex, breaking ties by index, until the forest is empty. Each vertex has at most one later neighbor, its parent if present. Starting at zero, make four coordinate-mode sweeps in this removal order. In each scalar update the score is strictly decreasing with derivative at most $-1$. Its root is in $[-d_i,d_i]$, with $d_i$ the degree. Bisection in steps of $h$, allowing early exit when the computed score is within $h$ of zero, incurs distance below $2h$ by the arithmetic estimates.

For earlier and later inputs with discrepancies $D_j$, the discrepancy between two exact scalar modes is at most $r$ whenever
$$
                \sum_{j\sim i}\min(1,(D_j-r)_+/4)\le r.             \tag{3}
$$
Indeed shifting the argument by $r$ loses $r$ in the prior score, and the monotone logistic scores can gain at most the terms on the left. Reverse the comparison for the other direction. Compare the computed updates to the fixed mode $a$. If earlier updates have errors at most $r+2h$, they cost at most $\Delta_{\max} h/2$ in (3), where $\Delta_{\max}$ is maximum degree. Take $r=1+\Delta_{\max} h/2$ on the first scan. From a preceding bound $A$ take $r=A/5+\Delta_{\max} h/2$ on later scans. Induction in removal order gives $1/125+(2+\Delta_{\max}/2)h\sum_{j=0}^3 5^{-j}$ after four. Rounding each coordinate to a nearest integer $c_i$ gives $|c_i-a_i|<.51$. Also $|c_i|\le d_i$. These operations do not draw from a Markov chain.

Since $\log_5 n<9$, in every subtree experiment above the deterministic interval $I_i=[c_i-24,c_i+24]$ contains the mean with margin exceeding 13. This is the only truncation window used. Quantized edge offsets affect arithmetic but never the width.

## 3. Two lattices and arbitrary conditional probabilities

For each vertex choose $m_i$ equal to the smallest power of two at least $16+d_i/32$. The **coarse** rule is ordinary trapezoidal summation on the entire lattice of step $1/m_i$ inside $I_i$, with both endpoints carrying full weight. The **fine** rule uses all midpoints of the reporting cells in $I_i$ with step $h$. Both rules approximate integrals on the full real line.

**Uniform integral comparison.** In any subtree with a fixed exterior parent, integrate the raw unnormalized density, optionally multiplied by an arbitrary real linear tilt. Before truncation, replacing any set of integral signs by either lattice incurs absolute log error at most $2^{-141}$ per variable. To see this, hold the remaining variables fixed. At imaginary offsets $\pm i$ in the scalar being integrated, the Gaussian modulus ratio is $e^{1/2}$ and a likelihood ratio has modulus at most $\sec(1/2)<8/7$. The linear tilt has no cost there. Indeed $|1+t e^{i\theta}|\ge(1+t)\cos(\theta/2)$ for $t\ge0$. Every scalar integrand is analytic in that strip, decays at both ends and has horizontal absolute integral at most $e^{1/2}(8/7)^{d_i}$ times the real integral. The [strip trapezoidal bound of Trefethen and Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16) gives relative error at most
$$
                \frac{2e^{1/2}(8/7)^{d_i}}{e^{2\pi m_i}-1}<2^{-142}.       \tag{4}
$$
For an arbitrary shift translate the function. All other sums and integrals are positive, so these multiplicative comparisons compose.

For the untilted mixed law, apply (4) to the normalizing constant and to its exponential tilt at $\pm13$ in each coordinate. Using the **continuous** means in (1), the mass outside the box is bounded by $2n\exp(-169/2+2n\,2^{-141})$. Consequently every mixed integral after truncation has absolute log error less than $2^{-98}$, including one in which the parent is set to an extremely unlikely value. Only use the truncated version for untilted laws. This uniformity permits changing just the descendants from fine to coarse inside a conditional. It does not assert that a coarse atomic law is close to a continuous one in TV.

**The reported reference.** For a scalar conditional density $f=e^\ell/Z$ let $\Lambda_i=1+d_i/4$. Integration by parts gives $E_f(\ell')^2=E_f(-\ell'')\le\Lambda_i$, hence $\int |f''|\le2\Lambda_i$. Integrating the Taylor remainder about each midpoint and summing gives absolute mass discrepancy at most $\Lambda_i h^2/4$ across all cells. For the joint distribution replace one integral at a time by midpoint evaluations while retaining the cell labels. Conditional on all other real or already fixed midpoint coordinates, the bound is relative to that scalar integral. Thus the total absolute discrepancy is at most
$$
     \prod_{i=1}^{n}(1+\Lambda_i h^2/4)^B-1
     \le \exp((D+B|E|/2)h^2/4)-1.                                    \tag{5}
$$
For example this follows by telescoping unnormalized measures in product order, bounding the intermediate total masses by the same preceding factors. Drop the outside labels, charging their true mass by (1)–(2). Normalizing costs at most the resulting absolute discrepancy in TV. This gives distance less than $2^{-54}$ from the rounded posterior for the entire fine midpoint batch.

## 4. Deterministic upward calculation and evidence

Use one directed edge per nonroot, to its later neighbor. Factor that edge likelihood as its value at the centers times
$$
           R_{ip}(x,y)=\frac{p(u+s_i(x-c_i)+s_p(y-c_p))}{p(u)},       \tag{6}
$$
where $u$ is its signed logit at the two centers. On the box $e^{-48}\le R_{ip}\le e^{48}$ even when the center likelihood is astronomically small.

At node $i$ let $\nu_i$ be the normalized positive grid weights computed below. Its conceptual outgoing message is the function
$$
             M_i(y)=\sum_{x\text{ coarse}} \nu_i(x)R_{ip}(x,y).
$$
For the incoming messages from children $j$ put
$$
          G_i(x)=e^{-x^2/2}\prod_j M_j(x).
$$
The code stores only log messages at a common mesh $1/128$ on the parent's window. Positive discrete weights in the definition of $M_i$ make the interpolation estimate independent of the number of descendants.

1. For the coarse grid of node $i$, evaluate $\log G_i$ by interpolating the aggregated incoming logs, followed by the exact prior log. Let $A_i$ be the largest computed value. Form weights $w_i(x)$ by approximating $\exp(\log G_i(x)-A_i)$ at these nodes and adding $2^{-320}$. Normalize for the outgoing message, so $\nu_i=w_i/\sum w_i$.
2. Sum the log scales
$$
      \sum_i \left[A_i+\log\!\left(\frac{\sum w_i}{m_i}\right)
                         -\tfrac12\log(2\pi)\right]
         +\sum_e\log p(u_e).                                         \tag{7}
$$
In (7) the weights are real units. The code uses integer numerators and divides out $2^{512}$. Up to local arithmetic errors this is the log evidence. To check the identity with exact factors, multiply each message by its omitted scale. Each child then supplies its entire unnormalized subtree weight and the constant part of its parent edge. Repeating leaves each factor exactly once.
3. At the same node retain another table of weights constructed in the same way on a mesh $1/(64J_i)$ for the downward sampler, where $J_i$ is the smallest power of two at least $(d_i+16)/4$.

The [arithmetic proof](arithmetic.md) bounds log errors in $\log G_i$ by $2^{-180}$ against the **actual conceptual** messages. Relative to exact evaluation at the current stage, the absolute additive error in each weight beyond this log error is below $2^{-319}$. Each sum has at most $2^{23}$ terms and its peak is at least $1/2$ in scaled units. Even multiplying the sum by the parent factor (6) changes the relative charge by at most $e^{96}<2^{139}$. This gives a local absolute log error less than $2^{-150}$ for the unnormalized subtree sum for any fixed parent value. The input errors from child sums add by positivity, without multiplication by the norm of an interpolation operator. This last assertion uses the comparison to the conceptual messages from positive weights **before** comparing to the true child sums. The total additional log error in (7) is less than $2^{-128}$ after elementary rounding in log constants. Combining with (4) and truncation gives the claimed absolute $2^{-95}$ error on log evidence.

## 5. A downward draw or a deterministic probability

Visit the vertices in reverse order. At a root use $G_i(x)$ on the fine lattice. Else given the previously reported parent midpoint $y$, use $G_i(x)R_{ip}(x,y)$. Evaluate the fine distribution as positive piecewise polynomials by the [arithmetic proof](arithmetic.md). No table with $2^{40}$ entries is needed. Normalize all its masses together and apply the [range rule](tape.py) in Section 6.

In the exact fine model, conditional on the prefix, the subtree below the current vertex has just this one boundary value. Any normalized child factors can be multiplied by their omitted scales without changing the conditional. At each candidate $x$ in its interval, replace all **strict descendant** fine integrals by their coarse counterparts. Condition on $x$ and use the uniform comparison of Section 3 on each descendant subtree. The same proof, summed over these disjoint subtrees of total size at most $n$, gives log error below $2^{-97}$. Section 4 adds less than $2^{-128}$ for evaluating the messages. The arithmetic proof adds less than $2^{-88}$ relative error for the polynomial approximation apart from a tail floor with relative mass cost below $2^{-145}$. The normalized one-site TV cost is less than $2^{-86}$. Sequential TV errors add over all $D$ positions because each bound holds for every admissible shared prefix.

This also gives a deterministic marginal CDF at the root of each component, before any use of random bits. The [two-pass extension](marginals.md) gives all one-coordinate reports. The proof does not identify a conditional distribution at an arbitrary reported prefix with the true posterior conditional at its midpoint. The comparison to the posterior is paid **once** at the joint level in (5).

## 6. A short arithmetic decoder

At the start of each site hold a uniform integer $a$ in $[0,r)$ with $2^{128}\le r<2^{129}$. On an unlimited fair tape, if $r$ is too small, append $l$ random bits by replacing $(a,r)$ by $(2^l a+U,2^l r)$ to put it in this range. Start at $(0,1)$. For the exact calculated grid CDF $F$ partition $[0,r)$ at the integer boundaries $\lfloor r F\rfloor$. Emit the label of the containing part, subtract its left endpoint from $a$ and set $r$ to the part length. Conditional on the emitted prefix the retained integer is uniform on the new range. The law for this step differs from the computed masses by at most $2^{46}/2^{128}$ in TV since there are $48\cdot2^{40}$ bins. Combining all errors through this point gives $\mathrm{TV}(q,p)<2^{-50}$, where $q$ is the unlimited-tape output law and $p$ the independently reported target.

**An extra observation removes the bit cost of the register itself.** Identify an infinite tape in big-endian order with a real point of $[0,1)$. Each completed label string is the inverse image of **one interval** of length equal to its unlimited-tape probability. Indeed a given prefix fixes the number of bits read, the live addresses are consecutive integers, and appending bits replaces each live address by contiguous children in order. Intersecting with the next part keeps them consecutive. Half-open intervals resolve dyadic endpoint conventions.

Use at most $L$ bits and replace further bits by zeros, even in the middle of a refill. The real point then ranges uniformly over $j/2^L$ for $0\le j<2^L$. On an interval of length $q_j$, the probability deficit relative to the unlimited tape is at most $\min(q_j,2^{-L})$. Therefore for $a=L\log2$,
$$
 \mathrm{TV}(q_L,p)\le H_q(a)+\mathrm{TV}(q,p)
               \le H_p(a)+2\mathrm{TV}(q,p).
$$
The last inequality uses the positive-part sum and monotonicity of the minimum. The [clipped mass theorem](frontier.md) and its [certificate](frontier.py) put the leading term below $0.99960520\cdot10^{-6}$ at $L=2\,821\,772\,556$ and $D=2^{26}$. For smaller $D$ at that cap the gamma tail only decreases by independent addition. At $L=43D+128$ the argument of $Q_{D/2+1}$ exceeds $D+88$. A Chernoff bound with exponent $1/2$ gives $2^{D/2+1}e^{-(D+88)/2}<10^{-17}$. Both suffice, including the $Dh^2/4$ clipping charge. This proves the claimed finite cap, with no independence assumption on the reported rows after padding.

## 7. Scope and prior work

The algorithm is a form of sum-product elimination. [Ogden's sequential reduction](https://arxiv.org/abs/1312.1903) already approximates marginal likelihoods for generalized linear mixed models by eliminating low-dimensional dependence. [Nonparametric belief propagation](https://ics.uci.edu/~sudderth/papers/cacm10nbp.pdf) studies continuous messages. [Trefethen and Weideman](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16) give the trapezoidal theorem. [Draper and Saad](https://arxiv.org/abs/2505.18879) show how to reuse random bits for online discrete laws. The comparisons that need priority review are the uniform high-degree tree calculation, the clipped probability bound and the proximity of the finite sampler to the **optimal cap**. No assertion of priority for tree elimination, interpolation, quantile transport or arithmetic decoding is intended.

The candidate suits a theory investigation. A clean falsifier is an eligible forest or an allowed prefix violating one of the uniform integral comparisons, or a program with a smaller budget that works even on the empty forest. The reference intentionally favors auditable arithmetic. Large constants, independent random bits, known offsets and the absence of cycles limit its immediate practical scope.
