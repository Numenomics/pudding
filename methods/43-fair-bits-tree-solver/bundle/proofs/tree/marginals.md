# All scalar posterior probabilities without sampling

[Two-pass implementation](marginals.py) · [Study](README.md) · [Integer primitives and bounds](arithmetic.md) · [Verifier](check.py)

**Claim.** With the same forest and reporting grid as in the main theorem, a second deterministic pass computes a representation of each reported one-coordinate distribution. Every reported marginal has TV error below $2^{-50}$. In particular the CDF error bound holds simultaneously at every vertex and every integer threshold. No probability of failure and no calibration dataset enter the bound. There is no claim of independence between vertices. Multiplying the marginal laws together would generally be wrong.

For an integer boundary $j$, the implementation returns the rational mass below $jh$. For instance on one edge with a single success, signs $+1,-1$ and zero offset,

~~~python
from marginals import Marginals
p = Marginals(2, [(0,1,1,1,-1,0)])
left = p.cdf(0,0)   # Pr(X_0 < 0)
right = p.cdf(1,0)  # Pr(X_1 < 0)
~~~

The two probabilities are approximately $0.349021129725522$ and $0.650978870274478$. The exact model is invariant under $(x,y)\mapsto(-y,-x)$, so their sum must be one. This is a useful check of edge orientation. The bound concerns the rational outputs before decimal formatting.

## 1. Removing one incoming message

A direct calculation would root the tree at the requested site and repeat elimination. Even a two-pass algorithm that copies a high-resolution parent table per child can have quadratic cost on a star. Here a single projection of that table suffices for all children. Messages in either direction are functions of one variable on an interval of length 48. Their analytic and lower bounds do not depend on the degree of the sending site.

Use the upward pass of the [main theorem](README.md#4-deterministic-upward-calculation-and-evidence). Retain the incoming tables on the common mesh $1/128$. In the reverse pass, every message towards vertex $j$ has already arrived when $j$ is visited. Use the complete aggregate log table to form its coarse weights $w(x)$ and its fine-stage reported distribution, just as at a root. If there are children to visit, compress the coarse weights once by the construction below.

To send to child $i$, remove the contribution of the positive conceptual message $M_i(x)$ from that child. At a requested knot $y$ in $I_i$ the conceptual return value is
$$
 M_{j\to i}(y)=
       \frac{\sum_x w(x)R_{ji}(x,y)/M_i(x)}
            {\sum_x w(x)/M_i(x)},                                    \tag{1}
$$
where $R_{ji}$ is the edge ratio in the main theorem. Normalizing constants cancel. Each outgoing function is still an expectation of a likelihood ratio under **positive** weights, even though its numerical approximation involves signed sums. The child-to-parent values in the denominator of (1) are from the ordinary upward pass. There is never a division by an approximate downward message.

## 2. One compression for all incident edges

For a function $F$ define its degree-64 interpolation on each half-unit panel, denoted $\mathcal I F$, as in [the arithmetic calculation](arithmetic.md#2-interpolation-independent-of-the-number-of-descendants). The vector $b$ represents the linear functional
$$
                  \sum_\ell b_\ell F(t_\ell)
                    = c \sum_x w(x)\,(\mathcal I F)(x)                 \tag{2}
$$
on the common knots $t_\ell$, with one positive scale $c$ independent of $F$. For $m\le128$ place all weights directly on those knots, $c=1$. Otherwise $r=m/128$ is an integer. In the interpolation coordinate $v=u/r$, a point contributes to each of its 65 knots the integer $w(x)64!r^{64} L_\ell(u/r)$. This gives (2) with $c=64!r^{64}$. For a knot use the exact weight, including at the last right endpoint. A nonknot value divides by a nonzero factor of the full product. All divisions in `_collapse` are exact. We have
$$
              \sum_\ell |b_\ell|\le 2^{64}\sum_\ell b_\ell,
             \qquad \sum_\ell b_\ell=c\sum_x w(x)>0.
$$

Apply (2) to $F=1/M_i$ and to $F=R_{ji}(\cdot,y)/M_i$. On a complex circle of radius two each factor varies by at most 16 in modulus relative to the real center, in **both** directions by the sector argument for (9) in the arithmetic proof. On a real panel the log slope is bounded by two, hence the maximum-to-minimum ratio is at most $e$. The interpolation error of either quantity at any real point is bounded relative to its value there by
$$
                 16^2 e\,(64!/64^{64})4^{-65}<2^{-208}.              \tag{3}
$$
This holds for the exact virtual weights. No smoothness of the high-degree site's quadrature measure itself is required.

**Evaluation at the knots.** Write $l_0$ for the computed smallest incoming log of child $i$ and use a common scaling factor $e^{l_0}$. Its products with $1/M_i(t)$ lie between $e^{-49}$ and $2$ since the log varies at most 48 and the upward knot errors are below $2^{-387}$. The exponentially scaled reciprocals and the edge ratios have relative errors below $2^{-380}$ at all knots. A sum of their nodal noise against a single stencil costs at most $2^{64} e\, 2^{-378}$ relative to the corresponding positive integrand. This comparison is local to the panel, before summing over the positive values of $w(x)$.

The remaining step floors the coefficients $b_\ell e^{l_0}/(M_i(t_\ell)\sum |b|)$ to the $2^{-512}$ grid, using the computed exponential. Either sum after scaling is bounded below before floors by $(1-2^{-205})e^{-97}2^{-64}>2^{-205}$. The floor can change the numerator by at most $6145\cdot 2^{-512}2^{70}$, and the denominator by less. Thus it costs below $2^{-223}$ in relative error. Signed convolution is the difference of two exact nonnegative packed products. Their inputs are within the stated integer caps, including the floor on a negative product. All arguments to the final two logs are positive. Combining these errors with (3), a returned log at a macro knot differs from the log of (1) by less than $2^{-201}$.

## 3. Propagation and output

The [independent review](../marginal-review/README.md) gives sharper bounds than those below. The [continuous version](continuous.md) removes midpoint bias by polynomial integration.

There is at most **one** reverse message in the aggregate at any site. The forward messages still have log error below $2^{-387}$ at knots against their own conceptual values. The last display of Section 2 here and the same interpolation as (9) of the arithmetic proof give a log error for $G$ at every required grid point below
$$
        2^{-180}+2^{64}2^{-201}+2^{-211} < 2^{-136}.                 \tag{4}
$$
This is again relative to the analytic positive messages for the computed weights. It is not a statement that a previously accumulated error is multiplied at every level of the tree.

To compare to full exact coarse elimination in a directed subtree, insert the unnormalized scales. Equation (1) divides the site weights by the conceptual child message. They were formed with that message multiplied in, so before numerical error the extraneous child cancels. In comparing the additive floor with a scaled sum the multiplication or division now involves $R_{ji}/M_i$, whose maximum-to-minimum ratio across $x$ is at most $e^{96}<2^{139}$ by the log slope bound. Thus the same $2\cdot2^{23}2^{-319}2^{139}$ allowance applies. In particular the local **unnormalized** log error is below $2^{-133}$ for every boundary condition. Formally one can multiply the entire expression by the site scale, divide out the global normalization in (1), and restore every incoming scale except $i$'s. This gives a positive representative of the outgoing function independently of $y$. Then comparisons from the other components add because summation has positive weights. Over at most $2^{20}$ sites the resulting log error is below $2^{-113}$. The lattice conversion and truncation in Section 3 of the main proof give another charge below $2^{-97}$. This establishes the required estimate on the incoming unnormalized product at a site viewed as a root, up to a site-independent-in-$x$ scale.

In the last polynomial stage, (4) gives relative knot error below $2^{-134}$ including the exponential, the additive protection and elementary roundoff. Interpolation amplifies it by at most $2^{64}2^{12}$. With the circle remainder and the floor this gives relative error below $2^{-57}$. Normalizing, adding the previous log comparison and then the midpoint-to-cell cost in (5) for one copy gives TV below $2^{-50}$. This is a simultaneous statement about the computed laws. Unlike a stochastic confidence bound, it requires no charge for inspecting many thresholds.

The second pass uses at most 65 exact contributions per coarse grid point when building (2), and then a constant-size table with 6,145 knots per incident edge. Total numbers of coarse and fine-stage nodes are bounded by absolute multiples of $n+\sum d_i$. The arithmetic proof's operation and memory qualifications apply. In particular, summing out all the vertices is deterministic but can be much more expensive per vertex than a single Gibbs update.

The construction uses ordinary tree message passing and polynomial interpolation. The point that needs a separate proof is the signed compression of a *shared* outgoing functional in the presence of normalization by data-dependent incoming messages. A counterexample at a hub, with many saturated positive and negative offsets, would invalidate the unrestricted degree claim. The proof currently covers this likelihood and one observation per edge.
