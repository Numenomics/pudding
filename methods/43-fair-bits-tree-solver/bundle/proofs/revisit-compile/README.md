# Compile the posterior after shifting the Gaussian

**Follow-up.** The [multi-variable separator supplement](separators.md) adds an ownership check for explicit bag trees. It also includes a counterexample to treating shared variables as separate copies. Automatic discovery from a succinct source program remains open.

[Exact checker](check.py) · [Transcript](checks.txt) · [Earlier forest calculation](../tree/README.md) · [Continuous marginals](../tree/continuous.md) · [Knockout](../tournament/README.md)

**Decision for #43 and #44.** Expose two separate compiler decisions. Can we integrate this graph with a certified error at an affordable width? How many of those calculations survive exact identification of equivalent subproblems? Even zero reuse leaves a deterministic solver. A repeated schedule alone promises no reuse after observing data.

**Result.** For a simple forest with the likelihoods below, a change of origin followed by a labeled tree comparison recognizes *all* posterior equivalences by permutations, coordinate reflections and translations. It finds reuse invisible to comparing the observed factors. A second construction produces one absolutely continuous joint surrogate with prescribed TV error and log evidence error. It answers arbitrary axis-aligned box probabilities by exact polynomial integration. The latter construction also handles cycles given a cheap elimination order. This is a proof and a small structural prototype. No runtime advantage or production numerical implementation is claimed.

## 1. A normal form that accounts for the data

Take independent standard normal coordinates and one observed bit per edge of a known simple undirected graph. Given the coordinates, bits are independent with logits $g_e+s_{ei}x_i+s_{ej}x_j$, rational known offsets and signs in $\{\pm1\}$. A recorded knockout contributes these same factors when its schedule is determined by the preceding results. Treat the observed record as fixed. Put

$$
r_e=2y_e-1,\quad h_i=\tfrac12\sum_{e\ni i}r_es_{ei},\quad
C=\tfrac12\sum_e r_e g_e+\tfrac12\sum_i h_i^2,\qquad
q(t)=1/(2\cosh(t/2)).
$$

Since $p(rt)=e^{rt/2}q(t)$, completing the square with $x_i=h_i+a_i z_i$, $a_i=\pm1$, gives the **joint density of data and coordinates** with respect to $dz$,

$$
 e^C(2\pi)^{-n/2}\prod_i e^{-z_i^2/2}
 \prod_{e=ij}q(g_e+s_{ei}h_i+s_{ej}h_j+s_{ei}a_i z_i+s_{ej}a_j z_j).
$$

On a tree, propagate $a_j=-s_{ei}s_{ej}a_i$ from either root sign. By evenness the edge is then $q(z_i-z_j+b_{ij})$ where
$b_{ij}=s_{ei}a_i(g_e+s_{ei}h_i+s_{ej}h_j)=-b_{ji}$.
Use the **full** graph to compute the shift, including when compiling a cut. Recomputing $h$ on the detached branch changes its boundary.

**Classification theorem.** Two such connected tree posteriors agree under an affine signed permutation exactly when there is a graph isomorphism $P$ and a single $u=\pm1$ with $b'_{Pi,Pj}=u b_{ij}$ for every directed incidence. The map in the original coordinates is
$x'_{Pi}=h'_{Pi}+a'_{Pi}u a_i(x_i-h_i)$.
For a forest match components independently. The evidences can differ by $e^{C'-C}$.

*Proof.* In the two normal forms write a candidate map as $z'_{Pi}=u_i z_i+t_i$. Smooth positive normalized densities equal almost everywhere agree everywhere. A mixed log derivative vanishes identically off edges and equals $\tfrac14\operatorname{sech}^2((z_i-z_j+b_{ij})/2)>0$ on edges. The chain rule recovers adjacency and forces $u_i u_j=1$. The unique maximum as a function of the difference gives $t_i-t_j+b'_{Pi,Pj}=u b_{ij}$. Thus the edge products agree exactly. Comparing the remaining Gaussian exponents up to a constant forces every $t_i=0$. This also handles isolates. Substitution proves sufficiency. This class preserves coordinate boxes. There can be other transformations, for instance reflection of the common location direction.

**Witness.** Two leaves, logits $x_0-x_1$ and $1+x_0-x_2$, observations 1 and 0. Then $h=(0,-1/2,1/2)$, $C=-1/4$, $a_i=1$ and both outgoing offsets are $1/2$. Exchange $x_1$ with $x_2-1$ and add one back to the new second leaf. Thus $X_2$ has the law of $X_1+1$. The two raw observed factors have opposite slopes at the hub. Dropping the offset or treating the *unshifted* leaves as exchangeable gives wrong answers.

## 2. What the compiler counts

Use an optional interval mark $I_i$ in the $z$ coordinate, initially the whole line. Transform endpoints with the same shift and sign as the variables. Define a key for the branch from $i$ to $j$ in orientation $u$,

$$
 K(i,j,u)=\operatorname{intern}\left(u b_{ij},u I_i,
  \operatorname{sort}\{K(k,i,u): k\sim i,\ k\ne j\}\right).
$$

A root key omits the boundary label and keeps all neighbors. Intern by exact equality including multiplicity. Reversing an interval negates and swaps endpoints. Compute both signs by postorder and preorder. Messages are functions of the **oriented** parent argument. In the positive orientation they are

$$
 M_{i\to j}(y)=\int_{I_i} e^{-x^2/2}q(x-y+b_{ij})
                  \prod_{k\ne j,\ k\sim i} M_{k\to i}(x)\,dx .
$$

At a root omit the boundary factor and retain the integrand for a marginal. Substituting $x\mapsto -x$ throughout a branch proves the negative rule. Equality of keys implies identical messages by induction. Conversely a rooted labeled isomorphism matches exactly the child multiset, and matching multisets can be paired recursively to construct the isomorphism. Hence equality across either sign recognizes exactly the rooted equivalences in §1 for unmarked whole trees, or those additionally transporting the specified marks. Directed branch keys certify reuse even without a whole-tree symmetry. No converse about accidental equality of scalar integrals is needed.

For $n$ vertices and maximum degree $D$, explicitly copying every excluded list costs $O(n(D+1))$ entries since $\sum d_i^2\le 2nD$. Sorting and interning via a balanced trie with ordered child maps costs $O(n(D+1)\log(2n))$ comparisons of exact labels or integer IDs. Store one representative per key, plus the indexing map. Let $S$ count signed keys, including roots, and $L$ count child references **in the representatives**. Then $S\le 6n$, $L\le DS$. This bound includes downward contexts. For a single root only request dependencies of that root. For a new box, change marks and recompute keys, retaining old nodes if desired. With a fixed root only the union of paths from changed marks to the root needs rebuilding. For all scalar distributions compile once without marks and integrate the retained root densities. A product of scalar answers is generally invalid.

**Controls.** On a perfect binary tree of height $H$ with level-constant directed labels, each depth is one vertex orbit and each depth transition one orbit per direction (swap sibling subtrees recursively). Thus $S=O(H+1)$ for *all* roots. Give edge to child $j$ raw offset $10j$ with signs $(+,-)$ and all successes. Shifts change it by at most 3. Absolute labels are distinct, forcing each edge fixed, hence every vertex fixed for a connected tree of at least three vertices. Now $S=\Theta(n)$ at the same width and degree. At 127 vertices the checker obtains 38 versus 758 signed keys. A balanced knockout has a different graph. Rooting at its champion leaves one child of each smaller round type. The full shift of each nonchampion depends only on wins before losing, so child-to-parent labels depend on both round types. Even counting all such ordered pairs gives $O(H^2)$ upward keys. All-root reuse need not follow since the defeat tree has distinct child sizes recursively. The [special recurrence](../tournament/README.md#3-a-recursion-and-a-joint-distribution) is cheaper for its particular target.

## 3. One joint certificate, independent of the chosen root

Here is a deliberately conservative alternative to relying on the earlier marginal error as a joint bound. Take $0<\epsilon\le1/2$, $m$ edges, $F=n+m$, $n\ge1$. Choose an integer $W\ge D/2+\sqrt{2\log(16n/\epsilon)}$ rounded up, and $k=\lceil\log_2(4096 F/\epsilon)\rceil$. Slightly larger integers certified by simple bounds work too.

**Tail.** Given all other variables, the derivative of the non-Gaussian log factor in one coordinate lies in $[-D/2,D/2]$. Its conditional density divided by the $N(D/2,1)$ density is decreasing, so its upper tail is smaller (the normalized densities cross at most once). Reflect for the lower tail. Gaussian Chernoff and a union bound give mass $\tau\le\epsilon/8$ outside $[-W,W]^n$, also for cycles and arbitrary offsets.

**Local polynomials.** Split each axis into $P=8W(W+1)$ equal panels of width $1/[4(W+1)]$. For a Gaussian panel centered at $c$, take the Taylor polynomial through degree $k$ of
$\exp(-c R v-R^2 v^2/2)$ with $R=1/(W+1)$ and $v=(x-c)/R$. Multiply by $e^{-c^2/2}$. For an edge panel pair let $c$ be its central logit and $v$ the signed deviations summed. Use the degree $k$ Taylor series in $v$ of

$$
 q(c+v)/q(c)=[\cosh(v/2)+\tanh(c/2)\sinh(v/2)]^{-1}
$$

times $q(c)$. Compute coefficients by formal series division. On the unit complex disk both normalized functions have modulus below 5. For the edge the real part of the denominator is at least $e^{-1/2}\cos(1/2)$ by writing it as a convex combination of exponentials. At actual arguments $|v|\le1/4$ both functions exceed $1/2$. Cauchy's coefficient bound gives absolute remainder $\le(5/3)4^{-k}$.

For rational execution enclose each normalized coefficient and each positive center scale by rational intervals, choosing rational representatives within $2^{-k}$ absolute for coefficients and $2^{-k}$ relative for scales. This terminates by continuity and positivity. For example enclose $e^{|t|}$ by summing through order $l$ with $l+2\ge2|t|$ and bounding the remainder by twice the next term, then invert as needed. Use symmetric panel pairs and reflected representatives by substitution, including under exchange of endpoints. Equivalently round once in a canonical orientation and transport, setting odd terms at zero center to zero. Endpoints of panels are irrelevant to integrals. The additional normalized polynomial error is at most $(4/3)2^{-k}$. Thus every approximant is positive with relative error below $16\,2^{-k}$, giving total pointwise log error $\delta\le32 F 2^{-k}\le\epsilon/128$ on the box. Count occurrences, even if a key was computed only once.

**Outputs.** Normalize the rational product on the box and set it to zero elsewhere. Its joint TV from the posterior is at most $\tau+e^{2\delta}-1<\epsilon$. Its integral before normalization, multiplied by $e^C(2\pi)^{-n/2}$, has absolute log evidence error at most $\delta-\log(1-\tau)<\epsilon/2$. Reserve $\epsilon/2$ for enclosing the final log expression, for example by rational bisection against exponential intervals with overlapping tolerance and Machin's arctangent series for $\pi$. One joint law gives simultaneous absolute probability error for *every* box, including adaptively chosen boxes. Clip the query intervals to the panels and integrate by monomial antiderivatives, dividing by the original unmarked integral. An empty intersection returns zero. This does not certify relative rare-event error, arbitrary conditional laws, or cheap integration of every measurable event.

**Cost.** On a tree each outgoing polynomial in the parent has degree at most $k$ per panel because only the boundary factor contains the parent. Products at a site have degree at most $B=(D+1)k$. Form each incoming product once per key and panel. For each panel pair integrate the product against the bivariate edge polynomial by monomials (or precompute moments). With schoolbook arithmetic an upper bound is
$$
 O((S+L)P^2(B+1)^3)
$$
rational operations after constructing local tables, and $O(SP(B+1))$ stored message and root coefficients, streaming panel pairs. Expanding one panel pair by binomial coefficients costs $O((k+1)^2)$ after scalar approximations. The graph read and key cost remains. For bounded degree, numerical operation count is polynomial in $\log(n/\epsilon)$ per key. **This is not a bit bound.** Exact rational messages can grow with the expanded population, and literal relative scales can be enormously expensive for large offsets. The checker uses small rationals. Section 6 gives a separate bit bound under additional assumptions.

**Cycles.** Keep $a_i=1$ if necessary and skip signed tree reuse. Simulate any proposed elimination order, cliquing remaining neighbors before deleting each vertex. Record maximum remaining neighbor count $w$. A greedy minimum-degree order supplies a checkable upper bound without an optimal-width oracle. Assign factors to their earliest variable. Multiply each bucket and integrate that variable panelwise, sending the result to the next bucket in scope. Every intermediate represents disjoint original factors integrated over eliminated variables. Hence degree in each surviving variable stays at most $B$ and no new breakpoints arise. At most $w+1$ axes occur together. Dense schoolbook multiplication and summation therefore cost $O((F+n)[P(B+1)^2]^{w+1})$ rational operations per integral after table construction, plus order selection. A cycle has $w=2$ by successive deletion. Large width, high degree, or many distinct keys can defeat a cost budget. Failure of this test gives no hardness result.

## 4. What to reproduce and where to resume

Run `python3 -B check.py` here and compare stdout to [checks.txt](checks.txt). The standard-library checker implements the shift, rejects non-trees, interns both orientations and checks all ordered root pairs and signs against all permutations and signs on one five-node shape, all 16 outcomes, 81 offset assignments and two mark patterns. Its independent integration check replaces the Gaussian by 1 and the edge by $1+t^2$ on finite intervals. It contracts the resulting rational polynomials at every root in both orientations. For the witness the direct integral is $4\int_{-1}^1(19/12+x+x^2)^2 dx=983/30$. These checks test the structural compiler and integration algebra. They do **not** execute the analytic approximation of §3. The recursive implementation is for small instances.

Start in [FactorGraph and FactorNode](../../../numenomics/crates/numenomics-ir/src/graph.rs) before lowering away factor structure. Use [LocalTape::affine](../../../numenomics/crates/numenomics-ir/src/graph/expr.rs) on the single argument of each observed BernoulliLogit. Require identity unconstrained slots, exactly one standard normal prior per slot, no extra terms, two distinct unit signed coefficients per edge, fixed finite rational offsets, and no repeated unordered pair. Verify constants through exact expression evaluation or a restricted literal grammar. A tape node ID or a nearly unit floating value is insufficient. Preserve all likelihood and prior normalization constants for evidence. Reject opaque or parameter-dependent offsets. Report the first unsupported factor separately from a resource rejection.

Emit a replayable plan with the original factor IDs, slot map, $h,a,C,b$, transformed marks, key representatives and child multiplicities, or the checked elimination order and induced bags. Include the requested tolerance, panel and degree choices, estimated counts and actual scalar precision policy. Test the shifted twins first, then the two controls and a four-cycle. Compare normalized versus unnormalized results separately. The [existing marginal audit](../marginal-review/README.md) is a useful independent cross-check on its finite domain. Its per-site TV theorem alone cannot certify this joint output.

## 5. Priority and open problem

* The exponential tilt and hyperbolic factor are already explicit in [Polson, Scott and Windle, Theorem 1](https://arxiv.org/pdf/1205.0310). The algebra here needs no auxiliary variables.
* [Kersting, Ahmadi and Natarajan](https://proceedings.mlr.press/r7/kersting09a.html) compress indistinguishable belief-propagation computations with counts. [Anand et al.](https://proceedings.mlr.press/v54/anand17a.html) study symmetries that also transform values in discrete domains. Reusing messages and allowing value transformations have clear precedents.
* [Shenoy and West](https://www.sciencedirect.com/science/article/pii/S0888613X10001258) propagate piecewise polynomial potentials. [Zeng et al.](https://starai.cs.ucla.edu/papers/ZengICML20.pdf) give exact tree weighted model integration and reuse across marginal queries. Neither polynomial closure nor two-pass inference is a priority claim.

The candidate contribution is narrower. A data-dependent completion of squares yields a **necessary and sufficient** offset test for affine signed coordinate symmetries of these continuous posteriors, even when the raw likelihoods differ. It feeds an explicit joint-TV and log-evidence construction whose tree arithmetic count depends on distinct directed contexts and whose error depends on expanded occurrences. The sources checked do not establish priority for this combination.

## 6. A bit-complexity refinement for a supplied compressed tree

For bounded degree one can close the cancellation gap **if** the input supplies a rooted subtree DAG, including constant-degree child lists, rational labels and interval marks, with no sharing of random variables between occurrences. Assume offsets of magnitude at most $A$, input rationals of at most $b$ bits, and dyadic tolerance. Then one box probability and log evidence cost polynomial bit time in DAG size, $A,b,\log(n/\epsilon)$. This is pseudo-polynomial in the offset bound. To obtain the shifted DAG from raw oriented rows, specialize each node by its incoming edge type (or root) and propagated sign. These determine its shift together with its child list. There are at most twice the product of node and edge type counts plus root cases. Compute expanded counts and $C$ by dynamic programming, adding child totals once per occurrence. Each count has $O(\log(2n))$ bits and denominators divide a product over input types raised to a constant power. No all-root pass is needed.

*Positive coefficients.* On each panel use the Bernstein basis $B_{i,d}(t)=\binom di t^i(1-t)^{d-i}$ in local unit coordinates and its tensor products. The normalized Taylor variable is affine with corner magnitudes at most $1/4$. Its degree-one tensor Bernstein coefficients are its corner values. Products have coefficients that are convex combinations of pairwise products by the binomial identity, also proving degree elevation by multiplying by 1. Thus the power $v^j$ elevated to degree $k$ has coefficients bounded by $4^{-j}$. For the edge the normalized series on the unit disk is bounded by $e^{1/2}/\cos(1/2)<2$, so nonconstant terms cost at most $2/3$ per coefficient. For the Gaussian the actual $|v|\le1/8$, so even the bound 5 costs at most $5/7$. Coefficient rounding in §3 adds at most $(4/3)2^{-k}$. Hence all local Bernstein coefficients are strictly positive. Build these small tables exactly before propagating. Restrict a source panel to its marked subinterval by affine substitution (the new coefficients are convex combinations by expanding the two linear factors with nonnegative endpoint values). Integration then averages coefficients times interval length. Skip zero lengths. All contractions now use positive sums and products.

*Finite precision.* Store each outgoing table or final root integral with $p=\lceil\log_2(256n/\epsilon)\rceil$ significant binary digits with unrestricted signed exponent. Use guard bits inside each contraction as specified below. To see the required range, a nonzero local factor coefficient is between $2^{-J}$ and $2^J$ for $J$ polynomial in $A,W,k,b$. This follows from the margins just proved and the center scales. Nonzero clipped lengths have the same property by rational bit size. The convex combination formulas and sums over panels give exponent magnitude $O(n(J+\log P+1))$ for nonzero messages, enlarging $J$ to cover binomial weights and local intermediates. Exponents therefore need only logarithmically many bits in this bound.

More explicitly, let $T$ be a polynomial upper bound on the number of scalar operations in **one** local contraction, expanded as a formula for any single output coefficient. Such a bound follows by enumerating the bounded number of child coefficient indices, panel indices and restriction weights directly, with exact local rational constants. Each summand uses one coefficient from each child. Use $p+\lceil\log_2(8T)\rceil$ significant bits internally. Round positive products and sums to that precision with log error at most four units of the last relative binary place, dropping the smaller addend when its exponent trails by more than precision plus two. Comparable exponents require only a polynomial shift. Round the output to $p$ bits. Positive sums take the maximum log error and products add errors, so each node adds at most $5\,2^{-p}$ beyond the sum of child bounds. The expanded root charge is at most $\epsilon/32$. Zeros are exact. Local exponential enclosures from §3 require only polynomially many terms and bits under the magnitude bound (after order twice the argument the terms decrease geometrically). For a final log, split off the binary exponent and evaluate log on $[1,2]$ by the series for $2\operatorname{atanh}((x-1)/(x+1))$, including $\log 2$ to enough extra bits for exponent multiplication. This avoids exponentiating a population-sized number. The two rounded integrals change their ratio by at most $e^{\epsilon/16}-1$ in absolute probability since the exact surrogate ratio is at most one. Together with §3 this stays below $\epsilon$, with room for final rounding to $\epsilon/8$. The rounded answer is a certified scalar, while the exact polynomial product remains the common joint reference.

**Strongest remaining question.** Can a compiler discover comparably small certified plans for repeated *multi-vertex separators* directly from a succinct model program, with a bound in terms of separator width and compressed program size? A supplied subtree DAG already states which latent occurrences are independent copies. A plate can also reuse the same latent variable at several occurrences. Counting those as independent silently changes the integral. The next proof obligation is a checkable criterion for boundary identity and interior disjointness before exploiting repeated bags. The checker here implements neither that extension nor the Bernstein bit algorithm.
