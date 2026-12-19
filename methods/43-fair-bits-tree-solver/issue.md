# Snapshot of papers#43

Copied from https://github.com/Numenomics/papers/issues/43 on 18 December 2026, before the issue was closed.

## Research candidate — a sharp fair-bit limit for posterior reports and a direct solver on trees

## Why track it

How many independent unbiased bits are necessary to generate an entire batch of posterior draws at a stated reporting precision? A sampler that spends random bits on every intermediate update may use much more than the final output requires. This is a different question from the number of ordered Gibbs scans in #40.

**Provisional leading theory candidate.** The two arguments below are written proofs with exact arithmetic checks. Independent mathematical, implementation and priority reviews are needed.

## Proposed separation

For the grid $h=2^{-40}$ report $\lfloor X_i/h\rfloor$ at every coordinate. Require joint TV at most $10^{-6}$ from the law of the whole identically reported array. For $D=2^{26}$ scalar reports the proposed minimum hard cap is **2,821,772,544 fair bits** over all positive densities proportional to $\exp(-\|x\|^2/2-V(x))$ with convex finite $V$. This allows a separate unlimited calculation per input. The reported standard Gaussian already forces the lower bound.

* For any clipping level $e^{-a}$, the sum of clipped cell masses is at most the corresponding continuous Gaussian clipped integral plus $Dh^2/4$. The proof conditions on earlier intervals and uses one-dimensional Gaussian contraction. Combined with integer probability rounding this resolves a single bit in the finite calculation, and gives a general threshold to within a vanishing fraction of one bit in the fine-grid regime.
* On a signed logistic forest with $2^{20}$ vertices, one Bernoulli observation per edge, standard normal priors and the specified bounded dyadic offsets, the proposed constructive cap for 64 independent target vectors is **only 12 more bits in total**. It uses deterministic elimination and a common arithmetic decoder with a truncated bit stream. It also gives a deterministic log-evidence bound. No complete Markov history needs to be sampled.
* This is a randomness bound. The integer implementation can require large memory and very costly preprocessing. No wall-time comparison or full-size execution is claimed.

## Questions before publication

- [ ] Independently verify the clipping lemma, the two fractional-part bounds and the gamma tail calculation at adjacent tape lengths. Check the changing-alphabet asymptotics.
- [ ] Challenge the conditional quadratures, high-degree vertices, extreme offsets, range rounding and the comparison between reported joint laws. Avoid comparing a discrete output in TV to the unrounded posterior.
- [ ] Determine whether the information optimum itself is attainable with moderate deterministic work.
- [ ] Check novelty relative to [Böcherer and Geiger](https://arxiv.org/abs/1307.6843), [Saad et al.](https://arxiv.org/abs/2001.04555), [Nomura and Han](https://arxiv.org/abs/1106.1879), [Draper and Saad](https://arxiv.org/abs/2505.18879) and [Ogden](https://arxiv.org/abs/1312.1903).

The December research bundle contains proofs/tree, including a standalone certificate for the cap and a separate conditional probability reference.

## Independent theorem check · 16 December 2026

**The twelve-bit gap has a proposed constructive closure.** The new sequential decoder fits the same **2,821,772,544-bit** hard cap as the unrestricted lower bound. On a Gaussian grid the lower certificate with one bit fewer exceeds $1.00040653\times10^{-6}$ joint TV. The independently checked upper certificate for the forest is below $9.998725\times10^{-7}$. This concerns the full, equally rounded batch in the original problem.

The construction uses conditional normal quantile intervals. Each retained fine leaf gets its target probability plus a reserve of one address before the finite tape is used. Gaussian and uniform-ball slices pay for this reserve without enumerating the leaves. An independent mathematical review checked allocation under the scalar probability guarantees. A separate arithmetic review checked those guarantees, including a variant reducing the working precision from 1,536 to 512 fractional bits. The earlier finite duality and clipping comparisons have a partial Lean development. The analytic and implementation proofs remain written arguments with integer checks.

The accompanying deterministic calculation now obtains all continuous one-coordinate marginals by two passes and exact polynomial integration. The proposed marginal TV bound is below $2^{-87}$. It also computes log evidence. CDF error on each coordinate alone could never imply the joint output guarantee.

Independent reviews of the cap and sequential allocation also propose asymptotic extensions at coarser grids. Check those extensions and priority before submission. The bit bound can coexist with very large computational costs, especially at high-degree vertices. No maximum-size forest run or wall-time advantage is claimed.

The December bundle contains proofs/cap-review, proofs/tree-review, proofs/marginal-review, proofs/radial, proofs/reserve-review and proofs/radial-review, together with the original proofs/tree and integer code.

## Recognizing reusable tree integrals from observed factors · 16 December 2026

**Exact compiler criterion.** Start with independent standard normals and a simple forest with one Bernoulli outcome per edge, rational offset $g_e$, and logit $g_e+s_{ei}x_i+s_{ej}x_j$ with unit signs. Compute $r_e=2y_e-1$ and $h_i=\tfrac12\sum_{e\ni i}r_es_{ei}$ on the **full graph**. Keep the log prefactor $C=(\sum_e r_e g_e+\sum_i h_i^2)/2$. Substitute $x_i=h_i+a_i z_i$ and propagate $a_j=-s_{ei}s_{ej}a_i$ on each tree. The remaining edge is $1/(2\cosh((z_i-z_j+b_{ij})/2))$ with
$$
b_{ij}=s_{ei}a_i(g_e+s_{ei}h_i+s_{ej}h_j)=-b_{ji}.
$$
The normalized tree laws agree under a signed permutation and translation exactly when one graph isomorphism preserves all directed labels up to a common sign on each component. The mixed log derivatives identify edges, their signs and the location of their maximum. Comparing the remaining Gaussian exponents forces zero residual translation. Evidences may still differ by $\exp(C'-C)$. For reuse, keep the oriented boundary, transformed interval marks and all child multiplicities.

**Small test.** Observe 1 and 0 respectively at logits $x_0-x_1$ and $1+x_0-x_2$. Then $h=(0,-1/2,1/2)$ and $C=-1/4$. The shifted outgoing labels are both $1/2$. Consequently $X_2$ has the law of $X_1+1$. Comparing raw factors misses this symmetry. Recomputing shifts on an isolated subtree can change its boundary.

**One joint surrogate.** With maximum degree $D$, take integer $W\ge D/2+\sqrt{2\log(16n/\epsilon)}$ and $k=\lceil\log_2(4096(n+m)/\epsilon)\rceil$ for $n$ vertices, $m$ edges and $0<\epsilon\le1/2$. The box $[-W,W]^n$ loses mass $\tau\le\epsilon/8$. Use positive degree-$k$ panel approximants on intervals of width $1/(4(W+1))$, enclosing normalized coefficients to $2^{-k}$ absolute and center scales to $2^{-k}$ relative error. Count every occurrence in the log error $\delta\le32(n+m)2^{-k}$. Joint TV is bounded by $\tau+e^{2\delta}-1<\epsilon$ and absolute log-evidence error before the final logarithm by $\delta-\log(1-\tau)<\epsilon/2$. All box queries use the same normalized law. Relative rare-event error needs its own bound.

**Verification and limits.** The checker below tested 2,592 marked trees and rejects a cycle. The analytic backend is a specification. For wider separators see the variable-ownership counterexample in #44. The existing direct tree solver has a separate log-evidence bound below $2^{-181}$ at radius 24, and a worst-case marginal TV between $2^{-69}$ and $2^{-68}$. Exact integration of its stored polynomials improves the marginal ceiling to $2^{-87}$. Memory at hubs remains the primary implementation risk.

The finite bit argument has an independent 2,821,772,544-bit upper certificate below $9.998725\cdot10^{-7}$, with the Gaussian lower witness above $1.00040653\cdot10^{-6}$ one bit earlier. The alternate radial calculation uses 512 fractional bits and degree 420. [Resolution](https://github.com/Numenomics/pudding/blob/main/lean/src/Foundations/Posterior/Resolution.lean) and [Reserve](https://github.com/Numenomics/pudding/blob/main/lean/src/Foundations/Posterior/Reserve.lean) prove the finite allocation and error-accounting lemmas under their premises. The continuous approximation and the numerical backend are separate obligations.

**Reproduce the two checks together.** Save the block below as `check.py` and the Python block from #44 as `separators.py` in the same directory. Run `python3 -B check.py` with assertions enabled. It calls both checks.

<details>
<summary>check.py · shifted trees and marked integrals</summary>

~~~python
"""Exact structural and elimination checks. Run with python3 -B check.py."""
from fractions import Fraction as F
from itertools import permutations, product
from functools import cache


def compile_tree(n, rows):
    # rows: i, j, outcome, first sign, second sign, raw offset
    h = [F(0)] * n
    adj = [{} for _ in h]
    const = F(0)
    for i, j, y, s, t, g in rows:
        if not (0 <= i < n and 0 <= j < n and i != j and j not in adj[i]
                and y in (0, 1) and s in (-1, 1) and t in (-1, 1)
                and isinstance(g, (int, F))):
            raise ValueError("invalid row")
        r = 2*y-1
        h[i] += F(r*s, 2)
        h[j] += F(r*t, 2)
        const += F(r*g, 2)
        adj[i][j], adj[j][i] = (s, t, g), (t, s, g)
    if n < 1:
        raise ValueError("empty")
    a = [0]*n
    a[0] = 1
    order = [0]
    for i in order:
        for j, (s, t, _) in adj[i].items():
            if not a[j]:
                a[j] = -s*t*a[i]
                order.append(j)
    if len(order) != n or len(rows) != n-1:
        raise ValueError("expected one tree")
    b = [{j: s*a[i]*(g+s*h[i]+t*h[j]) for j, (s, t, g) in row.items()}
         for i, row in enumerate(adj)]
    return h, a, const + sum(x*x for x in h)/2, b


def signatures(b, marks):
    intern = {}
    @cache
    def key(i, parent, sign):
        children = tuple(sorted(key(j, i, sign) for j in b[i] if j != parent))
        label = None if parent is None else sign*b[i][parent]
        lo, hi = marks[i]
        mark = (lo, hi) if sign == 1 else (-hi, -lo)
        return intern.setdefault((label, mark, children), len(intern))
    roots = [tuple(key(i, None, s) for s in (1, -1)) for i in range(len(b))]
    return roots, intern


def brute(b, marks):
    n = len(b)
    for p in permutations(range(n)):
        for s in (1, -1):
            if all({p[j]: s*v for j, v in b[i].items()} == b[p[i]]
                   and (mark if s == 1 else (-mark[1], -mark[0])) == marks[p[i]]
                   for i, mark in enumerate(marks)):
                yield p, s


def verify(b, marks):
    roots, dag = signatures(b, marks)
    group = list(brute(b, marks))
    for i, (k, _) in enumerate(roots):
        for j, pair in enumerate(roots):
            for v, s in zip(pair, (1, -1)):
                assert (k == v) == any(p[i] == j and r == s for p, r in group)
    # Exact continuous toy integral on the marked box. Kernel 1+t^2.
    # Each child returns polynomial coefficients in the parent's variable.
    nodes = list(dag)
    @cache
    def evaluate(k):
        offset, (lo, hi), kids = nodes[k]
        poly = [F(1)]
        for kid in kids:
            out = [F(0)]*(len(poly)+2)
            for u, x in enumerate(poly):
                for v, y in enumerate(evaluate(kid)):
                    out[u+v] += x*y
            poly = out
        def moment(r):
            return sum(c*F(hi**d-lo**d, d)
                       for l, c in enumerate(poly) for d in [l+r+1])
        z = moment(0)
        if offset is None:
            return z
        return (z*(1+offset**2)+2*offset*moment(1)+moment(2),
                -2*(offset*z+moment(1)), z)
    values = {evaluate(k) for pair in roots for k in pair}
    assert len(values) == 1
    return len(group), len({min(pair) for pair in roots}), values.pop()


def main():
    rows = [(0, 1, 1, 1, -1, 0), (0, 2, 0, 1, -1, 1)]
    h, a, c, b = compile_tree(3, rows)
    assert h == [0, F(-1, 2), F(1, 2)] and c == F(-1, 4)
    assert b[0][1] == b[0][2] == F(1, 2)
    print("shifted twins", h, "log prefactor", c, "root offsets", *b[0].values())
    print("group size, root classes, toy integral:", verify(b, [(-1, 1)]*3))
    assert verify(b, [(-1, 1)]*3)[-1] == 8*(F(19,12)**2+2*F(19,12)/3+F(1,3)+F(1,5))
    cases = 0
    for ys in product((0, 1), repeat=4):
        for gs in product((-1, 0, 1), repeat=4):
            rows = [(i, j, ys[k], (-1)**k, -1, gs[k])
                    for k, (i, j) in enumerate([(0,1),(0,2),(1,3),(1,4)])]
            b = compile_tree(5, rows)[3]
            for marks in ([(-1, 1)]*5, [(-1, 1)]*4+[(0, 1)]):
                verify(b, marks)
                cases += 1
    print("exhaustive signed root comparisons and integral reroots:", cases, "trees with marks")
    for n in (7, 31, 127):
        for unique in (False, True):
            rows = [((j-1)//2, j, 1, 1, -1, 10*j if unique else 0)
                    for j in range(1, n)]
            roots, dag = signatures(compile_tree(n, rows)[3], [(-1, 1)]*n)
            print(n, "unique" if unique else "level", "root classes",
                  len({min(pair) for pair in roots}), "signed DAG nodes", len(dag))
    try:
        compile_tree(3, [(i, (i+1)%3, 1, 1, -1, 0) for i in range(3)])
    except ValueError:
        print("cycle rejected")
    else:
        raise AssertionError


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
    from separators import test
    test()
~~~

</details>
