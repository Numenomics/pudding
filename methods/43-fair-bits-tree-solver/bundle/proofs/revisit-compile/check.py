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
