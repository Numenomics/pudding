"""Finite exact certificates for the accompanying review. No sampling."""
from fractions import Fraction as Q
from math import factorial


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def norm(values):
    return tuple(x / sum(values) for x in values)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, c):
    return tuple(x * c for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def apply(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def scalar():
    # Integrate l(x)=1+x, f=l+x^2, u=l+1 on [0,1] exactly.
    cuts = (Q(0), Q(1, 4), Q(1, 2), Q(1))
    cells = tuple(zip(cuts, cuts[1:]))
    lower = tuple((b - a) + (b**2 - a**2) / 2 for a, b in cells)
    gap = tuple(b - a for a, b in cells)
    residual = tuple((b**3 - a**3) / 3 for a, b in cells)
    target = plus(lower, residual)
    upper = plus(lower, gap)
    require(sum(lower) / sum(upper) == Q(3, 5), "lower label probability")
    # Cell selection followed by an exact conditional redraw.
    cdf = tuple(sum(lower[:i]) / sum(lower) for i in range(len(cuts)))
    law = tuple(y - x for x, y in zip(cdf, cdf[1:]))
    require(law == norm(lower) and cdf[1] == Q(3, 16), "mass partition")
    first = plus(scale(law, cdf[-1] * sum(lower) / sum(upper)),
                 tuple(r / sum(upper) for r in residual))
    require(norm(first) == norm(target) and sum(first) == Q(11, 15), "split law")
    # A finite analogue of accepting f/u only on the gap label.
    wrong = plus(lower, tuple(g * f / u for g, f, u in zip(gap, target, upper)))
    require(norm(wrong) != norm(target), "incorrect residual rule passed")
    print("Scalar split: lower 3/5, trial acceptance 11/15, wrong residual detected")

    # Final coupling with unlike normalizers and exp(d*r) represented by 2.
    ref = (Q(2), Q(4), Q(8))
    act = (Q(3), Q(2), Q(14))
    a = tuple(y / (2 * x) for x, y in zip(ref, act))
    sub = tuple(x * p for x, p in zip(norm(ref), a))
    require(min(a) == Q(1, 4) and max(a) <= 1, "common coin lower bound")
    require(plus(sub, scale(norm(act), 1 - sum(sub))) == norm(act), "one-shot law")
    require(plus(sub, scale(norm(ref), 1 - sum(sub))) != norm(act), "bad retry passed")
    print("Final correction: unequal normalizers, common mass 1/4, one-shot mass", sum(sub))


def returns():
    # K = p*nu + (1-p)*R with R a deterministic 3-cycle.
    p, q = Q(3, 5), Q(2, 5)
    nu = (Q(1), Q(0), Q(0))
    before = norm((Q(1), q, q**2))
    cycle = before[-1:] + before[:-1]
    require(before == plus(scale(nu, p), scale(cycle, q)), "read-once return")
    require(before != nu and before[0] == Q(25, 39), "wrong flag return")
    # Two equal-probability outputs, both accepted. Discarding the expensive
    # value and invoking a fresh exact draw biases the overall law.
    fair = (Q(1, 2), Q(1, 2))
    timed = plus((Q(1, 2), Q(0)), scale(fair, Q(1, 2)))
    require(timed[0] == Q(3, 4) != fair[0], "runtime truncation")
    # Complete attempts may be capped even if costs and success are dependent.
    success = Q(2, 7)
    miss = (1 - success)**5
    first = sum(success * (1 - success)**i for i in range(5))
    require(plus(scale(before, first), scale(before, miss)) == before, "attempt cap")
    print("Returns: before flag P(0)=25/39, at flag 1, timed switch 3/4 vs 1/2")


def elimination():
    # Two adjacent hubs with leaves on each. Either bipartition has a hub.
    edges = [(0, 1)] + [(0, i) for i in range(2, 13)] + [(1, i) for i in range(13, 24)]
    n = 24
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    live, order, k = set(range(n)), [], 0
    while live:
        i = min(live, key=lambda x: (len(adj[x] & live), x))
        k = max(k, len(adj[i] & live))
        order.append(i)
        live.remove(i)
    require(k == 1 and max(map(len, adj)) == 12, "elimination width")
    # Extremal score comparison, verifying the positive-part inequality
    # against every incident edge separately, including earlier leaves.
    D = Q(7, 5)
    h = Q(1, (n + 2)**9)
    q = Q(k, k + 4)
    distances = [D] * n
    for j, i in enumerate(order):
        shift = q * D + 2 * j * h
        excess = sum(max(0, distances[v] - shift) for v in adj[i])
        require(excess <= 4 * shift, "shift comparison")
        distances[i] = shift + 2 * h
    require(max(distances) == q * D + 2 * n * h, "sweep slack")
    # Minimal N after replacing log N by N in the two uniform estimates.
    N = 4
    require(Q(24, N**5) + Q(2, N**2) < Q(1, 2), "flag union")
    require(Q(1, 8 * N) + Q(2, N**3) < 1, "radius")
    require(800 * N**2 + 2 * N**101 <= N**110, "sandwich gap")
    print("Double star: degree 12 on both sides, elimination width 1, contraction", q)


def tiers():
    b = 8
    g, n = 2 * b, 4 * b
    signs = (1,) * b + (-1,) * b
    for flips in (0, 1):
        wins, fitted = [0] * n, [Q(0)] * n
        curvature = Q(0)
        for i in range(g):
            for j in range(g):
                high, low = signs[i], signs[j]
                if high == low:
                    y = (i + j) % 2
                    p = Q(1, 2)
                else:
                    reverse = bool(flips and i % b == j % b)
                    y = int((high > low) != reverse)
                    p = Q(b - flips if high > low else flips, b)
                wins[i] += y
                wins[g + j] += 1 - y
                fitted[i] += p
                fitted[g + j] += 1 - p
                curvature += Q((high - low)**2, n) * p * (1 - p)
        expected = [b + s * (b // 2 - flips) for s in signs + signs]
        require(wins == expected == fitted, "tier score / column sign")
        require(curvature == 2 * flips * (1 - Q(flips, b)), "contrast curvature")
        require(min(wins) > 0 and max(wins) < g, "interior margins")
        print(f"Tier fixture: reversals {flips}, wins {min(wins)}/{max(wins)}, "
              f"contrast likelihood curvature {curvature}")
    require(sum(Q(7, 10)**j / factorial(j) for j in range(5)) > 2, "log 2 bound")
    lower = Q(2**20, 64 * (4 + 14))
    require(lower > 910, "nonseparated budget")
    print("Tier size 2^20: necessary charged sweeps >", lower, "at flag probability 1/2")


def operator():
    # Noncommuting conditional expectations followed by independence MH.
    pi = (Q(1, 10), Q(2, 10), Q(3, 10), Q(4, 10))
    q = (Q(1, 4),) * 4

    def heat(groups):
        return tuple(tuple(pi[j] / sum(pi[k] for k in range(4) if groups[i] == groups[k])
                           if groups[i] == groups[j] else 0 for j in range(4))
                     for i in range(4))

    A, B = heat((0, 0, 1, 1)), heat((0, 1, 0, 1))
    M = []
    for i in range(4):
        row = [min(q[j], q[i] * pi[j] / pi[i]) for j in range(4)]
        row[i] += 1 - sum(row)
        M.append(row)

    def inner(x, y):
        return sum(w * a * b for w, a, b in zip(pi, x, y))

    f = (Q(-2), Q(1), Q(-4), Q(3))
    require(dot(pi, f) == 0, "test function")
    require(apply(A, apply(B, f)) != apply(B, apply(A, f)), "commuting fixture")
    x = f
    total, dissipated, cross = Q(0), Q(0), Q(0)
    cols = list(zip(*[[Q(i == j) for j in range(4)] for i in range(4)]))
    for P in (A, M, B):
        require(all(pi[i] * P[i][j] == pi[j] * P[j][i]
                    for i in range(4) for j in range(4)), "reversibility")
        u = apply(P, x)
        total += inner(f, f) - inner(f, apply(P, f))
        cross += inner(f, x) - inner(f, u)
        dissipated += inner(x, x) - inner(x, u)
        require(inner(u, u) <= inner(x, u), "positivity contraction")
        cols = [apply(P, col) for col in cols]
        x = u
    mass = sum(min(col) for col in cols)
    loss = inner(f, f) - inner(x, x)
    require(cross == inner(f, f) - inner(f, x), "product telescope")
    require(cross**2 <= total * dissipated and dissipated <= loss, "energy inequality")
    require(0 < mass < 1 and mass * inner(f, f) <= loss <= 4 * total, "flag bound")
    print("Noncommuting product: common mass", mass, "and energy bounds verified")


def admission():
    graph = 2 * sum(j**2 * 4**(j - 1) for j in (2, 3, 4))
    barrier = 72 * (8 * graph)**2
    require(graph == 2368 and barrier == 25839009792, "accelerated cap")
    # Exponents are lower bounds in powers of D_* in the Gaussian proof.
    C_f, inv_d, C_E = Q(5, 2), 4, 2
    C = 2 * C_f + 1
    lam = 2 * C + inv_d
    C_z = C_E + inv_d
    C_star = 2 * (2 * C_z + lam) + lam
    log_g = 256 * C_star * Q(3, 2)
    require(C_star == 72 and log_g == 27648, "Gaussian cap")
    require(sum((log_g / 12000)**j / factorial(j) for j in range(13)) > 10, "log 10")
    print("Necessary admission: accelerated log log N >", barrier,
          "and Gaussian log g >", log_g, "(g > 10^12000)")


if __name__ == "__main__":
    scalar()
    returns()
    elimination()
    tiers()
    operator()
    admission()
