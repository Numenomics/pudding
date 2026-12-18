"""Small deterministic certificates for the accompanying proof. No sampling."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def evaluate(p, x):
    return sum(a * x**i for i, a in enumerate(p))


def derivative(p):
    return [i * a for i, a in enumerate(p) if i]


def derivatives(k):
    polynomials = [[], [0, 1]]
    for m in range(1, k):
        polynomials.append(mul(derivative(polynomials[m]), [0, 1, -1]))
        check(sum(map(abs, polynomials[-1])) <= 2**m * factorial(m), "derivative norm")
    return polynomials


def formal_log_cell(p, u, k):
    # Derive log(1+p*(exp(t*u)-1)) from f' = f*(log f)'.
    f = [F(1)] + [p * F(u**j, factorial(j)) for j in range(1, k + 1)]
    c = [F(0)]
    for j in range(1, k + 1):
        c.append(f[j] - sum(i * c[i] * f[j-i] for i in range(1, j)) / F(j))
    return c


def rectangle():
    # Three rectangles, two adjacent holes and a separate one.
    row, col = ((-1, 2), (3, 0)), ((2, -3), (1, 4))
    blocks = {(0, 0): F(2), (0, 1): F(6), (1, 0): F(1, 2)}
    holes = {(0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 1, 0)}
    k = 8
    dp = derivatives(16)
    raw, reduced = [F(0)] * (k + 1), [F(0)] * (k + 1)
    for (a, b), odds in blocks.items():
        p = odds / (1 + odds)
        w = p * (1 - p)
        check(evaluate(dp[3], p) == w * (1 - 2*p), "signed cubic")
        check(w**3 * (1/(1-p)**2 - 1/p**2) == -evaluate(dp[3], p), "dual cubic")
        x, y = row[a], col[b]
        missing = []
        for i, j in product(range(2), repeat=2):
            u = x[i] + y[j]
            raw[2] += w*u*u/2
            if (a, b, i, j) in holes:
                missing.append(u)
            else:
                series = formal_log_cell(p, u, k)
                for r in range(2, k + 1):
                    raw[r] -= series[r]
        for r in range(2, k + 1):
            total = sum(comb(r, s) * sum(v**s for v in x) *
                        sum(v**(r-s) for v in y) for s in range(r + 1))
            lost = sum(v**r for v in missing)
            reduced[r] -= evaluate(dp[r], p) * ((total if r > 2 else 0) - lost) / factorial(r)
    check(raw == reduced and raw[2] > 0 and raw[3] != 0, "observed Taylor expansion")
    # Identity for all mean-stretch coefficients by degree-two interpolation.
    y0 = (-4, 1, 5, 2)
    b0 = (-2, 1, 2, 2)
    eta = (0, 2, -1, 1)
    t = [x - y for x, y in zip(y0, b0)]
    v = [x - y for x, y in zip(b0, eta)]

    def meanpart(z):
        return [F(sum(z[:2]), 2)]*2 + [F(sum(z[2:]), 2)]*2

    def sq(z):
        return sum(a*a for a in z)

    for alpha in map(F, (-1, 0, 1)):
        delta = (1 + alpha)**2 - 1
        left = sq([x + alpha*m for x, m in zip(t, meanpart(t))])
        left -= delta * sq(meanpart([x+y for x, y in zip(t, v)]))
        right = sq(t) - delta*sq(meanpart(v)) - 2*delta*sum(x*y for x, y in zip(meanpart(v), t))
        check(left == right, "mean change of variables")
    print(f"Three rectangles and three holes, degrees 2..8 agree. Quadratic {raw[2]}, cubic {raw[3]}.")
    print("Dual cubic signs and mean-stretch quadratic identity agree.")


# Weighted base measure proportional to (1 + x^2) times the standard normal.
terms = ((1, 0, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 2), (0, 0, 0, 1))


def base_moment(j):
    if j % 2:
        return F(0)
    return F(prod(range(1, j, 2)) + prod(range(1, j+2, 2)), 2)


@lru_cache(None)
def moment(indices, prefix):
    deg = [sum(terms[i][a] for i in indices) for a in range(4)]
    return prod(prefix[i]**j if i < len(prefix) else base_moment(j) for i, j in enumerate(deg))


@lru_cache(None)
def cumulant(indices, prefix):
    # Partition at the block containing position zero.
    out = moment(indices, prefix)
    for mask in range(2**(len(indices)-1) - 1):
        group = [indices[0]]
        rest = []
        for j, i in enumerate(indices[1:]):
            (group if mask & (1 << j) else rest).append(i)
        out -= cumulant(tuple(group), prefix) * moment(tuple(rest), prefix)
    return out


def touches(indices, j):
    return any(terms[i][j] for i in indices)


def connected(indices):
    # The five original supports form a path in index order.
    return len(set(indices)) == max(indices) - min(indices) + 1


def update_test():
    tuples = [list(product(range(len(terms)), repeat=j)) for j in range(5)]
    saved = {}
    prefix = ()
    checked = 0
    for step in range(5):
        if step:
            prefix += (F(step-2, step+1),)
        cumulants, from_log = [0], [F(1)]
        for j in range(1, 5):
            for indices in tuples[j]:
                if not connected(indices):
                    check(cumulant(indices, prefix) == 0, "disconnected tuple")
                elif not step or touches(indices, step-1):
                    saved[indices] = cumulant(indices, prefix)
            cumulants.append(sum(saved.get(index, 0) for index in tuples[j]))
            value = sum(comb(j-1, k-1) * cumulants[k] * from_log[j-k] for k in range(1, j+1))
            direct = sum(moment(index, prefix) for index in tuples[j])
            check(value == direct, "conditional integration with overlapping pairs")
            checked += 1
            from_log.append(value)
    print(f"Connected-only updates reproduce {checked} direct conditional moments through order four.")


def scalar():
    # Exact unit-interval densities. Restrict a seed to a bin, then resample conditionally.
    l = [F(2), F(-1), F(1)]
    f = [F(2), F(0), F(0)]
    u = [F(3), F(-1), F(1)]

    def integrate(p, a=F(0), b=F(1)):
        return sum(x * (b**(i+1)-a**(i+1))/(i+1) for i, x in enumerate(p))

    L, Z, D = map(integrate, (l, f, u))
    for j in range(8):
        a, b = F(j, 8), F(j+1, 8)
        good = integrate(l, a, b)
        target = integrate(f, a, b)
        accepted_mass = L/D * good/L + (D-L)/D * (target-good)/(D-L)
        check(accepted_mass/(Z/D) == target/Z, "lower-label auto-accept with correction")
    # A finite analogue of (10) for dF/d(parameter), using CDF weights.
    weights = (2, 1, 4, 3)
    probs = [F(v, sum(weights)) for v in weights]
    for odds in (F(1, 2), F(3)):
        score = [odds*2**j/(1+odds*2**j) for j in range(4)]
        mean = sum(p*s for p, s in zip(probs, score))
        for cut in (1, 2, 3):
            direct = -sum(probs[i]*(score[i]-mean) for i in range(cut))
            pair = sum(probs[i]*probs[j]*(score[j]-score[i])
                       for i in range(cut) for j in range(cut, 4))
            check(direct == pair > 0, "cross-cut derivative sign")
    print(f"Lower-label split integrates on eight bins. First-trial acceptance {Z/D}.")
    print("All six cross-cut score identities have positive sign.")


def graph():
    # Type path A-B-C-D, four vertices per type, holes of degree one.
    n = 16
    adj = [set() for _ in range(n)]
    for i, j in product(range(n), repeat=2):
        a, b = i//4, j//4
        if abs(a-b) == 1 and not (min(a, b) in (0, 2) and i % 4 == j % 4):
            adj[i].add(j)
    check(min(map(len, adj)) == 3, "minimum degree")
    b = [F(i+1, 3) for i in range(n)]  # exact exp(neighbor value)
    for i in range(n):
        base = [j for j in range(n) if abs(i//4-j//4) == 1]
        q = [F(1)]
        for j in base:
            q = mul(q, [F(1), 1/b[j]])
        t = F(i+2, i+1)
        val = evaluate(q, t)
        slope = t*evaluate(derivative(q), t)/val
        for j in set(base)-adj[i]:
            val /= 1+t/b[j]
            slope -= t/(b[j]+t)
        check(val == prod(1+t/b[j] for j in adj[i]), "product tree with omissions")
        check(slope == sum(t/(b[j]+t) for j in adj[i]), "score with omissions")
    # Exact walk counts and stochastic row products with unequal local weights.
    cols = [i for i in range(n) if i//4 % 2 == 1]
    paths = [[int(i == j) for j in cols] for i in range(n)]
    mass = [[F(x) for x in row] for row in paths]
    for step in range(1, 9):
        for i in range(n):
            if (i//4 + step) % 2:
                weights = {v: 1+(step+i+v) % 2 for v in adj[i]}
                total = sum(weights.values())
                paths[i] = [sum(paths[v][j] for v in adj[i]) for j in range(len(cols))]
                mass[i] = [sum(weights[v]*mass[v][j] for v in adj[i])/total
                           for j in range(len(cols))]
    for i in range(n):
        depth = 7 + i//4 % 2
        check(min(paths[i]) >= 2**(depth-1), "path multiplicity")
        check(min(mass[i]) >= F(2**(depth-1), (2*n)**depth), "positive overlap")
        check(sum(mass[i]) == 1, "stochastic product")
    overlap = sum(map(min, zip(*mass)))
    check(0 < overlap <= 1, "row-common mass")
    z = [F((-1)**i * i, n) for i in range(n)]
    z = [x - sum(z)/n for x in z]
    C = 2*sum(j*j*8**(j-1) for j in range(2, 9))
    for psi in (lambda x: x*x, lambda x: x*x if abs(x) <= 1 else 2*abs(x)-1):
        edges = sum(psi(z[i]-z[j]) for i in range(n) for j in adj[i] if i < j)
        check(C*edges >= n*sum(map(psi, z)), "centered graph inequality")
    # Equality of sorting-based distance sums and direct pin exponents.
    ordered = sorted(z)
    prefix = F(0)
    for i, a in enumerate(ordered):
        distance_sum = (2*i-n)*a-2*prefix  # centered
        check(distance_sum == sum(abs(a-v) for v in z), "sorted pin exponents")
        prefix += a
    zbad = [-1]*15+[15]
    check(sum(abs(15-v) for v in zbad) > 2*sum(map(abs, zbad)), "single-pin adverse case")
    print("All 16 product and score queries match direct sums with deletions.")
    print("Depth 7/8 walk multiplicities, stochastic overlap, Huber and squared bounds pass.")
    print("Sorted pin sums agree. A fixed outlier pin costs 240 against the proposed bound 60.")


def renewal():
    # K = p nu + (1-p)R, where nu is concentrated at 0 and R flips the state.
    # Solve the two equations for the invariant vector directly.
    p = F(2, 3)
    nu = (F(1), F(0))
    K = ((p, 1-p), (F(1), F(0)))
    pi = (K[1][0]/(K[1][0]+K[0][1]), K[0][1]/(K[1][0]+K[0][1]))
    even = p/(1-(1-p)**2)
    check((even, (1-p)*even) == pi != nu, "read-once return point")
    # Exact Cauchy bound for the old prior fallback event at g = 82.
    g = 82
    check(g**4 > g*(2*g+4)**2, "integrability failure")
    count = 2**(g*g-g)
    check(F(count**2, 2**(g*g)) == 2**(g*g-2*g), "prior rejection event size")
    # Conservative union bound using t+1 <= 8 N^2 and N >= 4.
    check(F(24, 4**5)+F(2, 4**2) < F(1, 2), "fallback flag probability")
    print(f"Pre-second-flag probability of zero {pi[0]}. First flagged value alone gives one.")
    print("Old prior fallback at g=82 has fair-data mean attempts at least 2^6560.")


if __name__ == "__main__":
    rectangle()
    update_test()
    scalar()
    graph()
    renewal()

