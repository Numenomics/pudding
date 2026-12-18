"""Independent finite certificates for README.md. Only integers and rationals."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def all_slacks(rows, cols):
    a, b = len(rows), len(cols)
    assert sum(rows) == sum(cols)
    for bits in product((0, 1), repeat=a+b):
        k, l = sum(bits[:a]), sum(bits[a:])
        out, inc = k*(b-l), (a-k)*l
        if out+inc:
            yield F(out-dot(bits[:a], rows)+dot(bits[a:], cols), out+inc)


def passes(rows, cols, eta):
    # Independent counting-order / moving-pointer algorithm.
    g = len(rows)
    assert g == len(cols)
    hist = [[0]*(g+1) for _ in range(2)]
    for j, totals in enumerate((rows, cols)):
        for t in totals:
            hist[j][t] += 1
    r = [i for i in range(g, -1, -1) for _ in range(hist[0][i])]
    c = [i for i in range(g+1) for _ in range(hist[1][i])]
    l = total = prev = 0
    for k in range(g+1):
        if k:
            total += r[k-1]
        z = eta*g+(1-2*eta)*k
        while l < g and c[l] <= z:
            prev += c[l]
            l += 1
        if total-(1-eta)*k*g+z*l-prev > 0:
            return False
    return True


def cuts():
    count = 0
    for bits in product((0, 1), repeat=9):
        r = [sum(bits[i:i+3]) for i in (0, 3, 6)]
        c = [sum(bits[j::3]) for j in range(3)]
        eta = min(all_slacks(r, c))
        assert 0 <= eta <= F(1, 2)
        assert passes(r, c, eta)
        if eta < F(1, 2):
            assert not passes(r, c, (eta+F(1, 2))/2)
        r2 = [F(r[0]+r[1], 2)]*2 + [r[2]]
        c2 = [c[0]] + [F(c[1]+c[2], 2)]*2
        assert min(all_slacks(r2, c2)) >= eta
        count += 1
    assert min(all_slacks([3, 3, 1, 1], [1, 1, 3, 3])) == 0
    print(f"PASS all {count} binary 3x3 arrays, all cuts, threshold scan, averaging and saturated 4x4 cut")

    sizes = [2, 4, 8, 16, 32, 64]
    for k in sizes:
        # Exact unscaled margins (one block has mass one). Every cut
        # minimum at fixed sizes selects rows down and columns up.
        h = 1
        for j in range(k):
            h *= 1 + 2**j
        r = [sum(F(2**i, 2**i+2**j) for j in range(k)) for i in range(k)]
        assert all((h*x).denominator == 1 for x in r)
        assert sum(r) == F(k*k, 2)
        assert r == sorted(r) and len(set(r)) == k
        # Column totals are reversed before sorting. Between grid vertices
        # both D and deficit are bilinear in the two fractional block sizes.
        prefix = [sum(r[:i]) for i in range(k+1)]
        slacks = []
        for i, j in product(range(k+1), repeat=2):
            D = i*(k-j)+j*(k-i)
            if D:
                slacks.append((i*(k-j)-prefix[k]+prefix[k-i]+prefix[j])/D)
        assert F(1, 12*k*k) <= min(slacks) <= F(8, k*k)
    print("PASS sharp range construction, exact fractional cut extrema at 2, 4, 8, 16, 32, 64 levels")


def transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def mix(*terms):
    n = len(terms[0][1])
    return [[sum(c*A[i][j] for c, A in terms) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    out = [row[:] + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for k in range(n):
        diag = out[k][k]
        assert diag > 0
        out[k] = [x/diag for x in out[k]]
        for i in range(n):
            if k != i:
                r = out[i][k]
                out[i] = [x-r*y for x, y in zip(out[i], out[k])]
    return [row[n:] for row in out]


def psd(a):
    assert a == transpose(a)
    while a:
        p = a[0][0]
        if p < 0 or (not p and any(a[0])):
            return False
        a = [[x-(row[0]*y/p if p else 0) for x, y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    return True


def slack_matrix():
    # A rational geometry fixture, independent of fit admission. All
    # levels on a side share a tree leaf. Its level-zero averages are F0.
    g, n = 8, 16
    I = [[F(i == j) for j in range(n)] for i in range(n)]
    N = [[F(1, n)]*n for _ in range(n)]
    F0 = [[F(i//g == j//g, g) for j in range(n)] for i in range(n)]
    levels = [1]*4+[0]*4+[-1]*4+[0]*4
    lap = [[F(0)]*n for _ in range(n)]
    for i, j in product(range(g), range(g, n)):
        p = 1/(1+F(4)**(levels[j]-levels[i]))
        w = p*(1-p)
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] = lap[j][i] = -w
    M = mix((F(1, 2), I), (F(1, 2), N), (F(1, 2), lap))
    B = mix((F(1, g), I), (F(g-1, g), F0))
    S = mix((4, I), (7, F0))
    assert mm(S, S) == mix((1, I), (120, B))
    assert mm(S, M) != mm(M, S)
    E = mix((1, M), (-1, I))
    assert not psd(E) and psd(mix((1, M), (-F(1, 2), I)))
    for sign in (-1, 1):
        assert psd(mix((5, B), (sign, E)))
    # C=5, d0=1/2, Lambda=60 >= 1+C+C^2/d0
    Mi, Si = inverse(M), inverse(S)
    Z = mm(Mi, Si)
    assert mm(mm(S, M), Z) == I
    assert mm(mm(S, M), mm(Si, Mi)) != I
    Q = mix((1, I), (-1, mm(Si, Z)))
    assert psd(mix((1, Q), (-60, mm(mm(Si, B), Si))))
    assert psd(mix((F(121, 60), Q), (-1, B)))
    err = mix((1, Z), (-1, I))
    assert psd(mix((8, Q), (-1, mm(transpose(err), err))))
    print("PASS 16-dimensional noncommuting square root, exact dual cancellation, all slack bounds, swapped inverse fails")


def score():
    # All arrays. Artificial blocks are chosen to vary both margins.
    # Probabilities depend on block only. No numerical nonlinear solve.
    g = 3
    block = [0, 0, 1, 2, 3, 3]
    odds = [F(1, 2), F(2), F(1, 2), F(2)]
    edges = list(product(range(g), range(g, 2*g)))
    p = {(i, j): odds[block[i]]/(odds[block[i]]+odds[block[j]]) for i, j in edges}
    w = {e: u*(1-u) for e, u in p.items()}
    D = [sum(w[e] for e in edges if i in e) for i in range(2*g)]
    groups = [[i for i in range(2*g) if block[i] == h] for h in range(4)]
    misses = 0
    for bits in product((0, 1), repeat=9):
        m = [sum(bits[i:i+3]) for i in (0, 3, 6)] + [-sum(bits[j::3]) for j in range(3)]
        means = [F(sum(m[i] for i in group), len(group)) for group in groups]
        r = [x-means[block[i]] for i, x in enumerate(m)]
        v = [x/(1+d) for x, d in zip(r, D)]
        assert sum(v) == 0
        lhs = v[:]
        for i, j in edges:
            y = w[i, j]*(v[i]-v[j])
            lhs[i] += y
            lhs[j] -= y
        assert lhs == r
        misses += any(r)
    assert misses > 0
    # Independent signed pair expansion through degree 12
    u = [F(2*i-5, 37) for i in range(6)]
    for I, J in product(groups[:2], groups[2:]):
        for k in range(13):
            exact = sum((u[i]-u[j])**k for i, j in product(I, J))
            proxy = sum(comb(k, h)*(-1)**(k-h)*sum(u[i]**h for i in I)*
                        sum(u[j]**(k-h) for j in J) for h in range(k+1))
            assert exact == proxy
    print(f"PASS 512 grouped score identities, omitted correction fails {misses} times, 52 signed power sums")


def constants():
    e0 = sum(F(1, factorial(j)) for j in range(14))
    e1 = e0+F(2, factorial(14))
    assert e0 + 1/e1 > 3 and e1**2 < 8
    C = 16*9**5*410**4
    assert C == 26697337806240000
    assert 720000000**5 < 4920**12
    assert F(C, 6)-350 > 4*10**15
    assert 2*e1*2**28 < e0**64 and F(128*16, 72) < 29
    # Coefficient identity w(1-3w) = 1/12-3(w-1/6)^2.
    for i in range(1, 128):
        p = F(i, 128)
        w = p*(1-p)
        assert w*(p**3+(1-p)**3) == F(1, 12)-3*(w-F(1, 6))**2
        for k in range(4, 17):
            coeff = (p*(1-p)**k+(1-p)*(-p)**k)/k/(k-1)
            assert abs(coeff) <= w*(1-3*w)/12
    # At p=1/2, even the fourth and sixth coefficients alone defeat 1/192.
    assert F(1, 2)**4/12 + F(1, 2)**8/30 > F(1, 192)
    N = 33
    assert F(12, N**3)+2*N**20/e0**(N*N//2) <= 1
    assert 4*N**9 <= N**12
    assert N**5/e0**N + F(2, N**4) < 1
    assert F(6*(1+N*N), N**7)+F(2, N**2) < F(1, 2)
    # A first flag always outputs 0. Failure flips the input state.
    # Separating the geometric series by parity verifies the second rule.
    p = F(1, 2)
    law = [p/(1-(1-p)**2), p*(1-p)/(1-(1-p)**2)]
    assert law != [1, 0] and law == [p+(1-p)*law[1], (1-p)*law[0]]
    print("PASS conjugate 1/72, balanced log bound with 350, safeguard constants and first-flag counterexample")
    return e0, e1


def geometry(e0, e1):
    for u, v in product(range(-10, 11), repeat=2):
        assert 4*(u-v)*(u**3-v**3)-(u-v)**4 == 3*(u*u-v*v)**2
    # Odd d=2m-1. Compare exact d [vol(B_d)(d/(2 pi e))^(d/2)]^2
    # with constants using 3 < pi < 4 and rational bounds on e.
    dimensions = [3, 5, 7, 9, 15, 31, 63, 127, 255, 511]
    for d in dimensions:
        m = (d+1)//2
        scale = d*F(d, 2)**d*F(4**m*factorial(m), factorial(2*m))**2
        assert F(1, 5) < scale/(4*e1**d) <= scale/(3*e0**d) < F(1, 2)
        moment = gaussian = F(1)
        for j in range(1, 25):
            moment *= F((2*j-1)*d, d+2*j-2)
            gaussian *= 2*j-1
            assert moment <= gaussian
            # Unit-sphere first-coordinate density is proportional to
            # (1-x^2)^((d-3)/2). Use an exact beta integral ratio.
            k = (d-3)//2
            integral = F(1, 2*j+1)
            mass = F(1)
            for i in range(1, k+1):
                integral *= F(2*i, 2*j+1+2*i)
                mass *= F(2*i, 1+2*i)
            assert moment == d**j*integral/mass
    print("PASS 441 cubic field identities, 240 sphere moments and the sqrt(d) volume factor in 10 dimensions")


if __name__ == "__main__":
    cuts()
    score()
    slack_matrix()
    geometry(*constants())
