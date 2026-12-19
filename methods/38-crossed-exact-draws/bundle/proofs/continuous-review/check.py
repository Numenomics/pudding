"""Independent finite audits for the continuous-effects review. Standard Python only."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def add(a, b, t=1):
    return [[x+t*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, t):
    return [[t*x for x in r] for r in a]


def mm(a, b):
    cols = list(zip(*b))
    return [[dot(r, col) for col in cols] for r in a]


def mv(a, x):
    return [dot(row, x) for row in a]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    rows = [r[:] + s for r, s in zip(a, eye(n))]
    for i in range(n):
        diag = rows[i][i]
        assert diag > 0
        rows[i] = [v / diag for v in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [v - rows[j][i]*w for v, w in zip(rows[j], rows[i])]
    out = [row[n:] for row in rows]
    assert mm(a, out) == eye(n)
    return out


def psd(a):
    assert a == [list(row) for row in zip(*a)]
    while a:
        p = a[0][0]
        if p < 0 or (p == 0 and any(a[0])):
            return False
        a = [[x - (row[0]*y/p if p else 0) for x, y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    return True


def geometry():
    # A complete crossed design with centered effects 2k log(2), g=5.
    levels = [-3, -3, -1, 1, 2, -2, -1, 2, 2, 3]
    assert sum(levels) == 0
    g, n = 5, 10
    I = eye(n)
    nn = [[F(1, n)]*n for _ in range(n)]
    B = scale(I, F(0))
    last = B
    for level in range(3):
        keys = [(i//g, ((k+4)*2**level)//8) for i, k in enumerate(levels)]
        P = [[F(j == i, keys.count(i)) for j in keys] for i in keys]
        B = add(B, add(P, last, -1), F(3, 8)**level)
        last = P
    B = add(B, add(I, P, -1), F(1, g))
    assert psd(add(B, I, -F(1, 4*g))) and psd(add(I, B, -1))
    # Proxy degree g/4, with the full true Laplacian in the dual proof.
    lap = scale(I, F(0))
    for i, j in product(range(g), range(g, n)):
        p = 1/(1+F(4)**(levels[j]-levels[i]))
        w = p*(1-p)
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    M = add(nn, scale(add(add(I, nn, -1), lap), F(4, g)))
    assert mv(M, [1]*n) == [1]*n
    assert psd(add(M, I, -F(1, 2)))
    assert not psd(add(M, I, -1))  # Some directions really need widening.
    E = add(M, I, -1)
    C, d = F(40), F(1, 2)
    assert psd(add(scale(B, C), E, -1)) and psd(add(scale(B, C), E))
    lam = 1+C+C*C/d
    S = add(I, B, lam)
    mi, si = inv(M), inv(S)
    assert mm(M, S) != mm(S, M)
    assert mi == add(add(I, E, -1), mm(mm(E, mi), E))
    assert psd(add(add(I, B, lam-1), mi, -1))
    assert psd(add(add(I, B, -lam/(1+lam)**2), mm(mm(si, mi), si), -1))
    wrong = 0
    for i in range(n):
        for v in [-10**6, -2, F(1, 5), 2, 10**6]:
            y = [F((j*7+2*i)%9-4, 3) for j in range(n)]
            y[i] = F(v)
            b = [min(1, max(-1, t)) for t in y]
            z = mv(mi, mv(si, b))
            swapped = mv(si, mv(mi, b))
            assert dot(mv(M, z), mv(S, y)) == dot(b, y)
            wrong += dot(mv(M, swapped), mv(S, y)) != dot(b, y)
    assert wrong > 40
    print(f"PASS crossed Hessian and Loewner bounds, 50 dual tests, reversed order fails {wrong}/50")

    # Equally spaced dyadic midpoints. Each level has energy 4^(-l-1)
    # for the vector of locations / sqrt(g) on [0,1].
    for L in range(1, 17):
        assert sum(2**(j-1)*F(1, 2)**j for j in range(1, L+1)) == F(L, 2)
        assert sum(F(1, 4)**(j+1)/F(1, 4)**j for j in range(1, L+1)) == F(L, 4)
        m = 2**L
        # The first rank leaf is half zero and half one.
        rank_energy = (m//2)*(F(1, 2)**2 + (1-F(1, 2))**2)
        assert rank_energy == F(m, 4)
    print("PASS 16 dyadic depths, both bad weights and the equal-count split fail uniform bounds")


def finite_constants():
    # e in (lo, hi), via a geometric bound on the positive series tail.
    lo = sum(F(1, factorial(j)) for j in range(11))
    hi = lo + F(2, factorial(11))
    assert lo+1/hi > 3 and hi**2 < 8
    # sqrt(2 pi) < 3, so twice the Gaussian density at 2 exceeds 1/12.
    assert 2/(3*hi**2) > F(1, 12)
    z = 5*(1+9**2)
    c = 16*9**5*z**4
    assert z == 410 and c == 26697337806240000
    assert 720000000**5 < (4*z*3)**12
    assert F(c, 6) - 1370 > 4*10**15
    assert 2*hi*2**28 < lo**64
    assert F(8, 2**10) < F(1, 2) and 114**2 < 2**28
    assert F(128*16, 18) < 114
    # (2/3)*w*(1-3w) = 1/18 - 2*(w-1/6)^2.
    for j in range(1, 124):
        p = F(j, 124)
        w = p*(1-p)
        assert F(2, 3)*w*((1-p)**3+p**3) == F(1, 18)-2*(w-F(1, 6))**2
    print("PASS balanced data, g > 720000000 and log acceptance < -4000000000000000")

    N = 33
    assert F(12, N**3)+F(2*N**20, 1)/lo**(N*N//2) < 1
    assert F(N**5, 1)/lo**N + F(2, N**4) < 1
    assert F(6*(1+N*N), N**7) + F(2, N**2) < F(1, 2)
    assert 4*F(1, N**12) < F(1, N**9)
    # Width two for the large compressed fixture below, K=3.
    assert 1 < 512/(hi**3+1/lo**3)**2 < 512/(lo**3+1/hi**3)**2 < 2
    print("PASS uniform conjugate constant and all polynomial safeguard endpoint bounds")



def derivatives(p, n):
    # Independent recurrence from p' = p - p^2, via Leibniz's rule.
    out = [p]
    for j in range(n-1):
        out.append(out[j]-sum(comb(j, k)*out[k]*out[j-k] for k in range(j+1)))
    return [F(0)] + out


def series_bound(k):
    # Upper bound on the absolute sum of coefficients for derivative k.
    # Applying p(1-p)d/dp to a polynomial of degree i costs at most 2i.
    return (2**(k-1))*factorial(k-1)


def cumulant_change_bracket(p, x):
    # A(s+x)-A(s) = log(1+p*(exp(x)-1)).
    # Bound exp then log by two independent rational Taylor intervals.
    assert abs(x) < F(1, 16)
    n = 16
    em = sum(x**j/factorial(j) for j in range(1, n))
    err = 2*abs(x)**n/factorial(n)
    ends = []
    for sign in (-1, 1):
        t = p*(em + sign*err)
        assert abs(t) < F(1, 8)
        ends.append(sum((-1)**(j-1)*t**j/j for j in range(1, n))
                    + sign*2*abs(t)**n/n)
    assert ends[0] <= ends[1]
    return ends


def poly(ds, x, k):
    return sum(ds[j]*x**j/factorial(j) for j in range(1, k))


def margin_fixture():
    # A binary array of size 2^18 by 2^18. Four circulant blocks, each
    # of size g/2. The two diagonal blocks have one extra diagonal entry
    # in their first g/4 rows; the unaugmented circulants omit the diagonal.
    g = 2**18
    count = g//4
    q = g//2
    degree = (26214, 104858)
    assert all(0 <= d < q-1 for d in degree)
    base = [d+q//2 for d in degree]
    assert base == [91750, 170394] and all(x % 2 == 0 for x in base)
    # Within each family: low, low+1, high, high+1. Group log effects
    # are +/-log(2) for rows, and their negatives for columns.
    block = [0, 0, 1, 1]
    odds = [F(1, 2), F(2)]
    p = {(a, b): odds[a]*odds[b]/(1+odds[a]*odds[b])
         for a, b in product(range(2), repeat=2)}
    deriv = {key: derivatives(prob, 10) for key, prob in p.items()}
    w = {key: d[2] for key, d in deriv.items()}
    D = [q*sum(w[a, b] for b in range(2)) for a in range(2)]
    assert D[0] == D[1] == F(41*g, 200)
    # log 2 in (2/3, 3/4) from 2*atanh(1/3).
    for a in range(2):
        residual = q*sum(p[a, b] for b in range(2)) - base[a] - F(1, 2)
        assert all(abs(residual+(2*a-1)*t) < 1 for t in (F(2, 3), F(3, 4)))
    margins = [base[a]+i % 2 for i, a in enumerate(block)]
    errors = [v - base[a]-F(1, 2) for v, a in zip(margins, block)]
    dr = [v/(1+D[a]) for v, a in zip(errors, block)]
    dc = [-v for v in dr]
    assert max(map(abs, dr)) < F(1, 512)
    for i, a in enumerate(block):
        assert sum(count*w[a, b]*dc[j] for j, b in enumerate(block)) == 0
        assert sum(count*w[b, a]*dr[j] for j, b in enumerate(block)) == 0
        assert (1+D[a])*dr[i] == errors[i] and (1+D[a])*dc[i] == -errors[i]
        assert D[a]*dr[i] != errors[i]  # Removing the prior term is wrong.

    def moments(x, k):
        return [[sum(count*v**j for v, label in zip(x, block) if label == a)
                 for j in range(k+1)] for a in range(2)]

    sr, sc = moments(dr, 2), moments(dc, 2)
    for side in range(2):
        for i, a in enumerate(block):
            direct = [F(0)]*3
            grouped = [F(0)]*3
            for j, b in enumerate(block):
                key = (b, a) if side else (a, b)
                ds = deriv[key]
                v = dr[j]-dc[i] if side else dr[i]-dc[j]
                for h in range(3):
                    direct[h] += count*sum(ds[h+k+1]*v**k/factorial(k)
                                           for k in range(3-h))
            for b in range(2):
                key = (b, a) if side else (a, b)
                ds = deriv[key]
                for h in range(3):
                    for k in range(3-h):
                        total = sum(comb(k, j)*(-1)**(k-j) *
                                    (sr[b][j]*dc[i]**(k-j) if side else
                                     dr[i]**j*sc[b][k-j]) for j in range(k+1))
                        grouped[h] += ds[h+k+1]*total/factorial(k)
            assert direct == grouped
            assert F(1, 16) < grouped[1]/g < F(1, 2)
    print(f"PASS g={g} compressed binary array, exact score cancellation and 24 grouped sums")

    cases = 0
    for fixture in range(3):
        ur = [x+F((i*3+fixture*4)%9-4, 512) for i, x in enumerate(dr)]
        uc = [x+F((i*7+fixture*3)%11-5, 512) for i, x in enumerate(dc)]
        for k in (6, 8, 10):
            bound = series_bound(k)
            direct, grouped, per_cell = F(0), F(0), F(0)
            for i, j in product(range(4), repeat=2):
                key = (block[i], block[j])
                ds = deriv[key]
                for sign, x in ((1, ur[i]-uc[j]), (-1, dr[i]-dc[j])):
                    val = poly(ds, x, k)
                    rem = bound*abs(x)**k/factorial(k)
                    lo, hi = cumulant_change_bracket(p[key], x)
                    assert val-rem <= lo <= hi <= val+rem
                    direct += sign*count**2*val
                    per_cell += count**2*rem
                    cases += 1
            for sign, r, c in ((1, ur, uc), (-1, dr, dc)):
                mr, mc = moments(r, k), moments(c, k)
                for a, b in product(range(2), repeat=2):
                    for l in range(1, k):
                        power = sum(comb(l, j)*(-1)**(l-j)*mr[a][j]*mc[b][l-j]
                                    for j in range(l+1))
                        grouped += sign*deriv[a, b][l]*power/factorial(l)
            radius = F(2**(k-1)*bound*g, factorial(k))*count*sum(
                abs(x)**k for x in ur+uc+dr+dc)
            assert direct == grouped and per_cell <= radius
    print(f"PASS 9 grouped comparisons, {cases} independent exp/log enclosures through degree 9")


def sharp_piece_constants():
    # Check finite implications of the inequalities in the piece theorem.
    # a' = 1/100 is a hypothetical lower curvature constant. e<3.
    a = F(1, 100)
    for g in (2, 3, 5, 16, 100, 1000):
        dim = 2*g-1
        L = 1+F(g, 2)
        assert L <= dim
        # Squared small-ball base at s = c*g, C=3. For g>=2,
        # 3^(2g) * (1/144)^(dim/2) < 1/2.
        c = a/(8*3*144)
        assert 3**(4*g)*(8*3*c/a)**dim < F(1, 4)
        # Exterior integration base with 2*pi>=6.
        assert 64*dim*L/(g*g*a*a*6) <= (8/a)**2
    print("PASS small-ball and exterior-integral constants for six dimensions")


def refinement():
    coeff = [0, 1]
    cases = 0
    for k in range(1, 101):
        assert sum(abs(x) for x in coeff) <= series_bound(k)
        assert F(2**(k-1)*series_bound(k)*4, factorial(k)*8**k) == F(1, k*2**k)
        nxt = [0]*(k+2)
        for j, a in enumerate(coeff):
            nxt[j] += j*a
            nxt[j+1] -= j*a
        coeff = nxt
    for g in (1, 35, 36, 37, 100, 144, 145, 4096, 262144, 10**8):
        for b in (2, 4, 17, max(2, g//6), 2*g):
            if b > 2*g:
                continue
            k, ops = 6, 0
            while k*k <= g and k*b <= g:
                assert g+k*k+k*b <= 3*g
                ops += k*k*b*b + k*g + k*k
                k *= 2
            assert ops <= 5*g*g
            assert k*k > g or k*b > g
            cases += 1
    print(f"PASS 100 derivative bounds and {cases} refinement budgets")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    finite_constants()
    geometry()
    margin_fixture()
    sharp_piece_constants()
    refinement()

