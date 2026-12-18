"""Finite exact audits of the crossed-logistic band argument. No random draws."""

from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O so assertion checks remain active.")


def add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for poly in (a, b):
        for i, x in enumerate(poly):
            c[i] += x
    return c


def scale(a, k):
    return [x * k for x in a]


def multiply(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def derivative(a):
    return [i * x for i, x in enumerate(a) if i]


def evaluate(a, t):
    val = F(0)
    for x in reversed(a):
        val = val * t + x
    return val


def expansion_and_dual():
    # Coefficients of (1-x)^a times the proposed negative-binomial series.
    degree = 12
    for a in range(1, 13):
        denominator = [(-1) ** j * comb(a, j) for j in range(a + 1)]
        series = [comb(a + j - 1, j) for j in range(degree + 1)]
        assert multiply(denominator, series)[:degree + 1] == [1] + [0] * degree
        for j, value in enumerate(series):
            assert (1 + j) ** 2 * value <= a * (a + 1) * comb(j + a + 1, j)
    # Exact change of origin for a nonzero midpoint in odds coordinates.
    x, y, middle = F(9, 4), F(1, 17), F(2)
    s, t = (x - middle) / (x + middle), (y - middle) / (y + middle)
    assert (1 + s) * (1 - t) / (2 * (1 - s * t)) == x / (x + y)
    assert abs(s) <= F(1, 4) < abs(t) < 1

    # w^n times the nth derivative in probability of Bernoulli KL, at r=p.
    # After multiplication by w=p(1-p), these are polynomials in p.
    p, q = [0, 1], [1, -1]
    w = multiply(p, q)
    cumulant3 = multiply(w, derivative(w))
    third = multiply(w, add(multiply(p, p), scale(multiply(q, q), -1)))
    assert third == scale(cumulant3, -1) + [0]
    cubes = add(multiply(multiply(p, p), p), multiply(multiply(q, q), q))
    # (1-p)^3 + p^3 = 1 - 3w. Both terms at a shifted r cost at most 2^3.
    assert cubes == add([1], scale(w, -3)) + [0]
    assert F(2 * 2**3, factorial(4)) == F(2, 3)
    assert F(2, 3) * F(1, 4) == F(1, 6) < 1
    assert F(15, 16) * F(16, 81) + F(1, 16) * F(2, 3) < F(1, 4)
    assert 8 * (F(2, 3) - F(1, 4)) * (10 * 2**16)**4 * 16 > 2**82 > 1215 * 10**20
    print("PASS local series through degree 12, KL cubic sign and both fourth bounds")
    print("PASS revised explicit proposals have -log(acceptance) > 10^20")


def derivative_sums():
    # Log derivatives from a polynomial product, compared to direct cell sums.
    # Repeated query points and opposite-side orientation are intentional.
    rows = (F(1, 3), F(2), F(2))
    cols = (F(1, 5), F(7, 3), F(11))
    count = 0
    for points, neighbors, sign in ((rows, cols, 1), (cols, rows, -1)):
        product = [1]
        for odds in neighbors:
            product = multiply(product, [1, 1 / odds])
        # (t d/dt)^r log(product) = numerator / product**r.
        numerator = [0] + derivative(product)
        cumulant = [0, 1]
        for r in range(1, 13):
            for odds in points:
                via_product = evaluate(numerator, odds) / evaluate(product, odds)**r
                direct = sum(evaluate(cumulant, odds / (odds + z)) for z in neighbors)
                assert via_product == direct
                if sign < 0 and r >= 2:
                    oriented = sum(evaluate(cumulant, z / (odds + z)) for z in neighbors)
                    assert sign**r * via_product == oriented
                count += 1
            numerator = [0] + add(multiply(derivative(numerator), product),
                                  scale(multiply(numerator, derivative(product)), -r))
            cumulant = multiply([0, 1, -1], derivative(cumulant))
    print(f"PASS {count} exact incident derivative sums, including repeated odds and column signs")


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(a):
    n = len(a)
    rows = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = scale(rows[j], 1 / rows[j][j])
        for i in range(n):
            if i != j:
                rows[i] = add(rows[i], scale(rows[j], -rows[i][j]))
    return [row[n:] for row in rows]


def weighted_kernel():
    odds = (F(1, 3), F(2), F(4), F(1, 7), F(3, 5), F(9))
    n = len(odds)
    g = n // 2

    def opposite(i, j):
        return (i < g) != (j < g)

    eye = matrix(n, lambda i, j: F(i == j))
    weights = matrix(n, lambda i, j: odds[i] * odds[j] / (odds[i] + odds[j])**2
                     if opposite(i, j) else F(0))
    degrees = list(map(sum, weights))
    pi = [x / sum(degrees) for x in degrees]
    kernel = matrix(n, lambda i, j: weights[i][j] / degrees[i])
    lazy = matrix(n, lambda i, j: (eye[i][j] + kernel[i][j]) / 2)
    two = matmul(lazy, lazy)
    d = min(kernel[i][j] / (2 * pi[j]) for i in range(n) for j in range(n)
            if opposite(i, j))
    assert 0 < d < 1 and sum(pi[:g]) == F(1, 2)
    base = matrix(n, lambda i, j: eye[i][j] - kernel[i][j] + pi[j])
    perturbation = matrix(n, lambda i, j: (eye[i][j] - F(1, n)) / degrees[i])
    resolvent = inverse(base)
    assert matmul(resolvent, base) == eye
    for i in range(n):
        assert sum(kernel[i]) == 1
        assert sum(map(abs, resolvent[i])) <= 1 + 4 / d
        assert sum(map(abs, perturbation[i])) <= 2 / min(degrees)
        for j in range(n):
            assert two[i][j] >= d * pi[j] / 2
            for op in (kernel, perturbation, resolvent):
                assert pi[i] * op[i][j] == pi[j] * op[j][i]
    # The unmodified bipartite kernel has no common same-side and cross-side mass.
    assert sum(min(col) for col in zip(*matmul(kernel, kernel))) == 0

    # Two distinct damped, substochastic steps in the centered span argument.
    def damped(factor):
        return matrix(n, lambda i, j: (eye[i][j] + factor * weights[i][j]
                                       / (1 + factor * degrees[i])) / 2)

    pair = matmul(damped(F(3, 2)), damped(F(2, 3)))
    mass = sum(min(col) for col in zip(*pair))
    assert all(sum(row) <= 1 for row in pair) and 0 < mass < 1
    # Differences of two rows with missing mass appended at the zero state.
    augmented = [row + [1 - sum(row)] for row in pair]
    for row in augmented:
        for other in augmented:
            assert sum(abs(x - y) for x, y in zip(row, other)) <= 2 * (1 - mass)
    print("PASS weighted reversibility, resolvent, lazy minorization and damped span contraction")


def grouped_displacements():
    # Fixed legal margins from a matrix with row sets of ones
    # {1}, {2,3}, {1,2,4}, {1,2,3,4}, {1,2,3,5}.
    counts = (1, 2, 3, 4, 4, 1, 1, 2, 3, 4)
    odds = (F(1, 3), F(1, 3), F(3), F(3), F(3), F(1, 4), F(1, 4),
            F(1, 4), F(5), F(5))
    g = 5
    assert sum(counts) == g * g and all(0 < x < g for x in counts)
    groups = ((0, 1), (2, 3, 4), (5, 6, 7), (8, 9))
    n = 2 * g
    w = matrix(n, lambda i, j: odds[i] * odds[j] / (odds[i] + odds[j])**2
               if (i < g) != (j < g) else F(0))
    degrees = list(map(sum, w))
    residual = [F(0)] * n
    for group in groups:
        average = F(sum(counts[i] for i in group), len(group))
        for i in group:
            residual[i] = counts[i] - average
            assert residual[i]**2 <= 4 * min(counts[i], g - counts[i])
    zeta = [residual[i] / (1 + degrees[i]) for i in range(n)]
    assert sum(zeta) == 0 and any(zeta)
    for i in range(n):
        offdiag = sum(w[i][j] * zeta[j] for j in range(n))
        assert offdiag == 0
        assert (1 + degrees[i]) * zeta[i] - offdiag == residual[i]
    # Groupwise polynomial contributions to the two terms in the log ratio.
    degree = 28
    assert 2 - F(degree, 2 * (1 + 1)) == -5
    shifted = [x + F(i - 3, 11) for i, x in enumerate(zeta)]
    for vector in (zeta, shifted):
        sums = [[sum(vector[i]**q for i in group) for q in range(degree)]
                for group in groups]
        for a in (0, 1):
            for b in (2, 3):
                for q in range(degree):
                    direct = sum((vector[i] - vector[j])**q
                                 for i in groups[a] for j in groups[b])
                    grouped = sum((-1)**(q-r) * comb(q, r) * sums[a][r] * sums[b][q-r]
                                  for r in range(q+1))
                    assert direct == grouped
    print("PASS grouped score cancellation and both binomial sums through degree 27")


def exponents_and_switch():
    # Exponents in D_* with all multiplicative lower constants dropped except 1/2.
    inv_d = 1 + 1 + 2
    energy = 2 * F(5, 2) + 1
    widening = 2 * energy + inv_d
    inverse_fourth = 2 + F(3, 4) + inv_d
    cubic_error = 2 + 2 * inverse_fourth + widening
    quartic = 2 * cubic_error + widening
    slack = 2 + 4 * inverse_fourth
    assert (quartic, slack) == (79, 29)
    assert F(3, 2) * (256 * quartic + 40) == 30396
    assert F(3, 2) * (257 * quartic - 1 + 40) == 30513
    assert 256 * slack + 40 == 7464
    assert 2 ** int(slack) > 15 * 3**4 == 1215
    # Symbolic numerator of 2-r+(r-P)/P = -1 for r=2(k+1), P=(k+1)/k.
    k, k1 = [0, 1], [1, 1]
    r = scale(k1, 2)
    assert add(multiply(add([1], scale(r, -1)), k1), multiply(r, k)) == [-1, -1, 0]
    print("PASS original log(g) > 30396, log(-log(acceptance)) > 7464, revised exponent -1")

    target = (F(1, 2), F(1, 2))
    success = (F(3, 4) * F(1, 3), F(1, 4))
    failure = 1 - sum(success)
    cap = 3
    complete = tuple(sum(failure**j * s for j in range(cap)) + failure**cap * p
                     for s, p in zip(success, target))
    interrupted = (success[0] + (1 - success[0]) / 2, (1 - success[0]) / 2)
    assert complete == target
    assert interrupted == (F(5, 8), F(3, 8)) != target
    print("PASS complete-attempt switch gives (1/2, 1/2), interruption gives (5/8, 3/8)")


if __name__ == "__main__":
    expansion_and_dual()
    derivative_sums()
    weighted_kernel()
    grouped_displacements()
    exponents_and_switch()
