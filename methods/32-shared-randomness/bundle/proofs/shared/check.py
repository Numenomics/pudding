"""Finite integer certificates for the accompanying proofs. No data or sampling."""


def require(condition, claim):
    if not condition:
        raise ArithmeticError(claim)


def signed_tilt():
    # Degree at most 1 in f, t, y and 2 in u. Tensor interpolation proves
    # the identity everywhere, with c^2 replaced by t+(1-t)u^2.
    for f in (0, 1):
        for t in (0, 1):
            for y in (0, 1):
                for u in (-1, 0, 1):
                    left = f + (1 - f) * (2 * u - u * u) - 2 * u * y
                    right = t + (1 - t) * u * u + (f - t) * (1 - u)**2
                    right -= 2 * u * (y - (1 - t) * (1 - u))
                    require(left == right, "predictable tilt identity (18)")


def shift_interval():
    # Write R=B cosh(ig), S=B sinh(ig), so B^2=R^2-S^2.
    # The next edge times (1-c^2) is (1+c^2)R+2cS. After substitution
    # the identity has degree at most two in each of c, R, S, z.
    grid = (-1, 0, 1)
    for c in grid:
        for R in grid:
            for S in grid:
                for z in grid:
                    left = c*c*z*z - (z - R - c*S)**2
                    right = c*c*(R*R - S*S)
                    right += (z - R)*((1 + c*c)*R + 2*c*S - (1 - c*c)*z)
                    require(left == right, "uniform interval identity (23)")


def singular_paths():
    # Reference probabilities (1/2,1/2,0), proposal probabilities
    # (a^2,b^2,50-a^2-b^2)/50. On ordinary branches, the ratio of
    # sqrt(phi*q) to row affinity is a/(a+b) or b/(a+b).
    def row(a, b):
        require((a + b) > 0 and 120 % (a + b) == 0, "row scale")
        masses = (a*a, b*b, 50 - a*a - b*b)
        factors = (120*a//(a + b), 120*b//(a + b), 0)
        require(min(masses) >= 0, "negative probability")
        return tuple(zip(masses, factors))

    first = row(5, 5)
    middle = (row(7, 1), row(1, 5), row(2, 2))
    last = (row(2, 4), row(5, 3), row(3, 1))
    total = ordinary = normalized = 0
    selected = [0, 0, 0]
    for i, (a, u) in enumerate(first):
        for j, (b, v) in enumerate(middle[i]):
            for k, (c, w) in enumerate(last[j]):
                total += a*b*c
                normalized += u*v*w
                if max(i, j, k) < 2:
                    ordinary += a*b*c
                if j == 0:
                    selected[i] += a*b*c
    require(total == 50**3 and 0 < ordinary < total, "singular path accounting")
    require(normalized == 120**3, "product of affinity-normalized factors")
    require(selected[0] == 49*selected[1] > 0, "conditioning on the middle row")


def words(q, m):
    for index in range(q**m):
        yield tuple((index // q**i) % q for i in range(m))


def roots(q, k, m):
    # A complete table, grouped into cyclic orbits. omega=1/16.
    # In a matching bin the mass is 15/(16k), otherwise 1/(16(q-k)).
    denominator = 16*k*(q-k)
    good = 15*(q-k)
    bad = k
    require(k*good + (q-k)*bad == denominator, "root normalization")
    for bins in words(q, m):
        joint = central = matches = 0
        for suffix in words(q, m - 1):
            base = (0,) + suffix
            counts = [0]*m
            for shift in range(q):
                mass = 1
                every = True
                for i in range(m):
                    match = (bins[i] - base[i] - shift) % q < k
                    counts[i] += match
                    mass *= good if match else bad
                    every = every and match
                joint += mass
                if every:
                    matches += 1
                    central += mass
            # This verifies the two possible coefficients of every child
            # in (25), for arbitrary child values, group sizes and shifts.
            require(counts == [k]*m, "unbalanced conditional log densities")
        require(joint == denominator**m, "uniform root marginal")
        require(matches == k**m, "all-root match multiplicity")
        require(central*16**m == joint*15**m, "central recovery")
        require(matches*16**m < q**m*15**m, "unweighted adverse control")


def rejection_bound():
    # With c^2=1/2 and p=1/3, c_p^2=1/4. The ratio is <7/20 iff
    # (3+2sqrt(2))^13 < 3^21. Multiply in Z[sqrt(2)] then square.
    a, b = 1, 0
    for _ in range(13):
        a, b = 3*a + 4*b, 2*a + 3*b
    gap = 3**21 - a
    require(gap > 0 and gap*gap > 2*b*b, "strict 7/20 comparison")


if __name__ == "__main__":
    signed_tilt()
    shift_interval()
    singular_paths()
    roots(3, 1, 3)
    roots(5, 2, 3)
    rejection_bound()
    print("Exact identities (18), (23), singular paths, 152 root-bin vectors and 7/20 verified.")
