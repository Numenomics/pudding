#!/usr/bin/env python3
"""Rational identities for the map review. No numerical integration or samples."""
from fractions import Fraction as F
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O to retain all assertions.")


# Adverse example. Flat prior, 36 successes in 48 trials.
p = F(36, 48)
h = 1 / (48 * p * (1 - p))
assert h == F(1, 9)
a = (2 * p - 1) / 3


def raw(z):
    return z + a * (z*z + 2) / 6


def clipped(z):
    square = z*z if abs(z) <= 3 else 6*abs(z) - 9
    return z + a * (square + 2) / 6


assert raw(-20) == raw(-16)
assert raw(-18) == -F(161, 18)
for sign in (-1, 1):
    z = 3*sign
    assert raw(z) == clipped(z)
    assert (clipped(z + sign) - clipped(z)) / sign == 1 + a*z/3
    assert 1 + a*z/3 == (F(5, 6) if sign < 0 else F(7, 6))
print("Unclipped fold at -18, minimum", raw(-18), "  Clipped slopes 5/6 and 7/6")


# Schur complement for flipped coefficients. The coordinates here are
# q = n dot theta and r = rho dot theta, so both axes are normalized.
for la, lb in [(F(2), F(5)), (F(3, 7), F(11, 5)), (F(3), F(3))]:
    d, e = (la + lb)/2, (la - lb)/2
    eff = 2*la*lb/(la + lb)
    assert la*lb == d*eff
    for q, r in product(map(F, range(-2, 3)), repeat=2):
        full = (la*(q+r)**2 + lb*(q-r)**2)/2
        cond = d*(q + e*r/d)**2
        assert full == cond + eff*r*r
    for g in (2, 5):
        assert (la*lb)**g == d * la**(g-1)*lb**(g-1)*eff
print("Null conditional, harmonic precision and prior determinant verified")


# Sparse bivariate polynomials with rational coefficients.
def add(*terms):
    out = {}
    for term in terms:
        for index, v in term.items():
            out[index] = out.get(index, 0) + v
    return {i: v for i, v in out.items() if v}


def mul(*terms):
    out = {(0, 0): F(1)}
    for term in terms:
        if isinstance(term, (int, F)):
            term = {(0, 0): F(term)}
        acc = {}
        for (i, j), a0 in out.items():
            for (k, l), b0 in term.items():
                key = (i+k, j+l)
                acc[key] = acc.get(key, 0) + a0*b0
        out = {i: v for i, v in acc.items() if v}
    return out


def diff(poly, j):
    return {(r-(j == 0), s-(j == 1)): v * (r, s)[j]
            for (r, s), v in poly.items() if (r, s)[j]}


def moment(i):
    if i % 2:
        return 0
    return factorial(i) // (2**(i//2)*factorial(i//2))


def mean(poly):
    return sum((v*moment(i)*moment(j) for (i, j), v in poly.items()), F(0))


def dot(v, w):
    return add(*(mul(a0, b0) for a0, b0 in zip(v, w, strict=True)))


def grad(poly):
    return [diff(poly, j) for j in range(2)]


def stein(v):
    return add(dot(z, v), *(mul(-1, diff(x, i)) for i, x in enumerate(v)))


def solve(poly):
    # For p_j homogeneous, (z.grad - Laplacian) sends p_j/j to
    # p_j minus terms of lower degree. Eliminate from the top.
    rest = poly
    potential = {}
    for degree in range(max(map(sum, poly)), 0, -1):
        block = {i: v/degree for i, v in rest.items() if sum(i) == degree}
        potential = add(potential, block)
        rest = add(rest, mul(-1, stein(grad(block))))
    assert rest == mul(mean(poly))
    return grad(potential)


z = [{(1, 0): F(1)}, {(0, 1): F(1)}]
# Two axes and a 3-4-5 direction. The weights sum to one.
rows = [(F(1, 4), F(1, 3), (1, 0)),
        (F(1, 4), F(-1, 4), (0, 1)),
        (F(1, 2), F(2, 7), (F(3, 5), F(4, 5)))]
m = [sum(c*a0*u[j] for c, a0, u in rows) for j in range(2)]
cubic = add(*(mul(c*a0/6, *([dot(z, u)]*3)) for c, a0, u in rows))
field = [add(*(mul(c*a0*u[j]/6, add(mul(dot(z, u), dot(z, u)), mul(2)))
               for c, a0, u in rows)) for j in range(2)]
assert stein(field) == cubic and solve(cubic) == field
assert [mean(x) for x in field] == [x/2 for x in m]
der = [grad(x) for x in field]
trace2 = add(*(mul(der[i][j], der[j][i]) for i, j in product(range(2), repeat=2)))
quartic = mul(F(-1, 77), *([add(z[0], z[1])]*4))
residual = add(quartic, dot(grad(cubic), field),
               mul(F(-1, 2), add(dot(field, field), trace2)))
assert mean(residual) == mean(quartic) + mean(mul(cubic, cubic))/2
assert mean(add(dot(field, field), trace2)) == mean(mul(cubic, cubic))
print("Coupled cubic, volume term and mean residual verified. E R =", mean(residual))

# Precision tilt at reference Gaussian. Its two deterministic corrections
# must use the unshifted field mean and half the trace, with negative signs.
ell = (F(-1, 5), F(3, 7))
mat = ((F(1, 7), F(-2, 13)), (F(-2, 13), F(1, 9)))
az = [dot(row, z) for row in mat]
tilt = add(mul(-1, dot(ell, field)), mul(F(-1, 2), dot(z, az)))
constant = -(sum(x*y for x, y in zip(ell, m, strict=True)) + mat[0][0]+mat[1][1])/2
assert mean(tilt) == constant != 0
shift = [add(x, mul(-y)) for x, y in zip(z, ell, strict=True)]
assert add(mul(F(-1, 2), dot(shift, shift)), mul(-1, dot(ell, shift)),
           mul(F(1, 2), dot(z, z))) == mul(sum(x*x for x in ell)/2)
poly = add(residual, tilt)
assert stein(solve(poly)) == add(poly, mul(-mean(poly)))
assert 49*F(2, 2000) < F(1, 9)
print("Linear shift, trace, quartic Stein solve and cutoff verified. Tilt mean =", constant)


# Exact finite law exhibiting the gap between free and independent coupling.
q = [F(1, 2), F(1, 3), F(1, 6)]
target = [F(1, 4), F(1, 4), F(1, 2)]
excess = sum(max(p0-2*q0, 0) for p0, q0 in zip(target, q, strict=True))
selected = [F(5, 12), F(1, 4), F(1, 3)]
other = [2*x-y for x, y in zip(q, selected, strict=True)]
assert min(other) >= 0 and sum(other) == sum(selected) == 1
assert sum(abs(x-y) for x, y in zip(selected, target, strict=True))/2 == excess
joint = [[(selected[i]*other[j]+other[i]*selected[j])/2 for j in range(3)] for i in range(3)]
assert list(map(sum, joint)) == q and list(map(sum, zip(*joint))) == q
iid = max(sum(pi*b for pi, b in zip(target, mask, strict=True)) - 1
          + (1-sum(qi*b for qi, b in zip(q, mask, strict=True)))**2
          for mask in product((0, 1), repeat=3))
assert iid == F(7, 36) > excess == F(1, 6)
print("Finite two-candidate errors under free coupling and iid sampling:", excess, iid)


# Rational Gaussian CDF enclosures. pi/4 = atan(1/2) + atan(1/3).
def pi_partial(n):
    return 4*sum(F((-1)**i, (2*i+1)*j**(2*i+1)) for j in (2, 3) for i in range(n))


lo, hi = F(39894228, 10**8), F(39894229, 10**8)
assert 2*pi_partial(17)*lo**2 < 1 < 2*pi_partial(16)*hi**2


def cdf(x, lower):
    series = sum((-1)**k*x**(2*k+1)/(2**k*factorial(k)*(2*k+1))
                 for k in range(14 if lower else 15))
    assert series > 0
    return F(1, 2) + (lo if lower else hi)*series


p = F(3, 4)
v = F(2, 3)
x = F(4, 3)
assert v*v == (2*p-1)**2/(3*p*(1-p))
free_bound = 2*cdf(x, True)-1-cdf(x-v, False)
iid_bound = cdf(x, True)**2-cdf(x-v, False)
assert free_bound > F(7006, 100000)
assert iid_bound > F(783, 10000)
print("p=3/4, b=1, N=2, x=4/3. Limiting TV > 0.07006 even coupled, > 0.0783 iid")
