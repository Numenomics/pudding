#!/usr/bin/env python3
"""Exact identities and rational inequalities only. No sampling."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute")

# Gaussian integration exact through degree six in each coordinate.
weights = [F(7, 18), F(1, 4), F(1, 20), F(1, 180)]
grid = [(x, weights[abs(x)]) for x in range(-3, 4)]
assert [sum(w*x**k for x, w in grid) for k in range(7)] == [1, 0, 1, 0, 3, 0, 15]
second = variance = cost = omitted = 0
for (x, wx), (y, wy) in product(grid, repeat=2):
    # C = x^3 + 2 x^2 y - x y^2 + 3 y^3, Q4 = (x-y)^4/24.
    c = x**3 + 2*x*x*y - x*y*y + 3*y**3
    a, b = 3*x*x + 4*x*y - y*y, 2*x*x - 2*x*y + 9*y*y
    u, v = F(a+4, 3), F(b+22, 3)
    d, e, f = F(6*x+4*y, 3), F(4*x-2*y, 3), F(-2*x+18*y, 3)
    assert x*u + y*v - d - f == c
    assert x*(x**3+3*x) - (3*x*x+3) == x**4-3
    # Second coefficient of log det(I+tD) via the 2-by-2 determinant.
    log2 = d*f - e*e - (d+f)**2/2
    assert log2 == -(d*d+2*e*e+f*f)/2
    second += wx*wy*(F((x-y)**4, 24)+a*u+b*v-(u*u+v*v)/2+log2)
    variance += wx*wy*c*c
    cost += wx*wy*(u*u+v*v-2*log2)
    omitted += wx*wy*(d+f)**2
assert cost == variance == 195 and second == (variance+1)/2 == 98
assert omitted == F(500, 9)  # deleting the trace shift leaves a linear error
print("Cubic Stein identity and log determinant: E C^2 =", variance, "E R =", second)
print("Omitting trace shift leaves variance", omitted)

# Signed threshold identity and pair averaging, exhaust a two-point law.
m, n = 3, 4
a = -F(1, 4)
law = [(-F(2, 3), F(3, 5)), (F(1), F(2, 5))]
def h(x):
    return max(x-a, F(0))

def w(x):
    return n*max(a-x, F(0))

eh = sum(p*h(x) for x, p in law)
assert sum(p*w(x) for x, p in law) == 1 and sum(p*x for x, p in law) == 0
probs = {}
score = excess = diff = norm = 0
for j in (m-1, m, n):
    probs[j] = 0
    for sample in product(law, repeat=j):
        xs, prob = [], F(1)
        for x, p in sample:
            xs.append(x)
            prob *= p
        gap = sum(map(h, xs))-m*eh
        hit = gap > 0
        probs[j] += prob*hit
        if j == m:
            score += prob*hit*sum(xs)
            excess += prob*max(gap, 0)
        if j == n:
            t = [F(1)-w(x) for x in xs]
            pair = (sum(t)**2 - sum(x*x for x in t))/(2*comb(n, 2))
            diff += prob*hit*pair
            norm += prob*pair*pair
assert score == excess + F(m, n)*(probs[m]-probs[m-1])
assert isinstance(diff, F) and isinstance(norm, F)
assert diff == probs[n]-2*probs[m]+probs[m-1] != 0
assert norm == sum(p*(1-w(x))**2 for x, p in law)**2/comb(n, 2)
print("Selection identity: score =", score, "second difference =", diff)

# Leading Wick variances after scaling by gb^2, fair data.
c, h0, incident = F(2), F(8), F(8)
h3 = c*c*h0*incident/32
h4 = (h0/4)**2 * 2*c*c/16
v = (2*(h0/4)**2, (h0/4)**2*c*c/4, h3/6, h4/6)
assert sum(v) == F(41, 3) and sum(v[2:]) == F(5, 3)
print("Fair data: total variance constant", sum(v), "optimized", sum(v[2:]))

# Rigorous normal CDF bounds on [0,3/2]. pi/4 = atan(1/2)+atan(1/3).
def pi_sum(k):
    return 4*sum(F((-1)**i, (2*i+1)*j**(2*i+1)) for j in (2, 3) for i in range(k))

lo, hi = F(398, 1000), F(400, 1000)
assert 2*pi_sum(9)*lo**2 < 1 < 2*pi_sum(8)*hi**2

def phi_bound(x, lower):
    assert 0 < x <= F(3, 2)
    # Integrate the Taylor polynomial of exp(-t^2/2) with signed remainder.
    s = sum((-1)**i*x**(2*i+1)/(2**i*factorial(i)*(2*i+1))
            for i in range(10 if lower else 11))
    assert s > 0
    return F(1, 2) + (lo if lower else hi)*s

p = F(3, 4)
assert (2*p-1)**2/(3*p*(1-p)) == F(2, 3)**2
bound = phi_bound(F(3, 2), True)**2 - phi_bound(F(5, 6), False)
assert bound > F(44, 625) > F(7, 100)
print("p=3/4, b=1: limiting two-candidate TV >", F(44, 625))
