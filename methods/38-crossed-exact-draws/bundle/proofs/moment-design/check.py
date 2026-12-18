"""Exact certificate checks. Run with python3 -B -W error check.py."""
from fractions import Fraction as F
from itertools import product
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")


# After third-moment minimization in (5), compare constant and sqrt(2)
# coefficients of the l^2, l*u, u^2 terms multiplying p.
q = (24 - F(16**2, 12), F(2*16*4, 12), -6 - F(4**2, 12))
check((q[0]/2 + q[2], q[1]/2) == (-6, F(16, 3)))
check((q[0], q[1]/2) == (F(8, 3), F(16, 3)))
check(q[0]/2 == F(4, 3))
check(16**2 * 2 > 18**2 and 16**2 * 2 < (3*12-8)**2)
check([comb(4, i)*(1+(-1)**i)-(i == 0) for i in range(5)] == [1, 0, 12, 0, 2])
check(sum((a+b)**4 for a, b in product((-1, 1), repeat=2)) == 4*8)
print("(5) fourth-power certificate: positive mean term and cross coefficient < 12")

# (4), (9), (15), coefficient identities for local signals (t = a^2).
for t in map(F, range(3)):
    v, w = 1+t, 3+6*t+t**2
    target = (2*w+6*v**2+6*2*2*v+3*4)/12
    envelope = 2*(w+6*v+3)/3
    check(envelope-target == 4+4*t)
    check(6*2*v/9 + F(24*2, 144) == (5+4*t)/3)
print("(4), (9), (15) local acceptance and residual variance constants verified")

# (10), finite balanced design. Only rational bounds enter.
g, L = 4096, 8
check(g == L**4)
h = 2*(1-F(1, g))/(g+4) + F(2, g*(2*g+4))
check(g*g*h == F((2*g-2)*g, g+4) + F(2*g, 2*g+4))
check(F(g, 1)**2 > L*L*(2*g+4))  # all-success adverse case fails the tail test
lam = (1+F(1, g))**4 / (3*(1-F(9, L**2)))
check(0 < lam < 1 and L**2 == 64)
loss = 2*g*(3*lam/g + (105*lam**2/(2*g*g)+F(2, 2**32*L))/(1-lam))
loss -= g*g*(h*h/4-h**3/3)
check(loss < F(4, 3)+F(4, 81))
print(f"(10) g={g}, -log(acceptance) < {int(1000*loss)+1}/1000 < log 4")

# (21), univariate Gaussian divergence and global derivative identity.
# The interpolation grid exceeds each polynomial's individual degrees.
for s, d, h in product(map(F, range(-2, 3)), range(5), range(3)):
    field = s**3+3*h*s+4*d*(s*s+2*h)+6*d*d*s+4*d**3
    deriv = 3*s*s+3*h+8*d*s+6*d*d
    check(s*field-h*deriv == (s+d)**4-(d**4+6*h*d*d+3*h*h))
    check(deriv == 3*(s+F(4*d, 3))**2 + 3*h + F(2*d*d, 3))
print("(21) cubic divergence and monotonicity polynomial identities verified")

# Three equally likely scores, with nonzero clipping and two spares.
m, k = 4, 2
b, a = F(k, m+k), F(1, 4)
scores = (-2*a, F(0), 2*a)
W = {u: max(a-u, 0) for u in scores}
H = {u: max(u-a, 0) for u in scores}
mean = sum(H.values()) / 3
check(sum(W.values()) == 3*b and mean > 0)


def event(xs):
    return sum(H[x] for x in xs) > m*mean


def avg(j, func):
    return sum((func(xs) for xs in product(scores, repeat=j)), F(0))/3**j


V = {j: avg(j, event) for j in range(m-1, m+k+1)}
J = avg(m, lambda xs: abs(sum(H[x]-mean for x in xs)))/2
check(avg(m, lambda xs: event(xs)*sum(xs)) == J+m*b*(V[m]-V[m-1]))
for j in (m+1, m+2):
    check(V[j]-2*V[j-1]+V[j-2] == avg(
        j, lambda xs: event(xs)*(1-W[xs[0]]/b)*(1-W[xs[1]]/b)))
for pair in product(scores, repeat=2):
    density = sum(3*W[u]-(sum(W[x] for x in pair+(u,))-1) for u in scores)/3
    check(density == 1-sum(W[x]-b for x in pair))
print(f"(20) finite marked event, J={J}, both second differences and group density verified")
powers = [(1+F(j*j, 5))/2 for j in (1, 2)]
check(powers == [F(3, 5), F(9, 10)])
print("(17) delta=1/5 gives one-spare exponent 3/5 and two-spare exponent 9/10")
