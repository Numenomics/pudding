"""Finite exact identities for the review. Run python3 -B check.py."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def signs(n):
    return product((-1, 1), repeat=n)


def density(x, widths):
    # Inclusion-exclusion for the sum of independent uniforms on [-w,w].
    n = len(widths)
    return sum(prod(s) * max(0, x + sum(a*b for a, b in zip(s, widths)))**(n-1)
               for s in signs(n)) / F(factorial(n-1) * 2**n * prod(widths))


# One unread sign per block, a central sum, labels aligned with the read signs.
t = F(1, 8)
one = {prod(1-t*z for z in s) for s in signs(8) if sum(s) == 0}
assert one == {(1-t*t)**4}
print("central sum with one unread sign per block", one.pop())

# Expose the first two columns of orthonormal rows (u,0,w,0), (0,1,0,0).
# The residual rank drops to one. The new basis may be rotated on survivors.
for k in (1, 10**20):
    u, w = F(k*k-1, k*k+1), F(2*k, k*k+1)
    assert w and u*u+w*w == 1
    assert u*u/100 + 8*w*w >= F(1, 100)
print("rank drop 2 to 1, exact covariance comparison passed")

# Two unread signs per block. Uniform input jitter, an exact weighted sum.
# Averaging the sign-conditioned density must give that of uniforms on [-2,2].
a, v = (2, -1, 1, 3), F(5, 3)
mass = weighted = F(0)
for s in signs(4):
    p = density(v-sum(x*y for x, y in zip(a, s)), tuple(map(abs, a))) / 16
    mass += p
    weighted += p * (1-t*s[0]*s[1]) * (1+t*s[2]*s[3])
assert mass == density(v, tuple(2*abs(x) for x in a))
assert weighted/mass == F(12289, 12672)
print("weighted continuous fiber density and product mean", mass, weighted/mass)

# True signs X are fair. Given X, a noisy estimate is Y/4 with P(Y=X)=3/4.
# Enumerate the entire joint law, including normalization of the accepted branch.
for branch in (F(1, 4), F(3, 4)):
    accepted = {}
    loss = F(0)
    for x in signs(3):
        accepted[x] = F(0)
        for y in signs(3):
            p = prod(F(3 if i == j else 1, 4) for i, j in zip(x, y)) / 8
            w = 1-(1-branch)*prod(1+F(j, 4) for j in y)
            clipped = min(2*branch, max(0, w))
            accepted[x] += p*clipped
            loss += p*abs(clipped-w)
    total = sum(accepted.values())
    output = [(1-branch)*prod(1+F(i, 8) for i in x)/8 + branch*p/total
              for x, p in accepted.items()]
    tv = sum(abs(p-F(1, 8)) for p in output) / 2
    assert sum(output) == 1 and total > 0 and tv <= loss
    if branch == F(1, 4):
        assert (total/(2*branch), tv, loss) == (F(73, 128), F(19765, 598016), F(83, 1024))
    else:
        assert (total, tv, loss) == (branch, 0, 0)
    print("branch, acceptance, TV, clipping bound", branch, total/(2*branch), tv, loss)
