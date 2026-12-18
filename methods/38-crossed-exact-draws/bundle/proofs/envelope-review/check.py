"""Balanced crossed logistic case. No random numbers or floating point."""
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Intervals with integer endpoints in units of 10^-124. The extra digits
# allow cancellation when a power-sum monomial is multiplied by g^18.
SCALE = 10**124


class I:
    __slots__ = ("l", "h")

    def __init__(self, lo, hi=None):
        assert isinstance(lo, int) and (hi is None or isinstance(hi, int))
        self.l, self.h = (lo*SCALE, lo*SCALE) if hi is None else (lo, hi)
        assert self.l <= self.h

    def __add__(self, b):
        if isinstance(b, int):
            return I(self.l+b*SCALE, self.h+b*SCALE)
        return I(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            a, c = self.l*b, self.h*b
            return I(min(a, c), max(a, c))
        vals = self.l*b.l, self.l*b.h, self.h*b.l, self.h*b.h
        return I(min(vals)//SCALE, -(-max(vals)//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, int):
            assert b > 0
            return I(self.l//b, -(-self.h//b))
        assert b.l > 0
        return self * I(SCALE**2//b.h, -(-SCALE**2//b.l))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        a, t = self, I(1)
        while n:
            if n & 1:
                t = t*a
            n //= 2
            if n:
                a = a*a
        return t

    def root(self):
        assert self.l >= 0
        return I(isqrt(self.l*SCALE), isqrt(self.h*SCALE)+1)


def exp_pos(x):
    # Positive series at x/64 <= 1/2. Remaining terms after 95 < 2*t_96.
    assert 0 <= x.l <= x.h <= 32*SCALE
    t = r = I(1)
    for k in range(1, 96):
        t = t*x/(64*k)
        r += t
    return (r + I(0, (t*x/(64*96)).h*2))**64


def atan_inv(n):
    # Consecutive odd and even truncations, atan(1/n).
    r = sum(I((-1)**k)/((2*k+1)*n**(2*k+1)) for k in range(206))
    return r + I(0, (I(1)/(413*n**413)).h)


def show(label, x, digits=15):
    scale = SCALE//10**digits

    def fixed(n):
        return f"{n//10**digits}.{n%10**digits:0{digits}d}"

    assert x.l >= 0 and x.h-x.l < scale
    print(f"{label}  [{fixed(x.l//scale)}, {fixed(-(-x.h//scale))}]")


def within(x, lo, hi, digits):
    assert x.l*10**digits > lo*SCALE and x.h*10**digits < hi*SCALE


def equal(x, y):
    diff = x-y
    assert -10**75 < diff.l <= 0 <= diff.h < 10**75


g, L = 4096, 8
n = 2*g
pi = 4*(atan_inv(2)+atan_inv(3))
within(pi, 3141592653589793, 3141592653589794, 15)
lam = (1+I(1)/g)**4/(3*(1-I(9)/64))
a = exp_pos(lam)-1
tail = (1+a)*2/(exp_pos(I(32))*(2*pi).root()*L)
z = 1+3*a/g+tail
ZH = z**n
rho = (I(g+4)/(2*g+4)).root()
delta = (1-rho)/g


def gauss(r):
    # Absolute moment. Signed odd moments are set to zero separately.
    if r < 2:
        return (I(2)/pi).root() if r else I(1)
    return (r-1)*gauss(r-2)


def tilted(r):
    t = sum(I(comb(r, k)*factorial(k)*L**(r-k))/L**k for k in range(r+1))
    return (gauss(r)+a*gauss(r+4)/g+tail*t)/z


# A monomial is a sorted tuple of power-sum indices. Positive labels are
# rows and negative labels columns. The empty tuple denotes the constant.
def add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + v
    return out


def times(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            key = tuple(sorted(i+j))
            out[key] = out.get(key, 0) + x*y
    return out


def scale(p, c):
    return {k: v*c for k, v in p.items()}


def cell_power(h):
    # Sum (x_i + y_j - delta*(S1+T1))^h / (g+4)^(h/2).
    out = {}
    for i in range(h+1):
        for j in range(h-i+1):
            k = h-i-j
            c = (-delta)**k * comb(h, i)*comb(h-i, j)
            c = c*g**((i == 0)+(j == 0))/(g+4)**(h//2)
            for m in range(k+1):
                key = tuple(sorted(t for t in (i, -j)+(1,)*m+(-1,)*(k-m) if t))
                out[key] = out.get(key, 0) + c*comb(k, m)
    return out


@lru_cache(None)
def subsets(labels):
    # Repeated labels are indistinguishable apart from binomial factors.
    counts = [(k, labels.count(k)) for k in sorted(set(labels))]
    result = []
    for take in product(*(range(c+1) for _, c in counts)):
        mult, degree, rest = 1, 0, ()
        for (k, count), j in zip(counts, take):
            mult *= comb(count, j)
            degree += k*j
            rest += (k,)*(count-j)
        result.append((mult, degree, rest))
    return result


def make_integrator(abs_moment):
    mu = [abs_moment(i) if i % 2 == 0 else I(0) for i in range(19)]

    @lru_cache(None)
    def single(size, labels):
        if not labels:
            return I(1)
        if sum(labels) % 2:
            return I(0)
        # Fix the index of the last power sum. Which other sums use it?
        total = I(0)
        for mult, degree, rest in subsets(labels[:-1]):
            r = labels[-1]+degree
            if r % 2 == 0:
                total += mult*mu[r]*single(size-1, rest)
        return size*total

    def integral(p, nrow=g):
        total = I(0)
        for labels, val in p.items():
            rows = tuple(t for t in labels if t > 0)
            cols = tuple(-t for t in reversed(labels) if t < 0)
            if sum(rows) % 2 == sum(cols) % 2 == 0:
                total += val*single(nrow, rows)*single(g, cols)
        return total

    return integral


def split_row(p):
    # Replace each S_k by S'_k + X^k. Group by the exponent of X.
    result = [{} for _ in range(5)]
    for labels, val in p.items():
        rows = tuple(t for t in labels if t > 0)
        cols = tuple(t for t in labels if t < 0)
        for mult, k, rest in subsets(rows):
            target = result[k]
            target[cols+rest] = target.get(cols+rest, 0) + mult*val
    return result


Q, B = make_integrator(gauss), make_integrator(tilted)
U = scale(cell_power(4), I(1)/12)
gap = scale(cell_power(6), I(1)/45)
nu = Q(U)
s = add(U, {(): -nu})
t = add(s, scale(gap, -1))
s2 = times(s, s)
v, w = Q(s2), B(s2)
lower = 1+Q(t)
upper = 1+(v+ZH*w)/4
acc = lower/upper
old = exp_pos(2*lam*(3-I(10395)/8**8)-nu)/upper
h = 2*(1-I(1)/g)/(g+4)+I(2)/(g*(2*g+4))
equal(nu, g*g*h**2/4)
equal(lower, 1-g*g*h**3/3)
within(v, 1053523612, 1053523613, 12)
within(w, 1073683598, 1073683599, 12)
within(ZH, 17218146563113, 17218146563114, 12)
within(acc, 994492910877, 994492910878, 12)
within(old, 3767402477636, 3767402477637, 12)
print("Balanced g=4096, J=1. Family power sums and distinct-index partitions.")
for name, x in [
    ("nu", nu), ("E_Q s^2", v), ("E_H s^2", w), ("H mass", ZH),
    ("Z- / exp(nu)", lower), ("Z+ / exp(nu)", upper),
    ("acceptance floor", acc), ("ratio floor against original", old),
    ("full checks per attempt, ceiling", 1-acc),
    ("full checks per return, ceiling", (1-acc)/acc),
    ("correction label probability", ZH*w/4/upper),
]:
    show(name, x)

# T3(t) is a global lower bound, even though its integral is signed.
t2 = times(t, t)
lower3 = lower+Q(t2)/2+Q(times(t2, t))/6
even_upper = 1+v/2+ZH*w/4/exp_pos(1+nu)
show("T3 lower / exp(nu)", lower3)
show("even polynomial upper / exp(nu)", even_upper)
show("even proposal acceptance floor", lower3/even_upper)
show("original proposal, stronger floor", lower3/upper)

# One further log squeeze before the same exact dense fallback.
W = scale(cell_power(10), I(31)/14175)
main = add(add({(): I(1)}, s), scale(s2, I(1)/4))
width = (Q(times(main, W))+ZH*B(times(s2, W))/4)/upper
show("full checks per attempt with degree ten, ceiling", width, 19)
show("full checks per return with degree ten, ceiling", width/acc, 19)
within(lower3/upper, 9950163704, 9950163705, 10)
within(lower3/even_upper, 9987249711, 9987249712, 10)
within(width/acc, 9657281, 9657282, 16)

# Expected counts, including every attempt to sample every coordinate.
# Each part consists of an affine polynomial r + c*s, squared.
parts = split_row(s)


def resource(integral, moment, offset, slope, quartic_weight):
    cs = [scale(p, slope) for p in parts]
    cs[0] = add(cs[0], {(): I(offset)})
    gram_diag = [integral(times(p, p), g-1) for p in cs]
    # The sum of signed cross terms exactly reconstructs the mass.
    mass = trials = primitives = I(0)
    for i, p in enumerate(cs):
        for j, q in enumerate(cs):
            k = i+j
            if k % 2 == 0:
                mass += integral(times(p, q), g-1)*moment(k)
            b = (gram_diag[i]*gram_diag[j]).root()
            trials += b*moment(k)
            primitives += b*(k+1)*moment(k)
            if quartic_weight is not None:
                primitives += b*4*quartic_weight*gauss(k+4)
    return mass, trials, primitives


r0 = resource(Q, gauss, 1, I(1)/2, None)
r1 = resource(B, tilted, 0, I(1)/2, a/g/z)
equal(r0[0], 1+v/4)
equal(r1[0], w/4)
counts = [p+ZH*q for p, q in zip(r0, r1)]
equal(counts[0], upper)
print("Scalar resources for the original two-square proposal.")
show("main trials per attempt, ceiling", n*r0[1]/r0[0], 9)
show("correction trials per attempt, ceiling", n*r1[1]/r1[0], 9)
show("all trials per attempt, ceiling", n*counts[1]/upper, 9)
show("all normal/exponential draws per attempt, ceiling", n*counts[2]/upper, 9)
show("all trials per return, ceiling", n*counts[1]/lower3, 9)
show("all normal/exponential draws per return, ceiling", n*counts[2]/lower3, 9)

# 1+s+s^2/2 = ((1+s)^2+1)/2. No need to split labels, since
# the absolute-coefficient cost of a sum is subadditive.
e0 = resource(Q, gauss, 1, I(1), None)
even_counts = [(p+1)/2+ZH*q/exp_pos(1+nu) for p, q in zip(e0, r1)]
equal(even_counts[0], even_upper)
show("even proposal trials per return, ceiling", n*even_counts[1]/lower3, 9)
show("even proposal normal/exponential draws per return, ceiling", n*even_counts[2]/lower3, 9)

# Exact structural counts for a sparse implementation. An order j that
# appears t times admits t+1 choices of its surviving prefix multiplicity.
def closure(keys):
    return {rest for key in keys for _, _, rest in subsets(key)}


def complexity(keys):
    def one_side(monomial):
        return len(subsets(tuple(k for k in monomial if k > 0)))
    return len(keys), sum(map(one_side, keys))


def full_basis(order, top):
    # Count two families of moments through "top", weight <= order.
    # A row index with m occurrences has m+1 local expansion terms.
    size, transitions = [1]+[0]*order, [1]+[0]*order
    for degree in range(1, top+1):
        for arr, repeats in ((size, 2), (transitions, 3)):
            for _ in range(repeats):
                for i in range(degree, order+1):
                    arr[i] += arr[i-degree]
    return sum(size), sum(transitions)


support = closure(s2)
print("Upper-component coefficient and row-expansion counts.")
print("J=1 downward closure of quartic square:", *complexity(support))
print("J=1 if all odd-total prefix monomials vanish:", *complexity(
    {k for k in support if sum(k) % 2 == 0}))
print("J=1 full weighted basis:", *full_basis(8, 4))
print("J=2 first square full weighted basis:", *full_basis(48, 8))
print("J=2 even replacement full weighted basis:", *full_basis(32, 8))
within(n*counts[1]/upper, 81924257, 81924258, 4)
within(n*counts[1]/lower3, 82334583, 82334584, 4)
within(n*counts[2]/lower3, 82387547, 82387548, 4)
within(n*even_counts[2]/lower3, 82067776, 82067777, 4)
assert complexity(support) == (336, 1355)
assert full_basis(48, 8) == (107837409, 10026857001)


def uniform_bound(k, gaussian):
    bound = 0
    for j in range(k+1):
        if gaussian:
            # E H_j^#(G)^2/j!: extract j,j from exp(t^2 + t*u + u^2).
            bound += sum(comb(j, r)*comb(j-r, r) for r in range(j//2+1))
        else:
            # The exponential moment (r+s)! cancels both factorials.
            bound += sum(comb(j, r)*comb(j, t)*comb(r+t, r)
                         for r in range(j+1) for t in range(j+1))
    return bound


limits = uniform_bound(4, True), uniform_bound(6, True), uniform_bound(4, False)
print("J=1 trial bounds for all prefixes, normal/tilted normal/exponential:", *limits)
assert limits == (31, 223, 2205)

# The already proposed sharper product majorant (exact-review, Section 2).
# Its central chord has slope (exp(w6)-1)/6^4.
zeta = I(9*6**2)/g
lam6 = (1+I(1)/g)**4*(1+2*zeta/(5*(1-zeta)))/3
w6 = lam6*6**4/g
a6 = (exp_pos(w6)-1)/6**4
tail6 = exp_pos(w6)*2/(exp_pos(I(18))*(2*pi).root()*6)
z6 = 1+3*a6+tail6


def tilt6(k):
    m = sum(I(comb(k, j)*factorial(j)*6**(k-j))/6**j for j in range(k+1))
    return (gauss(k)+a6*gauss(k+4)+tail6*m)/z6


B6 = make_integrator(tilt6)
upper6 = 1+v/2+z6**n*B6(s2)/4/exp_pos(1+nu)
ratio6 = exp_pos(2*lam6*(3-I(10395)/6**8)-nu)/upper6
main_even = add(main, scale(s2, I(1)/4))
width6 = (Q(times(main_even, W)) +
          z6**n*B6(times(s2, W))/4/exp_pos(1+nu))/lower3
show("even proposal with L=6, acceptance floor", lower3/upper6)
show("ratio floor against the sharper L=6 product", ratio6)
show("L=6 even proposal with degree ten, checks per return, ceiling", width6, 19)
r6 = resource(B6, tilt6, 0, I(1)/2, a6/z6)
counts6 = [(p+1)/2+z6**n*q/exp_pos(1+nu) for p, q in zip(e0, r6)]
equal(counts6[0], upper6)
show("L=6 even proposal trials per return, ceiling", n*counts6[1]/lower3, 9)
show("L=6 even proposal normal/exponential draws per return, ceiling",
     n*counts6[2]/lower3, 9)
within(lower3/upper6, 999028573156, 999028573157, 12)
within(ratio6, 2909003986453, 2909003986454, 12)
within(width6, 9611594, 9611595, 16)
within(n*counts6[1]/lower3, 82000315, 82000316, 4)
within(n*counts6[2]/lower3, 82041776, 82041777, 4)
assert 8194*10**8*100 + 3*823346*99501637 < 32940*99501637*100
assert complexity({k for k in support if sum(k) % 2 == 0}) == (204, 862)
assert full_basis(32, 8) == (2632243, 83963794)

# Adverse control. An all-success row forces eta_1 >= g/sqrt(2g+4).
assert g**2 > L**2*(2*g+4)
print("All-success row violates the L=8 integrability condition.")
print("PASS")
