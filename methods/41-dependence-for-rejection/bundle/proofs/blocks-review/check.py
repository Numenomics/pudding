"""Independent, deterministic certificates. Run with python3 -B check.py."""
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

down = Context(prec=55, rounding=ROUND_FLOOR)
up = Context(prec=55, rounding=ROUND_CEILING)
near = Context(prec=55)


class I:
    """Closed decimal intervals. No binary floats allowed."""
    __slots__ = ('lo', 'hi')

    def __init__(self, a, b=None):
        assert isinstance(a, (int, str, D)) and (b is None or isinstance(b, D))
        self.lo = D(a)
        self.hi = self.lo if b is None else b
        assert self.lo.is_finite() and self.hi.is_finite() and self.lo <= self.hi

    def __add__(self, other):
        y = box(other)
        return I(down.add(self.lo, y.lo), up.add(self.hi, y.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = box(other)
        corners = ((self.lo, y.lo), (self.lo, y.hi), (self.hi, y.lo), (self.hi, y.hi))
        return I(min(down.multiply(*p) for p in corners),
                 max(up.multiply(*p) for p in corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = box(other)
        assert y.lo > 0
        return self * I(down.divide(1, y.hi), up.divide(1, y.lo))

    def __rtruediv__(self, other):
        return box(other) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return I(1)
        if n == 1:
            return self
        z = self**(n//2)
        return z*z if n % 2 == 0 else z*z*self

    def apply(self, func):
        return I(near.next_minus(func(self.lo)), near.next_plus(func(self.hi)))

    def sqrt(self):
        return self.apply(near.sqrt)

    def exp(self):
        return self.apply(near.exp)

    def log(self):
        return self.apply(near.ln)

    def show(self, places=10):
        unit = D("1e-" + str(places))
        assert up.subtract(self.hi, self.lo) < unit
        return f"[{down.quantize(self.lo, unit)}, {up.quantize(self.hi, unit)}]"

    def in_cell(self, value):
        # value is the lower endpoint in 10^-10 ticks from the submitted output.
        assert D(value).scaleb(-10) <= self.lo <= self.hi <= D(value+1).scaleb(-10)


def box(x):
    return x if isinstance(x, I) else I(x)


def pi():
    # pi/4 = atan(1/2)+atan(1/3), with alternating even truncations.
    def atan(d):
        partial = sum(I((-1)**k)/((2*k+1)*d**(2*k+1)) for k in range(96))
        return I(partial.lo, (partial+I(1)/(193*d**193)).hi)
    return 4*(atan(2)+atan(3))


def times(a, b, limit=None):
    """Polynomial product, ascending powers."""
    degree = len(a)+len(b)-2 if limit is None else limit
    out = [0]*(degree+1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if i+j <= degree and y != 0:
                out[i+j] += x*y
    return out


def series_power(a, n):
    z = [1, 0, 0, 0, 0]
    while n:
        if n & 1:
            z = times(z, a, 4)
        n //= 2
        if n:
            a = times(a, a, 4)
    return z


def integral(coeff, moments):
    assert len(coeff) <= len(moments)
    return sum(c*m for c, m in zip(coeff, moments) if c != 0)


def gaussian(mu):
    # Direct binomial expansion around the mean.
    centered = [1, 0]
    for j in range(2, 33):
        centered.append((j-1)*centered[j-2])
    powers = [mu**k for k in range(33)]
    return [sum(comb(j, k)*centered[k]*powers[j-k] for k in range(0, j+1, 2))
            for j in range(33)]


g = 4096
r = (I(g)/(g+4))**2
rho = (I(g+4)/(2*g+4)).sqrt()
alpha = I(1)-I(1)/(2*g+4)
gauss_height = 1/(2*pi()).sqrt()


def mass(shifts):
    """Integrate M2 with truncated exponential generating functions, no cumulants."""
    L = 7
    zeta = I(9*L*L)/g
    coeff = (1+I(1)/g)**4*(1+2*zeta/(5*(1-zeta)))/(3*g)
    omega = coeff*L**4
    h8 = (omega.exp()-1-omega)/L**8
    p = 1+sum(mu**2 for mu in shifts)/len(shifts)
    u = [0, 0, r*p/(2*g), 0, r/(12*g)]
    h = [1, 0, 0, 0, coeff, 0, 0, 0, h8]
    gp = [x/2 if x != 0 else 0 for x in times(u, u)]
    for j, x in enumerate(u):
        gp[j] += x
    gp[0] += 1
    u3 = times(times(u, u), u)
    u6 = times(u3, u3)
    factors = [[0, 2, 0, I(1)/2], [0, 2, 0, -I(1)/2], [-p, 0, 1]]
    per_sign = g//(2*len(shifts))
    mult = 4*per_sign
    z = [(-r*p*p/2).exp(), I(1)]
    rare = [I(0), I(0)]
    egf = [[[1, 0, 0, 0, 0] for _ in factors] for _ in range(2)]
    for mu in shifts:
        normal = gaussian(mu)
        law = [[integral(poly, normal[k:]) for k in range(25)] for poly in (gp, h)]
        for sign in (-1, 1):
            # Integration by parts of (L+s)^k exp(-rate*s), s>0.
            rate = L-sign*mu
            height = gauss_height*(omega-rate**2/2).exp()
            tail = I(0)
            for k in range(25):
                tail = (L**k*height+k*tail)/rate
                law[1][k] += sign**k*tail
        for j, raw in enumerate(law):
            z[j] *= raw[0]**mult
            moments = [x/raw[0] for x in raw]
            rare[j] += mult*(integral(u3, moments) if j == 0
                             else integral(u6, moments).sqrt())/6
            for t, poly in enumerate(factors):
                power = [1]
                vec = [1]
                for k in range(1, 5):
                    power = times(power, poly)
                    vec.append(integral(power, moments)/factorial(k))
                # Odd powers change sign between opposite shifts in the first two sums.
                opposite = [(-1)**k*x if t < 2 else x for k, x in enumerate(vec)]
                pair = times(vec, opposite, 4)
                piece = series_power(pair, per_sign*(2 if t < 2 else 1))
                egf[j][t] = times(egf[j][t], piece, 4)
    for t, multiplier in enumerate([(2*rho-1)/2, I(1)/2, I(6)]):
        # The second-moment term occurs twice, once in each family.
        c = multiplier*r/(12*g*g)
        rare[0] += c*2*egf[0][t][2]
        rare[1] += c*(24*egf[1][t][4]).sqrt()
    return z[0]*(1+rare[0])+z[1]*rare[1]**2/2


def cell_poly(mu, variance):
    m2 = mu*mu
    fourth = m2*m2 + 6*m2*variance + 3*variance**2
    sixth = m2**3 + 15*m2**2*variance + 45*m2*variance**2 + 15*variance**3
    return r*(fourth/12-sixth/(45*(g+4)))


def bound(shifts, variance, common):
    # Direct average over ordered magnitude pairs, folded by opposite signs.
    return sum(cell_poly(x+y, 2*variance*(1+common))
               + cell_poly(x-y, 2*variance*(1-common)) for x in shifts for y in shifts
               )/(2*len(shifts)**2)


def case(ds, printed, ratios, z_printed, floor_printed):
    assert g % (2*64*len(ds)) == 0 and min(ds) >= 0 and max(ds) <= g//4
    # Gale-Ryser for every k, with capacities counted directly.
    rows = sorted([g//2+sign*d for d in ds for sign in (-1, 1)]*(g//(2*len(ds))),
                  reverse=True)
    total = 0
    for k, row in enumerate(rows, 1):
        total += row
        assert total <= sum(min(k, g//2+s*d) for d in ds for s in (-1, 1))*g//(2*len(ds))
    assert total == g*g//2
    shifts = [2*d/I(g+4).sqrt() for d in ds]
    zm = mass(shifts)
    zm.in_cell(z_printed)
    independent = bound(shifts, I(1), 0)
    shared = bound(shifts, I(1), 1)
    original_floor = bound(shifts, alpha, 0).exp()/zm
    original_floor.in_cell(floor_printed)
    print(f"g={g}, displacements {ds[0]}..{ds[-1]}, {len(ds)} magnitude classes")
    print("Z2", zm.show(), "original floor", original_floor.show())
    for b, value, ratio in zip((1, 4, 16, 64), printed, ratios):
        cert = ((b-1)*independent+shared)/b
        cap = zm/cert.exp()
        cap.in_cell(value)
        (1/cap).in_cell(ratio)
        print(f"  original b={b:2}  ceiling {cap.show()}  factor {(1/cap).show()}")

    # Analytic first-order Gaussian tilt, including the full KL cost.
    m2 = sum(x**2 for x in shifts)/len(shifts)
    delta = [r*x*(x*x+3*m2+6*alpha)/(3*g) for x in shifts]
    shifted = [x+d for x, d in zip(shifts, delta)]
    v = 1+2*r*(m2+alpha)/g
    kl = g*(sum(d*d for d in delta)/len(delta)+v-1-v.log())
    tilted = bound(shifted, v*alpha, 0)-kl
    print("  tilted Jensen acceptance floor", (tilted.exp()/zm).show())
    diff = bound(shifted, v, 0)
    same = bound(shifted, v, 1)
    t = 2*alpha
    m = 2*shifted[-1]
    weight = r*v**2*(I(1)/2-(2*m*m+14*v*t/3)/(g+4))
    assert weight.lo > 0
    for b in (1, 64):
        signed = ((b-1)*diff+same)/b-kl
        off = 2*alpha**2-(b+2+8*alpha*rho)/g
        assert off.lo > 0
        rotated = tilted+weight*off/b
        for name, cert in [('signed ', signed), ('rotated', rotated)]:
            ceiling = zm/cert.exp()
            assert ceiling.hi < 1 and (1/ceiling).lo > D('1.004')
            print(f"  tilted {name} b={b:2}  ceiling {ceiling.show()}  factor {(1/ceiling).show()}")
    m_edges = 8*g
    cross = 2*I(2*g+2*m_edges).sqrt()/g
    available = t**2-((2*alpha**2+I(2)/g).sqrt()+cross)**2
    degree = 4*t*rho**2*m_edges/(g*available)
    assert degree.hi < 20
    collisions = available/21*(I(20)/21)**20
    graph_cap = zm/(tilted+weight*collisions).exp()
    assert graph_cap.hi < 1 and (1/graph_cap).lo > D('1.003')
    print("  tilted rotated graph m<=8g  ceiling", graph_cap.show(),
          " factor", (1/graph_cap).show())


def verify_signs():
    # Polynomial Wick identity for the variance after random signs.
    # A sign monomial survives iff all exponents are even.
    n = 5
    basis = [tuple(int(i == k) for k in range(n)) for i in range(n)]
    for colors in [(0,)*n, (0, 0, 1, 0, 1), tuple(range(n))]:
        for power in (2, 3):
            terms = [(i, j) for i in range(n) for j in range(n) if colors[i] == colors[j]]
            actual, expected = {}, {}
            for seq in product(terms, repeat=power):
                degree = tuple(sum(basis[i][k]+basis[j][k] for i, j in seq) for k in range(n))
                if all(d % 2 == 0 for d in degree):
                    actual[degree] = actual.get(degree, 0)+1
            for seq in product(range(n), repeat=power):
                degree = tuple(2*seq.count(k) for k in range(n))
                coeff = 1
                if seq[0] != seq[1] and colors[seq[0]] == colors[seq[1]]:
                    coeff += 2 if power == 2 else 6
                if power == 3 and len(set(seq)) == 3 and len({colors[k] for k in seq}) == 1:
                    coeff += 8
                expected[degree] = expected.get(degree, 0)+coeff
            assert actual == expected
    print("PASS signed variance square and cube by exact monomial comparison")


def verify_graph():
    # A rare hub, overlapping parent sets and nonadjacent co-parents.
    parents = [set(), set(), {0, 1}, {0}, {0, 1, 3}, {0, 2}]
    n, palette = len(parents), 3
    pairs = [(i, j) for j in range(n) for i in range(j)]
    counts = dict.fromkeys(pairs, 0)
    for raw in product(range(palette), repeat=n):
        repaired = [i+palette if any(raw[p] == raw[i] for p in parents[i]) else raw[i]
                    for i in range(n)]
        for i, j in pairs:
            counts[i, j] += int(repaired[i] == repaired[j])
    for i, j in pairs:
        d = len(parents[i] | parents[j])
        target = 0 if i in parents[j] else (palette-1)**d * palette**(n-d-1)
        assert counts[i, j] == target
    assert counts[0, 1] > 0
    print("PASS exact collision counts with shared parents over 729 colorings")


def verify_quadratic():
    # For each of six moment variables, and every pair, polarize a degree-two
    # Taylor polynomial in one scalar parameter. Work in Q[sqrt(2),sqrt(3),sqrt(7)].
    class Field:
        def __init__(self, x):
            if isinstance(x, tuple):
                self.c = x
            else:
                self.c = (F(x),)+(F(0),)*7

        def __add__(self, other):
            y = as_field(other)
            return Field(tuple(x+y for x, y in zip(self.c, y.c)))

        __radd__ = __add__

        def __neg__(self):
            return Field(tuple(-x for x in self.c))

        def __sub__(self, y):
            return self+(-y)

        def __rsub__(self, y):
            return -self+y

        def __mul__(self, other):
            y = as_field(other)
            result = [F(0)]*8
            for i, a in enumerate(self.c):
                if a:
                    for j, b in enumerate(y.c):
                        if b:
                            result[i ^ j] += a*b*roots_squared[i & j]
            return Field(tuple(result))

        __rmul__ = __mul__

        def __eq__(self, y):
            return self.c == as_field(y).c

    def as_field(x):
        return x if isinstance(x, Field) else Field(x)

    roots_squared = [1, 2, 3, 6, 7, 14, 21, 42]
    _, s2, s3, s6, s7, _, _, s42 = [Field(tuple(F(j == i) for j in range(8))) for i in range(8)]
    s = s3*s7*F(1, 3)
    inv = F(3, 7)*s
    c = s3*F(1, 3)
    d = 1-s2*F(1, 2)
    lam = 1-2*d
    cv = s6*F(1, 6)
    assert s*s == F(7, 3) and cv*(1+lam) == c
    plus = ((0, lam*cv), (lam*cv, 0))
    minus = ((-1, -cv), (-cv, 0))
    reflection = ((inv, 2*c*inv), (2*c*inv, -inv))
    h = ((1, c), (c, 0))

    def multiply(a, b):
        return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2))
                     for i in range(2))

    def add(a, b, scale=1):
        return tuple(tuple(a[i][j]+scale*b[i][j] for j in range(2)) for i in range(2))

    def trace(a):
        return a[0][0]+a[1][1]

    def det(a):
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]

    assert multiply(reflection, reflection) == ((1, 0), (0, 1))
    assert h == add(plus, minus, -1)
    absolute = multiply(h, reflection)
    half = ((F(1, 2), 0), (0, F(1, 2)))
    y = multiply(half, add(absolute, add(plus, minus)))
    for a in (plus, minus):
        assert det(add(y, a, -1)) == 0
    assert 2*trace(y)+1 == s and trace(absolute) == s
    assert y[0][0] == ((1+2*c*c)*inv-1)*F(1, 2)
    assert y[1][1] == c*c*inv
    assert 2*y[0][1] == c-2*cv+c*inv
    numeric = (I(7)/3).sqrt()
    y11 = (I(5)/3/numeric-1)/2
    y22 = 1/(3*numeric)
    y12 = (1/I(3).sqrt()-2/I(6).sqrt()+1/I(7).sqrt())/2
    assert y11.lo > D('.045') and y22.lo > D('.218') and 0 < y12.lo <= y12.hi < D('.070')
    assert (y11*y22-y12*y12).lo > 0

    def quadratic(mat, x):
        return sum(x[i]*mat[i][j]*x[j] for i in range(2) for j in range(2))

    for a in range(6):
        for b in range(a, 6):
            w = [int(i == a or i == b) for i in range(6)]
            x, h1, j, z, h2, k = w
            # Moments in the two families. Fourth moments enter linearly only.
            left = [(1, 0), (0, x), (1, s2*j), (0, 3*x+s6*h1), (3, 0)]
            right = [(1, 0), (0, z), (1, s2*k), (0, 3*z+s6*h2), (3, 0)]
            coefficient = 0
            for degree in range(2, 5):
                for i in range(degree+1):
                    q = times(left[i], right[degree-i])
                    t = 1
                    for _ in range(4-degree):
                        t *= -d*(x+z)
                    coefficient += F(comb(4, degree)*comb(degree, i), 12)*q[degree-2]*t
            target = (quadratic(plus, (x+z, h1+h2))+quadratic(minus, (x-z, h1-h2)))*F(1, 2)+j*k
            assert coefficient == target
    print("PASS all 21 Hessian coefficients, exact reflection, trace and PSD certificates")
    print("Sharp mesoscopic constant", numeric.show(14))


if __name__ == '__main__':
    verify_signs()
    verify_graph()
    verify_quadratic()
    # Submitted intervals in ticks of 10^-10, used only at assertion sites.
    case([0], [3698973717, 7807869584, 9411208107, 9861059596],
         [27034525691, 12807590971, 10625628384, 10140898046], 27154922024, 9981857219)
    case(list(range(1, 33)), [2185667472, 6856637091, 9125211357, 9801123791],
         [45752613908, 14584409043, 10958650280, 10202911638], 60074899333, 9959495548)
    case(list(range(2, 65, 2)), [455852695, 4686888358, 8392659993, 9708527928],
         [219369109887, 21336117346, 11915173505, 10300222725], 2083997658094, 9806392112)
    print("PASS finite certificates and all integral margin cuts")
