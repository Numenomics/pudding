"""Finite audit of the asymmetric three-square certificate. Standard library only."""
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Rat
from math import comb, factorial
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

lo = Context(prec=50, rounding=ROUND_FLOOR)
hi = Context(prec=50, rounding=ROUND_CEILING)


class I:
    """Closed intervals. Decimal.sqrt and exp are nearest, so pad on each side."""
    def __init__(self, a, b=None):
        if b is None and isinstance(a, Rat):
            p, q = map(Decimal, (a.numerator, a.denominator))
            a, b = lo.divide(p, q), hi.divide(p, q)
        assert not isinstance(a, float) and not isinstance(b, float)
        self.a = Decimal(a)
        self.b = self.a if b is None else Decimal(b)
        assert self.a.is_finite() and self.b.is_finite() and self.a <= self.b

    def __add__(self, x):
        x = interval(x)
        return I(lo.add(self.a, x.a), hi.add(self.b, x.b))

    __radd__ = __add__

    def __neg__(self):
        return I(self.b.copy_negate(), self.a.copy_negate())

    def __sub__(self, x):
        return self + (-interval(x))

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        x = interval(x)
        if self.a >= 0 and x.a >= 0:
            return I(lo.multiply(self.a, x.a), hi.multiply(self.b, x.b))
        pairs = [(r, s) for r in (self.a, self.b) for s in (x.a, x.b)]
        return I(min(lo.multiply(*p) for p in pairs), max(hi.multiply(*p) for p in pairs))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.a > 0
        return I(lo.divide(1, self.b), hi.divide(1, self.a))

    def __truediv__(self, x):
        return self * interval(x).reciprocal()

    def __rtruediv__(self, x):
        return x * self.reciprocal()

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        p = I(1)
        for _ in range(k):
            p = p * self
        return p

    def sqrt(self):
        assert self.a >= 0
        return I(lo.next_minus(lo.sqrt(self.a)), hi.next_plus(hi.sqrt(self.b)))

    def exp(self):
        return I(lo.next_minus(lo.exp(self.a)), hi.next_plus(hi.exp(self.b)))

    def sixth(self):
        # Bracket both roots with exact rational comparisons.
        assert self.a > 0
        low, high = 0, 10**32
        unit = 10**27
        assert Rat(high, unit)**6 > Rat(self.b)
        def floor6(x):
            l, u = low, high
            rhs = Rat(x) * unit**6
            while l + 1 < u:
                mid = (l+u)//2
                if mid**6 <= rhs:
                    l = mid
                else:
                    u = mid
            return l
        return I(floor6(self.a), floor6(self.b)+1) / unit

    def __lt__(self, x):
        return self.b < interval(x).a

    def __gt__(self, x):
        return self.a > interval(x).b


def interval(x):
    return x if isinstance(x, I) else I(x)


def larger(x, y):
    x, y = interval(x), interval(y)
    return I(max(x.a, y.a), max(x.b, y.b))


def report(name, value, digits=12):
    v = interval(value)
    q = Decimal("1e-" + str(digits))
    assert hi.subtract(v.b, v.a) < q
    a, b = lo.quantize(v.a, q), hi.quantize(v.b, q)
    print(f"{name:44s} [{a:f}, {b:f}]")


def arctan_reciprocal(n):
    s = sum(Rat((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(40))
    return I(s) + I(0, 1) / (81*n**81)


pi = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)
g = 4096
n = 2*g
G = g+4
rho2 = I(G)/(2*g+4)
rho = rho2.sqrt()
D = 1-rho
r = I(g)**2/G**2
a0 = r/(12*g)
v = I(10)/G
eps = 12*(2*v-v**2/2)/45
tau = v**2*g/(45*(g+2))
m, limit, low2, high2, t3, t4, t6, t8 = map(
    I, ('.06', '5.75', '.91', '1.16', '.26', '4.25', '29', '360'))


def cumulants(raw):
    k = [Rat(0)]
    for j in range(1, len(raw)):
        k.append(raw[j] - sum(comb(j-1, i-1)*k[i]*raw[j-i] for i in range(1, j)))
    return k


def moments(k):
    u = [Rat(1)]
    for j in range(1, len(k)):
        u.append(sum(comb(j-1, i-1)*k[i]*u[j-i] for i in range(1, j+1)))
    return u


def event(signal, stated):
    print(f"\nObservable margin event, like-sign bias {signal}")
    def tail(size, gap):
        # Chernoff tilt, then bound the maximum tilted lattice mass by Fourier.
        u = gap/size
        assert u > 0 and u+signal < '.1'
        naive = 2*(-u*gap/2).exp()
        improved = naive*(pi/(2*size*I('.99'))).sqrt()/(1-(-2*u).exp())
        return naive, improved

    mean, better_mean = tail(g*g, m*g*I(G).sqrt())
    peak, _ = tail(g, limit*I(G).sqrt()-I(signal)*g/2)
    old = mean+n*peak
    report("Tilted lattice bound for grand mean", better_mean)

    def sign(d):
        return cumulants([d if j%2 else Rat(1) for j in range(33)])
    sums = moments([(a+b)*(g//2) for a, b in zip(sign(signal), sign(Rat(0)))])
    for j, order, upper, lower in [(2, 14, '1.16', '.91'), (3, 10, '.26', '-.26'),
                                   (4, 6, '4.25', None), (6, 4, '29', None),
                                   (8, 4, '360', None)]:
        k = cumulants(sums[::j][:order+1])
        # Odd total sign powers cancel before the square root enters.
        centered = [Rat(0) if j*h%2 else (g*x)/(g**h * G**(j*h//2))
                    for h, x in enumerate(k)]
        mu, centered[1] = centered[1], Rat(0)
        values = moments(centered)
        gaps = [Rat(upper)-mu]
        if lower is not None:
            gaps.append(Rat(lower)-mu)
        assert gaps[0] > 0 and (len(gaps) == 1 or gaps[1] < 0)
        markov = values[order] / min(abs(x) for x in gaps)**order
        old += 2*markov
    report("Original probability floor", 1-old)
    assert 1-old > stated
    strict = truncated(signal, sums, better_mean)
    assert strict < old
    return 1-strict


def truncated(signal, sums, meanloss):
    # The PGF of the count of positive signs is proportional to
    # (A+B z+C z^2)^(g/2). Differentiate to recover the coefficients.
    num, den = signal.numerator, signal.denominator
    A, B, C = den-num, 2*den, den+num
    prev, now = 0, A**(g//2)
    total = retained = 0
    values = []
    for i in range(g+1):
        assert now > 0
        total += now
        if 16*(2*i-g)**2 <= 21**2*G:
            retained += now
            values.append((I(2*i-g)/I(G).sqrt(), now))
        nxt, residue = divmod(B*(g//2-i)*now+C*(g-i+1)*prev, A*(i+1))
        assert residue == 0
        prev, now = now, nxt
    assert now == 0 and total == (4*den)**(g//2)
    near = [(t, I(w)/total) for t, w in values]
    loss = meanloss+n*I(total-retained)/total
    report("Union loss for mean and maximum at 5.25", loss)
    for j, targets in [(2, ('.91', '1.16')), (3, ('-.26', '.26')), (4, ('4.25',)),
                       (6, ('29',)), (8, ('360',))]:
        mu = I(sums[j])/I(G).sqrt()**j
        variance = I(sums[2*j])/G**j-mu**2
        risk = I(0)
        for t in map(I, targets):
            gap = t - (mu if j%2 == 0 else I(0))
            sign = 1 if gap > 0 else -1
            step = -sign*larger(-sign*gap/variance, -7/I("5.25")**j)
            plus = sum(w*(step*(x**j-t)).exp() for x, w in near)
            minus = plus if j%2 == 0 else sum(w*(step*(-(x**j)-t)).exp() for x, w in near)
            risk += 2*(plus*minus)**(g//2)
        report(f"Two-side loss, power {j}, truncated mgf", risk, 16)
        loss += risk
    report("Truncated mgf probability floor", 1-loss)
    return loss


def quartic():
    # Compare coefficients in independent empirical deviations, from the raw
    # shifted fourth moment. Encode multidegrees in base 16 (total degree <=8).
    class Poly:
        def __init__(self, value):
            if isinstance(value, Poly):
                self.c = value.c
            elif isinstance(value, dict):
                self.c = {i: x for i, x in value.items() if x}
            else:
                self.c = {0: Rat(value)} if value else {}

        def __add__(self, other):
            p = dict(self.c)
            for i, x in Poly(other).c.items():
                p[i] = p.get(i, 0) + x
            return Poly(p)

        __radd__ = __add__

        def __neg__(self):
            return Poly({i: -x for i, x in self.c.items()})

        def __sub__(self, other):
            return self + (-Poly(other))

        def __rsub__(self, other):
            return (-self) + other

        def __mul__(self, other):
            p = {}
            for i, x in self.c.items():
                for j, y in Poly(other).c.items():
                    p[i+j] = p.get(i+j, 0) + x*y
            return Poly(p)

        __rmul__ = __mul__

        def __pow__(self, k):
            result = Poly(1)
            for _ in range(k):
                result = result*self
            return result

    # Last six variables are the first three moment increments.
    d0, a, b, p, q, e, f, x, y, u, w, z, t = [Poly({16**i: Rat(1)}) for i in range(13)]
    M, N, J, K = a+x, b+y, p+u, q+w
    A, s, d, lam = a+b, x+y, x-y, 1-2*d0
    # Fourth moments are purely affine and drop out.
    m1 = M+N
    m2 = J+K+2*M*N
    m3 = e+z+f+t+3*(J*N+K*M)
    m4 = 4*((e+z)*N+(f+t)*M)+6*J*K
    raw = m4-4*d0*s*m3+6*(d0*s)**2*m2-4*(d0*s)**3*m1+(d0*s)**4
    rem = Poly({i: c for i, c in raw.c.items() if sum(int(j, 16) for j in format(i >> 28, 'x')) >= 2})
    q1 = (z+t)*Rat(1, 2)
    q2 = (z-t-3*d0*(p-q)*s)*Rat(1, 2)
    twice_upper = lam*(2*s+q1)**2+(2*d-q2)**2+3*(u+w-2*d0*A*s)**2
    twice_difference = lam*(2*s-q1)**2+(2*d+q2)**2+3*lam*(u-w)**2
    twice_difference += 6*d0*(s*(M-N)-(u-w))**2+12*d0*(1-d0)*s**2*(J-M**2+K-N**2)
    twice_difference += 6*d0*lam*s**2*(M+N)**2
    twice_difference += 2*(d0*s)**2*(6*(A+d0*s*Rat(1, 3))**2+d0*(4-5*d0*Rat(1, 3))*s**2)
    assert (twice_upper-twice_difference).c == (2*rem).c
    print(f"PASS full quartic residual, {len(rem.c)} nonzero coefficients")
    # Integrate the formal tanh series via y'=1-y^2.
    tanh = [Rat(0), Rat(1)]
    for i in range(1, 13):
        tanh.append(-sum(tanh[k]*tanh[i-k] for k in range(i+1))/(i+1))
    coef = [abs(tanh[2*j-1])/(2*j) for j in range(1, 8)]
    assert coef[1:5] == [Rat(1, 12), Rat(1, 45), Rat(17, 2520), Rat(31, 14175)]
    assert coef[-1] < coef[4]/4
    # All coordinates sqrt(v*(g+2)/2), all cell arguments sqrt(v).
    fail = g**2 * v**3 / 45 * (I(2)/G - (I(1)/2-45*coef[3])*v - 45*coef[4]*v**2)
    assert fail > 0 and tau > v**2*g/(45*G)
    report("Excess over old (11), lower", fail, 16)
    # The discarded slacks also protect the old proposal on the event.
    error = n*(tau-v**2*g/(45*G))
    assert error/2 < eps*r*(1-2*D)/3 and 2*rho2*m**2*error < n*296*a0**3/6
    print("PASS old envelope salvaged by slack on the event")
    assert I(5).exp() < 156 and 0 < eps < 1 and 0 < D < I(1)/2


# Dense univariate coefficient lists, in increasing degree.
def add(*p):
    out = [I(0)]*max(map(len, p))
    for poly in p:
        for i, c in enumerate(poly):
            out[i] += c
    return out


def times(poly, c):
    return [interval(c)*x for x in poly]


def mul(x, y):
    p = [I(0)]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            p[i+j] += interval(a)*b
    return p


def power(x, k):
    p = [I(1)]
    for _ in range(k):
        p = mul(p, x)
    return p


def dot(p, seq, offset=0):
    return sum(interval(x)*seq[i+offset] for i, x in enumerate(p))


def gauss(i):
    return 0 if i%2 else factorial(i)//(2**(i//2)*factorial(i//2))


def translate(seq, shift, length=None):
    """E(X + shift)^j from the raw moments of X."""
    length = length or len(seq)
    powers = [I(1)]
    for _ in range(length-1):
        powers.append(powers[-1]*shift)
    return [sum(comb(j, k)*powers[j-k]*seq[k] for k in range(j+1)) for j in range(length)]


def compose(p, shift):
    return [sum(comb(i, j)*interval(p[i])*shift**(i-j) for i in range(j, len(p)))
            for j in range(len(p))]


# Global constants for the finite event.
a = rho2*m
p = 1+high2
pmin = 1+low2-(1-rho2**2)*m**2


def third(c):
    return t3+3*m*larger(c-(1-c)*low2, (1-c)*high2-c)+(1-c)**2*(2+c)*m**3


f = third(rho2)
k = rho2-D*rho
ell = third(k)+D*(2*f+6*a*p)
L = I('10.5')
zeta = (2*(1+D)*L)**2/G
alpha = (1+I(1)/g)**4*(1+2*zeta/(5*(1-zeta)))/(3*g)
omega = alpha*L**4
h8 = (omega.exp()-1-omega)/L**8
maj = times([8, 0, 15, 0, '1.05'], a0)
sharp = times([4, 4*ell, 6*p+I('.01'), 4*k*m, 1], a0)
cubic = times(power(maj, 3), Rat(1, 6))
gpoly = add([1], maj, times(power(maj, 2), Rat(1, 2)))
hpoly = add([1], [0]*4+[alpha], [0]*8+[h8])
gcoeff = add(sharp, times(power(sharp, 2), Rat(1, 2)))
polys = [gpoly, hpoly]
u = [I(1), None, high2, None, t4, None, t6, None, t8]
for i in range(1, 8, 2):
    u[i] = (u[i-1]*u[i+1]).sqrt()
while len(u) < 40:
    u.append(u[-1]*limit)
small, tiny = I('.03'), I('.02')
Y = translate(u, small)
N = [sum(comb(i, j)*gauss(j)*Y[i-j] for j in range(0, i+1, 2)) for i in range(len(Y))]
groups = []
for cap, frac in [(I(4), I(1)), (limit, t8/4**8)]:
    rate = L-cap-tiny
    mass = 2*(omega-rate**2/2).exp()/((2*pi).sqrt()*rate)
    raw = [I(1)]
    for i in range(1, 40):
        raw.append(L**i+i*raw[-1]/rate)
    groups.append((frac, cap, mass, raw))


def J(P, base, offset=0):
    x = dot(mul(P, polys[base]), N, offset)
    if base:
        x += sum(frac*mass*dot(P, raw, offset) for frac, _, mass, raw in groups)
    return x


def hermite(p, centered):
    # Coefficients of He_j(z) in p(y+z), themselves polynomials in y.
    # He_0 is E_z p(y+z). All coefficients nonnegative.
    return [[sum(comb(i, k)*comb(i-k, j)*interval(p[i])*gauss(i-k-j)
                 for i in range(k+j, len(p), 2)) for k in range(len(p)-j)]
            if j or not centered else [I(0)] for j in range(len(p))]


def wick_product(a, b):
    # He_s He_t = sum_i binom(s,i)binom(t,i)i! He_{s+t-2i}.
    c = [[I(0)] for _ in range(len(a)+len(b)-1)]
    for s, u0 in enumerate(a):
        for t, u1 in enumerate(b):
            z = mul(u0, u1)
            for i in range(min(s, t)+1):
                j = s+t-2*i
                c[j] = add(c[j], times(z, comb(s, i)*comb(t, i)*factorial(i)))
    return c


def central(q, order, P):
    h = hermite(q, True)
    prod = h
    for _ in range(1, order):
        prod = wick_product(prod, h)
    ph = hermite(P, False)
    return sum(factorial(i)*dot(mul(a0i, b0i), Y) for i, (a0i, b0i) in enumerate(zip(prod, ph)))


def bound(q, order, base):
    if order == 1:
        poly = gcoeff if not base else add(hpoly, [-1])
    else:
        poly = polys[base]
    value = central(q, order, poly)
    if base:
        for frac, cap, mass, raw in groups:
            shiftedmean = dot(hermite(q, False)[0], [(cap+small)**j for j in range(len(q))])
            plus = add(compose(q, tiny), [shiftedmean])
            value += mass*frac*dot(power(plus, order), raw)
    return value


def constants():
    assert 0 < k < 1 and (1-rho2)*m < small and D*m < tiny and D*rho*m < tiny
    assert 0 < zeta < 1 and h8 > 0 and L > limit+tiny
    assert 0 < ell < '.63' and 4*ell**2 < 2 and tau/a0 < '.01'
    assert 6*p+80*(k*m)**2+1+I('.01') < 15 and 6-80*(k*m)**2-1 > 0
    assert (8+16*I(2).sqrt())/3 < 12 and 16*I(2).sqrt() > 18
    print("\nProduct comparison and actual mass")
    bottom = 3+6*(pmin-1)+(pmin-1)**2
    top = t4+4*small*t3+6*small**2*high2+small**4+6*high2+3
    minimum = r*(2*bottom+6*pmin**2-8*a*f)/12
    maximum = r*(2*top+6*p**2+8*a*f)/12
    shift = D*rho*m
    diff = 4*shift*f+6*shift**2*p+4*shift**3*a+shift**4
    assert 6*(alpha*g-r/12) > r*pmin/2
    loghg = (2*(alpha*g-r/12)*top+2*alpha*g*diff+2*r*a*f/3
             -r*pmin*(pmin+2*(high2-low2))/2
             +n*(h8*N[8]+sum(w*t for w, _, t, _ in groups)+dot(cubic, N))+eps*maximum)
    assert loghg < '5.837628'
    report("log H/G ceiling", loghg)
    d, vv = [[bound([0]*j+[1], order, 0) for j in (1, 2, 3)] for order in (1, 2)]
    d1, d2, d3 = d
    v1, v2, v3 = vv
    cov = (v1*v3).sqrt()+3*(a+d1)*(v1*v2).sqrt()+3*v1*(p+d2)
    change = 2*d3+6*(p*d1+d2*(a+d1))
    lu = r*(8*d1*d3+6*d2**2+8*D*(d1*change+cov/g))/12
    w4 = top+J([1], 0, 4)-N[4]
    w6 = J([1], 0, 6)
    m6 = 2*w6+12*(a+d1)*(w4*w6).sqrt()+30*w4*(p+d2)+20*(f+d3)**2
    bigk = 64*bound([0, 1], 6, 0)
    ls = 2*d1+((1+25*n)*n*bigk+15*(n*v1)**3).sixth()/g
    l6 = r*(m6.sixth()+D*ls)**6/(45*G)
    x2 = p+J([1], 0, 2)-N[2]
    under = minimum-lu-tau*n*x2/(1-eps)
    z = (eps*under-(1-eps)*lu-l6-tau*n*x2).exp()
    assert lu < '.000830' and l6 < '.007152' and z > '.99404334'
    report("Quartic loss", lu)
    report("Sextic loss", l6)
    report("Z/G floor", z)
    # Retain shared second and fourth moments across the two signs of
    # eps P_* - L6. A deficit from the maximal moments reduces L6 more.
    top4 = top-6*high2-3
    anchor = r*(2*top+6*p**2-8*a*f)/12
    W6 = Y[6]+15*top4+45*high2+15+J([1], 0, 6)-N[6]
    common6 = 2*W6+12*(a+d1)*(w4*W6).sqrt()+30*w4*(p+d2)+20*(f+d3)**2
    improved6 = r*(common6.sixth()+D*ls)**6/(45*G)
    coeff = eps*(45*G)/12
    assert top4 < Y[4] and coeff < 20 and coeff*(6+6*p) < 380
    assert 15+15*(pmin+d2) > 20 and 45+90*(pmin+d2)+15*w4 > 380
    assert 30+15*(pmin-1) > 20 and 180+180*(pmin-1)+15*Y[4] > 380
    improved = (eps*anchor-lu-improved6-tau*n*x2/(1-eps)).exp()
    report("Joint quartic and sextic anchor P", anchor)
    report("Sextic charge at that anchor", improved6)
    report("Improved Z/G floor", improved)
    assert improved > z
    return loghg.exp(), z, minimum, improved, anchor


@lru_cache(None)
def gaussian_norm(j):
    return sum(comb(j, k)*Y[j-k]*I(gauss(2*k)).sqrt() for k in range(j+1))


def univariate(base):
    extra = add(polys[base], [-1])
    weight = I(0)
    for j in range(0, len(cubic), 2):
        cap = gaussian_norm(j)
        for k in range(0, len(extra), 2):
            if extra[k] > 0:
                cap += extra[k].sqrt()*gaussian_norm(j+k//2)
            else:
                assert extra[k].a == extra[k].b == 0
        if base:
            cap += sum(frac*(mass*raw[2*j]).sqrt() for frac, _, mass, raw in groups)
        weight += cubic[j]*cap
    return n*weight


def even_bound(q, j, center):
    raw = power(add(compose(q, tiny), [center]), j)
    for i in range(1, len(raw), 2):
        raw[i-1] += raw[i]/2
        raw[i+1] += raw[i]/2
        raw[i] = I(0)
    return raw


def totals(base, j):
    extra = add(polys[base], [-1])
    cost = sum((i+1-base)*c*N[i] for i, c in enumerate(extra))
    zmax = limit+tiny
    max14 = larger((zmax+I(45).sqrt())**14, (L+38/(L-zmax))**14)
    m14 = n*J([1], base, 14)
    worst = dot(extra, translate([gauss(i) for i in range(9)], zmax))
    caps = [(I(0), I(0), 0), (cost, I(8), 8+3*j)] if base else [
        (dot(extra, N), worst, 0), (cost, 9*worst, 8+3*j)]
    single = n*J(cubic, 0) if j == 2 else univariate(base)
    mass = single+int(j == 2)
    counts = [n*average*mass for average, top, degree in caps]
    counts[1] += (8+6*j)*single
    dense = mass*m14+single*max14
    q1 = 2+3*D*(high2-low2)/2
    q2 = 4*D*a
    labels = [([0, q1, 0, I('.5')], q1*a+f/2, rho*a0/g),
              ([0, q2, 1], p+q2*a, 3*a0/(2*g))]
    for q, centering, c in labels:
        mean, var, fourth = [n*bound(q, order, base) for order in (1, 2, 4)]
        U = mean**2+var if j == 2 else (mean+(3*var**2+16*fourth).sqrt().sqrt())**4
        coefficient = c if j == 2 else c/U.sqrt()
        mass += coefficient*U
        poly = even_bound(q, j, centering)
        l, h = (I(51)/50)**(j-1), 51**(j-1)
        for idx, (average, top, degree) in enumerate(caps):
            prefix = ((1+average)*l**2-1)*U
            local = h*(l*(1+top)+1+degree)*J(poly, base)
            counts[idx] += coefficient*n*(prefix+local)
        power2 = 2**(j-1)
        dense += coefficient*(power2**2*U*m14+(power2**2+power2)*n*J(poly, base, 14))
    report(f"{'H' if base else 'G'}{j}, mass or sum of weights", mass)
    return [mass, *counts, dense]


def work(hg, z, improved):
    print("\nOuter mass and work per successful vector")
    primary = totals(0, 2)
    gauss4 = totals(0, 4)
    heavy4 = totals(1, 4)
    assert primary[0] < '1.001839355' and gauss4[0] < '.004901471' and heavy4[0] < '.007445681'
    R, trials, primitives, dense = add(primary, times(gauss4, 6*gauss4[0]),
                                      times(heavy4, hg*heavy4[0]/25))
    acceptance = z/R
    trials = (n*R+trials)/z
    primitives = (n*R+primitives)/z
    dense *= (31*2**13*g*(1+D)**14)/(4*14175*G**7*z)
    report("Proposal mass / G ceiling", R)
    report("Acceptance floor", acceptance)
    report("Scalar trials ceiling", trials)
    report("Gaussian or exponential draws ceiling", primitives)
    report("Uniform draws ceiling", 3*trials+2/acceptance)
    report("Dense evaluations ceiling", dense, 16)
    assert R < '1.00274404' and acceptance > '.99132'
    assert trials < '8275.427' and primitives < '8306.822' and dense < '.00000854'
    report("Joint bound acceptance floor", improved/R)
    report("Joint bound scalar trials ceiling", trials*z/improved)
    report("Joint bound primitive ceiling", primitives*z/improved)
    report("Joint bound uniform ceiling", (3*trials+2/acceptance)*z/improved)
    report("Joint bound dense ceiling", dense*z/improved, 16)
    assert improved/R > '.993126' and trials*z/improved < '8260.404'
    assert primitives*z/improved < '8291.742' and dense*z/improved < '.000008522'
    assert (3*trials+2/acceptance)*z/improved < '24783.226'
    return R, improved/R


def compare(R, acceptance, minimum, anchor):
    print("\nIndependent blocks in the original coordinates")
    mad = I('.38')
    residual = add(power([low2, -2*m, 1], 3),
                   times([t4, 4*t3, 6*high2, 4*m, 1], -mad**2))
    for j, scale in [(1, I('.45')), (3, I(1)), (5, I(1))]:
        assert residual[j] < 0
        residual[j-1] += residual[j]*scale/2
        residual[j+1] += residual[j]/(2*scale)
    assert all(x > 0 for x in residual[::2])
    gain = eps*minimum-tau*n*p
    expense = n*central(sharp, 2, [1])/2
    h3 = f+3*a
    b2 = 2*high2+2*a**2
    b4 = 2*Y[4]+8*a*h3+6*high2**2
    b6 = 2*Y[6]+12*a*Y[5]+30*high2*Y[4]+20*h3**2
    full = b6+60*b4+720*b2+960
    common = b6+30*b4+180*b2+120
    extra_match = 30*16*Y[4]+540*4*high2+840

    # Uniform comparison after changing the reference mean and scalar variance.
    # The first and the common second Hermite coefficients cancel.
    hshift = (2*rho2-1)*m
    y2 = high2+2*hshift*m+hshift**2
    y4 = t4+4*hshift*t3+6*hshift**2*high2+4*hshift**3*m+hshift**4
    rem = n*a0**2*(36*y4+48*y2+12)+n*tau**2*(2+4*high2)/(2*eps)
    beta = 6*a0*(2+2*high2+2*a**2)
    # Uniform bound on the new mean change of a single cell, plus the
    # sixth norm of the change in its Gaussian noise.
    hh = limit+small
    shiftmax = 4*a0*(hh**3+3*a*hh**2+(3*high2+6)*hh+h3+6*a+D*(2*f+6*a*p))
    shift6 = (shiftmax**4*2*expense/n).sixth()
    displacement = 2*(1+D)*shift6+2*beta*I(15).sixth()
    report("Original variance expense", expense)
    report("Uncancelled variance expense", rem)
    report("Sixth norm of displacement, upper", displacement)
    original_bounds = {1: ('.285135', '3.5071'), 16: ('.940738', '1.0629'),
                       32: ('.978471', '1.0220'), 64: ('.997996', '1.0020')}
    for b in (1, 16, 32, 64, 128):
        assert g%(2*b) == 0
        spread = 2*limit*b/g if b > 1 else I(0)
        reward = r*(1+2*mad**2-spread**2/2)/b
        B = -larger(-full, -common-extra_match/b)
        baseline = gain+reward-expense-r*B/(45*G)
        if b in original_bounds:
            cap, floor = original_bounds[b]
            report(f"{b} original acceptance ceiling", R/baseline.exp())
            report(f"{b} original relative floor", baseline.exp()/R)
            assert R/baseline.exp() < cap and baseline.exp()/R > floor
        delta = eps*anchor-tau*n*p+reward-rem-r*(B.sixth()+displacement)**6/(45*G)
        cap, floor = R/delta.exp(), delta.exp()/R
        report(f"{b} shifted acceptance ceiling", cap)
        report(f"{b} shifted relative floor", floor)
        stronger = {1: ('.282313', '3.5421'), 16: ('.931054', '1.0740'),
                    32: ('.968366', '1.0326'), 64: ('.987673', '1.01248'),
                    128: ('.997658', '1.00234')}
        assert cap < stronger[b][0] and floor > stronger[b][1]
        if b <= 64:
            assert cap < acceptance


if __name__ == '__main__':
    quartic()
    assert event(Rat(0), '.99296937') > '.997823'
    assert event(Rat(1, 128), '.97926122') > '.993450'
    ratio, zmass, minimum, improved, anchor = constants()
    mass, acceptance = work(ratio, zmass, improved)
    compare(mass, acceptance, minimum, anchor)
    print("PASS deterministic inequalities")
