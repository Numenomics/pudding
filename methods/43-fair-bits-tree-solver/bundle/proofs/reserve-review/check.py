"""Independent integer and rational certificates. No imports from other studies."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Assertions are part of the proof. Remove -O.")

P = 192
U = 1 << P


def up(a, b):
    return -(-a // b)


class Bounds:
    """Endpoints in units of 2**-192. Positive denominators only."""
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, y):
        y = exact(y)
        return Bounds(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        y = exact(y)
        t = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Bounds(min(t)//U, up(max(t), U))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = exact(y)
        assert y.lo > 0
        return self * Bounds(U*U//y.hi, up(U*U, y.lo))

    def __rtruediv__(self, y):
        return exact(y) / self

    def __lt__(self, y):
        return self.hi < exact(y).lo

    def __gt__(self, y):
        return self.lo > exact(y).hi

    def report(self, what, digits=22):
        def show(t):
            assert t >= 0
            return f"{t//10**digits}.{t%10**digits:0{digits}d}"
        print(f"{what}  [{show(self.lo*10**digits//U)}, {show(up(self.hi*10**digits, U))}]")


def exact(x):
    if isinstance(x, Bounds):
        return x
    x = F(x) * U
    return Bounds(x.numerator//x.denominator, up(x.numerator, x.denominator))


def power2(k):
    return exact(F(2)**k)


def pi():
    # 6 asin(1/2), using a ratio below 1/4.
    term = exact(3)
    total = term
    for j in range(1, 104):
        term = term * (2*j-1)**2 / (8*j*(2*j+1))
        total += term
    return total + Bounds(0, term.hi)


def log_unit(z):
    # log(z), 1 <= z <= 2. Positive powers of 1-1/z.
    assert U <= z.lo <= z.hi <= 2*U
    w = 1 - 1/z
    a = exact(0)
    for j in range(204, 0, -1):
        a = w * (a + exact(1)/j)
    return a + Bounds(0, 1)


LOG2 = log_unit(exact(2))


def log(x):
    z = exact(x)
    n = z.lo.bit_length() - 1 - P
    return n*LOG2 + log_unit(z * power2(-n))


def exp_pos(x):
    x = exact(x)
    assert 0 <= x.lo and x.hi <= 128*U
    w = x / 256
    a = exact(1)
    for j in range(64, 0, -1):
        a = 1 + a*w/j
    # remainder <= 2/(2**65 * 65!) < 2**-192
    a += Bounds(0, 1)
    for _ in range(8):
        a = a*a
    return a


def exp(x):
    x = exact(x)
    return exp_pos(x) if x.lo >= 0 else 1/exp_pos(-x)


D, b, L = 2**26, 40, 2821772544
k, h = D//2, power2(-b)
X = F(33581974) + F(1, 8)
LP = log(2*pi())
A = (L-b*D)*LOG2 - k*LP


def survival(y):
    """Return Q_k(y), f_{k+1}(y), Q_{k+1}(y). Horner in the Poisson tail."""
    def one(num, den):
        # y = num / den, bound Q_{k+1}/f_{k+1}.
        r = 49152
        assert num > den*k > den*r
        low = U
        high = up(U*num, num-den*(k-r))
        for j in range(r-1, -1, -1):
            t = den*(k-j)
            low = U + low*t//num
            high = U + up(high*t, num)
        return Bounds(low, high)
    y = exact(y)
    factor = Bounds(one(y.hi, U).lo, one(y.lo, U).hi)
    rem = Bounds(0, up(U, 12*k))
    f = exp(k*log(y/k) - (y-k) - (LP + 25*LOG2)/2 - rem)
    return (factor-1)*f, f, factor*f


def certify():
    assert 3 < pi() < 4
    q, f, _ = survival(X)
    raw = exp(X-A)*f
    inflation = 1/(1-power2(-32))
    for _ in range(26):
        inflation *= inflation
    reserve = raw*inflation
    coarse = raw/(1-power2(-6))
    q.report("available Q_k(x)")
    reserve.report("volume charge with exact delta")
    coarse.report("volume charge with Bernoulli bound")
    assert q > F(999, 10**9) and reserve < coarse < F(959, 10**9)
    assert 2*reserve > q  # Same radius and width at L-1 fail the root test.
    assert 20*D*h < F(1, 512)
    q2 = survival(X-F(1, 512))[0]
    def normal(t):
        return exp(-(t*t+LP)/2)
    u = F(19, 2)
    tails = 2*D*normal(u)/u
    tails.report("inner-window union bound")
    lost = q2 + tails
    lost.report("energy plus inner-window bound")
    assert lost < F("0.000000999875")
    r = exp(F(1, 4)-LOG2/2)
    small = exp(128-256*LOG2)/(1-r)
    assert small < F(1, 10**19)
    assert 2**46 + 2 + 20/(h*(1-power2(-32))) < 2**47
    splits = 2*D*2**47*(power2(-128)+power2(-140))
    knots = D*2**46*power2(-124)
    assert splits < power2(-52) and knots.lo == knots.hi == U >> 52
    # Allow a conservative threshold on a 2**-140 accurate F query.
    total = lost + small + D*(power2(-79)+power2(-139)) + splits + knots + power2(-50)
    total.report("full conservative TV bound")
    assert total < F(1, 10**6)
    assert lost + F(1, 10**19) + 13*power2(-53) < F(1, 10**6)

    # Forest midpoint, normalization, endpoint and interval tests.
    assert 2*exp(F(-169, 2)) < power2(-120)
    d = 2**20
    c = h*h*((2*d+24)**2+1+d//4)*exp((2*d+24)*h)/24
    c.report("uniform local midpoint error bound")
    assert c < power2(-42)
    a, e = power2(-40), power2(-37)
    assert (1+c)/(1-c)/(1-power2(-120))*(1+power2(-86)) < 1+a
    assert (1-c)/(1+c)*(1-power2(-86)) > 1-a
    t = F(1001, 100)
    mills = normal(t)*t/(t*t+1)
    assert mills > power2(-79)
    err = (power2(-120)+power2(-198))/power2(-79)
    assert (1-a)/(1+err) > 1-e and (1+a)/(1-err) < 1+e
    slack = h*(1-a)/(1+e) - 2*power2(-124) - h*(1-power2(-32))
    slack.report("positive width slack", 30)
    assert slack > 0

    # Clipping lower test for the empty forest at one fewer bit.
    t = F(707, 100)
    y = A-LOG2
    lower = survival(y+t)[2] - exp(-t)*survival(y-2*D*h*h)[2]
    lower.report("empty-forest lower test at L-1")
    assert lower > F("0.00000100040653")

    # New integer recursion, keep the analytic Gaussian reference at every depth.
    s = (2*D+2)*h*h
    assert raw*exp(s) < q
    one_batch = 3*D*h*h/8 + D*(power2(-120)+power2(-86))
    assert one_batch < power2(-54)
    assert one_batch + power2(-50) + 8*D*power2(-90) < power2(-46)
    alternate = q + h*h/(1-h) + power2(-46)
    alternate.report("integer allocation, including 2^-46 allowance")
    assert alternate < F(1, 10**6)
    print("PASS  root, stops, both tails, integer splits, necessary bit, second upper bound")


def address_test():
    """Exhaust an adaptive tree with ragged refills and a nonmonotone approximation."""
    reg = 16
    leaves = {}
    reversals = 0

    def cuts(path, size):
        nonlocal reversals
        n = 3 + sum(path) % 3
        # Boundary 2 is very close to boundary 1.
        weights = [3+len(path), 1] + [10+i for i in range(n-2)]
        total = sum(weights)
        natural = [F(sum(weights[:j]), total) for j in range(n+1)]
        estimates = [F(0)] + [natural[j]+F((-1)**(j+1), 16)
                               for j in range(1, n)] + [F(1)]
        reversals += int(estimates[1] > estimates[2])
        bdy = [0]*n+[size]
        def fill(i, j):
            if i+1 == j:
                return
            m = (i+j)//2
            bdy[m] = min(bdy[j], max(bdy[i], int(size*estimates[m])))
            fill(i, m)
            fill(m, j)
        fill(0, n)
        for t, u in zip(bdy, natural):
            assert abs(F(t, size)-u) <= F(1, reg)+F(1, 16)
        return bdy

    def step(path, r):
        if len(path) == 5 or (len(path) > 1 and sum(path) % 7 == 0):
            return None
        l = max(0, reg.bit_length()-r.bit_length())
        assert reg <= r << l < 2*reg
        return l, cuts(path, r << l)

    def tree(path, base, size, used):
        result = step(path, size)
        if result is None:
            leaves[path] = (base, size, used)
            return
        l, bdy = result
        for j, (lo, hi) in enumerate(zip(bdy, bdy[1:])):
            if hi > lo:
                tree(path+(j,), (base << l)+lo, hi-lo, used+l)
    tree((), 0, 1, 0)
    assert sum(F(n, 2**u) for _, n, u in leaves.values()) == 1
    assert len({u for _, _, u in leaves.values()}) > 4 and reversals > 0
    cases = 0
    for bits in (1, 4, 7, 11):
        N = 2**bits
        count = dict.fromkeys(leaves, 0)
        for seed in range(N):
            a, r, read, path = 0, 1, 0, ()
            while True:
                result = step(path, r)
                if result is None:
                    break
                l, bdy = result
                for _ in range(l):
                    a = 2*a + ((seed >> (bits-read-1)) & 1 if read < bits else 0)
                    read += 1
                j = max(i for i, cut in enumerate(bdy) if cut <= a)
                r, a = bdy[j+1]-bdy[j], a-bdy[j]
                path += (j,)
            count[path] += 1
        for path, (base, n, u) in leaves.items():
            ideal = F(N*n, 2**u)
            assert count[path] == up((base+n)*N, 2**u)-up(base*N, 2**u)
            assert abs(ideal-count[path]) < 1
            cases += 1
    # Two components with one shared label can lose more than one address.
    width = F(3, 8)
    assert 4*width > 1
    assert not any(F(1, 16) <= F(j, 4) < F(1, 4) or
                   F(5, 16) <= F(j, 4) < F(1, 2) for j in range(4))
    print("PASS  adaptive interval counts:", cases, "leaf-budget pairs, fragmentation control loses 3/2")


def dual_test():
    """Check integer conjugates and exact budget allocation, including ties."""
    cases = 0
    gap = F(0)
    for a in range(1, 10):
        for b in range(1, 10):
            # Two reference information values per child, two children.
            costs = []
            for v in (F(a, 4), F(b, 3)):
                def C(t):
                    return (min(v, t*(v+2)) + min(v, t*(v+5)))/2
                knots = (0, v/(v+2), v/(v+5), 1)
                u = [max(C(t)-t*m for t in knots) for m in range(14)]
                assert u[-1] == 0 and u[0] == v
                costs.append(u)
                for i in range(21):
                    t = F(i, 20)
                    diff = min(c+t*m for m, c in enumerate(u)) - C(t)
                    assert 0 <= diff <= t
                    gap = max(gap, diff)
            A, B = costs
            prices = {0, 1}
            for costs_i in costs:
                prices.update(c-d for c, d in zip(costs_i, costs_i[1:]))
            assert all(0 <= t <= 1 for t in prices)
            conjugate = {t: sum(min(x+t*i for i, x in enumerate(c)) for c in costs)
                         for t in prices}
            for m in range(12):
                val = min(A[i]+B[m-i] for i in range(m+1))
                assert max(x-t*m for t, x in conjugate.items()) == val
                cases += 1
    assert gap > 0
    print("PASS  integer allocation:", cases, "budget instances, strict real-to-integer gap", gap)


def curvature_test():
    """Dimension two, h=1/4, v=1. Compare exact count optima at a supporting price."""
    b = 32*pi()
    t = 1/(1+2*b)
    slope = exact(F(1, 2)) + b*LOG2
    assert 70 < slope < 71
    relaxed = exact(F(1, 2)) + t*slope
    # For integer n at the optimizing cut x_n, U(n)=exp(-x_n).
    # Bisection brackets the only stationary cut via its increasing count.
    def candidate(n):
        low, high = F(0), F(1)
        for _ in range(72):
            x = (low+high)/2
            derivative = 1-exp(-x)+b*x
            if derivative < n:
                low = x
            else:
                assert derivative > n
                high = x
        return exp(-Bounds(exact(low).lo, exact(high).hi)) + t*n
    left, right = candidate(70), candidate(71)
    assert left < right
    gap = left - relaxed
    gap.report("d=2 excess from integer counts")
    assert gap > F(1, 10**8)
    c = F(1, 4)
    shifted = exp(c)/2 + t*(1-exp(c)/2+exp(c)*b*(LOG2-c))
    assert right < shifted < 1
    print("PASS  Gaussian integer conjugate needs an allowance, horizontal shift covers it")


def cdf_test():
    """A single hidden peak in an implicit list. Only query cumulative sums."""
    B, peak, xi = 2**64, 2**48+191, F(1, 128)
    tau = xi/B
    def cdf(i):
        assert 0 <= i <= B
        return F(i, 2*B) + F(int(i > peak), 2)
    assert cdf(1) == 1-cdf(B-1)
    pending = [(0, B)]
    blocks = []
    while pending:
        lo, hi = pending.pop()
        mean = (cdf(hi)-cdf(lo))/(hi-lo)
        low = min(cdf(lo+1)-cdf(lo), cdf(hi)-cdf(hi-1))
        if hi-lo > 1 and mean > (1+xi)*low + 2*tau:
            mid = (hi+lo)//2
            pending.extend(((lo, mid), (mid, hi)))
        else:
            blocks.append((lo, hi, mean))
    assert len(blocks) == 65 and sum((j-i)*w for i,j,w in blocks) == 1
    assert (peak, peak+1, F(1, 2)+F(1, 2*B)) in blocks
    assert all(w == F(1, 2*B) for i,j,w in blocks if i != peak)
    print("PASS  unimodal CDF compression: 2^64 implicit labels, 65 exact blocks")


if __name__ == "__main__":
    certify()
    address_test()
    dual_test()
    curvature_test()
    cdf_test()
