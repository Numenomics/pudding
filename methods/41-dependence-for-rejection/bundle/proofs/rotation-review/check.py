"""Deterministic arithmetic for the rotation review. Run python3 -B check.py."""
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("run without -O")

SCALE = 10**62


def ceil_ratio(x, y):
    return -((-x) // y)


class Interval:
    """Endpoints in integer multiples of 1/SCALE. No floating point."""
    __slots__ = ("l", "h")

    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.l, self.h = lo, hi

    def __neg__(self):
        return Interval(-self.h, -self.l)

    def __add__(self, rhs):
        b = iv(rhs)
        return Interval(self.l + b.l, self.h + b.h)

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, rhs):
        return -self + rhs

    def __mul__(self, rhs):
        if isinstance(rhs, int):
            a, b = self.l * rhs, self.h * rhs
            return Interval(min(a, b), max(a, b))
        b = iv(rhs)
        vals = self.l*b.l, self.h*b.l, self.l*b.h, self.h*b.h
        return Interval(min(vals)//SCALE, ceil_ratio(max(vals), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, rhs):
        if isinstance(rhs, int):
            assert rhs > 0
            return Interval(self.l // rhs, ceil_ratio(self.h, rhs))
        b = iv(rhs)
        assert b.l > 0
        return self * Interval(SCALE**2 // b.h, ceil_ratio(SCALE**2, b.l))

    def __rtruediv__(self, lhs):
        return iv(lhs) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return iv(1)
        if n == 1:
            return self
        z = self ** (n // 2)
        return z*z*self if n % 2 else z*z

    def sqrt(self):
        assert self.l >= 0
        return Interval(isqrt(self.l*SCALE), isqrt(self.h*SCALE)+1)

    def exp(self):
        x = self / 128
        assert max(abs(x.l), abs(x.h))*2 <= SCALE
        # Absolute Taylor tail <= 2 * (1/2)^57 / 57! < 1/SCALE.
        assert 2*SCALE < 2**57*factorial(57)
        out = iv(1)
        for k in range(56, 0, -1):
            out = 1 + x*out/k
        return (out + Interval(-1, 1))**128

    def log1p(self):
        assert 0 <= self.l <= self.h <= SCALE//100
        out = sum((-1)**(j+1)*self**j/j for j in range(1, 33))
        return out + Interval(0, 1)  # next term <= 10^-66 / 33

    def check(self, lower, upper):
        assert iv(lower).h <= self.l <= self.h <= iv(upper).l, self.show()

    def show(self, places=10):
        unit = 10**places
        lo, hi = self.l*unit//SCALE, ceil_ratio(self.h*unit, SCALE)
        assert 0 <= lo and hi-lo <= 2, (lo, hi)
        def fmt(n):
            return f"{n//unit}.{n%unit:0{places}d}"
        return "[" + fmt(lo) + ", " + fmt(hi) + "]"


def iv(x):
    if isinstance(x, Interval):
        return x
    if isinstance(x, int):
        return Interval(x*SCALE, x*SCALE)
    assert isinstance(x, (str, Fraction))
    f = Fraction(x)
    return Interval(f.numerator*SCALE//f.denominator,
                    ceil_ratio(f.numerator*SCALE, f.denominator))


def atan_inverse(q):
    # Alternating lower bound and next positive term.
    low = sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(52))
    high = low + Fraction(1, 105*q**105)
    return Interval(iv(low).l, iv(high).h)


PI = 16*atan_inverse(5) - 4*atan_inverse(239)
PI.check("3.14159265358979323846264338327950", "3.14159265358979323846264338327951")
PHI = 1/(2*PI).sqrt()
g = 4096
rho = (iv(g+4)/(2*g+4)).sqrt()
r = (iv(g)/(g+4))**2
alpha = 1-iv(1)/(2*g+4)
t = 2*alpha


def powers(x, n):
    out = [iv(1)]
    for _ in range(n):
        out.append(out[-1]*x)
    return out


def moment_sum(raw, c1, c2, n, k):
    """E[(c1 X^k + c2 X^(k+2))^n] using raw moments."""
    return sum(comb(n, h)*c1**(n-h)*c2**h*raw[k*n+2*h] for h in range(n+1))


def cumulants(m):
    a, b, d, e = m
    return (a, b-a*a, d-3*b*a+2*a**3,
            e-4*d*a-3*b*b+12*b*a*a-6*a**4)


def mass(shifts):
    """Integrate M2 with Gaussian recursion, explicit tail sums and cumulants."""
    L = 7
    zeta = iv(9*L*L)/g
    coeff = (1+iv(1)/g)**4*(1+2*zeta/(5*(1-zeta)))/(3*g)
    omega = coeff * L**4
    eighth = (omega.exp()-1-omega)/L**8
    p = 1+sum(mu**2 for mu in shifts)/len(shifts)
    a, b = r*p/(2*g), r/(12*g)
    reps = 2*g//len(shifts)  # both signs, both families
    assert reps*len(shifts) == 2*g and reps % 4 == 0
    z = [(-r*p*p/2).exp(), iv(1)]
    total = [iv(0), iv(0)]
    cum = [[[iv(0) for _ in range(4)] for _ in range(3)] for _ in range(2)]
    for mu in shifts:
        raw = [iv(1), mu]
        for j in range(2, 33):
            raw.append(mu*raw[-1]+(j-1)*raw[-2])
        ga, ha = [], []
        for j in range(25):
            ga.append(raw[j]+a*raw[j+2]+b*raw[j+4]+
                      (a*a*raw[j+4]+2*a*b*raw[j+6]+b*b*raw[j+8])/2)
            ha.append(raw[j]+coeff*raw[j+4]+eighth*raw[j+8])
        for sign in (-1, 1):
            rate = L-sign*mu
            height = PHI*(omega-rate**2/2).exp()
            tail = [height*factorial(j)*x for j, x in enumerate(powers(1/rate, 24))]
            for k in range(25):
                ha[k] += sign**k*sum(comb(k,j)*L**(k-j)*tail[j]
                                    for j in range(k+1))/rate
        for kind, un in enumerate((ga, ha)):
            z[kind] *= un[0]**reps
            m = [v/un[0] for v in un]
            if kind == 0:
                total[kind] += reps*moment_sum(m, a, b, 3, 2)/6
            else:
                total[kind] += reps*moment_sum(m, a, b, 6, 2).sqrt()/6
            for j, (c1,c2,k) in enumerate(((iv(2),iv(1)/2,1),
                                            (iv(2),-iv(1)/2,1),(-p,iv(1),0))):
                cs = cumulants([moment_sum(m,c1,c2,d,k) for d in range(1,5)])
                for n, val in enumerate(cs, 1):
                    if k == 1 and n % 2:
                        continue  # odd sums are symmetric after pairing opposite shifts
                    cum[kind][j][n-1] += val*(reps//2 if j==2 else reps)
    for kind in (0,1):
        for j, coef in enumerate(((2*rho-1)/2, iv(1)/2, iv(6))):
            a1,a2,a3,a4 = cum[kind][j]
            second = a2+a1*a1
            fourth = a4+4*a1*a3+3*a2*a2+6*a1*a1*a2+a1**4
            total[kind] += r*coef/(12*g*g)*(second if kind==0 else fourth.sqrt())
    return z[0]*(1+total[0])+z[1]*total[1]**2/2


def signed_moment_lists(xs):
    return [sum(x**k for x in xs)/len(xs) for k in range(7)]


def certificate(xs, variance, corr):
    """Average of L with same and opposite signs via moment convolution."""
    m = signed_moment_lists(xs)
    def average(order):
        out = iv(0)
        for sign in (-1,1):
            v = 2*variance*(1+sign*corr)
            for k in range(order//2+1):
                n = order-2*k
                shift = sum(comb(n,j)*sign**j*m[j]*m[n-j] for j in range(n+1))
                out += shift*v**k*factorial(order)/(factorial(n)*2**k*factorial(k))
        return out/2
    return r*(average(4)/12-average(6)/(45*(g+4)))


def finite(step):
    shifts = [iv(2*step*i)/iv(g+4).sqrt() for i in range(1,33)] if step else [iv(0)]
    m2 = sum(x**2 for x in shifts)/len(shifts)
    Z2 = mass(shifts)
    v = 1+2*r*(m2+alpha)/g
    xi = [x+r*x*(x*x+3*m2+6*alpha)/(3*g) for x in shifts]
    K = g*(sum((u-x)**2 for u,x in zip(xi,shifts))/len(shifts)+v-1-(v-1).log1p())
    base = certificate(xi, v*alpha, 0)-K
    old0 = certificate(xi,v,0)
    old1 = certificate(xi,v,1)
    sparse = base.exp()/Z2
    weight = r*v**2*(iv(1)/2-(2*(2*xi[-1])**2+iv(14)*v*t/3)/(g+4))
    weight.check("0.4","0.51")
    b = 64
    oldb = (2*alpha**2-(b+2+8*alpha*rho)/g)/b
    newb = (2*(1-iv(1)/g)**2-iv(b+1)/g)/b
    m = 8*g
    oldW = t**2 - ((2*alpha**2+iv(2)/g).sqrt()+2*iv(2*g+2*m).sqrt()/g)**2
    (4*t*rho**2*m/(g*oldW)).check(0,20)
    oldg = oldW*(iv(20)/21)**20/21
    W = 2*(1-iv(1)/g)**2-iv(g+2*m)/(g*g)
    newg = W**2/(W+iv(4*m*(g-1))/(g*g))
    original1 = (old1-K).exp()/Z2
    original64 = (old0+(old1-old0)/b-K).exp()/Z2
    rb = (base+weight*oldb).exp()/Z2
    rg = (base+weight*oldg).exp()/Z2
    nb = (base+weight*newb).exp()/Z2
    ng = (base+weight*newg).exp()/Z2
    # Comparisons with outward bounds reported in the study, after computation.
    lower = [("0.99867054","1.014168","1.013090"),
             ("0.99738160","1.012803","1.011730"),
             ("0.98936517","1.004495","1.003444")][step]
    upper = [("0.36935925","0.98561207"),("0.21775059","0.97866942"),
             ("0.04477922","0.96215351")][step]
    for val, tick in zip((sparse, rb, rg),lower):
        val.check(tick, Fraction(tick)+Fraction(1,10**len(tick.split(".")[1])))
    for val, tick in zip((1/original1,1/original64),upper):
        val.check(Fraction(tick)-Fraction(1,10**8),tick)
    assert ng.l > rg.h and nb.l > rb.h
    print(f"g={g}, step={step}, classes={len(shifts)}, Z2 {Z2.show()}")
    print("  sparse floor",sparse.show()," original scalar factor",original1.show())
    print("  original scalar and b=64 ceilings",(1/original1).show(),(1/original64).show())
    print("  reviewed rotated factors, b=64 and m<=8g",rb.show(),rg.show())
    print("  new rotated factors, b=64 and m<=8g     ",nb.show(),ng.show())
    print("  new rotated ceilings, b=64 and m<=8g    ",(1/nb).show(),(1/ng).show())


def constants():
    f = Fraction
    s0 = (iv(7)/3).sqrt()
    s = (iv(5)/3).sqrt()
    c = 1/iv(6).sqrt()
    a = (iv(5)/(3*s0)-1)/2
    b = 1/(3*s0)
    d = (iv(1)/iv(3).sqrt()-2*c+1/iv(7).sqrt())/2
    assert a.l > iv(".045").h and b.l > iv(".218").h and 0 < d.l < d.h < iv(".07").l
    assert (a*b-d*d).l > 0
    assert (2*(a+b)+1-s0).l <= 0 <= (2*(a+b)+1-s0).h
    mu = ((1-1/s)/2).sqrt()
    h = ((1+1/s)/2).sqrt()
    lam = (s-1)/2
    for z in (2*c*mu*h-mu**2-lam, lam*h-c*mu, (1+lam)*mu-c*h):
        assert -1000 < z.l <= 0 <= z.h < 1000
    assert (2*c*mu-lam).l > 0
    # Extract the quadratic coefficients directly from the raw fourth moment.
    # Variables are unnormalized Hermite averages, in family order.
    def raw(x, w, t0):
        a,h,j,d,k,l = (t0*u for u in x)
        M = (1,a,1+j,3*a+h,3)
        N = (1,d,1+l,3*d+k,3)
        return sum(f(comb(4,i)*comb(4-i,q),12)*M[i]*N[q]*(-w*(a+d))**(4-i-q)
                   for i in range(5) for q in range(5-i))
    for i in range(6):
        for j in range(i,6):
            x = [int(i==u or j==u) for u in range(6)]
            a,h,jj,d,k,l = x
            for w in (f(0),f(1,2),f(1)):
                def ev(t0):
                    return raw(x,w,t0)+raw(x,w,-t0)-2*raw(x,w,0)
                coef = (16*ev(1)-ev(2))/24
                energy = 2*a*d+(w*w-2*w)*(a+d)**2
                predicted = energy+f(jj*l,2)+(h*d+k*a-w*(a+d)*(h+k))/3
                assert coef == predicted
                if w == f(1,2):
                    # Restore the energy from the plane rotation, leaving only minus.
                    got = coef-energy-f((a-d)**2,2)
                    assert got == -f((a-d)**2,2)-f((a-d)*(h-k),6)+f(jj*l,2)
    print("PASS 21 quadratic coefficients at 3 shifts, positive match and eigenvector")
    print("fixed and optimized coefficients",s0.show(15),s.show(15))


def dot(x, y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))


def householder(x):
    return [[int(i==j)-Fraction(2*a*b,dot(x,x)) for j,b in enumerate(x)]
            for i,a in enumerate(x)]


def loading():
    # A mixed block and two pure blocks. Use rational unit directions to
    # check the identities independently of the optimal irrational constants.
    f = Fraction
    mu, gamma = f(3,5), f(4,5)
    T = [row[:4] for row in householder([1,-3,2,4,5,-2])]
    row = [0,0,1,2,1,2]
    col = [0,0,1,2]
    q = [f(3,5),-f(4,5),f(2,3),-f(1)]
    qt = sum(v*v for v in q)
    assert all(dot(a,b)==int(i==j) for i,a in enumerate(zip(*T))
               for j,b in enumerate(zip(*T)))
    T0 = [[t*int(row[i]==col[j]) for j,t in enumerate(r0)] for i,r0 in enumerate(T)]
    u = [dot(v,q) for v in T0]
    L = [[T[i][j]-T0[i][j]+gamma*u[i]*q[j]*int(row[i]==col[j])
          for j in range(4)] for i in range(6)]
    M = [[-mu*u[i],*L[i]] for i in range(6)]
    H = [[gamma*q[j],*(mu*int(j==i) for i in range(4))] for j in range(4)]
    for i in range(6):
        for j in range(4):
            if row[i]==col[j]:
                assert dot(M[i],H[j])==0
        for j in range(6):
            if row[i]==row[j]:
                n2 = sum(t*t for t,k in zip(q,col) if k==row[i])
                off = sum(T[i][k]*T[j][k] for k in range(4) if col[k]!=row[i])
                assert dot(M[i],M[j])==off+(mu**2+gamma**2*n2)*u[i]*u[j]
    d0 = dot(u,u)
    d1 = sum((x-y)**2 for a,b in zip(T,T0) for x,y in zip(a,b))
    assert d0+d1 >= qt
    assert sum(dot(a,b) for a,b in zip(T,L))==d1+gamma*d0
    # Conditional second and third contractions on all permutations of a centered tuple.
    vec = (-4,-1,0,2,3)
    w = (1,5,0,-2,-4)
    n = len(vec)
    for k in (2,3):
        actual = f(sum(dot(w,p)**k for p in permutations(vec)),factorial(n))
        coef = f(1,n-1) if k==2 else f(n,(n-1)*(n-2))
        assert actual == coef*sum(x**k for x in vec)*sum(x**k for x in w)
    print("PASS exact within-block covariances, trace recovery, conditional contractions")


def graphs():
    # Enumerate all graphs on four labeled vertices and all orderings.
    n = 4
    edges = [(i,j) for i in range(n) for j in range(i+1,n)]
    count = 0
    for mask in range(1<<len(edges)):
        closed = [{k} for k in range(n)]
        for bit,(i,j) in enumerate(edges):
            if mask & (1<<bit):
                closed[i].add(j)
                closed[j].add(i)
        marks = [{i for i in range(n) if ranks[i]==min(ranks[j] for j in closed[i])}
                 for ranks in permutations(range(n))]
        for i,j in edges:
            both = sum(i in a and j in a for a in marks)
            either = sum(i in a or j in a for a in marks)
            if i in closed[j]:
                assert both==0
            else:
                assert both*(len(closed[i] | closed[j])-1)==either
                count += 1
    print("PASS exact first-round ratios on all 64 four-vertex graphs,",count,"nonedges")
    # Independent double-centering and tensor projection in a rational basis.
    f = Fraction
    N = 3
    O = householder([3,5,-7,11,13,17])
    h = [[r0[l]-sum(a[l] for a in O[:N])/N for l in range(2*N)] for r0 in O[:N]]
    k = [[r0[l]-sum(a[l] for a in O[N:])/N for l in range(2*N)] for r0 in O[N:]]
    H, K = list(zip(*h)),list(zip(*k))
    z = [[[a+b+f(d-2,7) for d,(a,b) in enumerate(zip(x,y))] for y in k] for x in h]
    u = []
    for i in range(2*N):
        line = []
        for j in range(2*N):
            raw = [[x[i]*x[j] for x in row] for row in z]
            av = sum(map(sum,raw))/(N*N)
            res = [raw[a][b]-sum(raw[a])/N-sum(v[b] for v in raw)/N+av
                   for a in range(N) for b in range(N)]
            val = dot(H[i],H[i])*dot(K[j],K[j])+dot(K[i],K[i])*dot(H[j],H[j])
            val += 2*dot(H[i],H[j])*dot(K[i],K[j])
            assert val==dot(res,res) and 0<=val<=(f(1,2) if i==j else 1)
            line.append(val)
        assert sum(line)<=N-1
        u.append(line)
    assert sum(map(sum,u))==2*(N-1)**2
    print("PASS exact interaction weights and bounds in a rotated rational example")
    # A coloring with two triangles checks the ordered-triple multiplicity.
    for z0 in ((1,2,-3,4,5,6), (0,1,2,3,-4,5)):
        t0 = dot(z0,z0)
        values = [sum(sum(signs[i]*z0[i] for i in s)**2 for s in (range(3),range(3,6)))
                  for signs in product((-1,1), repeat=6)]
        pairs = sum(z0[i]**2*z0[j]**2 for i,j in permutations(range(6),2) if i//3==j//3)
        tri = sum((z0[i]*z0[j]*z0[k])**2 for i,j,k in permutations(range(6),3)
                  if i//3==j//3==k//3)
        assert sum((v-t0)**2 for v in values)==len(values)*2*pairs
        assert sum((v-t0)**3 for v in values)==len(values)*8*tri
    print("PASS ordered sign-pair and triangle factors")


if __name__ == "__main__":
    constants()
    loading()
    graphs()
    for step in (0,1,2):
        finite(step)
    print("PASS all tilted bounds in the review table and both finite improvements")

