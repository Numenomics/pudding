"""Exact interval proof of the balanced, first-order envelope comparison.

All interval endpoints are integers in units of S^{-1}. No floating arithmetic
or external data. The numerical part bounds scalar inequalities in Section 7.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt

S = 10**60


def ceil_ratio(x, y):
    assert y > 0
    return -((-x)//y)


class I:
    __slots__ = ("l", "h")

    def __init__(self, lo, hi=None):
        self.l = lo
        self.h = lo if hi is None else hi
        assert type(lo) is int and type(self.h) is int and lo <= self.h

    def __add__(self, other):
        y = it(other)
        return I(self.l+y.l, self.h+y.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = it(other)
        products = (self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h)
        return I(min(products)//S, ceil_ratio(max(products), S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = it(other)
        assert y.l > 0
        return self * I(S*S//y.h, ceil_ratio(S*S, y.l))

    def __rtruediv__(self, other):
        return it(other)/self

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        return power(self, n, I(S), lambda a,b:a*b)

    def sqrt(self):
        assert self.l>=0
        return I(isqrt(self.l*S), isqrt(self.h*S)+1)

    def lower(self):
        return F(self.l,S)

    def upper(self):
        return F(self.h,S)

    def covers(self, x):
        assert self.lower() <= x <= self.upper()

    def report(self, name, digits=12):
        def short(t):
            return f"{t//10**digits}.{t%10**digits:0{digits}d}"
        assert self.l>0
        print(name, f"in [{short(self.l*10**digits//S)}, "
              f"{short(ceil_ratio(self.h*10**digits,S))}]")


def it(v):
    if isinstance(v,I):
        return v
    assert type(v) is int or isinstance(v,F)
    v=F(v)
    return I(v.numerator*S//v.denominator,ceil_ratio(v.numerator*S,v.denominator))


def power(a, n, one, times):
    x=one
    while n:
        if n&1:
            x=times(x,a)
        n //= 2
        if n:
            a=times(a,a)
    return x


def exp_bound(x):
    # For 0 <= t <= 1 sum 48 terms, then bound the rest by twice next term.
    x=it(x)
    assert 0<=x.l<=x.h<=32*S
    t=x/32
    z=it(1)
    a=it(1)
    for k in range(1,49):
        a=a*t/k
        z+=a
    return (z+I(0,(2*a*t/49).h))**32


def pi_bound():
    def atan(n):
        partial = sum(F((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(50))
        return it(partial) + I(0,it(F(1,101*n**101)).h)
    # Machin's identity follows from tan(4 atan(1/5))=120/119.
    return 16*atan(5)-4*atan(239)


def normal(d):
    return 0 if d%2 else factorial(d)//(2**(d//2)*factorial(d//2))


def multiply(P,Q):
    result={}
    for (i,j),a in P.items():
        for (u,v),b in Q.items():
            if i+u<=4 and j+v<=4:
                key=i+u,j+v
                result[key]=result.get(key,0)+a*b
    return result


def two_cells(mu, g, shared):
    rho=it(F(g+4,2*g+4)).sqrt()
    u=(1-rho)/g
    result={(0,0):it(1)}
    for x,y,n in ((1,1,shared),(1,0,2-shared),(0,1,2-shared),(0,0,2*g-4+shared)):
        B={(i,j):mu[i+j]*(x-u)**i*(y-u)**j/(factorial(i)*factorial(j))
           for i in range(5) for j in range(5) if (i+j)%2==0}
        result=multiply(result,power(B,n,{(0,0):it(1)},multiply))
    return (result[4,0]*24/(g+4)**2,result[4,4]*24**2/(g+4)**4)


def centered(mu,g,nu,*,gaussian=False):
    first=second=0
    h=F(2*(g-1),g*(g+4))+F(2,g*(2*g+4))
    for shared,amount in enumerate(((g-1)**2,2*(g-1),1)):
        fourth,joint=two_cells(mu,g,shared)
        if gaussian:
            # Independent Wick expansion for each of the three cell types.
            cross=F(shared,g+4)-F(2,g)*(
                F(1,g+4)-F(1,2*g+4))
            fourth.covers(3*h*h)
            joint.covers(9*h**4+72*h*h*cross**2+24*cross**4)
        second+=joint*amount
        first=fourth
    EU=first*g**2/12
    EU2=second*g**2/144
    if gaussian:
        EU.covers(nu)
    centered=EU2-2*nu*EU+nu**2
    assert centered.l>0 and centered.h-centered.l<10**32
    return centered


def certificate():
    g,L=4096,8
    assert L**4==g
    lam=F((g+1)**4,g**4)/(3*(1-F(9,L**2)))
    e=exp_bound(lam)
    a=e-1
    tail=e/(exp_bound(32)*(2*pi_bound()).sqrt())/L
    unit=1+3*a/g+2*tail
    ZH=unit**(2*g)
    mu={}
    for d in range(0,9,2):
        shift=sum(F(comb(d,j)*factorial(j)*L**(d-j),L**j) for j in range(d+1))
        mu[d]=(normal(d)+a*normal(d+4)/g+2*tail*shift)/unit
    mu[0].covers(1)
    mu[0]=it(1)
    h=F(2*(g-1),g*(g+4))+F(2,g*(2*g+4))
    nu=g*g*h*h/4
    var=centered({d:it(normal(d)) for d in range(0,9,2)},g,nu,gaussian=True)
    momentH=centered(mu,g,nu)
    low=it(1-g*g*h**3/3)
    high=1+(var+ZH*momentH)/4
    guaranteed=low/high
    # Lower bound for original envelope normalizer by Jensen, and upper
    # bound for the new one. The posterior numerator cancels exactly.
    old_min=exp_bound(2*lam*(3-F(normal(12),L**8)))
    better=old_min/(exp_bound(nu)*high)
    for name,obj in [("Gaussian quartic mean",it(nu)),("Gaussian quartic variance",var),
                     ("tilted centered second moment",momentH),("H mass",ZH),
                     ("lower Z / exp(nu)",low),("upper Z / exp(nu)",high),
                     ("certified acceptance floor",guaranteed),
                     ("certified factor over original",better),
                     ("full-likelihood probability ceiling",1-guaranteed)]:
        obj.report(name)
    assert guaranteed.lower() > F(99,100)
    assert better.lower()>F(7,2)
    print("PASS balanced 4096 x 4096. 8192 posterior coordinates. Order J=1.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    certificate()
