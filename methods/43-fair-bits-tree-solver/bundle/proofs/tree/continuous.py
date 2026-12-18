"""Integrate the compiled univariate polynomial instead of summing midpoints.

Use Continuous(marginals.laws[i]). All public values and endpoints are exact
Fractions for the approximating polynomial. See continuous.md for guarantees.
"""
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from arith import BASIS, RADIUS, Q, polynomial

TV=F(1,1<<87)
SHIFT=factorial(Q+3)


@lru_cache(maxsize=3)
def _full(power):
    return [sum(c*(SHIFT//(k+power+1))*Q**(k+power+1) for k,c in enumerate(poly))
            for poly in BASIS]


def _part(values,v):
    """Integral in knot coordinates times SHIFT times Q!."""
    poly=polynomial(values)
    out=F(0)
    for k in range(Q,-1,-1):
        out=(out+poly[k]*(SHIFT//(k+1)))*v
    return out


class Continuous:
    def __init__(self,law):
        self.origin=law.center-RADIUS
        self.center=law.center
        self.m=law.m
        self.values=law.values
        prefix=[0]
        self.scale=Q*self.m
        first=second=0
        for start in range(0,len(self.values)-1,Q):
            panel=self.values[start:start+Q+1]
            area,r,s=(sum(x*y for x,y in zip(panel,_full(k))) for k in range(3))
            if area<=0:
                raise ArithmeticError("nonpositive integral")
            offset=start-RADIUS*self.scale
            prefix.append(prefix[-1]+area)
            first+=r+offset*area
            second+=s+2*offset*r+offset**2*area
        self.prefix=prefix
        self.total=prefix[-1]
        m=F(first,self.total*self.scale)
        self.mean=self.center+m
        self.variance=F(second,self.total*self.scale**2)-m*m

    def cdf(self,x):
        if not isinstance(x,(F,int)):
            raise TypeError("use an integer or Fraction")
        t=F(x-self.origin)*self.m
        if t<=0:
            return F(0)
        if t>=len(self.prefix)-1:
            return F(1)
        j=int(t)
        if j==t:
            return F(self.prefix[j],self.total)
        p=self.values[j*Q:j*Q+Q+1]
        return (self.prefix[j]+_part(p,(t-j)*Q))/self.total

    def _boundary(self,target,bits):
        j=bisect_right(self.prefix,target*self.total)-1
        base=self.origin*self.m+j
        l,r=0,1<<bits
        p=self.values[j*Q:j*Q+Q+1]
        mass=target*self.total-self.prefix[j]
        while r>l+1:
            u=(r+l)//2
            if _part(p,F(Q*u,1<<bits))<mass:
                l=u
            else:
                r=u
        return F((base<<bits)+l,self.m<<bits),F((base<<bits)+r,self.m<<bits)

    def quantile_bounds(self,p,bits=40):
        """Return proven lower and upper endpoints. None means unbounded."""
        if not isinstance(p,F) or not 0<p<1:
            raise ValueError("use a rational probability strictly inside (0,1)")
        if type(bits) is not int or bits<0:
            raise ValueError("use a nonnegative integer for the bisection depth")
        return (None if p<=TV else self._boundary(p-TV,bits)[0],
                None if p>=1-TV else self._boundary(p+TV,bits)[1])
