"""Sequentially spend the optimal tape on a compiled forest.

Use with a plan from tree.Forest. Inputs, probability calculations, and the
returned grid labels use integer arithmetic throughout. No special-function
library or pseudorandom fallback is invoked.
"""
import sys
from pathlib import Path
from math import isqrt
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tree"))
import arith
from arith import S as U, G, H, RADIUS
from tape import Tape
from balls import D,L,MINIMUM,Radial,S,Z,SQRT2PI,logint

BOUND=10*Z
ONE=1<<52
PHI=U*S//SQRT2PI


def _normal_coeffs():
    a=U
    values=[]
    for j in range(421):
        values.append(a//(2*j+1))
        a=-50*a//(j+1)
    return values


_NORMAL=_normal_coeffs()


def phi_cdf(z):
    if not -BOUND<=z<=BOUND:
        raise ArithmeticError("outside the inversion window")
    p=z*z*U//(100*Z*Z)
    a=0
    for v in reversed(_NORMAL):
        a=v+(a*p//U)
    return U//2+z*a*PHI//(Z*U)


def _clamp(z):
    k=z//ONE*ONE
    if k>=BOUND-2*ONE:
        return BOUND
    if k<=-BOUND+2*ONE:
        return -BOUND
    return k


def cutpoint(num,den):
    """Approximate Phi^{-1}(num/den), restricted to [-10,10]."""
    if not 0<=num<=den or den<=0:
        raise ArithmeticError("invalid probability")
    if 2*num<den:
        return -cutpoint(den-num,den)
    if 2*num==den:
        return 0
    u=num*U//den
    if u>=phi_cdf(BOUND)-U//(1<<240):
        return BOUND
    lo,hi=0,BOUND
    # The Newton guesses need no accuracy theorem. Only a CDF bracket or
    # an independent small-residual check is allowed to end the search.
    hint=2*(arith.P*arith.LOG2-arith.logint(2*(U-u)))
    z=min(hi,isqrt(max(0,hint)*Z*Z//U))
    for j in range(160):
        err=phi_cdf(z)-u
        if abs(err)<=U//(1<<240):
            return _clamp(z)
        if err>0:
            hi=z
        else:
            lo=z
        if hi-lo<=ONE//2:
            return _clamp(lo)
        if j<12:
            f=PHI*arith.exp_neg(z*z*U//(2*Z*Z))//U
            guess=z-err*Z//f
            if lo<guess<hi:
                z=guess
                continue
        z=(lo+hi)//2
    raise ArithmeticError("inversion did not finish")


def split(law,profile,tape):
    """Decode one refined cell, retaining one contiguous interval of addresses."""
    if not profile.begin():
        return None
    address,size=tape.current()

    def boundary(z):
        return size*profile.cut(z)//S

    left,right=boundary(-BOUND),boundary(BOUND)
    if not left<=address<right:
        return None
    z0,z1=-BOUND,BOUND
    i,j=(law.center-RADIUS)*G,(law.center+RADIUS)*G
    while j-i>1:
        mid=(i+j)//2
        z=cutpoint(law.cut(mid),law.total)
        pos=max(left,min(right,boundary(z)))
        if pos<=address:
            i,z0,left=mid,z,pos
        else:
            j,z1,right=mid,z,pos
    if z1-z0<MINIMUM:
        return None
    while z1-z0>=2*MINIMUM:
        if (z0+z1)%2:
            raise ArithmeticError("insufficient dyadic subdivision")
        z=(z0+z1)//2
        pos=max(left,min(right,boundary(z)))
        if pos<=address:
            z0,left=z,pos
        else:
            z1,right=z,pos
    tape.keep(left,right)
    mass=phi_cdf(z1)-phi_cdf(z0)
    if mass<=0:
        raise ArithmeticError("nonpositive Gaussian interval")
    profile.advance(max(z0*z0,z1*z1),logint(mass)-logint(U))
    return i


def draw(plan,bits,outputs=64):
    """One finite prefix of 64 times 2**20 levels. Unneeded coordinates vanish."""
    if type(outputs) is not int or not 1<=outputs<=64:
        raise ValueError("use one through 64 returns")
    n=len(plan.order)
    if outputs*n>D:
        raise ValueError("the cap applies only in the stated dimensions")
    tape=Tape(bits,L)
    profile=Radial()
    result=[]
    for _ in range(outputs):
        row=[None]*n
        for i in plan.order:
            e=plan.parent[i]
            if e is None:
                law=plan.roots[i]
            else:
                law=plan.nodes[i].given(e,H*row[e[0]]+H//2)
            v=split(law,profile,tape)
            if v is None:
                return ((0,)*n,)*outputs
            row[i]=v
        result.append(tuple(row))
    return tuple(result)
