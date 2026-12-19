"""Integer proof for the minimum fair-bit cap. No probability-library calls.

The proof brackets regularized gamma tails by summing a Poisson mass recurrence
and bounding the discarded positive tail geometrically. All exponents and logs
are enclosed by rational intervals. Only elementary integer operations are used.
"""
from fractions import Fraction as F
from pathlib import Path
import importlib.util

src = Path(__file__).resolve().parents[1]/"envelope"/"check.py"
spec = importlib.util.spec_from_file_location('certified_exp', src)
cert = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cert)
I, it, S, ceil = cert.I, cert.it, cert.S, cert.ceil_ratio

D=2**26
K=D//2
B=40
H=F(1,2**B)
L=2821772544
GOAL=F(1,10**6)


def small_log(x):
    """log in [0, log(3)] by 110 terms of 2 atanh(t), t <= 1/2."""
    x=it(x)
    assert S<=x.l<=x.h<=3*S
    t=(x-1)/(x+1)
    out=it(0)
    v=t
    for j in range(110):
        out+=2*v/(2*j+1)
        v*=t*t
    return out+I(0,it(F(8,3*221*2**221)).h)


LOG2=small_log(2)
LOG2PI=small_log(cert.pi_bound()/2)+2*LOG2


def gamma(a,n=K):
    """Return rigorous enclosures of Q(n+1,a), f_{n+1}(a) for n=2^25."""
    a=it(a)
    assert n==2**25 and a.l>n*S
    main=n*small_log(a/n)-(a-n)-(LOG2PI+25*LOG2)/2
    # Robbins two-sided Stirling bound for n!
    corr=I(it(F(1,12*n+1)).l,it(F(1,12*n)).h)
    f=1/cert.exp_bound(corr-main)
    # Q(n+1,a)/f_{n+1}(a) = sum (n)_j / a^j, falling powers.
    lo=hi=sl=sh=S
    for j in range(1,60001):
        lo=lo*(n+1-j)*S//a.h
        hi=ceil(hi*(n+1-j)*S,a.l)
        sl+=lo
        sh+=hi
    rem=ceil(hi*(n-j)*S,a.l-(n-j)*S)
    assert rem*10**35<S
    ratio=I(sl,sh+rem)
    return f*ratio,f


def offset(length):
    return (length-D*B)*LOG2-K*LOG2PI


def finite():
    # Uniform clipping cost from all marginal quantizer boundaries.
    cost=D*H*H/4
    # The upper maximum is in t in [7.05,7.08], with lambda=exp(-t).
    lo,hi=F(705,100),F(708,100)
    start=offset(L)
    q0,f0=gamma(start+lo)
    q1,f1=gamma(start+hi)
    assert (q0-(cert.exp_bound(lo)-1)*f0).l>0
    assert (q1-(cert.exp_bound(hi)-1)*f1).h<0
    upper=(1-1/cert.exp_bound(hi))*q0+cost
    assert upper.upper()<GOAL
    # Lower at a specific clipping point for the empty graph.
    t=F(707,100)
    a=offset(L-1)
    lower=gamma(a+t)[0]-(gamma(a)[0]+cost)/cert.exp_bound(t)
    upper.report("Uniform upper certificate at %d bits"%L,17)
    lower.report("Gaussian lower certificate at %d bits"%(L-1),17)
    assert lower.lower()>GOAL
    assert L*10**8 < D*4204768760
    # The streaming decoder uses the clipped Gaussian curve directly.
    end=offset(L+12)
    raw=gamma(end)[0]+cost
    raw.report("Upper charge for ideal high-information tail",17)
    assert raw.upper()<GOAL-F(1,10**10)
    return lower,upper,raw


if __name__=="__main__":
    finite()
