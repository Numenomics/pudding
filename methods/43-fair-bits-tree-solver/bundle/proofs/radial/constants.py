"""Rational constants for the address reserve. Does not use Arb."""
from pathlib import Path
import sys
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tree"))
from frontier import D,K,L,offset,it,gamma,cert,H,GOAL,LOG2

D_WORST=1<<26
DELTA=H*(1-F(1,2**32))
RADIUS=F(33581974)+F(1,8)


def check_constants():
    assert D==D_WORST and K==D//2
    x=RADIUS
    q,f=gamma(x)
    outside=q-f
    # (1-2^-32)^(-D) <= 1/(1-D*2^-32).
    extra=cert.exp_bound(it(x)-offset(L))*f/(1-F(D,1<<32))
    assert outside.lower()>F(999,10**9)
    assert extra.upper()<F(959,10**9)
    outside.report("available mass beyond ball",16)
    extra.report("reserve, upper envelope",16)
    assert 20*D*H<F(1,512)
    q,f=gamma(x-F(1,512))
    ph=1/(cert.pi_bound()*2).sqrt()
    tail=ph/(cert.exp_bound(F(19**2,16))**2)
    lost=q-f+2*D*tail/F(19,2)
    lost.report("excluded energy and Gaussian tails, upper envelope",16)
    assert lost.upper()<F('0.000000999875')
    a=1/cert.exp_bound(LOG2/2-F(1,4)).lower()
    assert a**512/(1-a)<F(1,10**19)
    assert 2*2**47*D*(F(1,1<<128)+F(1,1<<140))<F(1,2**52)
    # TV of pre-code, clipping knots, transitions, early tiny F and degree threshold.
    assert lost.upper()+F(1,10**19)+F(1+2+2+8,1<<53)<GOAL
    assert 20/DELTA+2**46+2<2**47
    # Normal tail lower via Mills: Phi(-u) >= phi(u)*u/(u*u+1).
    u=F(1001,100)
    assert (ph/(cert.exp_bound(u*u/4)**2)).lower()*u/(u*u+1)>F(1,2**79)
    d=2**20
    h=H
    c=h*h*((2*d+24)**2+1+d//4)*cert.exp_bound((2*d+24)*h).upper()/24
    assert c<F(1,2**42)
    assert ((1+c)/(1-c)/(1-F(1,2**120))*(1+F(1,2**86)))<1+F(1,2**40)
    assert (1-c)/(1+c)*(1-F(1,2**86))>1-F(1,2**40)
    assert (1-F(1,2**40)-F(1,2**41))/(1+F(1,2**41))>1-F(1,2**37)
    assert h*(1-F(1,2**40))/(1+F(1,2**37))-F(2,2**124)>DELTA
    print("PASS root allocation, retained mass, comparison of both cumulative tails, grid widths")


if __name__=="__main__":
    check_constants()
