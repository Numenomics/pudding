"""Independent arithmetic and deterministic branch checks for radial.py."""
from fractions import Fraction as F
from math import factorial, isqrt

import constants as c
from constants import cert
import radial
import balls as b
from balls import Z, E, S, D, PI, LOG2
from arith import G, S as U
from tree import Forest


def numerical_budget():
    c.check_constants()
    assert c.RADIUS*E==b.INITIAL and c.D==D and c.L==b.L and c.DELTA*Z==b.MINIMUM
    assert b.P==1536 and Z==1<<180 and E==2*Z**2 and E*2**1175==S
    assert b.DEG==1024 and S==1<<b.P
    eps=F(1,S)
    assert 400*22*eps+20*F(1,5**801)<F(1,2**1518)
    assert F(6000,S)+F(2,1001*3**1001)/(1-F(1,9))<F(1,2**1522)
    assert 2**17*F(1,2**1522)<F(1,2**1495)
    assert ((6*eps+F(2,2**241*factorial(241)))+eps)*112**12<F(1,2**1430)
    assert F(3,8)**1400<F(1,2**1430)
    rem=F(495057205241079648212477525,66)/(50*49*F(D-1,2)**49)
    assert rem<F(1,2**1100)
    x=c.RADIUS
    k=D//2
    j=200000
    t=(j*(x-k)+F(j*(j+1),2))/x
    assert t>759 and (1-F(k-j-1,1)/x)>F(1,200)
    assert 3*200*F(3,8)**759<F(1,2**1000)
    assert b.MINIMUM*2**45>20*Z and 20*Z%2**52==0
    assert (c.LOG2.upper()-F(LOG2,S))*2**180<1
    assert 0<abs(c.LOG2.lower()-F(LOG2,S))<F(1,2**180)
    assert cert.pi_bound().lower()<F(b.PI,S)<cert.pi_bound().upper()
    ex=cert.exp_bound
    assert ex(1).upper()*F(201,200)<3
    assert ex(30).upper()**10*5<2**436
    assert ex(19).upper()**15<2**412
    assert ex(25).upper()**2<2**73
    assert F(2*128**1025,factorial(1025))<F(1,2**1590)
    assert ex(32).upper()**4<2**185
    assert F(10*50**421,factorial(421))<F(1,2**680)
    assert F((422**2+52)*10,1<<512)*ex(25).upper()**2<F(1,2**410)
    assert (1/(2*cert.pi_bound()).sqrt()/ex(25)**2).lower()>F(1,2**74)
    assert (b.MINIMUM<<116)>Z*2**74
    assert F(1,2**588)*3*50<F(1,2**578)
    assert F(1,2**575)*D+F(1,2**990)<F(1,2**548)
    print("PASS elementary functions, Stirling remainder, both expansions and accumulated errors")


def inside(value,bound,scale=S):
    slack=F(1,10**43)
    assert bound.lower()-slack<F(value,scale)<bound.upper()+slack


def signed_cuts():
    for m in (-10,-8,-2,-1,0,1,2,8,10):
        z=m*Z
        v=radial.phi_cdf(z)
        assert abs(radial.cutpoint(v,U)-z)<=Z>>124
        assert abs(radial.phi_cdf(-z)+v-U)<=2
    marks=[0,1,2,2**120,2**180-1,2**180,2**180+1,2**181-9,2**181]
    ans=[radial.cutpoint(i,2**181) for i in marks]
    assert ans==sorted(ans)
    assert ans[0]==-10*Z and ans[-1]==10*Z and ans[5]==0
    # Compare one positive cut to the independently integrated normal.
    def normal_delta(z):
        t=F(1)
        tot=t
        for j in range(1,137):
            t=-t*z*z/(2*j)
            tot+=t/(2*j+1)
        assert abs(t)<F(1,10**85)
        return cert.it(tot*z)/(2*cert.pi_bound()).sqrt()
    for z in (F(1,2),F(1),F(2),F(4)):
        inside(radial.phi_cdf(int(z*Z)),normal_delta(z)+F(1,2),U)
    print("PASS inverse cuts, saturation, symmetry and independent normal quadrature")
    return normal_delta


def radii(normal_delta):
    # The upper tails in the hard regime are checked by a separate
    # Poisson recurrence using 60 decimal digits and Robbins endpoints.
    r=b.Radial()
    assert r.begin()
    q,f=c.gamma(c.RADIUS)
    inside(r.fp,1-q+f)
    assert 0<r.mix<S
    for m in (1,4,9,10):
        assert abs(r.cut(m*Z)+r.cut(-m*Z)-S)<=2
    old=r.fp
    x=c.RADIUS-50
    r.advance(50*E,-70*S)
    q,f=c.gamma(x)
    inside(r.fm,1-q+f+(f*c.K/x))
    assert r.begin()
    assert r.fm<old and 0<r.cut(-Z)<S//2<r.cut(Z)<S
    print("PASS initial gamma, maximum energy update and descending gamma shape")

    # d=3, a=1. The truncated Gaussian first-coordinate integral is an
    # ordinary Gaussian integral minus the integral of a constant.
    pi=cert.pi_bound()
    c0=1/(2*pi).sqrt()
    for radius in (2,8,128,160):
        r=b.Radial()
        r.d=3
        r.r=radius*E
        r.lgp=b.LOG2PI//2-3*LOG2//2
        r.lgm=0
        r.fp=b._scaled_gamma(3,r.r,r.lgp,sum(b._series(3,r.r)))
        r.fm=S-b.exp(-radius*S)
        # Exact prefix log set near equal component mass to exercise both terms.
        r.logprob=-(b.L*LOG2+3*b.LOGDELTA)+3*(b.LOG2PI+b.logint(radius))//2-r.lgp-b.logint(3)+LOG2
        assert r.begin() and S//10<r.mix<9*S//10
        invexp=1/(cert.exp_bound(F(radius,8))**8)
        tail=c0*invexp
        if radius<=8:
            norm=normal_delta(F(isqrt(2*radius)))*2-tail*2*isqrt(2*radius)
        else:
            assert invexp.upper()<F(1,10**54)
            norm=cert.it(1)
        inside(r.fp,norm)
        for z in (F(1,2),F(1)):
            a=cert.it(z)/(cert.it(2*radius)).sqrt()
            m=cert.it(F(r.mix,S))
            first=(normal_delta(z)-z*tail)/norm
            second=F(3,4)*(a-a**3/3)
            inside(r.cut(int(z*Z)),F(1,2)+m*first+(1-m)*second)
    # Tiny-radius branches at d=1 and 2, and the geometric stop.
    r=b.Radial()
    r.d=1
    r.r=E//2
    r.lgp=(b.LOG2PI-LOG2)//2
    r.logprob=-b.L*LOG2-b.LOGDELTA
    assert r.begin()
    y=F(1,2)
    weight=cert.it(F(r.mix,S))
    inside(r.cut(Z//2),y+weight*normal_delta(y)/(2*normal_delta(F(1)))+(1-weight)/4)
    assert r.cut(Z)==S and r.cut(-Z)==0
    gauss,uniform=b._small_values(2,E, Z,b._series(2,E))
    inside(uniform,F(1,2)+1/pi)
    assert S//2<uniform<gauss<S
    r=b.Radial()
    r.d=512
    r.r=128*E-1
    assert not r.begin()
    r.d=1
    r.lgp=(b.LOG2PI-LOG2)//2
    r.r=1
    assert not r.begin()
    print("PASS d=1,2,3, both sides of 128, tiny-radius stops and beta recurrence")


def code():
    f=Forest(2,[(0,1,1,1,-1,0)])
    seen=[]
    def digits(n):
        seen.append(n)
        return ((1<<n)*27)//64
    row=radial.draw(f,digits,outputs=1)
    assert len(row)==1 and len(row[0])==2 and all(abs(v)<25*G for v in row[0])
    assert sum(seen)<257 and tuple(seen)[0]==128 and row[0]!=(0,0)
    assert radial.draw(f,lambda n:0,1)==((0,0),)
    print("PASS one-edge arithmetic decoder, interior prefix and designated tail return")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    numerical_budget()
    radii(signed_cuts())
    code()
