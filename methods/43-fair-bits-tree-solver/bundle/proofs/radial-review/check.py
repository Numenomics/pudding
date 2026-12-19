"""Outward integer intervals for the radial decoder and its 512-bit variant."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as F
from math import factorial, isqrt, prod
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "../radial"))
import radial as orig
import balls
import compact
from tape import Tape, MOD

D, L, E, Z = 2**26, 2821772544, 2**361, 2**180
X = F(33581974*8+1, 8)
DELTA = F(1,2**40)-F(1,2**72)
Q = 2**960
def tiny(k):
    return F(1, 1 << k)

class I:
    """Closed interval [lo,hi]/Q. Round every endpoint outwards."""
    __slots__ = ("l", "h")
    def __init__(self,l,h):
        assert type(l) is int and type(h) is int and l<=h
        self.l,self.h = l,h
    def __add__(self,o):
        o=ival(o)
        return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __neg__(self):
        return I(-self.h,-self.l)
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return (-self)+o
    def __mul__(self,o):
        if type(o) is int:
            return I(self.l*o,self.h*o) if o>=0 else I(self.h*o,self.l*o)
        o=ival(o)
        ends=(self.l*o.l,self.l*o.h,self.h*o.l,self.h*o.h)
        return I(min(ends)//Q,-(-max(ends)//Q))
    __rmul__=__mul__
    def __truediv__(self,o):
        if type(o) is int:
            assert o>0
            return I(self.l//o,-(-self.h//o))
        o=ival(o)
        assert o.l>0
        return self*I(Q*Q//o.h,-(-Q*Q//o.l))
    def __rtruediv__(self,o):
        return ival(o)/self
    def sqrt(self):
        return I(isqrt(Q*self.l),isqrt(Q*self.h)+1)
    def pad(self,k):
        return self+I(-(Q>>k),Q>>k)
    def floor_scaled(self,scale):
        return self.l*scale//Q

def ival(x):
    if isinstance(x,I):
        return x
    x=F(x)
    return I(x.numerator*Q//x.denominator,-(-x.numerator*Q//x.denominator))

def near(value,ref,bits,scale):
    ref=ival(ref)
    assert max(abs(value*Q-ref.l*scale),abs(value*Q-ref.h*scale))*(1<<bits)<Q*scale, (bits,ref.h-ref.l)
    return True

def pi_interval():
    # 6 asin(1/2), consecutive ratios below 1/4.
    t=s=ival(3)
    for k in range(500):
        t=t*(2*k+1)**2/(8*(k+1)*(2*k+3))
        s+=t
    return I(s.l,s.h+t.h)
PI=pi_interval()
C=(2*PI).sqrt()

def odd_log(u):
    v=(u-1)/(u+1)
    assert 0<=v.l<=v.h and v.h*4<2*Q
    t=2*v
    y=v*v
    s=ival(0)
    for j in range(360):
        s+=t/(2*j+1)
        t=t*y
    return I(s.l,s.h+2*t.h)
LN2=odd_log(ival(2))

@lru_cache(None)
def log_frac(x):
    x=F(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**k:
        k-=1
    return odd_log(ival(x/F(2)**k))+k*LN2

def ln(x):
    if not isinstance(x,I):
        return log_frac(x)
    return I(log_frac(F(x.l,Q)).l,log_frac(F(x.h,Q)).h)

def exp(x):
    x=ival(x)
    if x.h<0:
        return 1/exp(-x)
    v=x
    k=0
    while max(abs(v.l),abs(v.h))>Q:
        v=v/2
        k+=1
    t=s=ival(1)
    for j in range(1,181):
        t=t*v/j
        s+=t
    assert 2*2**950 < factorial(181)
    s=s.pad(950)
    for j in range(k):
        s=s*s
    return s

HALFLOG=ln(C)
@lru_cache(None)
def lg(d):
    # log Gamma(1+d/2). Exact factorial or half-factorial for all small cases.
    if d<10000:
        n=d//2
        if d%2==0:
            return ln(factorial(n))
        return ln(prod(range(1,2*n+2,2))) + ln(PI)/2 - (n+1)*LN2
    assert d>D-32
    x=F(d,2)
    B=[F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66),-F(691,2730),F(7,6),
       -F(3617,510),F(43867,798),-F(174611,330),F(854513,138),-F(236364091,2730)]
    correction=sum(c/(j*(j-1)*x**(j-1)) for j,c in zip(range(2,26,2),B))
    assert F(8553103,6)/(26*25*x**25)<tiny(600)
    return ((x+F(1,2))*ln(x)-x+HALFLOG+correction).pad(600)

@lru_cache(None)
def gamma(d,r):
    # P_{d/2}(r) and the mass B_{d/2}(r) = exp(-r)*r**(d/2)/Gamma(1+d/2).
    # At full dimension this sums the LOWER tail forward, opposite to balls.py.
    if not d:
        return ival(1),exp(-r)
    base=exp(F(d,2)*ln(r)-r-lg(d))
    a=2*r.numerator
    lo=hi=sl=sh=Q
    n=200000 if d>10000 else 1250
    for j in range(1,n+1):
        den=(d+2*j)*r.denominator
        lo=lo*a//den
        hi=-(-hi*a//den)
        sl+=lo
        sh+=hi
    den=(d+2*n+2)*r.denominator
    assert den>a
    tail=-(-hi*a//(den-a))
    assert tail < Q>>510
    return base*I(sl,sh+tail),base

def normal(z):
    z=F(z)
    assert abs(z)<=10
    x=ival(-z*z/2)
    t=s=ival(1)
    for j in range(1,501):
        t=t*x/j
        s+=t/(2*j+1)
    assert 10*50**501*2**900<factorial(501)
    return (ival(F(1,2))+s*z/C).pad(900)

def wlog(d,r):
    p,_=gamma(d,r)
    return F(d,2)*(2*HALFLOG+ln(r))-lg(d)-L*LN2-d*ln(DELTA)-ln(p)

def ref_cut(d,r,z,weight):
    # Independent shape derivatives. B_{s-1}=s*B_s/r, P_{s-1}=P_s+B_{s-1}.
    # The series below uses unscaled shape values even for negative shapes.
    r,z=F(r),F(z)
    if z*z>=2*r:
        return ival(int(z>0))
    p,bp=gamma(d,r)
    pa,ba=gamma(d-1,r)
    assert ((r>=128 and abs(z)<=10) or (r<128 and z*z<=r/2 and d<=511 and r>=tiny(161))
            or (d==2 and r==F(1,2) and z==F(3,4)))
    x=-z*z/2
    t=F(1)
    gs,vs=pa,ba
    def rat(v,s):
        return (v*s.numerator)/s.denominator
    for j in range(1,801):
        ba=rat(ba,F(d+1-2*j,2)/r)
        pa+=ba
        t=t*x/j
        gs+=rat(pa,t/(2*j+1))
        vs+=rat(ba,t/(2*j+1))
    # Both raw series on |v|=2 have modulus < 2^436. For small r,
    # (1+1/2)^255 exp(64)<2^245. Normalize the volume series separately.
    # At z=3/4 in the unit disk use |v|=3/2. Both maxima are below 8.
    assert 16*F(2,3)**800<tiny(364)
    return ival(F(1,2))+z/C*(weight*gs.pad(364)/p+(1-weight)*(vs/bp).pad(364))

def settings():
    # Verify the exact mechanical derivation of the bundled variant.
    src=(HERE/"../radial/balls.py").read_text()
    for a,b in [("P=1536","P=512"),("DEG=1024","DEG=420"),("range(400)","range(128)"),
                ("range(500)","range(170)"),("range(240,", "range(90,"),
                ("range(1,49)", "range(1,25)"),("range(2,49,2)","range(2,25,2)"),
                ("range(1,200000)","range(1,120000)"),("range(650)","range(225)")]:
        assert src.count(a)==1
        src=src.replace(a,b)
    dec=(HERE/"../radial/radial.py").read_text()
    dec=dec[dec.index("import sys"):].replace("from balls import D,L,MINIMUM,Radial,S,Z,SQRT2PI,logint\n","").replace("from math import isqrt\n","")
    c=(HERE/"compact.py").read_text()
    assert c[c.index("from functools"):]==src[src.index("from functools"):]+"\n\n"+dec
    assert orig.Radial is balls.Radial
    assert orig.U==compact.U==compact.S==2**512 and 2**1536==balls.S
    for m in (balls, compact):
        assert (m.Z,m.E,m.D,m.L,m.INITIAL,m.MINIMUM)==(Z,E,D,L,X*E,DELTA*Z)
        near(m.PI,PI,498,m.S)
        near(m.LOG2,LN2,498,m.S)
    print("PASS source equivalence apart from 9 parameter edits and module packaging")

def bounds():
    # Bounds are shared, using the less favorable power, iteration count and scale.
    eps=tiny(512)
    assert 20*(400*eps+F(1,5**257))<2**14*eps
    assert 6000*eps+F(2,341*3**341)/(1-F(1,9))<2**13*eps
    assert 2*2**512<factorial(91)*2**91
    assert 8*17**12<2**54 and exp(2).h<8*Q and exp(4).h<55*Q
    assert F(8553103,6)/(26*25*F(D-1,2)**25)<tiny(600)
    assert F(495057205241079648212477525,66)/(50*49*F(D-1,2)**49)<tiny(1100)
    assert F(21,50)**451*4<eps
    n=120000
    assert (n*(X-D//2)+n*(n+1)//2)/X>312
    assert X/(X-D//2+n+1)<250 and 750*exp(-312).h*2**438<Q
    assert exp(115).h<Q*2**166 and exp(100).h<Q*2**145
    assert exp(50).h<Q*2**73 and exp(128).h<Q*2**185
    assert F(70,115)+F(25,64)<1
    assert F(25*2,128)+F(2500,128)<20
    # Analytic tails at rho = min(4,3r/160). Test the two endpoints
    # after taking logs on the linear branch, then the whole flat branch.
    for rho,r in ((F(12,5),128),(F(4),F(640,3))):
        assert (rho**420)**3>2**(262*3)*F(31,16)**int(6*r)
        assert Q*rho**420>2**342*exp(50*rho).h
    assert exp(400).h*2**262<Q*4**420
    assert 2+4*4*50*16<2**14
    assert F(2*128**(421-128)*factorial(128),factorial(421))<tiny(300)
    # Loss recurrence, including all 1025 steps in the larger code.
    terr=2**11*2**166*eps
    lerr=4*2**11*(50*terr+2*eps) + 50*2**74*tiny(446)+150*tiny(338)+eps
    assert lerr+tiny(446)<tiny(312)
    assert tiny(425)+D*tiny(312)<tiny(285)
    # Gaussian coefficient errors measured against *perturbed* initial data.
    power=2**11*2**145*eps
    coeff=2**11*2**73*(200*power+eps)
    raw=2**11*coeff+tiny(247)+tiny(284)
    assert 10*2**81*raw<tiny(158)
    assert (2**22*2**185*eps+tiny(300)+2**185*tiny(446))<tiny(259)
    assert 10*(422**2+50+2**16)*2**73*eps<tiny(410)
    assert 10*50**421*2**680<factorial(421)
    assert (exp(-50)/C).l*2**74>Q
    assert 20*Z<2**45*compact.MINIMUM and Z%2**(128+45)==0
    assert 2**128==MOD
    assert 2**46+20/DELTA+2<2**47
    assert 2*D*2**47*(tiny(128)+tiny(140))<tiny(52)
    print("PASS analytic and floor budgets for both codes, including 2^26 updates")
    print("     uniform analytic bounds: raw H tail < 2^-247, loss integrand tail < 2^-338")
    print("     positive-mixture omitted fraction < 2^-300; propagated P error < 2^-285")

def synthetic(b,d,r,odds=3):
    o=b.Radial()
    o.d=d
    o.r=int(r*E)
    assert o.r==r*E
    def logg(k):
        return (lg(k)-ln(F(k,2))).floor_scaled(b.S) if k else 0
    o.lgp,o.lgm=logg(d),logg(d-1)
    o.fp=gamma(d,r)[0].floor_scaled(b.S)
    o.fm=gamma(d-1,r)[0].floor_scaled(b.S)
    o.logprob=(wlog(d,r)+ln(odds)).floor_scaled(b.S)
    return o

def signed(o,b,d,r,pts,weight):
    near(o.mix,weight,180,b.S)
    assert o.cut(0)==b.S//2
    for z in pts:
        answer=ref_cut(d,r,z,weight)
        assert z*Z==int(z*Z)
        near(o.cut(int(z*Z)),answer,160,b.S)
        near(o.cut(-int(z*Z)),1-answer,160,b.S)

def start_and_update(b):
    o=b.Radial()
    r=X
    for i,dec in enumerate([F(50),F(1,8),F(3,2),None]):
        d=D-i
        assert (o.d,o.r)==(d,r*E)
        assert o.begin()
        for k,logg,prob in [(d,o.lgp,o.fp),(d-1,o.lgm,o.fm)]:
            near(logg,lg(k)-ln(F(k,2)),420,b.S)
            near(prob,gamma(k,r)[0],280,b.S)
        w=1/(1+exp(wlog(d,r)-F(o.logprob,b.S)))
        signed(o,b,d,r,[F(10) if not i else F(9,4)],w)
        if dec is None:
            break
        if not i:
            # Falsifier for the wrong orientation of (8).
            diff=gamma(d-1,r)[0]-gamma(d-1,r-dec)[0]
            assert diff.l*2**26>Q
            near(b._loss(d-1,o.r,o.lgm,50*E),diff,290,b.S)
        o.advance(int(dec*E),-60*b.S)
        r-=dec
    print("PASS",b.P,"bits: both starting shapes, four paired states, signed cuts and subtraction control")

def regimes(b):
    for d,r,pts in [(512,F(128),[F(10),F(1,8)]),(511,128-tiny(361),[F(7)]),
                    (3,F(128),[F(10)]),(2,F(178),[F(10)]),(1,F(128),[F(10)]),
                    (2,F(1,2),[F(1,2),F(3,4),F(1)]),(1,tiny(157),[tiny(80),tiny(77)])]:
        o=synthetic(b,d,r)
        assert o.begin() and o.small==(r<128)
        near(o.fp,gamma(d,r)[0],255,b.S)
        signed(o,b,d,r,pts,ival(F(3,4)))
        if d==512:
            o.advance(1,-100*b.S)
            assert o.begin() and o.small and (o.d,o.r)==(511,128*E-1)
            near(o.fp,gamma(511,128-tiny(361))[0],255,b.S)
        if d==2 and r==178:
            o.advance(50*E,-70*b.S)
            assert o.begin() and o.fm==b.S and o.d==1 and o.lgm==0
            near(o.fp,gamma(1,F(128))[0],255,b.S)
            near(o.lgp,ln(PI)/2,400,b.S)
        if d==2 and r==F(1,2):
            # A unit disk, density <= e^(1/2)/pi. Cap at 1-2^-180.
            assert 0<o.cut(1-Z)<b.S//2**260 and 0<b.S-o.cut(Z-1)<b.S//2**260
    o=synthetic(b,512,128-tiny(361))
    assert not o.begin()
    for d,r,ok in [(1,tiny(361),False),(2,tiny(80),False),(2,tiny(80)+tiny(160),True)]:
        o=synthetic(b,d,r)
        assert o.begin()==ok
        near(o.fp,gamma(d,r)[0],255,b.S)
    # A live step can update the gamma pair *before* the next guard fails.
    o=synthetic(b,630,F(178))
    assert o.begin()
    o.advance(50*E,-70*b.S)
    assert not o.begin() and (o.d,o.r)==(629,128*E)
    for k,mass in [(629,o.fp),(628,o.fm)]:
        near(mass,gamma(k,F(128))[0],280,b.S)
    for r in (F(128),F(1,2)):
        for logprob,component in [(0,1),(-2**33,0)]:
            o=synthetic(b,2,r)
            o.logprob=logprob*b.S
            assert o.begin() and o.mix==component*b.S
            signed(o,b,2,r,[F(1,2)],ival(component))
    print("PASS",b.P,"bits: extreme log odds and propagation before the next guard")
    print("PASS",b.P,"bits: threshold +/- one energy unit, d=2 to 1, near-tangent disk, tiny P stop")

def inversion(m):
    # Probability targets near a grid seam and the saturation threshold.
    for z in [F(0),tiny(150),F(1)-tiny(130),F(31,8),F(19,2),
              F(10)-3*tiny(128),F(10)-tiny(140),F(10)]:
        target=normal(z)
        pair=[]
        for sign in (-1,1):
            prob=target if sign==1 else 1-target
            near(m.phi_cdf(int(sign*z*Z)),prob,410,m.U)
            q=m.cutpoint(prob.l,Q)
            pair.append(q)
            assert abs(q-sign*z*Z)<Z*tiny(124) and q%(Z>>128)==0
        if z>=10-tiny(140):
            assert pair==[-10*Z,10*Z]
    assert m.cutpoint(1,2**3000)==-10*Z and m.cutpoint(2**3000-1,2**3000)==10*Z
    print("PASS",m.S.bit_length()-1,"bits: normal CDF and inverse at signed fine seams, saturation and extreme ratios")

class TwoLabels:
    # Only two nonempty preimages [-10,0) and [0,10). An arithmetic fixture,
    # independent of the posterior table. All other bins have width zero.
    center=0
    total=2
    def cut(self,i):
        return 0 if i<=-8 else 1 if i==-7 else 2

def terminal(m,b):
    # Each selected half-axis is split 43 times. The central cell's energy
    # either hits the sphere exactly or straddles the support.
    w=F(10,2**43)
    assert DELTA<=w<2*DELTA
    for radius in (w*w/2,w*w/8):
        for addr,cap,code in [(MOD//2-1,128,-8),(MOD//2,1,-7)]:
            o=synthetic(b,1,radius)
            calls=[]
            def bits(n):
                calls.append(n)
                assert len(calls)==1 and n==cap
                return addr>>(128-cap)
            t=Tape(bits,cap)
            result=m.split(TwoLabels(),o,t)
            assert calls==[cap] and result==code and t.used==cap and t.r==MOD//2
            assert (o.d,o.r)==(0,(radius-w*w/2)*E)
            assert t.a==addr%t.r
            assert t.current()==((addr%(MOD//2))*2,MOD) and calls==[cap]
    print("PASS",b.P,"bits: exact half-address tie, zero padding, 43 subdivisions, terminal r=0 and r<0")

def prefix(m,b):
    # Full size root. Inspect genuinely reachable one-site decoder state,
    # including the signed label, dyadic exponent and prefix mass update.
    from tree import Forest
    law=Forest(1,[]).roots[0]
    v=b.Radial()
    tape=Tape(lambda n: 1<<(n-1),1)
    assert m.split(law,v,tape)==0
    assert v.d==D-1 and v.r<b.INITIAL
    width=isqrt(b.INITIAL-v.r)
    assert width**2==b.INITIAL-v.r and b.MINIMUM<=width<2*b.MINIMUM
    assert width%(Z>>128)==0
    near(v.logprob,ln(normal(F(width,Z))-F(1,2)),285,b.S)
    assert v.begin()
    r=F(v.r,E)
    near(v.fp,gamma(v.d,r)[0],280,b.S)
    near(v.fm,gamma(v.d-1,r)[0],280,b.S)
    w=1/(1+exp(wlog(v.d,r)-F(v.logprob,b.S)))
    signed(v,b,v.d,r,[F(2)],w)
    print("PASS",b.P,"bits: actual empty-forest root, central label, charged width, log mass and next signed cut")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    settings()
    bounds()
    for m,b in [(orig,balls),(compact,compact)]:
        start_and_update(b)
        regimes(b)
        inversion(m)
        terminal(m,b)
        prefix(m,b)
    print("PASS deterministic interval audit")
