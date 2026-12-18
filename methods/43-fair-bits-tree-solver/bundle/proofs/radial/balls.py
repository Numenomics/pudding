"""Integer CDFs for the truncated Gaussian and uniform ball.

Arguments of cut() are dyadics z/Z. Energy has denominator E=2*Z**2.
All non-geometric real quantities are represented by integers scaled by S.
See numerics.md for the two branches, error bookkeeping and dimension limits.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb, isqrt

P=1536
S=1<<P
Z=1<<180
E=2*Z*Z
D=1<<26
L=2821772544
INITIAL=(33581974*8+1)*(E//8)
MINIMUM=(Z>>40)-(Z>>72)
DEG=1024


def _atan_recip(n):
    z=0
    t=S//n
    for j in range(400):
        z+=(-1)**j*(t//(2*j+1))
        t//=n*n
    return z


PI=16*_atan_recip(5)-4*_atan_recip(239)
SQRT2PI=isqrt(2*PI*S)


def _log_base(a,b):
    v=S*(a-b)//(a+b)
    y=v*v//S
    t,total=v,0
    for j in range(500):
        total+=t//(2*j+1)
        t=t*y//S
        if not t:
            break
    return 2*total


LOG2=_log_base(2,1)


def logint(a):
    if a<=0:
        raise ArithmeticError("positive log input required")
    j=a.bit_length()-1
    return j*LOG2+_log_base(a,1<<j)


def log(x):
    return logint(x)-P*LOG2


LOG2PI=log(2*PI)
LOGDELTA=logint(MINIMUM)-180*LOG2


def exp(x):
    if x < -1400*S:
        return 0
    if x>4*S:
        raise ArithmeticError("outside the bounded exponential domain")
    v=x//4096
    val=S
    for j in range(240,0,-1):
        val=S+v*val//(j*S)
    for _ in range(12):
        val=val*val//S
    return val


def _stirling(d):
    if d not in (D,D-1):
        raise ValueError("use only at the two initial arguments")
    b=[Fraction(1)]
    for j in range(1,49):
        b.append(-sum(comb(j+1,i)*u for i,u in enumerate(b))/(j+1))
    v=Fraction(d,2)
    s=sum(b[j]/(j*(j-1)*v**(j-1)) for j in range(2,49,2))
    return ((d-1)*(logint(d)-LOG2)-d*S+LOG2PI)//2+(S*s.numerator)//s.denominator


def _density(d,r,lg):
    if d==0:
        return 0
    return exp((d-2)*(logint(r)-361*LOG2)//2-r*(S//E)-lg)


def _initial_mass(d,r,lg):
    density=_density(d,r,lg)
    v=total=S
    for j in range(1,200000):
        v=v*(d-2*j)*4//(r//(E//8))
        total+=v
    return S-total*density//S


@lru_cache(maxsize=1)
def start_pair():
    a,b=_stirling(D),_stirling(D-1)
    return (a,b,_initial_mass(D,INITIAL,a),_initial_mass(D-1,INITIAL,b))


def _horner(coeffs,x,y):
    v=0
    for t in reversed(coeffs):
        v=t+v*x//y
    return v


def _loss(d,r,lg,dec):
    """F_d(r)-F_d(r-dec), with d/2 the gamma shape."""
    old,v=0,S
    terms=[]
    for j in range(DEG+1):
        terms.append(50*v//(j+1))
        nxt=((50*r+25*(2*j+2-d)*E)*v-2500*E*old)//(r*(j+1))
        old,v=v,nxt
    z=_horner(terms,dec,50*E)
    return z*dec*_density(d,r,lg)//(50*E*S)


def _series(d,r):
    v=S
    terms=[S]
    for i in range(1,DEG+1):
        v=2*r*v//(E*(d+2*i))
        terms.append(v)
    return terms


def _scaled_gamma(d,r,lg,total):
    return exp(d*(logint(r)-361*LOG2)//2-r*(S//E)-lg-logint(d)+LOG2)*total//S


def _atan_acute(u):
    """2 atan at the half-angle argument, for 0 <= u <= 1."""
    v=u*S//(S+isqrt(S*S+u*u))
    t,vv,acc=v,v*v//S,0
    for j in range(650):
        acc+=(-1)**j*(t//(2*j+1))
        t=t*vv//S
        if t==0:
            break
    return 2*acc


def _small_values(d,r,z,terms):
    q=z*z
    if q>=r:
        return S,S
    # Regularized beta at x=z^2/r. Compute both roots before rounding.
    x=isqrt(S*S*q//r)
    y=isqrt(S*S*(r-q)//r)
    t=S*(r-q)//r
    if d%2:
        b=2
        v=x
        diff=x*t//(2*S)
    else:
        b=1
        v=2*_atan_acute(x*S//y)*S//PI if x<=y else S-2*_atan_acute(y*S//x)*S//PI
        diff=2*x*y//PI
    def advance(b,diff):
        return diff*t*(b+1)//(S*(b+2))
    while b<d+1:
        v+=diff
        diff=advance(b,diff)
        b+=2
    uniform=v
    total=0
    for a in terms:
        total+=v*a
        v+=diff
        diff=advance(b,diff)
        b+=2
    return total//sum(terms),uniform


class Radial:
    def __init__(self):
        self.d=D
        self.r=INITIAL
        self.lgp,self.lgm,self.fp,self.fm=start_pair()
        self.logprob=0

    def begin(self):
        """Return False only on an allowed early-stop prefix."""
        d,r=self.d,self.r
        if d<1 or r<=0 or (d>=512 and 4*r<d*E):
            return False
        self.small=r<128*E
        if self.small:
            self.terms=_series(d,r)
            self.fp=_scaled_gamma(d,r,self.lgp,sum(self.terms))
        if self.fp*2**80 < S:
            return False
        lrp=logint(r)-361*LOG2
        logvol=d*(LOG2PI+lrp)//2-self.lgp-logint(d)+LOG2
        odds=L*LOG2+self.logprob+log(self.fp)+d*LOGDELTA-logvol
        z=exp(-abs(odds))
        self.mix=S*S//(S+z) if odds>=0 else S*z//(S+z)
        if not self.small:
            # Conditional density expansions in t = z^2/100.
            lower=_density(d-1,r,self.lgm)
            logc=self.lgp+logint(d)-LOG2-(self.lgm+logint(d-1)-LOG2 if d>1 else 0)
            logc-=(LOG2PI+lrp)//2
            g=self.mix*S*S//(SQRT2PI*self.fp)
            v=(S-self.mix)*exp(logc)//S
            a,b,c=self.fm,S,S
            co=[]
            for j in range(DEG+1):
                co.append((g*a+v*b)//(S*(2*j+1)))
                a=-50*(a*S+lower*c)//(S*(j+1))
                b=b*(2*j-d+1)*25*E//(r*(j+1))
                c=c*(2*j-d+3)*25*E//(r*(j+1))
            self.coeff=co
        return True

    def cut(self,z):
        """CDF of a single mixture coordinate in integer units of S."""
        if abs(z)>10*Z:
            raise ValueError("cut outside Gaussian window")
        if not z:
            return S//2
        if self.small:
            a,b=_small_values(self.d,self.r,z,self.terms)
            offset=(self.mix*a+(S-self.mix)*b)//(2*S)
            value=S//2+(offset if z>0 else -offset)
        else:
            value=S//2+z*_horner(self.coeff,z*z,100*Z*Z)//Z
        return max(0,min(S,value))

    def advance(self,dec,log_mass):
        """Consume one dyadic energy charge and one normal log interval mass."""
        d,r=self.d,self.r
        if d<1 or not 0<=dec<=50*E:
            raise ValueError("invalid step")
        self.r-=dec
        self.d-=1
        self.logprob+=log_mass
        if d==1 or self.r<=0:
            return
        if self.r>=128*E:
            # The next pair of gamma masses follows by subtraction and a
            # one-shape recurrence. The local density is computed afresh.
            g=self.fm-_loss(d-1,r,self.lgm,dec)
            h=S if d==2 else self.fp-_loss(d,r,self.lgp,dec)+_density(d,self.r,self.lgp)
            self.fp,self.fm=g,h
        self.lgp,self.lgm=self.lgm,(self.lgp-logint(d-2)+LOG2 if d>2 else 0)
