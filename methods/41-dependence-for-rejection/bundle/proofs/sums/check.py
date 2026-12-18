"""Outward arithmetic for the independent-product crossed logistic envelope."""
from fractions import Fraction as F
import importlib.util
from math import comb, factorial
from pathlib import Path

src=Path(__file__).resolve().parents[1]/"envelope"/"check.py"
spec=importlib.util.spec_from_file_location('envelope',src)
lib=importlib.util.module_from_spec(spec)
spec.loader.exec_module(lib)
it, normal, exp_bound, pi_bound = lib.it, lib.normal, lib.exp_bound, lib.pi_bound
if not __debug__:
    raise RuntimeError("Enable assertions")


def normal_moments(a, count):
    # Raw moments of the shifted standard Gaussian.
    s=[it(1),a]
    for j in range(2,count+1):
        s.append(a*s[-1]+(j-1)*s[-2])
    return s


def base(mean, L, coeff, second, ew):
    q=normal_moments(mean,32)
    gamma=[q[j]+coeff*q[j+4]+second*q[j+8] for j in range(25)]
    # Each shifted Gaussian tail times exp(w+(|x|-L)^2/2) is exponential.
    for sign in (-1,1):
        rate=L-sign*mean
        mass=ew/(exp_bound(rate**2/4)**2*(2*pi_bound()).sqrt()*rate)
        for j in range(25):
            gamma[j]+=mass*sign**j*sum(comb(j,h)*L**(j-h)*factorial(h)/rate**h
                                       for h in range(j+1))
    return q,gamma[0],[x/gamma[0] for x in gamma]


def exact(g,displacements):
    r=it(F(g,g+4))**2
    rho=it(F(g+4,2*g+4)).sqrt()
    D=1-rho
    L=7
    zeta=it(F(9*L*L,g))
    coeff=(1+it(1)/g)**4*(1+2*zeta/(5*(1-zeta)))/(3*g)
    w=coeff*L**4
    ew=exp_bound(w)
    second=(ew-1-w)/L**8
    assert coeff.l>0 and second.l>0
    # Positive entries stand for both signs, with the same multiplicity per side.
    levels=len(displacements)
    sides=g//(2*levels)
    assert 2*levels*sides==g
    shifts=[2*it(t)/it(g+4).sqrt() for t in displacements]
    assert all(x.upper()<L for x in shifts)
    n=2*g
    pooled=lambda j: sum(a**j for a in shifts)/levels if j%2==0 else it(0)
    p=1+pooled(2)
    v=2*(1-(1-rho**2)/g)/(g+4)
    def cellpower(l):
        def raw(j):
            return sum(comb(j,k)*pooled(k)*pooled(j-k) for k in range(j+1))
        return g*g*sum(comb(l,j)*raw(j)*normal(l-j)*v**((l-j)//2)
                       /it(g+4)**(j//2) for j in range(0,l+1,2))
    NU=cellpower(4)/12
    GAP=cellpower(6)/45
    low=exp_bound(NU-GAP)
    # Main mass and expected excess normal/exponential primitives.
    ZG=1/exp_bound(r*p*p/2)
    ZH=it(1)
    CG=CH=B=single=it(0)
    r0=r/(12*g)
    # Moments of the rare correction squares under the transformed product.
    high=lo=sec=avg=qabs=sabs=it(0)
    records=[]
    for t in shifts:
        a,z,h=base(t,L,coeff,second,ew)
        assert all(m.l>0 for m in h[::2])
        zj=r0*(a[4]+6*p*a[2])
        z2=r0**2*(a[8]+12*p*a[6]+36*p*p*a[4])/2
        zg=1+zj+z2
        qa=[(a[j]+r0*(a[j+4]+6*p*a[j+2])+r0**2*(a[j+8]+12*p*a[j+6]+36*p**2*a[j+4])/2)/zg for j in range(25)]
        records.append((qa,h))
        times=4*sides
        ZG*=zg**times
        ZH*=z**times
        CG+=times*(4*zj+8*z2)/zg
        CH+=times*(4*coeff*a[4]+8*second*a[8])/z
        B+=times*coeff*(a[4]-a[12]/L**8)
        single+=times*r0**3*sum(comb(3,k)*(6*p)**(3-k)*h[6+2*k]
                                   for k in range(4))/6
        score=4*h[2]+2*h[4]+h[6]/4
        high+=times*(score-(2*h[1]+h[3]/2)**2)
        lo+=times*(4*h[2]-2*h[4]+h[6]/4-(2*h[1]-h[3]/2)**2)
        qabs+=times*score
        sec+=times*(h[4]-h[2]**2)/2
        avg+=times*(h[2]-p)/2
        sabs+=times*(h[4]+2*p*h[2]+p**2)/2
    sec+=avg**2
    gamma=it(1)/it(g).sqrt()
    mult=r/(12*g*g)
    extra=primitives=rare=it(0)
    for c,M,A,active in [(mult*(1-2*D)/2,high,qabs,n),(mult/2,lo,qabs,n),
                         (6*mult,sec,sabs,g)]:
        assert M.l>0 and A.l>0 and c.l>0
        rare+=c*M
        trials=((1+gamma)**2-1)*active*M+(2+gamma)*(1+1/gamma)*A
        extra+=c*trials
        primitives+=c*(9*trials+14*(1+1/gamma)*A)
    ZM=ZG+ZH*(rare+single)
    Zexp=exp_bound(B)
    eq=(rare+single)*ZH/ZM
    trials=(n*ZM+ZH*extra)/low
    raw=(ZG*(n+CG)+ZH*((rare+single)*(n+CH)+primitives+20*single))/low
    assert ZM.lower()>low.upper() and raw.lower()>=trials.upper()
    print("g",g,"levels",2*levels if any(displacements) else 1)
    for name,value in [('lower integral',low),('main integral',ZG),('H integral',ZH),
                       ('total envelope integral',ZM),('outer acceptance floor',low/ZM),
                       ('rare label fraction',eq),('rare vector attempts per return',(rare+single)*ZH/low),
                       ('product E to new acceptance factor floor',Zexp/ZM),
                       ('H to new acceptance factor',ZH/ZM),('scalar attempts per return, ceiling',trials),
                       ('normal/exponential primitives per return, ceiling',raw)]:
        value.report(name,10)
    # Compute both envelope integrals, resource bounds and the block converse.
    results=second_order(g,records,r,p,CG,CH,ZG,ZH,low,ZM,rare+single)
    converse(g,shifts,results[0])
    return low/ZM,eq,Zexp/ZM,trials,raw


def cumulants(mu,linear,cubic,p,even):
    # For even=True use X^2-p. Otherwise the cubic has both signs.
    def raw(k, upper=False):
        if even:
            return sum(comb(k,j)*mu[2*j]*(p if upper else -p)**(k-j)
                       for j in range(k+1))
        return sum(comb(k,j)*mu[k+2*j]*(abs(cubic) if upper else cubic)**j*linear**(k-j)
                   for j in range(k+1))
    a,b,c,d=[raw(k) for k in range(1,5)]
    return [a,b-a*a,c-3*a*b+2*a**3,
            d-4*a*c-3*b*b+12*a*a*b-6*a**4,raw(2,True),raw(4,True)]


def second_order(g,records,r,p,CG,CH,ZG,ZH,low,first,previous_R):
    n=2*g
    multip=n//len(records)
    gamma=it(1)/it(g).sqrt()
    rho=it(F(g+4,2*g+4)).sqrt()
    mult=r/(12*g*g)
    a0=r/(12*g)
    # Rows (coefficient, multiplicity, active, G second, G abs, H fourth, H abs).
    rows=[]
    for c,count,m,b,even in [(mult*(2*rho-1)/2,1,n,F(1,2),False),
                             (mult/2,1,n,F(-1,2),False),
                             (3*mult,2,g,F(0),True)]:
        def collect(law):
            rs=[cumulants(rec[law],2,b,p,even) for rec in records]
            # In an odd row the equal negative shifts cancel the odd cumulants.
            A,B,C,D,X,Y=[sum(col)*(m//len(rs)) for col in zip(*rs)]
            if not even: A=C=it(0)
            var=B+A*A
            fourth=D+3*B**2+4*A*C+6*A*A*B+A**4
            assert fourth.l>0 and var.l>0
            return var,X,fourth,Y
        a,A,_,_=collect(0)
        b0,_,b,B=collect(1)
        rows.append((c,count,m,a,A,b,B,b0))

    def sumU(mu,j):
        return a0**j*sum(comb(j,k)*(6*p)**(j-k)*mu[2*j+2*k] for k in range(j+1))
    soloG=sum(sumU(left,3) for left,_ in records)*multip/6
    soloH=sum(sumU(right,3) for _,right in records)*multip/6
    soloH2=sum(sumU(right,6).sqrt() for _,right in records)*multip/6
    same=sum(c*k*t for c,k,_,_,_,_,_,t in rows)+soloH-previous_R
    assert same.l<=0<=same.h and same.h-same.l<10**22
    # Expected mass and primitive counts are weighted by the two base normalizers.
    uG=soloG+sum(c*k*a for c,k,_,a,_,_,_,_ in rows)
    bH=soloH2+sum(c*k*b.sqrt() for c,k,_,_,_,b,_,_ in rows)
    z=ZG*(1+uG)+ZH*bH**2/2
    rare=(ZG*uG+ZH*bH**2/2)/z
    cost=z*n
    draws=ZG*(1+uG)*(n+CG)+ZH*bH**2/2*(n+CH)+20*ZG*soloG+32*ZH*bH*soloH2/2
    for c,k,m,a,A,b,B,_ in rows:
        t=ZG*k*c
        gap=((1+gamma)**2-1)*m*a+(2+gamma)*(1+1/gamma)*A
        cost+=t*gap
        draws+=t*(9*gap+14*(1+1/gamma)*A)
        t=ZH*k*c*bH/(2*b.sqrt())
        gap=((1+gamma)**6-1)*m*b+(1+(1+gamma)**3)*(1+1/gamma)**3*B
        cost+=t*gap
        draws+=t*(9*gap+20*(1+1/gamma)**3*B)
    assert z.lower()>low.upper() and draws.lower()>cost.upper()
    # Optional degree 8 and 10 tests for the main component only. Charge
    # every non-main draw a dense evaluation, even if it would pass cheaply.
    D=1-rho
    main_m10=multip*sum(a[10] for a,_ in records)
    full=(z-ZG+ZG*31*512*(1+D)**10*g*main_m10/(14175*(g+4)**5))/low
    print("Second construction")
    for name,value in [('Q-polynomial rare part over main',uG),
                       ('H fourth-power charge over main', ZH*bH**2/(2*ZG)),
                       ('upper integral',z), ('outer acceptance floor',low/z),
                       ('non-main fraction',rare),('non-main attempts per return',(z-ZG)/low),
                       ('acceptance relative to first',first/z),('dense checks per return, ceiling',full),
                       ('scalar attempts per return, ceiling',cost/low),
                       ('normal/exponential primitives per return, ceiling',draws/low)]:
        value.report(name,10)
    assert full.upper()<F(1,300)
    assert (cost/low).upper()<8400 and (draws/low).upper()<8500
    return z,low/z,rare,cost/low,draws/low


def converse(g,shifts,ZM):
    # Each color occurs the same number of times in each shift class on both sides.
    L=len(shifts)
    def pair_raw(power,sign):
        # Mean of (u +/- v)^power over the absolute shifts.
        pool=[sum(s**i for s in shifts)/L for i in range(power+1)]
        return sum(comb(power,i)*sign**i*pool[i]*pool[power-i] for i in range(power+1))
    def moment(power,common):
        pos,neg=(4,0) if common else (2,2)
        return sum(comb(power,i)*normal(i)*(
                pair_raw(power-i,1)*pos**(i//2)+pair_raw(power-i,-1)*neg**(i//2))
                for i in range(0,power+1,2))/2
    def lower(common):
        return (moment(4,common)/12-moment(6,common)/(45*(g+4)))*g**2/(g+4)**2
    left,right=lower(False),lower(True)
    gain=(moment(4,True)-moment(4,False))/12-1-2*(sum(shifts)/L)**2
    assert gain.l<=0<=gain.h and gain.h-gain.l<10**22
    for b in (1,4,16,64):
        assert g%(2*b*L)==0
        exp=exp_bound(left+(right-left)/b)
        (ZM/exp).report(f"max acceptance bound for blocks of size {b}",10)
        (exp/ZM).report(f"relative acceptance floor against blocks of size {b}",10)


def algebra():
    # General rational coefficient identities, with no numerical test grid.
    assert 3*F(3,10) < 3*(1-2*F(3,10))
    assert 1-F(3,10) < F(7071,10000)
    assert F(7071,10000)**2 < F(1,2)
    # Reconstruct the general identities with exact sparse-polynomial arithmetic.
    zero=(0,)*13
    class R:
        def __init__(self,x):
            self.z=x if isinstance(x,dict) else {zero:F(x)}
        def __add__(self,x):
            if not isinstance(x,R): x=R(x)
            h=self.z.copy()
            for a,b in x.z.items(): h[a]=h.get(a,0)+b
            return R({a:b for a,b in h.items() if b})
        __radd__=__add__
        def __mul__(self,x):
            if not isinstance(x,R): x=R(x)
            h={}
            for a,u in self.z.items():
                for b,v in x.z.items():
                    k=tuple(s+t for s,t in zip(a,b))
                    h[k]=h.get(k,0)+u*v
            return R({a:b for a,b in h.items() if b})
        __rmul__=__mul__
        def __neg__(self): return self*(-1)
        def __sub__(self,x): return self+(-x)
        def __rsub__(self,x): return -self+x
        def __pow__(self,n):
            out=R(1)
            for _ in range(n): out*=self
            return out
    def var(i):
        return R({tuple(int(i==j) for j in range(13)):F(1)})
    a,b,p,q,e,f,x,y,u,v,r,s,D=map(var,range(13))
    A=[R(1),a+x,p+u,e+r,0]
    B=[R(1),b+y,q+v,f+s,0]
    m=x+y
    def joint(h):
        return sum(comb(h,j)*A[j]*B[h-j] for j in range(h+1))
    poly=sum(comb(4,h)*joint(h)*(-D*m)**(4-h) for h in range(5))
    # Order 0,1, residual by total exponent in the six deviations.
    rem=R({k:t for k,t in poly.z.items() if sum(k[6:12])>=2})
    lin=R({k:t for k,t in poly.z.items() if sum(k[6:12])==1})
    want=4*(a*s+b*r+e*y+f*x)+6*(p*v+q*u)-4*D*m*(e+f+3*p*b+3*q*a)
    assert not (lin-want).z
    M,N=a+x,b+y
    J,K=p+u,q+v
    cross=4*(r*(y-D*m)+s*(x-D*m))
    cand=(cross + 6*u*v - 6*D*m*(a+b)*(u+v) + 6*D*m*(x-y)*(p-q)
          - 6*D*(1-D)*m*m*(J+K) + 6*D*m*(M-N)*(u-v)
          +12*D**2*m**2*M*N - 4*D**3*m**3*(M+N)+D**4*m**4)
    assert not (rem-cand).z
    slack=(((2*(x+y)-(r+s)*F(1,2))**2)*(1-2*D)
           +(2*(x-y)+(r-s)*F(1,2))**2)*F(1,2)
    squares=(((2*(x+y)+(r+s)*F(1,2))**2)*(1-2*D)
             +(2*(x-y)-(r-s)*F(1,2))**2)*F(1,2)
    assert not (squares-cross-slack).z
    n=J+K
    assert not (2*n-4*M*N-2*((J-M*M)+(K-N*N)+(M-N)**2)).z
    print("PASS general linearization, residual and square identities by polynomial coefficients")


if __name__=="__main__":
    algebra()
    for vals in [[0],list(range(1,33)),list(range(2,65,2))]:
        exact(4096,vals)
