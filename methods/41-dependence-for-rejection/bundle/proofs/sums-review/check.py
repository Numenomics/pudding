"""Independent, deterministic bounds.  Run with python3 -B check.py."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")
S = 10**65

def ceil(a,b):
    return -((-a)//b)

class Box:
    def __init__(self,l,h):
        assert type(l) is int and type(h) is int and l<=h
        self.l,self.h=l,h
    def __add__(self,v):
        v=B(v)
        return Box(self.l+v.l,self.h+v.h)
    __radd__=__add__
    def __neg__(self):
        return Box(-self.h,-self.l)
    def __sub__(self,v):
        return self+(-v)
    def __rsub__(self,v):
        return v+(-self)
    def __mul__(self,v):
        v=B(v)
        t=(self.l*v.l,self.l*v.h,self.h*v.l,self.h*v.h)
        return Box(min(t)//S,ceil(max(t),S))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=B(v)
        assert v.l>0
        return Box(self.l*S//(v.h if self.l>=0 else v.l),
                   ceil(self.h*S, v.l if self.h>=0 else v.h))
    def __rtruediv__(self,v):
        return B(v)/self
    def __pow__(self,k):
        assert type(k) is int and k>=0
        if not k: return B(1)
        if k==1: return self
        t=self**(k//2)
        return (t*t)*self if k%2 else t*t
    def root(self,n=2):
        assert self.l>=0
        if n==2: return Box(isqrt(self.l*S),isqrt(self.h*S)+1)
        def lower(a):
            a*=S**(n-1)
            lo,hi=0,1<<ceil(a.bit_length(),n)
            while hi-lo>1:
                b=(lo+hi)//2
                if b**n<=a: lo=b
                else: hi=b
            return lo
        return Box(lower(self.l),lower(self.h)+1)
    def __lt__(self,v): return self.h<B(v).l
    def __gt__(self,v): return self.l>B(v).h
    def show(self,tag,places=10):
        d=10**places
        def display(a):
            return ('-' if a<0 else '')+f"{abs(a)//d}.{abs(a)%d:0{places}d}"
        print(f"  {tag}  [{display(self.l*d//S)}, {display(ceil(self.h*d,S))}]")

def B(x):
    if isinstance(x,Box): return x
    assert isinstance(x,(int,str,F))
    v=F(x)*S
    return Box(v.numerator//v.denominator,ceil(v.numerator,v.denominator))

def exp(x):
    x=B(x)
    if x.h<0: return 1/exp(-x)
    assert x.l>=0 and x.h<64*S
    v=x/64
    t=B(1)
    for k in range(50,0,-1):
        t=1+t*v/k
    return (t+Box(0,ceil(2*S,factorial(51))))**64

def pi():
    # atan(1/2)+atan(1/3)=pi/4.
    def atan(k):
        a=B(sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(108)))
        return a+Box(0,ceil(S,217*k**217))
    return 4*(atan(2)+atan(3))

g=4096
n=2*g
rho2=B(g+4)/(2*g+4)
rho=rho2.root()
D=1-rho
r=(B(g)/(g+4))**2
a0=r/(12*g)
mult=a0/g
rt=B(g+4).root()
phi0=1/(2*pi()).root()

def normal(j):
    return 0 if j%2 else factorial(j)//(2**(j//2)*factorial(j//2))

def convolve(x,y):
    # Raw moments of the sum of independent variables.
    return [sum(comb(k,j)*x[j]*y[k-j] for j in range(k+1))
            for k in range(min(len(x),len(y)))]

def copies(x,k):
    t=[B(1)]+[B(0)]*(len(x)-1)
    while k:
        if k%2: t=convolve(t,x)
        k//=2
        if k: x=convolve(x,x)
    return t

def scale(x,a):
    return [v*a**i for i,v in enumerate(x)]

def shifted(x,a):
    return convolve(x,[a**i for i in range(len(x))])

def hcoeff(L):
    z=(2*(1+D)*L)**2/(g+4) if L>B(8) else B(9*L*L)/g
    c=(1+B(1)/g)**4*(1+2*z/(5*(1-z)))/(3*g)
    e=exp(c*L**4)
    d=(e-1-c*L**4)/L**8
    assert d>0 and z<1
    return c,d,e

def poly_add(*polys):
    t={}
    for p in polys:
        for i,v in p.items(): t[i]=t.get(i,0)+v
    return t

def product(*polys):
    t={0:B(1)}
    for poly in polys:
        out={}
        for i,v in t.items():
            for j,u in poly.items():
                out[i+j]=out.get(i+j,0)+u*v
        t=out
    return t

def power(p,k):
    return product(*([p]*k))

def times(p,k):
    return {i:k*v for i,v in p.items()}

def integral(p,m,j=0):
    return sum(v*m[i+j] for i,v in p.items())

def risk():
    # Moment Markov bounds under two different, explicitly specified signal laws.
    print("Probability certificates for the margin event")
    for d in (B(0),B(1)/128):
        # Sum of 2048 fair signs and 2048 signs with mean d.
        signs=[B(1) if j%2==0 else d for j in range(33)]
        t=scale(convolve(copies(signs,g//2),copies([B(int(j%2==0)) for j in range(33)],g//2)),1/rt)
        meanloss=2*exp(-B('.06')**2*(g+4)/2)
        maxloss=2*n*exp(-(B('5.75')-t[1])**2*(g+4)/(2*g))
        risk=meanloss+maxloss
        d.show("signed mean in like-sign cells")
        meanloss.show("mean risk")
        maxloss.show("maximum risk")
        for j,k,bound in ((2,14,'.09'),(3,10,'.26'),(4,6,'4.25'),(6,4,'29'),(8,4,'360')):
            u=[t[j*l] for l in range(k+1)]
            pair=convolve(u,scale(u,(-1)**j))
            centered=shifted(pair,-pair[1])
            avg=scale(copies(centered,g//2),B(1)/g)
            if j==2:
                gap=minbox(pair[1]/2-B('.91'),B('1.16')-pair[1]/2)
            else: gap=B(bound)-pair[1]/2
            assert gap>0 and avg[k]>0
            loss=2*avg[k]/gap**k
            loss.show(f"order {j} risk (two families)")
            risk+=loss
        (1-risk).show("event probability floor")

        assert 1-risk>(B(".99296937") if d<".001" else B(".97926122"))

def maxbox(*args):
    return Box(max(B(v).l for v in args),max(B(v).h for v in args))

def minbox(*args):
    return -maxbox(*[-v for v in args])

def evenize(poly):
    ans={}
    for i,c in poly.items():
        if i%2: ans=poly_add(ans,{i-1:c/2,i+1:c/2})
        else: ans=poly_add(ans,{i:c})
    return ans

def general():
    print("\nAsymmetric finite event")
    L=B('10.5')
    c,b8,ew=hcoeff(L)
    m=B('.06')
    hi=B('5.75')
    t2lo,t2hi,t3,t4,t6,t8=map(B,['.91','1.16','.26','4.25','29','360'])
    # Bounds for means of families w and the same quantities for the partner
    # shifted so the free coordinate in A_i is x.
    a=rho2*m
    p=1+t2hi
    pl=1+t2lo-(1-rho2**2)*m*m
    def third(k):
        # avg (t-(1-k)*mean+Z)^3
        h=1-k
        return t3+3*m*maxbox(k-h*t2lo,h*t2hi-k)+h*h*(3-h)*m**3
    f=third(rho2)
    k=rho2-D*rho
    lin=third(k)+D*(2*f+6*a*p)
    C=B(4)
    assert lin<1 and 4*lin**2<C
    # x^4+4*k*m*x^3+6*q_x*x^2+4*ell*x+C.
    # +/- cubic <= .05*x^4+80*(k*m)^2*x^2; linear <= x^2+4*ell^2.
    assert 6*p+80*(k*m)**2+1<15
    lam=B(10)/(g+4)
    eps=12*(2*lam-lam**2/2)/45
    # The common-shift eigenvalue is larger than the within-side one.
    assert B(2*g)/(2*g+4) > B(g)/(g+4)
    tau=lam**2*(2*g)/(45*(2*g+4))
    assert tau/a0<B('.01') and 6*p+80*(k*m)**2+1+B('.01')<15
    A=times({0:8,2:15,4:B('1.05')},a0)
    Gextra=poly_add(A,times(power(A,2),B(1)/2))
    sharp=times({0:C,1:4*lin,2:6*p+B('.01'),3:4*k*m,4:B(1)},a0)
    Gsharp=poly_add(sharp,times(power(sharp,2),B(1)/2))
    Hextra={4:c,8:b8}
    Alift=times(power(A,3),B(1)/6)
    # Positive coefficient moments in |t|, |t|+.03 and |t|+.03+Z
    assert (1-rho2)*m<B('.03') and D*m<B('.02')
    u=[B(1),None,t2hi,None,t4,None,t6,None,t8]+[t8*hi**(i-8) for i in range(9,43)]
    for j in range(1,8,2): u[j]=(u[j-1]*u[j+1]).root()
    y=shifted(u,B('.03'))
    raw=convolve(y,[B(normal(i)) for i in range(len(y))])
    exG=integral(Gextra,raw)
    # Weighted H tail control.
    groups=[]
    for threshold,weight in ((B(4),B(1)),(hi,t8/4**8)):
        rate=L-threshold-B('.02')
        t=2*ew*phi0*exp(-rate**2/2)/rate
        v=shifted([B(factorial(i))/rate**i for i in range(len(y))],L)
        groups.append((t,weight,v,threshold))
    tail=[sum(t*w*v[j] for t,w,v,x in groups) for j in range(len(y))]
    # E of (q(w)-E_Q q(w))^j under polynomially tilted measures.
    # Expand before integrating out Z. Each centered factor has nonnegative
    # Wick contraction counts, including the terms paired with x^l.
    def centered(q,j,extra):
        # At |h|,|eta| <= y on each coordinate write
        # q(y+z)-E_Z q(y+Z) as an array of z-polynomials indexed by y powers.
        def mul(left,right):
            out={}
            for (p1,k1),v1 in left.items():
                for (p2,k2),v2 in right.items():
                    key=(p1+p2,k1+k2)
                    out[key]=out.get(key,0)+v1*v2
            return out
        def term(pol,center):
            out={}
            for l,w in pol.items():
                for i in range(int(center),l+1):
                    coeff=w*comb(l,i)
                    out[l-i,i]=out.get((l-i,i),0)+coeff
                    if center and i%2==0:
                        out[l-i,0]=out.get((l-i,0),0)-coeff*normal(i)
            return out
        h=term(q,True)
        e=term(extra,False)
        for _ in range(j): e=mul(e,h)
        return sum(v*normal(i)*y[l] for (l,i),v in e.items())
    def profile(q,law):
        extra=Gextra if law=='G' else Hextra
        def delta(j):
            z=centered(q,j,(Gsharp if law=='G' else extra) if j==1 else poly_add(extra,{0:1}))
            if law=='H':
                for t,w,v,x in groups:
                    means=shifted([B(normal(i)) for i in range(4)],x+B('.03'))
                    plus=poly_add({0:integral(q,means)},q)
                    z+=t*w*integral(power(plus,j),shifted(v[:3*j+1],B('.02')))
            return z
        return delta(1),delta(2),delta(4)
    def boundmom(j,law):
        return raw[j]+(integral(Gextra,raw,j) if law=='G' else
                       integral(Hextra,raw,j)+tail[j])
    def Gpoly(pol,j=0):
        return integral(pol,raw,j)+integral(product(pol,Gextra),raw,j)
    def Hpoly(pol,j=0):
        return integral(pol,raw,j)+integral(product(pol,Hextra),raw,j)+integral(pol,tail,j)
    # H/G uses cancellation of the two marginal fourth moment terms.
    # E_Q x^4 <= E_Q w^4+eps. x=w+D*rho*m, control via signed moments.
    hshift=D*rho*m
    w4=t4+4*B('.03')*t3+6*B('.03')**2*t2hi+B('.03')**4+6*t2hi+3
    eps4=4*hshift*f+6*hshift**2*p+4*hshift**3*a+hshift**4
    # p_A p_B >= p0^2+p0*((t2A+t2B)-2*t2lo), p0=pl.
    assert c*g>r/12 and 6*(c*g-r/12)>r*pl/2
    pp=pl*pl+2*pl*(t2hi-t2lo)
    x4log=2*(c*g-r/12)*w4+2*c*g*eps4-r*pp/2+r*8*a*f/12
    logHG=x4log+n*(b8*raw[8]+tail[0]+integral(Alift,raw))
    low4=3+6*(pl-1)+(pl-1)**2
    Pmin=r*(2*low4+6*pl**2-8*a*f)/12
    Pmax=r*(2*w4+6*p**2+8*a*f)/12
    logHG+=eps*Pmax
    HG=exp(logHG)
    print(" Main and tail charges")
    for tag,v in (("x linear coefficient / 4",lin),("log H/G upper",logHG),("H/G upper",HG),
                  ("base G retries upper",n*exG),("H tail union upper",n*tail[0])):
        v.show(tag)
    # Jensen relative to G. T is the population expectation of the cubic.
    d1,v1,_=profile({1:B(1)},'G')
    d2,v2,_=profile({2:B(1)},'G')
    d3,v3,_=profile({3:B(1)},'G')
    cv=(v1*v3).root()+3*(v1*v2).root()*(a+d1)+3*v1*(p+d2)
    dT=2*d3+6*(p*d1+d2*(a+d1))
    lossU=r*(8*d3*d1+6*d2*d2+4*D*(2*d1*dT+2*cv/g))/12
    # E_G (w_i+w_j)^6 and centered sum of w. Independent summands centered
    # at their true G means. Use the Q-centered absolute sixth moment.
    # w^6 polynomial tilted by extra(x), both conditional means at most y.
    w6=boundmom(6,'G')
    w4G=w4+integral(Gextra,raw,4)
    w5=(w4G*w6).root()
    pair6=2*w6+12*w5*(a+d1)+30*w4G*(p+d2)+20*(f+d3)**2
    z6=centered({1:B(1)},6,poly_add(Gextra,{0:1}))
    m6=64*z6
    s6=2*d1+((n*m6+25*n*n*m6+15*(n*v1)**3).root(6))/g
    gap6=r*(pair6.root(6)+D*s6)**6/(45*(g+4))
    # Cov(A_i, G_i)>=0. Upper bound E_G x^2 by p+the tilt.
    X2=p+integral(Gextra,raw,2)
    Ufloor=Pmin-lossU-tau*n*X2/(1-eps)
    gain=eps*Ufloor-tau*n*X2
    gain.show("quadratic improvement lower")
    ZoverG=exp(-(1-eps)*lossU-gap6+gain)
    for tag,v in (("d1",d1),("d2",d2),("d3",d3),("quartic loss",lossU),
                 ("sextic loss",gap6),("Z/G lower",ZoverG)):
        v.show(tag)
    # Univariate fourth-power normalization by the norm triangle before averaging.
    singleG=n*Gpoly(Alift)
    def single_bound(extra,law):
        # x^j in L2 of the corresponding unnormalized law.
        total=B(0)
        for j,v in Alift.items():
            def norm(k):
                return sum(comb(k,l)*y[k-l]*B(normal(2*l)).root() for l in range(k+1))
            shape=norm(j)+sum(w.root()*norm(j+i//2) for i,w in extra.items())
            if law=='H':
                shape+=sum(w*(t*vv[2*j]).root() for t,w,vv,x in groups)
            total+=v*shape
        return n*total
    print(" Correction charges")
    def moment(q,d,law,j):
        dt,vr,k4=profile(q,law)
        if j==2: return (dt*d)**2+d*vr
        return (d*dt+(3*(d*vr)**2+16*d*k4).root(4))**4
    wplus={0:B('.02'),1:B(1)}
    # New three-square bound. Merge the two odd charges only for bounding.
    q1=2+3*D*(t2hi-t2lo)/2
    q2=4*D*a
    qspec=[
        (mult*rho,n,{1:q1,3:B('.5')},
             poly_add(times(wplus,q1),times(power(wplus,3),B('.5')),{0:q1*a+f/2})),
        (3*mult/2,n,{2:B(1),1:q2},poly_add(power(wplus,2),times(wplus,q2),{0:p+q2*a}))]
    exGpr=sum((i+1)*v*raw[i] for i,v in Gextra.items())
    exHpr=sum(i*v*raw[i] for i,v in Hextra.items())
    xhi=hi+B('.02')
    one=shifted([B(normal(i)) for i in range(9)],xhi)
    worst=integral(Gextra,one)
    # Weighted costs from each family of labels, relative to G or H.
    # Mass and three excess sums (trials, primitives and all 14th powers).
    def family(law,j):
        extra=Gextra if law=='G' else Hextra
        base=Gpoly if law=='G' else Hpoly
        ex=exG if law=='G' else B(0)
        emax=worst if law=='G' else B(0)
        pr=exGpr if law=='G' else exHpr
        pmax=9*worst if law=='G' else B(8)
        m14=n*boundmom(14,law)
        max14=maxbox((xhi+B(45).root())**14,(L+B(38)/(L-xhi))**14)
        # Main and univariate labels, then the active sum labels.
        solo=singleG if j==2 else single_bound(extra,law)
        solo.show(law+str(j)+" univariate contribution")
        mass=solo+int(j==2)
        ret=mass*n*ex
        prim=mass*n*pr+(8+6*j)*solo
        dense=mass*m14+solo*max14
        for coeff,d,q,uq in qspec:
            U=moment(q,d,law,j)
            wt=coeff if j==2 else coeff/U.root()
            mass+=wt*U
            gamma=B(1)/50
            u1=(1+gamma)**(j-1)
            u2=(1+1/gamma)**(j-1)
            qp=evenize(power(uq,j))
            charge=d*base(qp)
            def excess(average,top,deg):
                return ((u1**2-1)*d*U+u1**2*n*average*U+
                        u2*(u1*(1+top)+1+deg)*charge)
            ret+=wt*excess(ex,emax,0)
            prim+=wt*excess(pr,pmax,8+3*j)
            dense+=wt*(2**(2*j-2)*U*m14+(2**(2*j-2)+2**(j-1))*d*base(qp,14))
        mass.show(law+str(j)+" total")
        return [mass,ret,prim,dense]

    a2=family('G',2)
    a4=family('G',4)
    h4=family('H',4)
    assert (exp(5)-6)/25<6
    factor=31*2**13*(1+D)**14*g/(4*14175*(g+4)**7)
    def summary(cg,ch):
        ratio,excess,prims,dense=[v+cg*a4[0]*w+ch*HG*h4[0]*z
                                 for v,w,z in zip(a2,a4,h4)]
        rate=ZoverG/ratio
        retries=(n*ratio+excess)/ZoverG
        prim=(n*ratio+prims)/ZoverG
        full=factor*dense/ZoverG
        for tag,v in (("mass/G upper",ratio),("acceptance floor",rate),
                      ("scalar attempts ceiling",retries),("normal/exponential primitives ceiling",prim),
                      ("dense checks ceiling",full)):
            v.show(tag)
        return ratio,rate,retries,prim,full
    print(" Single fourth-power base")
    summary(0,B(1)/2)
    print(" Two fourth-power bases")
    ratio,rate,retries,prim,full=summary(6,B(1)/25)
    # Comparison for arbitrary independent scalar marginals.
    # Median split. A uniform lower bound on mean absolute deviation.
    ad=B('.38')
    # Symmetric bounds in h=|median|. (t2lo - 2*m*h + h^2)^3
    # minus ad^2*(t4+4*t3*h+6*t2hi*h^2+4*m*h^3+h^4).
    coeffs=poly_add(power({0:t2lo,1:-2*m,2:B(1)},3),
                    times({0:t4,1:4*t3,2:6*t2hi,3:4*m,4:B(1)},-ad**2))
    for j in (1,3,5):
        assert coeffs[j]<0
        # subtract |a_j| (u*h^(j-1)+h^(j+1)/u)/2
        u=B('.45') if j==1 else B(1)
        coeffs[j-1]+=coeffs[j]*u/2
        coeffs[j+1]+=coeffs[j]/(2*u)
    assert min(coeffs[j].l for j in (0,2,4,6))>0
    # E of the common-sign sixth power by replacing the noise variance
    # by 4, with means equal to h_i+h_j before the Gaussian addition.
    e=shifted(u_abs(t2hi,t4,t6),B('.03'))
    # For even powers sharpen the expansion using the signed mean and third.
    h3=f+3*a
    b2=2*t2hi+2*a*a
    b4=2*e[4]+8*a*h3+6*t2hi**2
    b6=2*e[6]+12*a*e[5]+30*t2hi*e[4]+20*h3**2
    gainG=eps*Pmin-tau*n*p
    varG=n*centered(sharp,2,{0:B(1)})/2
    gainG.show("log G discount")
    varG.show("half summed A variances upper")
    assert gainG>0 and ratio<'1.00275' and rate>'.99132' and retries<8276 and prim<8307
    assert full<'.00000854'
    for block in (1,16,32,64):
        assert g%(2*block)==0
        # Identical colors have probability 1/b. Conditioned on a match
        # both individual indices are still uniform in their own families.
        pair6=b6+30*b4+180*b2+120+(30*16*e[4]+540*4*t2hi+840)/block
        pair6=minbox(pair6,b6+60*b4+720*b2+960)
        spread=2*hi*block/g if block>1 else B(0)
        cross=ad**2-spread**2/4
        delta=r*((1+2*cross)/block-pair6/(45*(g+4)))+gainG-varG
        (ratio*exp(-delta)).show(f"independent blocks {block} ceiling")
        (exp(delta)/ratio).show(f"relative acceptance floor for {block}")
        assert exp(delta)/ratio>'1.002'
        if block==1: assert ratio*exp(-delta)<'.285135' and exp(delta)/ratio>'3.5071'


def u_abs(t2,t4,t6):
    return [B(1),t2.root(),t2,(t2*t4).root(),t4,(t4*t6).root(),t6]


def divide(u,v):
    # Recover the first independent summand from moments of the sum.
    ans=[]
    for j,w in enumerate(u):
        ans.append((w-sum(comb(j,k)*ans[k]*v[j-k] for k in range(j)))/v[0])
    return ans

def fourth_sixth(records,idx):
    # One randomly selected cell. Take out its own factor from the mean first.
    pooled=[B(1)]+[B(0)]*6
    factor=[B(0)]*7
    for cnt,rec in records:
        x=rec[idx][:7]
        z=scale(x,-D/g)
        pooled=convolve(pooled,copies(convolve(z,scale(z,-1)),cnt))
        v=divide(scale(x,1-D/g),z)
        factor=[xj+2*cnt*zj/g if j%2==0 else xj for j,(xj,zj) in enumerate(zip(factor,v))]
    side=convolve(pooled,factor)
    cell=convolve(side,side)
    return r*(cell[4]/12-cell[6]/(45*(g+4)))

def original(deviations,accept,scalar,prim,dense):
    print("\nOriginal symmetric certificate, largest deviation",max(deviations))
    L=7
    c,d,e=hcoeff(L)
    t=[B(2*i)/rt for i in deviations]
    p=1+sum(x**2 for x in t)/len(t)
    count=g//(2*len(t))
    assert 2*count*len(t)==g
    A=times({4:B(1),2:6*p},a0)
    gp=poly_add({0:B(1)},A,times(power(A,2),B(1)/2))
    hp={0:B(1),4:c,8:d}
    ZG=exp(-r*p*p/2)
    ZH=B(1)
    CG=CH=B(0)
    soloG=soloH=betaU=meanA=tenth=B(0)
    records=[]
    for v in t:
        x=shifted([B(normal(i)) for i in range(33)],v)
        G=[integral(gp,x,k) for k in range(25)]
        H=[integral(hp,x,k) for k in range(25)]
        for sign in (-1,1):
            rate=L-sign*v
            height=e*phi0*exp(-rate**2/2)
            tail=height/rate
            for j in range(len(H)):
                if j: tail=(height*L**j+j*tail)/rate
                H[j]+=sign**j*tail
        m=4*count
        ZG*=G[0]**m
        ZH*=H[0]**m
        CG+=m*(4*integral(A,x)+4*integral(power(A,2),x))/G[0]
        CH+=m*(4*c*x[4]+8*d*x[8])/H[0]
        G=[a/G[0] for a in G]
        H=[a/H[0] for a in H]
        records.append((count,(x,G,H)))
        meanA+=m*integral(A,G)
        tenth+=m*G[10]
        soloG+=m*integral(power(A,3),G)/6
        soloH+=m*integral(power(A,3),H)/6
        betaU+=m*integral(power(A,6),H).root()/6
    lower=exp(fourth_sixth(records,0))
    relative=exp(fourth_sixth(records,1)+r*p*p/2-meanA)
    beta=betaU
    uG=soloG
    uH=soloH
    trialG=primitiveG=trialH=primitiveH=trial1=primitive1=B(0)
    for coeff,num,q,absq,odd in [
        (mult*(1-2*D)/2,1,{1:B(2),3:B('.5')},{1:B(2),3:B('.5')},True),
        (mult/2,1,{1:B(2),3:-B('.5')},{1:B(2),3:B('.5')},True),
        (3*mult,2,{0:-p,2:B(1)},{0:p,2:B(1)},False)]:
        active=n if odd else g
        def sumlaw(idx,j):
            a=B(0)
            z=[B(1)]+[B(0)]*j
            for cnt,rec in records:
                x=rec[idx]
                count=cnt*(2 if odd else 1)
                summand=[integral(power(q,k),x) for k in range(j+1)]
                pair=convolve(summand,scale(summand,-1 if odd else 1))
                z=convolve(z,copies(pair,count))
                a+=2*count*integral(power(absq,j),x)
            avg=z[j]
            gamma=B(1)/64
            l=(1+gamma)**(j-1)
            h=(1+1/gamma)**(j-1)
            retries=(l*l-1)*active*avg+(1+l)*h*a
            return avg,retries,9*retries+(8+3*j)*h*a
        M,rtG,prG=sumlaw(1,2)
        h,rt1,pr1=sumlaw(2,2)
        V,rtH,prH=sumlaw(2,4)
        assert M>0 and V>0 and h>0
        w=coeff*num
        uG+=w*M
        uH+=w*h
        beta+=w*V.root()
        trialG+=w*rtG
        primitiveG+=w*prG
        trial1+=w*rt1
        primitive1+=w*pr1
        trialH+=w*rtH/V.root()
        primitiveH+=w*prH/V.root()
    cost1=ZG*(n+CG)+ZH*((n+CH)*uH+primitive1+20*soloH)
    Z1=ZG+ZH*uH
    Z2=ZG*(1+uG)+ZH*beta**2/2
    ct=n*Z2+ZG*trialG+ZH*beta*trialH/2
    np=ZG*((1+uG)*(n+CG)+primitiveG+20*soloG)+ZH*beta/2*(beta*(n+CH)+primitiveH+32*betaU)
    densemass=Z2-ZG+ZG*31*512*(1+D)**10*g*tenth/(14175*(g+4)**5)
    assert lower/Z2>B(accept) and ct/lower<scalar and np/lower<prim and densemass/lower<B(dense)
    assert 1-ZG/Z2<B('.0025') and relative*ZG>lower and relative*ZG<Z2
    floor={0:'.99871046',32:'.99748728',64:'.98977403'}[max(deviations)]
    assert relative*ZG/Z2>floor
    for tag,v in (("G mass",ZG),("H mass",ZH),("original lower",lower),
                  ("first acceptance lower",lower/Z1),
                  ("first scalar trials upper",(n*Z1+ZH*trial1)/lower),
                  ("first primitives upper",cost1/lower),
                  ("second mass",Z2),("non-main probability",1-ZG/Z2),
                  ("second acceptance lower",lower/Z2),("scalar trials upper",ct/lower),
                  ("primitives upper",np/lower),("dense checks upper",densemass/lower),
                  ("new lower from G",ZG*relative),("improved acceptance floor",ZG*relative/Z2),
                  ("improved trials ceiling",ct/(ZG*relative)),("improved primitives ceiling",np/(ZG*relative)),
                  ("improved dense ceiling",densemass/(ZG*relative))):
        v.show(tag)

def squares():
    """Check all independent coefficient identities. Monomials are sorted strings."""
    class P:
        def __init__(self,x):
            if isinstance(x,str): self.c={x:F(1)}
            elif isinstance(x,P): self.c=x.c
            elif isinstance(x,dict): self.c={key:v for key,v in x.items() if v}
            else: self.c={'':F(x)} if x else {}
        def __add__(self,x):
            h=self.c.copy()
            for k,v in P(x).c.items(): h[k]=h.get(k,0)+v
            return P(h)
        __radd__=__add__
        def __neg__(self): return self*(-1)
        def __sub__(self,x): return self+(-x)
        def __rsub__(self,x): return -self+x
        def __mul__(self,x):
            h={}
            for k,v in self.c.items():
                for j,u in P(x).c.items():
                    key=''.join(sorted(k+j))
                    h[key]=h.get(key,0)+v*u
            return P(h)
        __rmul__=__mul__
        def __pow__(self,n):
            v=P(1)
            for _ in range(n): v*=self
            return v
        def __truediv__(self,v): return self*F(1,v)
    a,b,p,q,e,f,x,y,u,v,z,t,D=map(P,"abpqefxyuvztD")
    M,N,J,K=a+x,b+y,p+u,q+v
    s,d,A=x+y,x-y,a+b
    lam=1-2*D
    W=[1,M,J,e+z,P('h')+P('i')]
    V=[1,N,K,f+t,P('j')+P('k')]
    # Full trinomial, including the fourth empirical moments.
    actual=sum(comb(4,l)*comb(4-l,m)*(-D*s)**(4-l-m)*W[l]*V[m]
               for l in range(5) for m in range(5-l))
    lin=(P('h')+P('j')+4*(a*f+b*e)+6*p*q+
         P('i')+P('k')+4*(x*f+y*e+a*t+b*z)+6*(u*q+v*p)
         -4*D*s*(e+f+3*p*b+3*q*a))
    assert not P({k:c for k,c in (actual-lin).c.items()
                  if sum(char in 'xyuvztik' for char in k)<2}).c
    cross=4*(z*(y-D*s)+t*(x-D*s))
    residual=(cross+6*u*v-6*D*s*A*(u+v)+6*D*s*d*(p-q)
              -6*D*(1-D)*s**2*(J+K)+6*D*s*(M-N)*(u-v)+12*D**2*s**2*M*N
              -4*D**3*s**3*(M+N)+D**4*s**4)
    assert not (actual-lin-residual).c
    def mixed(B,sign):
        return lam*(2*s+sign*(z+t)/2)**2/2+(2*d-sign*B)**2/2
    assert not (mixed((z-t)/2,1)-mixed((z-t)/2,-1)-cross).c
    B=(z-t)/2-3*D*(p-q)*s/2
    upper=mixed(B,1)+3*(u+v-2*D*A*s)**2/2
    slack=(mixed(B,-1)+3*lam*(u-v)**2/2+3*D*(s*(M-N)-(u-v))**2+
           6*D*(1-D)*s**2*(J-M**2+K-N**2)+3*D*lam*s**2*(M+N)**2+
           D**2*s**2*(6*A**2+4*D*A*s+D*(4-D)*s**2))
    assert not (upper-slack-residual).c
    print("PASS quartic expansion, original mixed squares, and complete three-square slack")

if __name__=="__main__":
    squares()
    original([0],'.9981857219',8208,8216,'.000398')
    original(range(1,33),'.9959495548',8226,8242,'.000657')
    original(range(2,65,2),'.9806392112',8358,8451,'.002448')
    risk()
    general()
