"""Exact checks for the all-marginals audit. No sampling or parameter searches."""
import sys
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("run without -O")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tree"))
import arith
import marginals
import tree

N = 1 << 20
S = 1 << 512
G = 1 << 40
h = F(1, G)
K = 6144
Q = 64
fac = factorial(Q)
D = 1 << 360


def small(b):
    return F(1, 1 << b)


def exp_bounds(x):
    """Dyadically rounded Taylor enclosure for |x| <= 128."""
    if x < 0:
        l, u = exp_bounds(-x)
        return 1/u, 1/l
    assert x <= 128
    z = F(x, 128)
    p = sum(z**i / factorial(i) for i in range(82))
    lo, hi = int(p * D), int((p + 2*z**82/factorial(82))*D) + 1
    for _ in range(7):
        lo, hi = lo*lo//D, hi*hi//D + 1
    return F(lo, D), F(hi, D)


def inverse_atan(n):
    z = F(1, n)
    p = sum((-1)**i * z**(2*i+1)/(2*i+1) for i in range(52))
    return p, p + z**105/105


def pi_bounds():
    a, b = inverse_atan(5)
    c, d = inverse_atan(239)
    return 16*a-4*d, 16*b-4*c


def constants():
    assert (tree.CAP, arith.S, arith.G, arith.HALF, arith.Q, tree.SPAN) == (N,S,G,128,Q,48)
    pi0, pi1 = pi_bounds()
    e0, e1 = exp_bounds(1)
    assert F(314,100)<pi0<pi1<F(22,7) and F(271,100)<e0<e1<F(272,100)
    assert F(24,100)**2*2*pi1*e1 < 1 < F(243,1000)**2*2*pi0*e0
    assert F(1,125)+(2+N//2)*h*sum(F(1,5**k) for k in range(4)) < F(1,100)
    assert 5**9>N and 13 < 24-F(51,100)-9-1
    assert exp_bounds(F(628,3200))[0] > F(8,7)
    assert 2*exp_bounds(F(1,2))[1]/(exp_bounds(F(628,100)*16)[0]-1)<small(142)
    tail = 2*N*exp_bounds(-F(169,2))[1]*2
    assert 2*tail+N*small(141)<small(98)
    assert F(3,8)**400 < small(498)
    assert 1024*(small(91)/factorial(91)+F(4,S)) + F(1023,S) < small(498)
    assert F(2040,S) + F(2,341*3**341)*F(9,8) < small(500)
    assert (K+1)*2**(513+583) < 10**360 and 48*2**25+1<2**31
    assert exp_bounds(48)[1] < 2**70 and exp_bounds(96)[1]<2**139
    assert exp_bounds(8)[1]<2**12 and exp_bounds(29)[1]<2**42
    coslow = sum((-1)**k*F(3,2)**(2*k)/factorial(2*k) for k in range(6))
    assert coslow>F(1,16) and exp_bounds(3)[1]<32
    base = F(fac,64**64)
    assert 5*base/4**65<small(211)
    assert 16**2*3*base/4**65<small(208)
    assert (1-small(205))*exp_bounds(-97)[0]*small(64)>small(205)
    assert (K+1)*small(512-70-205) < small(223)
    assert 512**2*3*base/6**65 < small(236)
    floor = 2*(K+1)*small(512-64)*exp_bounds(97)[1]
    assert floor < small(293)
    one = small(236) + 3*2**64*small(378) + floor
    assert 4*one+2*small(460) < small(233)
    agg = N*(small(211)+2**64*small(387)) + 2**64*small(233) + small(512)
    assert agg<small(168)
    assert 2*(2*agg+2*2**(23+139)*small(319)) < small(153)
    assert 2*small(168) + small(498-320) < small(166)
    fine = small(166-76) + 2**42*base/2**65
    assert fine<small(89)
    assert 2*small(89)+4*(small(98)+N*small(153))+small(268) < small(87)
    print("PASS original and tightened interpolation, signed floors, local/global error budgets")

    # H^2 + 5H/4 - 1/4 <= 0. No computation of an optimizing offset.
    assert F(176,1000)**2+F(5,4)*F(176,1000)>F(1,4)
    assert F(1,6)>F(9,64)>F(1,8)
    assert exp_bounds(-F(9,2))[1] < F(1,10)
    Bmin = 1 + F(N-2,6)
    assert Bmin>174760 and (1+F(N-1,4))<513**2
    assert F(27,2)/F(9,64)==96
    assert 96*(F(1,32**2)+h*h)<F(1,10)
    assert 8*F(1,32**2)+48*h*h<F(1,50)
    # Interior integral under an enlarged Gaussian and tangent tails.
    v = F(24,25)
    interior = F(24,Bmin)/v**3 + 48*h*h/v**2
    exterior = F(64,1)*exp_bounds(-F(48,100)*Bmin/1024)[1]
    assert interior+exterior < F(17,100000)
    assert 32/Bmin+48*h*h < F(19,100000)
    assert 1-F(1,4*Bmin)>1-small(19)
    ratio = (1-513*h)*(1-F(19,100000))/(1+F(17,100000))*(1-small(19))
    assert ratio > F(9996,10000)
    residual = small(87)+small(140)+F(6,8)*h**3*513**3
    Wmin = h*h*F(24,100)*(1+F(N-1,6))/12
    Wmax = h*h*F(243,1000)*(1+(N-1)*F(176,1000))/12
    assert 2*residual < Wmin/100000
    assert F(9995,10000)*Wmin > small(69)
    assert F(100001,100000)*Wmax < small(68)
    # Fully specified zero-offset star. r=1/512 corresponds to code 2^31.
    r = F(1,512)
    Bmax = 1+F(N-2)*F(176,1000)
    assert r/h==2**31 and Bmin*r**2>F(4,5)**2
    assert Bmax*(r*r/2+8*r**4)<F(1,2)
    assert (1-32*r**2)*F(4,5)/(1+F(17,100000))>F(79,100)
    assert F(79,100)*F(24,100)*Bmin*h*h/24-residual>small(70)
    assert ratio*(1-8/Bmin)>F(9995,10000)
    print("PASS star and global bounds   2^-69 < worst TV < 2^-68, 2^-70 < worst CDF < 2^-69")


def lagrange_weights(u):
    # Direct product, omitting the target factor, for m=256 on one panel.
    return [(-1)**(Q-i)*comb(Q,i)*prod(u-2*j for j in range(Q+1) if j!=i)
            for i in range(Q+1)]


def signed_compression():
    for m in (16,32,64,128):
        w = [s*s+1 for s in range(48*m+1)]
        assert marginals._collapse(w,m)==[w[j*m//128] if j*m%128==0 else 0
                                         for j in range(K+1)]
    m = 256
    end = 48*m
    # Positive weights throughout. The nonknot spike makes the compressed
    # weights badly conditioned. Include shared and final panel endpoints.
    extra = {1:S, 128:S//11, 130:S//37, end-1:S//17, end:S//5}
    w = [1+extra.get(j,0) for j in range(end+1)]
    b = marginals._collapse(w,m)
    den = fac*2**Q
    unit_panel = [sum(v) for v in zip(*(lagrange_weights(u) for u in range(128)))]
    direct = [0]*(K+1)
    for band in range(96):
        for i,v in enumerate(unit_panel):
            direct[Q*band+i] += v
    direct[-1] += den
    for j,value in extra.items():
        band = min(95,j//128)
        for i,v in enumerate(lagrange_weights(j-128*band)):
            direct[Q*band+i] += value*v
    assert b==direct and sum(b)==den*sum(w)
    variation = sum(map(abs,b))
    assert 2**48*sum(b)<variation<=2**64*sum(b)
    assert sum(max(v,0) for v in b)!=sum(b)   # clipping fails even on 1

    # Synthetic incoming M(x)=exp(-x), saturated negative center, both signs -.
    # R=exp(-x-y) to negligible error, so the exact log law is -log E exp(x)-y.
    incoming = [(K//2-j)*(S//128) for j in range(K+1)]
    msg = marginals._backward(b,incoming,-N*S,-1,-1)
    affine = [v-incoming[j] for j,v in enumerate(msg)]
    assert max(affine)-min(affine)<2**(512-232)
    # Enclose the expectation by a geometric series plus the spike terms.
    l,u = exp_bounds(-24)
    ts,te = exp_bounds(F(1,m))
    eu,ev = exp_bounds(F(end+1,m))
    lo,hi = l*(eu-1)/(te-1),u*(ev-1)/(ts-1)
    for j,value in extra.items():
        x,y = exp_bounds(F(j,m)-24)
        lo,hi = lo+value*x,hi+value*y
    a0 = exp_bounds(F(min(affine),S))[0]
    a1 = exp_bounds(F(max(affine),S))[1]
    assert 1-small(231)<a0*lo/sum(w)<=a1*hi/sum(w)<1+small(231)
    # Compare selected packed outputs to independent direct signed products.
    least = min(incoming)
    weights = [x*arith.exp_neg(y-least)//variation for x,y in zip(b,incoming)]
    vals = arith.edge_values(-N*S,128,48)
    for j in (0,1,87,3091,K-1,K):
        dot = sum(v*vals[2*K-i-j] for i,v in enumerate(weights))
        assert dot>0 and msg[j]==arith.logint(dot)-arith.logint(sum(weights)*S)
    print("PASS all 6145 signed reverse knots vs analytic enclosure, |b|_1/sum(b) > 2^48")

    # Actual large-mesh strided path, including a non-unit stride and reversal.
    wide = tree._message(w,m,0,-1,1)
    vals = arith.edge_values(0,m,48)
    for j in (0,1,3025,K-1,K):
        dot = sum(v*vals[end-i+2*j] for i,v in enumerate(w))
        assert wide[j] == arith.logint(dot)-arith.logint(sum(w)*S)
    print("PASS upward direct products on m=256, coarse projection on all smaller meshes")


def polynomial_prefixes():
    for J in (4,8,2**19):
        length = G//J
        a = 2*length//Q
        values = [(a*j+1)**65-(a*j-1)**65 for j in range(Q+1)]
        law = tree._Law(24,J,values)
        for r in (-1,0,1,2,17,length//3,length-1,length,length+1):
            t = min(length,max(0,r))
            assert law.cut(r)==fac*a**64*(2*t)**65
    print("PASS exact degree-64 telescoping prefixes including both lattice extremes")


def integrated_weights(cut):
    """Antiderivative weights in local knot units, with no power-sum routines."""
    # Newton forward differences. Basis is binom(x,j).
    coeffs = [1]
    out = [F(0)]*(Q+1)
    for j in range(Q+1):
        mass = sum(F(c,k+1)*cut**(k+1) for k,c in enumerate(coeffs))/factorial(j)
        for k in range(j+1):
            out[k] += (-1)**(j-k)*comb(j,k)*mass
        coeffs = [a-j*b for a,b in zip([0]+coeffs,coeffs+[0])]
    return out


def continuous_cdf(law, x):
    """Alternative exact readout on a stored law, without its midpoint weights."""
    whole = integrated_weights(F(Q))
    t = (x-law.center+24)*law.m
    total=part=F(0)
    for panel in range(len(law.prefix)-1):
        vs = law.values[panel*Q:panel*Q+Q+1]
        mass = sum(v*c for v,c in zip(vs,whole))
        total += mass
        if t>=panel+1:
            part += mass
        elif t>panel:
            part += sum(v*c for v,c in zip(vs,integrated_weights((t-panel)*Q)))
    return part/total


def normal_cdf_bounds(x):
    assert 0 < x <= 1
    p0,p1 = pi_bounds()
    a = isqrt(D*D*p1.denominator//(2*p1.numerator))
    b = 1+isqrt(D*D*p0.denominator//(2*p0.numerator))
    terms = [(-1)**k*x**(2*k+1)/(2**k*factorial(k)*(2*k+1)) for k in range(48)]
    return F(1,2)+F(a,D)*sum(terms),F(1,2)+F(b,D)*sum(terms[:-1])


def rejects(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def end_to_end():
    # Deliberately orient some edges opposite to the removal order. The
    # response sign is already absorbed in the specified effective logits.
    edges = [(2,0,0,1,-1,-G//2),(1,2,1,-1,1,-N*G),
             (3,2,1,1,1,-3*G//2),(3,4,0,1,-1,-N*G)]
    r = marginals.Marginals(6,edges)
    for i,twice in enumerate([1,-2,2,1,0,0]):
        assert abs(r.cdf(i,twice*G//2)-F(1,2)) < small(69)
        assert r.cdf(i,-10**40)==0 and r.cdf(i,10**40)==1
    for x in (F(1),F(5,16)+h):
        l,u = normal_cdf_bounds(x)
        val = continuous_cdf(r.laws[5],x)
        assert l-small(87)<val<u+small(87) and u-l<small(140)
        regular = r.cdf(5,int(x*G))
        assert l < u < regular and regular-u>small(89)
        if x==1:
            assert F(24,100)*h*h/24-small(86) < regular-u
            assert regular-l<F(243,1000)*h*h/24+small(86)
    for i,j in [(-1,0),(6,0),(True,0),(0,F(1))]:
        rejects(r.cdf,i,j)
    for n,bad in [(0,[]),(N+1,[]),(1,[(0,0,0,1,1,0)]),
                  (6,[edges[0]]*2),(6,[edges[0],edges[1],(0,1,1,1,1,0)]),
                  (2,[(0,1,1,1,1,N*G+1)]),(2,[(0,1,1,0,1,0)])]:
        rejects(marginals.Marginals,n,bad)
    print("PASS mixed directed signs, offsets +/-2^20, exclusions, isolate and invalid inputs")
    print("PASS exact antiderivative vs independently enclosed Gaussian CDF, midpoint bias detected")


def kernel_algebra():
    # Bilinear edge kernels on [0,1], local density 1+c*(2x-1).
    def moment(c,k,r=F(1)):
        return (1-c)*r**(k+1)/(k+1)+2*c*r**(k+2)/(k+2)
    def table(f):
        return [[f(F(x),F(y)) for y in range(2)] for x in range(2)]
    def linear(m,x,y):
        return (1-x)*((1-y)*m[0][0]+y*m[0][1])+x*((1-y)*m[1][0]+y*m[1][1])
    c1,c2 = F(1,3),-F(1,5)
    mu1,mu2 = moment(c1,1),moment(c2,1)
    var1 = moment(c1,2)-mu1**2
    b1,b2 = F(2,7),F(4,9)
    first = table(lambda x,y: 1+b1*x*(y-mu1))
    second = table(lambda y,z: 1+b2*y*(z-mu2))
    gram = [[1-2*mu1+moment(c1,2),mu1-moment(c1,2)],
            [mu1-moment(c1,2),moment(c1,2)]]
    exact = table(lambda x,z: 1+b2*(mu1+b1*x*var1)*(z-mu2))
    for i in range(2):
        for j in range(2):
            assert exact[i][j]==sum(first[i][k]*gram[k][l]*second[l][j]
                                    for k in range(2) for l in range(2))
    unit = small(24)
    raw = [[v//unit*unit for v in row] for row in exact]
    fixed = [[v+1-linear(raw,i,mu2) for v in row] for i,row in enumerate(raw)]
    for i,row in enumerate(fixed):
        assert min(row)>F(1,2) and linear(fixed,i,mu2)==1
        assert max(abs(v-w) for v,w in zip(row,exact[i])) <= 2*unit
    x,r = F(3,11),F(5,9)
    val = linear(exact,x,0)*moment(c2,0,r)+(linear(exact,x,1)-linear(exact,x,0))*moment(c2,1,r)
    assert val==moment(c2,0,r)+b2*(mu1+b1*x*var1)*(moment(c2,1,r)-mu2*moment(c2,0,r))
    print("PASS exact path composition, dyadic rounding, row correction and prefix moments")


if __name__ == "__main__":
    constants()
    signed_compression()
    polynomial_prefixes()
    kernel_algebra()
    end_to_end()
