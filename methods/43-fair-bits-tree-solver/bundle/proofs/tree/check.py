"""Deterministic certificates and branch checks. Run with assertions enabled."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import arith as a
import tree
import marginals
from tape import Tape, LIMIT
from frontier import D,K,H,L,GOAL,LOG2,LOG2PI,cert,finite,it


def known_bounds():
    n=2**20
    h=F(1,2**40)
    eta=F(1,a.S)
    assert a.G*h==1 and h==H and a.P==512 and tree.CAP==n and a.Q==64
    assert a.S==2**a.P and a.H==a.S//a.G and a.RADIUS==24
    assert a.HALF==128 and D==n*64 and LIMIT==L+12
    assert 5**9>n
    assert (F(1,125)+(2+n//2)*h*sum(F(1,5**i) for i in range(4)))<F(1,100)
    assert a.S==1<<512 and a.G==1<<40
    assert F(3,8)**400<2**14*eta
    assert 1024*(F(1,2**91*factorial(91))+4*eta)+1023*eta<2**14*eta
    assert 2040*eta+F(2,341*3**341)/(1-F(1,9))<2**12*eta
    assert 2040*eta*2**40 < 2**52*eta
    assert (F(8,3)**2)<8 and F(163,60)**2<8
    exp=cert.exp_bound
    assert exp(24).upper()**2<2**70
    assert (1<<31)*(2**14+1)*eta<F(1,2**466)
    # Grid geometry, strip, exponential tilt and truncation.
    pi=cert.pi_bound()
    assert 2*pi.lower()>F(628,100)
    assert exp(F(628,3200)).lower()>F(8,7)
    assert 2*exp(F(1,2)).upper()/(exp(F(628,100)).lower()**16-1)<F(1,2**142)
    assert 2*F(1,exp(F(169,8)).lower()**4)*exp(F(2*n,2**141)).upper()<F(1,2**120)
    assert (n*F(1,2**141)+2*n*F(1,2**120)) < F(1,2**98)
    assert exp(1).upper()<3 and exp(2).upper()<8
    assert exp(F(48,2)).upper()**4<2**139
    assert exp(8).upper()<2**12
    assert exp(29).upper()<2**42
    assert 3*8+4*4*F(1,4)<29
    assert F(15,8)>F(3,2) and 2*F(1,4)**2<3*F(1,4)
    for point in (a.LOG2,tree.LOG2):
        assert abs(F(point,a.S)-LOG2.lower())<F(1,2**184)
    half=F(tree._half_log_2pi(),a.S)
    assert max(abs(half-b/2) for b in (LOG2PI.lower(),LOG2PI.upper()))<F(1,2**184)
    # Cardinal bounds and one-stage, total log error charges.
    f=F(factorial(64),64**64)
    assert 5*f/4**65<F(1,2**211)
    assert n*(F(1,2**211)+2**64*F(1,2**387))+eta<F(1,2**180)
    assert 2**42*f/2**65<F(1,2**110)
    assert F(1,2**110)+2**76*F(1,2**176)<F(1,2**88)
    assert F(1,2**179)+F(1,2**178)+F(1,2**389)<F(1,2**176)
    assert 4*F(2**(23+139),2**319)+F(1,2**178)<F(1,2**150)
    assert n*(F(1,2**150)+F(1,2**182))<F(1,2**128)
    assert SPAN*65536+1<1<<23 and SPAN*2**25+1<1<<31
    assert (SPAN*128+1)*2**(513+583)<10**360
    # Extra coverage for the reverse pass.
    assert 16**2*3*f/4**65<F(1,2**208)
    assert (1-F(1,2**205))/(exp(24).upper()**4*3*2**64)>F(1,2**205)
    assert 6145*eta*2**(70+205)<F(1,2**223)
    assert F(1,2**180)+F(1,2**201)*2**64+F(1,2**211)<F(1,2**136)
    assert F(1,2**134)*2**76+F(1,2**110)<F(1,2**57)
    assert F(1,2**57)+F(1,2**97)+F(1,2**113)+F(1,2**200)<F(1,2**56)
    print("PASS 4 mode sweeps, degree range, message and quadrature precision, evidence")
    print("PASS positive reporting interpolants, signed reverse messages and exact sums")
    # Overflow/precision constraints at the endpoints of every dyadic degree bin.
    degs={0,n-1}
    for i in range(21):
        for d in (4*2**i-16,32*(2**i-16)):
            degs.update(t for t in (d-1,d,d+1) if 0<=t<n)
    for d in sorted(degs):
        m=a.next_power(16+(d+31)//32)
        j=a.next_power((d+19)//4)
        assert 16+F(d,32)<=m<=2**16 and 4<=j<=2**19
        assert F(2*d+25,j)<=8 and F(4*d,j*j)<=4 and (a.G//j)%64==0
        assert (a.G%(j*a.Q))==0
    charge=F(3,2)*D*H*H/4
    cell=charge/(1-charge)+D*F(1,2**120)
    assert cell<F(1,2**54)
    local=cell+D*(F(1,2**86)+F(1,2**82))
    assert local<F(1,2**50)
    assert (3*LOG2-LOG2PI/2).lower()>1 and (128*LOG2).lower()>88
    assert F(2,1)/exp(22).lower()**2<F(1,10**17)
    _,_,high=finite()
    assert high.upper()+2*local<GOAL
    print("PASS constructed bound with",LIMIT,"fair bits including zero padding")


SPAN=2*a.RADIUS


def formal_fixtures():
    # Verify the full finite interpolation basis, recurrence and prefix routine.
    for i,p in enumerate(a.BASIS):
        for j in range(65):
            assert sum(v*j**k for k,v in enumerate(p))==int(i==j)*a.QFAC
    for v in (0,1,2,7,31,76,151):
        assert a.sums(v)==[sum((2*j+1)**k for j in range(v)) for k in range(65)]
    values=[(i-23)**4+3*i+1 for i in range(65)]
    N=64
    plain=a.polynomial(values)
    fast=a.cumulative(values,N)
    top=0
    for k in range(N+1):
        assert a.at(fast,k)==a.prefix(plain,N,k)==top
        x=2*k+1
        top+=a.QFAC*((x-46)**4*2**60+3*x*2**63+2**64)
    assert a.at(fast,N)==sum(u*v for u,v in zip(values,a.masses(N)))
    for n in (2**21,2**37,2**38):
        assert a.at(a.cumulative(values,n),n)==a.prefix(plain,n,n)
    # Non-knot high-degree reverse compression, also when the fold is negative.
    m=256
    K=SPAN*m
    w=[0]*(K+1)
    w[1]=7
    w[5]=12
    w[K]=4
    b=marginals._collapse(w,m)
    assert min(b)<0 and sum(b)==23*a.QFAC*2**64
    for k in (0,1,3,11,64):
        assert sum(t*j**k for j,t in enumerate(b))*(2**k)==a.QFAC*2**64*(7+12*5**k+4*K**k)
    # Signed-uniform expansion sent in both directions. Each weights list is
    # intentionally asymmetric so reversing either coordinate cannot pass.
    nodes=SPAN*128+1
    w=[(j+4)**2 for j in range(0,nodes,32)]
    table=a.edge_values(2*a.S,128,SPAN)
    conv=tree._convolve(w,table,32)
    for j in (0,1,1300,3072,6143,6144):
        assert conv[j]==sum(v*table[32*i+j] for i,v in enumerate(w))
    # A true power evaluated on dyadic nodes must survive refinement exactly.
    knots=[3*j**9*2**18+7 for j in range(129)]
    assert a.refine(knots,512)==[3*j**9+7 for j in range(513)]
    for x in (-2**21,-500,-48,0,48,500,2**21):
        tab=a.edge_values(x*a.S,16,48)
        assert tab[48*16]==a.S and min(tab)>0
        assert all(u<=v+1 for u,v in zip(tab,tab[1:]))
        for y in (-48,-5,19,48):
            assert abs(a.logint(tab[(48+y)*16])-a.P*a.LOG2-a.logp((x+y)*a.S)+a.logp(x*a.S))<2**135
    print("PASS 4225 cardinal identities, direct/polynomial sums, clipping and convolution")


def finite_tapes():
    # Cylinder property under cap, including short reads in a refilled register.
    # Deliberately use 4-bit precision for exhaustive testing.
    import tape
    old=tape.WIDTH,tape.MOD
    try:
        tape.WIDTH=4
        tape.MOD=16
        from itertools import product
        def run(L,k):
            used=0
            def bits(n):
                nonlocal used
                used+=n
                return (k>>(L-used))%2**n
            t=Tape(bits,L)
            y=t.choice([2,0,5])
            z=t.choice([7-y,3,9])
            x=t.choice([z+2,1,3+y,7])
            assert t.used==used<=L
            return y,z,x
        from collections import Counter
        full=[run(12,i) for i in range(4096)]
        assert full==sorted(full)
        law=Counter(full)
        assert len(law)==24
        for L in range(13):
            values=[run(L,i) for i in range(1<<L)]
            assert values==full[::2**(12-L)]
            counts=Counter(values)
            assert all(abs(n*(2**L)-counts[k]*4096)<4096 for k,n in law.items())
        print("PASS 8191 finite tapes and every dyadic boundary for the reduced decoder")
    finally:
        tape.WIDTH,tape.MOD=old


def example():
    # Single edge: prior reflection turns its likelihood into its complement.
    # Reversing the orientation also exchanges the posterior marginal tails.
    edges=[(0,1,1,1,-1,0)]
    plan=tree.Forest(2,edges)
    assert abs(plan.log_evidence_scaled+a.LOG2)<a.S//(1<<180)
    seen=[]
    def bit(n):
        seen.append(n)
        return 2**n-1
    row=plan.draw(bit,outputs=1)
    assert sum(seen)<=214 and row==plan.draw(lambda k:2**k-1,outputs=1)
    assert all(-24*a.G<=i<24*a.G for i in row[0])
    both=marginals.Marginals(2,edges)
    for z in (-a.G,0,a.G//2):
        assert abs(both.cdf(0,z)+both.cdf(1,-z)-1)<F(1,2**120)
    assert F(349021129725,10**12)<both.cdf(0,0)<F(349021129726,10**12)
    from continuous import Continuous,TV
    x,y=map(Continuous,both.laws)
    assert abs(x.mean+y.mean)<F(1,1<<120) and x.mean>F(1,4)
    assert abs(x.variance-y.variance)<F(1,1<<120) and 0<x.variance<1
    assert abs(x.cdf(F(-1,7))+y.cdf(F(1,7))-1)<F(1,1<<120)
    l,r=x.quantile_bounds(F(1,2))
    assert 0<l<r<1 and x.cdf(l)<=F(1,2)-TV and x.cdf(r)>=F(1,2)+TV
    assert x.quantile_bounds(TV,2)[0] is None
    assert x.quantile_bounds(1-TV,2)[1] is None
    print("PASS exact polynomial integrals, reflected moments and enclosed median")
    root=plan.roots[1]
    assert both.cdf(1,0)==F(root.cut(0),root.total)
    for bad in ([edges[0]]*2,[(0,1,1,1,-1,0),(1,2,1,1,-1,0),(2,0,1,1,-1,0)]):
        try:
            tree.Forest(3,bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid graph admitted")
    print("PASS one-edge evidence, both directions, CDF reflection, finite tape and graph checks")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    known_bounds()
    formal_fixtures()
    finite_tapes()
    example()
