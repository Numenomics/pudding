"""Check the exact operator facts and pricing identities without random trials."""
from fractions import Fraction as F
from itertools import product, islice
from math import comb
from tree import FamilyTree, derivative_coefficients, mixed_terms
from bands import verify_bands


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def projections(locations,y):
    n=len(y)
    d=0
    while 4**d<n:
        d+=1
    prev=[F(0)]*n
    for level in range(d+1):
        s=2**level
        groups=[min(s-1,int(t*s)) for t in locations]
        current=[sum(x for x,b in zip(y,groups,strict=True) if b==a)/groups.count(a)
                 for a in groups]
        yield tuple(x-y for x,y in zip(current,prev,strict=True))
        prev=current
    yield tuple(x-y for x,y in zip(y,prev,strict=True))


def tree_checks():
    count=0
    for g in (1,2,3,4,5,16,17,29,65):
        grids=[tuple(F(j,max(g-1,1)) for j in range(g)),
               tuple(F((j*j+1)%5,4) for j in range(g)), (F(1,2),)*g]
        for x in grids:
            tree=FamilyTree(x)
            assert all(F(1,4*g)<=e<=1 for e in tree.eigen)
            assert tree.trace()<=5 and sum(tree.multiplicities())==g
            basis=[tuple(F(i==j) for j in range(g)) for i in range(g)]
            samples=basis+[tuple(F((-1)**i*(i+3),5) for i in range(g))]
            trace=F(0)
            for i,y in enumerate(samples):
                parts=tuple(projections(x,y))
                assert all(dot(p,q)==0 for j,p in enumerate(parts) for q in parts[:j])
                expect=tuple(sum(a*b for a,b in zip(column,tree.eigen,strict=True))
                             for column in zip(*parts,strict=True))
                assert tree.apply(y)==expect
                if i<g:
                    trace+=expect[i]
                assert tree.apply(tree.apply(y,lambda e:1+5*e),lambda e:1/(1+5*e))==y
                assert dot(y,expect)>=dot(y,y)*F(1,4*g)
                count+=1
            assert tree.trace()==trace
    print("PASS",count,"tree actions, exact inversions, traces and energy comparisons.")


def series_checks():
    row=(F(-1,2),F(-1,3),F(1,5),F(0),F(1,4))
    col=(F(0),F(-1,5),F(1,2),F(1,9),F(1,2))
    r=(1,-5,2,-1,3)
    c=(-2,1,-1,3,7)
    count=0
    for order in range(1,7):
        a=derivative_coefficients(order)
        for d in range(10):
            got=sum(islice(mixed_terms(row,col,r,c,order),d))
            direct=rest=F(0)
            for i,u in enumerate(row):
                for j,v in enumerate(col):
                    p=(1+u)*(1-v)/(2*(1-u*v))
                    direct+=r[i]*c[j]*sum(x*p**k for k,x in enumerate(a))
                    # The exact remainder of sum_{l>=d} binom(l+b-1,b-1) z^l
                    # follows by differentiating z^(d+b-1)/(1-z) b-1 times.
                    z=u*v
                    for b in range(1,order+1):
                        residual=sum(comb(d+b-1,b-1-q)*z**(d+q)/(1-z)**(q+1)
                                     for q in range(b))
                        rest+=r[i]*c[j]*a[b]*((1+u)*(1-v)/2)**b*residual
            assert direct==got+rest
            count+=1
    for ell,b in product(range(100),range(1,7)):
        assert (ell+1)**2*comb(ell+b-1,b-1)<=b*(b+1)*comb(ell+b+1,b+1)
    print("PASS",count,"exact weighted series tails including order 6 and 600 coefficient bounds.")


def dual():
    # Bernoulli cumulants and the sign of the third derivative in the dual.
    for p in (F(i,17) for i in range(1,17)):
        w=p*(1-p)
        c3=sum(t*p**h for h,t in enumerate(derivative_coefficients(3)))
        assert c3==w*(1-2*p)
        assert w**3*(-1/p**2+1/(1-p)**2)==-c3
    for u,v in product((F(-2),F(-1,3),F(0),F(2,7),F(4)),repeat=2):
        assert (u-v)**4<=8*(u**4+v**4)
        assert (u-v)**6<=32*(u**6+v**6)
    # Verify the algebraic cancellation in (10) with genuinely noncommuting
    # positive matrices. Vectors are columns. No array asymptotics are assumed.
    def mat(a,b,c,d):
        return ((F(a),F(b)),(F(c),F(d)))
    def mv(A,x):
        return tuple(dot(r,x) for r in A)
    def inv(A):
        (a,b),(c,d)=A
        det=a*d-b*c
        assert det>0
        return mat(d/det,-b/det,-c/det,a/det)
    M=mat(3,1,1,2)
    S=mat(5,1,1,3)
    seed=(F(1),F(0))
    assert mv(M,mv(S,seed))!=mv(S,mv(M,seed))
    for y in product((F(-3),F(-1,3),F(0),F(4,3)),repeat=2):
        b=tuple(min(F(1),max(F(-1),x)) for x in y)
        z=mv(inv(M),mv(inv(S),b))
        assert dot(mv(M,z),mv(S,y))==dot(b,y)
        assert dot(z,mv(M,z))==dot(b,mv(inv(S),z))
        assert -dot(y,y)+sum((a-t)**2 for a,t in zip(y,b,strict=True))==dot(b,b)-2*dot(b,y)
    print("PASS conjugate sign, power bounds and 16 full dual cancellations.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("use Python with assertions enabled")
    tree_checks()
    series_checks()
    verify_bands()
    dual()
