"""Exact h-jet of scalar log pullback and a separate numerical TV check."""
from collections import defaultdict
from fractions import Fraction as Q
import math


def add(a,b,f=1):
    c = a.copy()
    for k,v in b.items():
        c[k] = c.get(k,Q(0))+f*v
        if not c[k]:
            del c[k]
    return c


def mul(a,b,limit):
    c = defaultdict(Q)
    for (j,m),x in a.items():
        for (k,n),y in b.items():
            if j+k<=limit:
                c[j+k,m+n] += x*y
    return dict(c)


def logcosh(K):
    # y=tanh(t/2) solves y'=(1-y^2)/2, (log cosh(t/2))'=y/2.
    y = [Q(0)]
    for j in range(K):
        y.append((Q(j==0)-sum(y[l]*y[j-l] for l in range(j+1)))/(2*(j+1)))
    return [Q(0)]+[v/(2*j) for j,v in enumerate(y,1)]


def pullback(K):
    lc = logcosh(K+2)
    T = {(0,1):Q(1)}
    for j in range(1,K+1):
        gap = {(k+1,m):-x/2 for (k,m),x in T.items()}
        J = {(k,m-1):m*x for (k,m),x in T.items() if k and m}
        Jpower = {(0,0):Q(1)}
        for k in range(1,j+1):
            Jpower = mul(Jpower,J,j)
            gap = add(gap,Jpower,Q((-1)**k,k))
        power = {(0,0):Q(1)}
        for k in range(1,j+3):
            power = mul(power,T,j)
            if k%2:
                continue
            # 1/2 T² - 1/2 z², then (4/h²-4) log cosh(hT/2)
            # minus its quadratic (already included), and delete one loss.
            for (p,l),x in add(power,{(0,k):Q(-1)}).items():
                if k==2:
                    gap = add(gap,{(p,l):x},Q(1,2))
                else:
                    gap = add(gap,{(p+k-2,l):x},4*lc[k])
                    gap = add(gap,{(p+k,l):x},-4*lc[k])
            gap = add(gap,{(p+k,l):x for (p,l),x in power.items()},-lc[k])
        assert all(k>=j or m==0 for k,m in gap)
        assert all(m<=j for k,m in gap if k==j)
        for k in range(j,0,-1):
            b = -gap.get((j,k),0)
            if b:
                T[j,k-1] = b
                if k>=2:
                    gap = add(gap,{(j,k-2):b},1-k)
    return T


def diagonal(K):
    # Independent series division for (t/2+log cosh(t/2))/(2*tanh(t/2)).
    lc = logcosh(K+2)
    b = []
    for j in range(K):
        num = Q(1,2) if j==0 else lc[j+1]
        b.append(num-sum(4*(j+2-l)*lc[j+2-l]*b[l] for l in range(j)))
    return b


def check_coeffs(K=12):
    T = pullback(K)
    top = diagonal(K)
    assert all(T[j,j-1]==top[j-1]!=0 for j in range(1,K+1))
    assert T[1,0]==Q(1,2) and T[2,1]==Q(1,8)
    assert T[3,0]==Q(5,24) and T[3,2]==Q(1,24)
    assert T[4,3]==Q(1,192) and T[4,1]==Q(9,128)
    return top


def tv(n):
    from controls import np
    # Symmetric composite Gauss-Legendre on [-16,16], stable logcosh near 0.
    h = (1+n/4)**-.5
    x,w = np.polynomial.legendre.leggauss(12)
    z = ((np.arange(-2048,2048)[:,None]+.5)+x/2).ravel()/128
    weight = np.tile(w/256,4096)
    def density(q,deleted):
        a = 2*np.sinh(h*q/4)**2
        p = weight*np.exp(-.5*(h*q)**2-(n-deleted)*np.log1p(a)+deleted*h*q/2)
        return p/p.sum()
    p = density(z,0)
    out = []
    for A in [0.,1/8+math.log(2)/12]:
        q = density(h/2+A*h**3+(1+h*h/8)*z,1)
        out.append(.5*abs(p-q).sum()/h**3)
    return out


if __name__ == '__main__':
    print('leading coefficients of v_1 to v_12')
    print(', '.join(map(str,check_coeffs())))
    print('n   orig_tv/h^3     tuned_tv/h^3')
    for n in (256,1024,4096,16384,65536,262144):
        print(n,*tv(n))
    print('predicted tuned limit',math.sqrt(2/math.pi)*math.log(2)/24)
