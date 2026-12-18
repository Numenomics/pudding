"""Integer numerical primitives for the proof implementation. No random calls."""
from math import comb, factorial
from functools import lru_cache

P=512
S=1<<P
B=40
G=1<<B
H=S//G
RADIUS=24
Q=64
HALF=Q*2
QFAC=factorial(Q)


def next_power(n):
    return 1 << (n-1).bit_length()


def exp_neg(x):
    """Floor-grid approximation to S exp(-x/S), x a nonnegative integer."""
    if x>=400*S:
        return 0
    if x<0:
        raise ValueError("nonnegative argument required")
    if x==0:
        return S
    t=x//1024
    a=S
    for j in range(90,0,-1):
        a=S-t*a//(j*S)
    for _ in range(10):
        a=a*a//S
    return a


def log_mantissa(a,b):
    """Compute log(a/b) in units 1/S for b <= a <= 2b."""
    if a==b:
        return 0
    y=(a-b)*S//(a+b)
    y2=y*y//S
    v=y
    total=0
    for j in range(170):
        total+=v//(2*j+1)
        v=v*y2//S
        if not v:
            break
    return 2*total


LOG2=log_mantissa(2,1)


def logint(a):
    if a<=0:
        raise ValueError("positive mass required")
    n=a.bit_length()-1
    return n*LOG2+log_mantissa(a,1<<n)


def acts(u):
    """Left and right logistic probabilities at u, in units of 1/S."""
    v=exp_neg(abs(u))
    p=S*v//(S+v)
    return (p,S-p) if u<0 else (S-p,p)


def logp(u):
    return min(u,0)-log_mantissa(S+exp_neg(abs(u)),S)


def edge_values(u,m,r):
    """S times sigmoid(u/S+t) / sigmoid(u/S) at t from -r to r by 1/m."""
    # The reciprocal denominator is sigmoid(u) + sigmoid(-u) exp(-t).
    # Construct the exponent progression away from zero without floats.
    p,pc=acts(u)
    unit=exp_neg(S//m)
    t=S
    scale=S*S
    a=r*m
    vals=[0]*(2*a+1)
    vals[a]=S
    for j in range(1,a+1):
        t=t*unit//S
        vals[a+j]=scale*S//(p*S+pc*t)
        vals[a-j]=scale*t//(p*t+pc*S)
    return vals


def poly_mul_linear(poly,r):
    # Multiply a polynomial in increasing powers by x-r.
    out=[0]*(len(poly)+1)
    for i,c in enumerate(poly):
        out[i]-=r*c
        out[i+1]+=c
    return out


def _basis():
    # Q! times the cardinal polynomials on integer nodes 0,...,Q.
    basis=[]
    for j in range(Q+1):
        p=[(-1)**(Q-j)*comb(Q,j)]
        for t in range(Q+1):
            if t!=j:
                p=poly_mul_linear(p,t)
        basis.append(tuple(p))
    return tuple(basis)


BASIS=_basis()


def polynomial(values):
    """Return Q! times the interpolant at consecutive integer nodes."""
    if len(values)!=Q+1:
        raise ValueError("wrong interpolation degree")
    return [sum(c*v for c,v in zip(row,values)) for row in zip(*BASIS)]


def refine(grid,lattice):
    """Evaluate the half-unit log panels at 1/lattice using integer floors."""
    if lattice<=HALF:
        return grid[::HALF//lattice]
    r=lattice//HALF
    out=[]
    scale=QFAC*(r**Q)
    for i in range(0,len(grid)-1,Q):
        p=polynomial(grid[i:i+Q+1])
        q=[c*(r**(Q-k)) for k,c in enumerate(p)]
        for x in range(Q*r):
            v=0
            for c in reversed(q):
                v=v*x+c
            out.append(v//scale)
    out.append(grid[-1])
    return out


def sums(num):
    """Exact power sums of 1,3,...,2*num-1 through degree Q."""
    # Telescope (2j+2)^(k+1) - (2j)^(k+1) about 2j+1.
    s=[]
    for k in range(Q+1):
        a=(2*num)**(k+1)//2-sum(comb(k+1,j)*s[j] for j in range(k-2,-1,-2))
        s.append(a//(k+1))
    return s


def integrated(panel_length,num):
    """Common-denominator moments of the first num cell midpoints in a panel."""
    n=2*panel_length//Q
    if n*Q!=2*panel_length or num<0 or num>panel_length:
        raise ValueError("invalid subpanel")
    return [v*n**(Q-k) for k,v in enumerate(sums(num))]


@lru_cache(maxsize=32)
def masses(panel_length):
    raw=integrated(panel_length,panel_length)
    return tuple(sum(c*v for c,v in zip(p,raw)) for p in BASIS)


def prefix(poly,panel_length,num):
    return sum(c*v for c,v in zip(poly,integrated(panel_length,num)))


# Power sums as polynomials in the prefix length. A single factorial clears
# the denominators at every stage in this triangular recurrence.
FACT=factorial(Q+1)


def _coefficients():
    polynomials=[]
    for j in range(Q+1):
        p=[0]*(j+2)
        p[-1]=(1<<j)*FACT
        for k in range(j-2,-1,-2):
            c=comb(j+1,k)
            for i,v in enumerate(polynomials[k]):
                p[i]-=c*v
        if any(v%(j+1) for v in p):
            raise ArithmeticError("power sum recurrence")
        polynomials.append(tuple(v//(j+1) for v in p))
    return polynomials


_COEFFS=_coefficients()


def cumulative(values,panel_length):
    n=(2*panel_length)//Q
    coeffs=[0]*(Q+2)
    for k,c in enumerate(polynomial(values)):
        a=c*n**(Q-k)
        for j,s in enumerate(_COEFFS[k]):
            if s:
                coeffs[j]+=a*s
    return coeffs


def at(poly,j):
    z=0
    for v in reversed(poly):
        z=z*j+v
    return z//FACT


def normalized(logs):
    peak=max(logs)
    # A tiny positive constant protects the polynomial on its full interval.
    return peak,[exp_neg(peak-y)+(1<<(P-320)) for y in logs]
