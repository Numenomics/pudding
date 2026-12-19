"""Independent, directed finite comparisons. No imports from the study being audited."""
from decimal import Decimal as D, Context, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import comb, gcd
import csv
import sys

down = Context(prec=50, rounding=ROUND_FLOOR)
up = Context(prec=50, rounding=ROUND_CEILING)


class I:
    """Closed decimal intervals. Only powers and quotients of nonnegative inputs."""
    __slots__ = ('l', 'h')

    def __init__(self, lo, hi=None):
        self.l = D(lo)
        self.h = self.l if hi is None else D(hi)
        assert self.l <= self.h

    def __add__(self, y):
        y = interval(y)
        return I(down.add(self.l, y.l), up.add(self.h, y.h))

    __radd__ = __add__

    def __sub__(self, y):
        y = interval(y)
        return I(down.subtract(self.l, y.h), up.subtract(self.h, y.l))

    def __rsub__(self, y):
        return interval(y) - self

    def __mul__(self, y):
        y = interval(y)
        if self.l >= 0 and y.l >= 0:
            return I(down.multiply(self.l, y.l), up.multiply(self.h, y.h))
        pairs = [(a,b) for a in (self.l,self.h) for b in (y.l,y.h)]
        return I(min(down.multiply(a,b) for a,b in pairs),
                 max(up.multiply(a,b) for a,b in pairs))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        assert self.l >= 0 and y.l > 0
        return I(down.divide(self.l, y.h), up.divide(self.h, y.l))

    def __rtruediv__(self, y):
        return interval(y) / self

    def __pow__(self, n):
        assert self.l >= 0 and isinstance(n, int) and n >= 0
        x, ans = self, I(1)
        while n:
            if n & 1:
                ans = ans*x
            n //= 2
            if n:
                x = x*x
        return ans

    def unit(self):
        # Use only on quantities mathematically in [0,1].
        return I(max(self.l, 0), min(self.h, 1))


def interval(x):
    return x if isinstance(x, I) else I(x)


def minimum(x,y):
    return I(min(x.l,y.l), min(x.h,y.h))


def critical(k,e):
    # Solve (1+t)^(2k-e) (1-t)^e = 2^k. No logs, radicals or root-finder tolerance.
    g = gcd(k,e)
    a, b, j = (2*k-e)//g, e//g, k//g
    q = 1 << 180
    rhs = (1 << j)*q**(a+b)
    def f(i):
        return (q+i)**a * (q-i)**b
    l, h = 0, q//2
    assert f(l) < rhs < f(h)
    while h-l > 1:
        mid = (l+h)//2
        if f(mid) <= rhs:
            l = mid
        else:
            h = mid
    assert f(l) <= rhs < f(h)
    return I(l,h)/q


def row_distribution(k, e, fixed_length):
    m = 2*k
    t = critical(k,e)
    r = (1-t)/(1+t)
    c = (1-r)*((1-I(e)/m)-(I(e)/m)/r)
    assert c.l > 0 and k == 1 << (k.bit_length()-1)
    # log 2 = sum_{j>=1} 2^-j / j. Tail <= 2^-190.
    log2 = sum((Fraction(1, j<<j) for j in range(1,191)), Fraction())
    d = (k.bit_length()-1)*(I(log2.numerator)/log2.denominator + I(0,1)/(1<<190))/(2*c)
    if fixed_length:
        j = 1 + 2*int(d.l//2)
        assert j-1 < d.l <= d.h < j+1
        return t,r,d,[(j,I(1))]
    j = 1 + 2*int((d.l-1)//2)
    assert 1 <= j < d.l <= d.h < j+2
    f = (d-j)/2
    return t,r,d,[(j,1-f),(j+2,f)]


def hit_counts(k,h,lengths,fixed):
    # Exact hypergeometric or binomial counts before any rounding of ratios.
    probs = [I(0) for _ in range(lengths[-1][0]+1)]
    for l,w in lengths:
        den = comb(k,l) if fixed else k**l
        total = 0
        for n in range(l+1):
            count = (comb(h,n)*comb(k-h,l-n) if fixed else
                     comb(l,n)*h**n*(k-h)**(l-n))
            total += count
            probs[n] += w*(I(count)/den)
        assert total == den
    return probs


def retained(k,t):
    # A forward mass ratio, then two partial sums. All rounding is outwards.
    m = 2*k
    mass = [(1-t)**m]
    for s in range(m):
        mass.append(mass[-1]*(m-s)*t/((s+1)*(1-t)))
    tail = [I(0)]*(m+1)
    for s in range(m-1,-1,-1):
        tail[s] = tail[s+1] + mass[s+1]
    total = mass[0] + tail[0]
    assert total.l <= 1 <= total.h
    pref = []
    acc = I(0)
    for s in range(k+1):
        acc += mass[s]*(1<<s)/(1<<k)
        pref.append(acc)
    def old_ceiling(count):
        s = k - (count-1).bit_length()
        return pref[s]*count + tail[s]
    return tail,old_ceiling


def pair_moments(k,e,r,odd,R):
    """E[U_i U_j] by distance between two words. Includes diagonal pairs."""
    pairs = {}
    for i in range(R+1):
        for j in range(R+1):
            mass = I(0)
            for shared in range(min(i,j)+1):
                d = i+j-2*shared
                both = ((odd[i]+odd[j]-odd[d])*I('0.5')).unit()
                # Probability of exactly one odd parity is odd[d].
                neither = (1-odd[d]-both).unit()
                def g(x):
                    return neither + odd[d]*x + both*x*x
                n = comb(k,i)*comb(i,shared)*comb(k-i,j-shared)
                mass += n*g(r)**(2*k-e)*g(1/r)**e
            pairs[i,j] = mass
    return pairs


def bounds(k, e=0, fixed=False):
    m = 2*k
    t,r,d,lengths = row_distribution(k,e,fixed)
    tail,old = retained(k,t)
    cut = {256:242,512:489,1024:979,2048:1919}[k]
    bins = sorted({cut,k} | {k-2**j for j in range(8)})
    deficit = {j:I(0) for j in bins}
    theta_factor = 1/(1+critical(k,0))  # 2^(-1/2)
    # theta_factor^k = 2^(-k/2). k here is even.
    R = 3
    Z = pre = I(0)
    W = [I(0),I(0)]
    U = [I(0),I(0)]
    old_U = I(0)
    true,thin,odd = [],[],[]
    pos,neg = m-e,e
    for h in range(k+1):
        counts = hit_counts(k,h,lengths,fixed)
        nwords = comb(k,h)
        a = sum(counts[1::2],I(0)).unit()
        odd.append(a)
        # Each factor is relative to the all-zero word of mass one.
        plus = (1-a)+a*r
        minus = (1-a)+a/r
        value = nwords*plus**pos * minus**neg
        true.append(value)
        Z += value
        kernel = 2*(1-a)
        scale = I(nwords)/(1<<k)
        for j in bins:
            deficit[j] += scale * kernel**j
        no_pair = sum((p*r**n for n,p in enumerate(counts)),I(0))
        one_pair = sum((p*(n//2)*r**(n-2) for n,p in enumerate(counts) if n>=2),I(0))*(1-r*r)
        c0 = no_pair**pos
        c1 = c0 + pos*one_pair*no_pair**(pos-1)
        # Negative checks are corrected by exact rejection after the branch choice.
        base_neg = sum((p/r**n for n,p in enumerate(counts)),I(0)) if e else I(1)
        pre += nwords*c1*base_neg**neg
        old_h = old(nwords)
        tp = 1-t + 2*theta_factor*t*(1-a)
        tn = 1-t + 2*theta_factor*t*a
        tilted = nwords*tp**pos * tn**neg / (1<<(k//2))
        thin.append(minimum(tilted,old_h))
        for idx,c in enumerate((c0,c1)):
            mass = nwords*c*minus**neg
            W[idx] += mass
            U[idx] += minimum(thin[-1],mass)
            if idx == 1:
                old_U += minimum(old_h,mass)
    old_dep = deficit[cut] + tail[cut] - 1
    dep = tail[k]
    left = I(1)
    for j in bins:
        dep += (left-tail[j])*minimum(I(1),deficit[j]-1)
        left = tail[j]
    assert dep.h >= 0
    # For aligned data D keeps dependent solutions, so no failure penalty is needed.
    failure = dep if e else I(0)
    tv = [minimum(I(1), (Z-1-W[i]+2*U[i]+2*failure)*I('0.5')) for i in (0,1)]
    attempts = 1+(pre-W[1])*I('0.5')
    moments = pair_moments(k,e,r,odd,R)
    for i in range(R+1):
        assert moments[i,0].l <= true[i].h and true[i].l <= moments[i,0].h
    # Choose the single best radius for the rank-filtered rival, using the
    # derived deterministic endpoints only, and use it for all stronger rivals.
    choices = []
    mass_B = leak = I(0)
    for H in range(min(32,k)+1):
        mass_B += true[H]
        leak += thin[H]
        if H < R:
            continue
        excess = Z-mass_B-1 + leak + failure
        assert excess.h >= 0
        lower = []
        for j in range(R+1):
            unit = sum(true[j:R+1],I(0))
            cross = sum((moments[u,v] for u in range(j,R+1) for v in range(R+1)),I(0))
            lb = unit**2/(unit+cross) - excess*I('0.25' if j==0 else '0.125') - leak - dep
            lower.append(lb)
        choices.append((lower[0].l,H,lower))
    _,H,lower = max(choices,key=lambda a:a[0])
    return dict(k=k,errors=e,design='distinct' if fixed else 'raw',length=lengths[0][0],
                t=t,d=d,cut=cut,H=H,z=Z,dep=dep,attempts=attempts,
                original_upper=(Z-1-W[1]+2*old_U)*I('0.5') if not e and not fixed else None,
                original_lower=1/Z-old(1)-old_dep if not e and not fixed else None,
                product_upper=tv[0],pair_upper=tv[1],rank_lower=lower[0],
                atom_lower=lower[1],singletons_lower=lower[2],pairs_lower=lower[3])


def printable(b):
    def fmt(key,val):
        if val is None:
            return ''
        if not isinstance(val,I):
            return val
        assert val.h-val.l < D('1e-22'), (key,val.l,val.h)
        if key.endswith('lower'):
            return str(max(D(0),down.quantize(val.l,D('1e-11'))))
        return str(up.quantize(val.h,D('1e-11')))
    return {k:fmt(k,v) for k,v in b.items()}


if __name__ == '__main__':
    writer = None
    for k in (256,512,1024,2048):
        for errors,fixed in [(0,False),(0,True),(k//16,False),(k//16,True)]:
            row = printable(bounds(k,errors,fixed))
            if writer is None:
                writer = csv.DictWriter(sys.stdout,fieldnames=row,lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            sys.stdout.flush()
