"""Finite exact audits of the signed-forest proof. Run with python3 -B check.py."""
import sys
from bisect import bisect_right
from fractions import Fraction as F
from itertools import product
from math import factorial as fac
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so the arithmetic assertions execute")
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tree"))
import arith
import tape
import tree

S, G, H = 1 << 512, 1 << 40, 1 << 472
C, D = 1 << 20, 1 << 26


def tiny(n):
    return F(1, 1 << n)


def exp_pair(x, terms=104):
    """Positive Taylor terms and geometric tail, or reciprocals for negative x."""
    x = F(x)
    if x < 0:
        l, u = exp_pair(-x, terms)
        return 1/u, 1/l
    assert x < terms
    term = total = F(1)
    for k in range(1, terms+1):
        term *= x/k
        total += term
    return total, total + term*x/(terms+1-x)


def log_loss(x, terms):
    """Enclose -log(1-x) directly, without the implementation's atanh series."""
    assert 0 < x <= F(1, 2)
    s = sum(x**j/j for j in range(1, terms+1))
    return s, s + x**(terms+1)/((terms+1)*(1-x))


def atan_inv(n):
    s = sum(F((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(72))
    return s, s + F(1, n**145*145)


def constants():
    assert (arith.S, arith.G, arith.H, arith.RADIUS, arith.Q, tree.CAP) == (S, G, H, 24, 64, C)
    assert (tape.WIDTH, tape.LIMIT, tree.LIMIT) == (128, 2821772556, 2821772556)
    alo, ahi = atan_inv(5)
    blo, bhi = atan_inv(239)
    pl, pu = 16*alo-4*bhi, 16*ahi-4*blo
    assert F(314, 100) < pl < pu < F(22, 7)
    ll, lu = log_loss(F(1, 2), 530)
    assert F(6931, 10000) < ll < lu < F(69315, 100000)
    assert max(abs(F(arith.LOG2, S)-z) for z in (ll, lu)) < tiny(500)
    scale = 1 << 300
    left, right = int(pl*scale/4), int(pu*scale/4)+1
    low = (3*ll - log_loss(1-F(left, scale), 140)[1])/2
    high = (3*lu - log_loss(1-F(right, scale), 140)[0])/2
    half = F(tree._half_log_2pi(), S)
    assert half < low < high < half + tiny(249)
    # A and K in the tangent bound, c = 21/2. Test the two endpoint bounds.
    assert exp_pair(F(283, 100))[1] < 17
    assert exp_pair(F(235, 100))[1] < F(21, 2)
    a, b = F(283, 100)+F(16, 17), F(64, 17)
    assert max(20*lu-F(235, 100)-1+b-a, F(21, 2)) < F(279, 100)*a
    cent = F(1, 2)+F(1, 125)+(2+F(C, 2))*tiny(40)*sum(F(1, 5**j) for j in range(4))
    assert cent < F(51, 100)
    # Aliasing. Handle isolates separately, otherwise m >= 32, d <= 32(m-16).
    x = F(5, 8)
    cos_low = 1-x*x/2+x**4/24-x**6/720
    assert cos_low*exp_pair(F(211, 1000))[0] > 1
    slope = 2*F(314, 100)*F(5, 4)
    assert slope > 32*F(211, 1000)
    assert min(slope*32-F(211, 1000)*512-F(25, 32), 64*F(314, 100)-2) > 205*lu
    assert F(197, 10)**2/2 - tiny(180) > 279*lu
    assert F(127, 10)**2/2 - tiny(180) > F(1162, 10)*lu
    assert F(8, 7)**5 < 2
    # Scalar arithmetic, interpolation, rounding and the resulting error ledger.
    assert 1024*(tiny(91)/fac(91)+4*tiny(512))+1023*tiny(512) < tiny(498)
    assert 400 > 498*lu
    assert 2040*tiny(512)+F(2, 3**341*341)*F(9, 8) < tiny(500)
    assert exp_pair(2)[1] < 8 and 48 < 70*ll and 24 < 35*ll and 8 < 12*ll
    assert 1-F(1, 2)+F(1, 24)-F(1, 720) > F(1, 2)
    qerr = F(fac(64), 64**64)
    assert 5*qerr*tiny(130) < tiny(215)
    assert 2**20*(tiny(215)+2**64*tiny(387))+tiny(512) < tiny(194)
    assert qerr*tiny(65)*2**42+tiny(176)*2**76 < tiny(99)
    assert 2*2**23*tiny(319)*2**70 < tiny(224)
    log_cost = 2*C*(tiny(215)+2**64*tiny(387))+C*(tiny(512)+2*tiny(224)+tiny(240))
    assert log_cost < tiny(192)
    assert C*tiny(202)+log_cost+2*tiny(258) < tiny(181)
    assert F(16, 15)*F(7, 8)*tiny(95)+C*tiny(202)+log_cost < tiny(95)
    assert 6145*2**(513+583) < 10**360
    assert 3*ll - high > 1 and 128*ll > 88
    assert 44-lu > 17*F(231, 100) and exp_pair(F(231, 100))[0] > 10
    midpoint = F(3, 8)*tiny(54)
    assert midpoint/(1-midpoint) < F(2, 5)*tiny(54)
    joint = F(1, 5)*tiny(54)+tiny(174)+tiny(252)
    assert joint+D*(tiny(97)+F(48*G, 2**129)) < tiny(55)
    assert tiny(55)+D*tiny(82) < F(1, 10**10)
    print("Rational scalar, strip, clipping and interpolation bounds passed")
    print("Mode to fixed-parent mean < 3.79, radius 24 log-evidence error < 2^-181")
    return ll, lu, pl, pu


def signed_edges():
    for i, y, a, b in product((0, 1), (0, 1), (-1, 1), (-1, 1)):
        _, order, parent = tree._graph(2, [(i, 1-i, y, a, b, 7)])
        s = 2*y-1
        assert order == [0, 1]
        assert parent == [(1, s*(b if i else a), s*(a if i else b), 7*s*H), None]
    for edges in [[(0, 1), (1, 0)], [(0, 1), (1, 2), (2, 0)]]:
        try:
            tree._graph(3, [(*ij, 0, 1, 1, 0) for ij in edges])
        except ValueError:
            continue
        raise AssertionError("parallel observation or cycle accepted")
    # The uncompressed strided branch, with a single nonzero test weight.
    m = 256
    w = [0]*(48*m+1)
    w[24*m+7*m//4] = S
    logs = tree._message(w, m, -C*S, -1, 1)
    assert len(logs) == 6145
    assert all(abs(z-((j-3072)*S//128-7*S//4)) < S>>384 for j, z in enumerate(logs))
    print("16 signed edge encodings, 2 invalid graphs, all 6145 strided outputs passed")


def panels():
    # Finite differences of the prefix for all degrees, including both endpoints.
    for n in (1 << 21, 1 << 38):
        den = 2*n//64
        for d in range(65):
            p = arith.cumulative([j**d for j in range(65)], n)
            assert arith.at(p, 0) == 0
            for k in (0, 1, n//3, n//2, n-1):
                diff = arith.at(p, k+1)-arith.at(p, k)
                assert diff == fac(64)*den**(64-d)*(2*k+1)**d
    # Two synthetic panels from one quadratic. The closed form telescopes independently.
    law = tree._Law(-3, 4, [1+j*j for j in range(129)])
    n = G//4
    first = -27*G
    def closed(k):
        return 4*n*n*k+64**2*k*(4*k*k-1)//3
    r = (1 << 128)+12345
    def boundary(k):
        return r*closed(k)//closed(2*n)
    for k in (0, 1, 2, n-1, n, n+1, 2*n-1):
        assert law.cut(first+k)*closed(2*n) == law.total*closed(k)
        left, right = boundary(k), boundary(k+1)
        for addr in (left, right-1):
            state = tape.Tape(None, 0)
            state.a, state.r = addr, r
            assert law.draw(state) == first+k
            assert (state.a, state.r) == (addr-left, right-left)
    print("650 exact monomial differences and 14 boundary addresses passed")


def rows(prefix):
    return [1+len(prefix), 0, 2+sum(prefix), 5]


def partition(prefix=(), left=F(0), right=F(1), depth=0):
    """Absolute dyadic endpoints, independent of Tape's local address and refill."""
    if len(prefix) == 4:
        yield left, right, prefix
        return
    while (right-left)*(1 << depth) < 1 << 128:
        depth += 1
    scale = 1 << depth
    w = rows(prefix)
    def boundary(j):
        cut = left+(right-left)*F(sum(w[:j]), sum(w))
        return F(int(cut*scale), scale)
    for j in range(len(w)):
        if w[j]:
            yield from partition(prefix+(j,), boundary(j), boundary(j+1), depth)


def decoder():
    cells = list(partition())
    ends = [b for _, b, _ in cells]
    assert [a for a, _, _ in cells] == [F(0)] + ends[:-1] and ends[-1] == 1
    tested = 0
    for cap in (0, 1, 5, 10, 127, 128, 129, 131, 259):
        scale = 1 << cap
        probes = set(range(scale)) if cap <= 10 else {0, scale-1}
        for b in ends[:-1]:
            i = int(b*scale)
            probes.update(j for j in range(i-1, i+2) if 0 <= j < scale)
        for word in sorted(probes):
            pos = cap
            def take(bits):
                nonlocal pos
                assert 0 < bits <= pos
                pos -= bits
                return word >> pos & ((1 << bits)-1)
            t = tape.Tape(take, cap)
            result = ()
            for _ in range(4):
                result += (t.choice(rows(result)),)
            assert result == cells[bisect_right(ends, F(word, scale))][2]
            assert t.used == cap-pos <= cap
            tested += 1
    print(f"{len(cells)} adaptive intervals, {tested} padded and unpadded words passed")


def mass(law, k):
    return law.cut(k+1)-law.cut(k)


def odds(y):
    # For U = +/- (1+h)/2 and y the shifted parent's midpoint.
    u = F(G+1, 2*G)
    lo1, hi1 = exp_pair(-y+u)
    lo2, hi2 = exp_pair(-y-u)
    return (1+lo1)/(1+hi2), (1+hi1)/(1+lo2)


def gaussian_central(p, pl, pu):
    # Square the Gaussian central mass to avoid taking any square root.
    a = sum(F((-1)**j, (2*j+1)*(1 << j)*fac(j)) for j in range(32))
    b = a+F(1, 65*(1 << 32)*fac(32))
    assert 0 < p < 1
    assert (p-tiny(75))**2 < 2*a*a/pu < 2*b*b/pl < (p+tiny(75))**2


def fork(pl, pu):
    # The second response partitions the singly observed model exactly.
    evidence = []
    central = []
    for y in (0, 1):
        f = tree.Forest(3, [(0, 2, 1, 1, 1, -2*G), (1, 2, y, 1, 1, 0)])
        assert f.order == [2, 1, 0]
        lo, hi = exp_pair(F(f.log_evidence_scaled, S))
        assert hi-lo < tiny(230)
        evidence.append(lo)
        root = f.roots[2]
        central.append(lo*F(root.cut(2*G)-root.cut(0), root.total))
    assert evidence[0] < evidence[1]
    lo, hi = exp_pair(-1)
    assert lo/2-tiny(180) < sum(evidence) < hi/2+tiny(180)
    gaussian_central(sum(central)/sum(evidence), pl, pu)
    print("Two-branch complement identity and evidence-weighted root CDF passed")


def chain(ll, lu, pl, pu):
    edges = [(0, 1, 1, 1, -1, -C*G), (2, 1, 0, -1, -1, -2*G), (2, 3, 1, -1, -1, -C*G)]
    f = tree.Forest(4, edges)
    assert f.order == [3, 2, 1, 0]
    assert [node.center for node in f.nodes] == [1, -1, -1, -1]
    measured = F(f.log_evidence_scaled, S)+2*C-2
    assert max(abs(measured+z) for z in (ll, lu))+tiny(300) < tiny(181)
    root = f.roots[3]
    assert abs(F(root.cut(-G), root.total)-F(1, 2)) < tiny(86)
    child = f.nodes[2].given(f.parent[2], -S+H//2)
    assert 2*child.cut(-G) < child.total
    for law in (root, child):
        gaussian_central(F(law.cut(0)-law.cut(-2*G), law.total), pl, pu)
    for k in (-G, 2*G):
        law = f.nodes[1].given(f.parent[1], k*H+H//2)
        ratio = F(mass(law, -G+G//2), mass(law, -G-G//2-1))
        lo, hi = odds(F(k+G, G)+F(1, 2*G))
        assert lo-tiny(80) < ratio < hi+tiny(80) and hi-lo < tiny(120)
        # Replacing the parent's midpoint by its left edge would be detectable.
        assert odds(F(k+G, G))[0] > ratio+tiny(50)
    # Record the actual conditioning arguments without changing any source module.
    calls = []
    class Record:
        def __init__(self, i, node):
            self.i, self.node = i, node
        def given(self, edge, mid):
            calls.append((self.i, edge, mid))
            return self.node.given(edge, mid)
    f.nodes = [Record(i, node) for i, node in enumerate(f.nodes)]
    sizes = []
    def zeros(k):
        sizes.append(k)
        return 0
    row, = f.draw(zeros, outputs=1)
    assert calls == [(i, f.parent[i], (2*row[i+1]+1)*H//2) for i in (2, 1, 0)]
    assert sum(sizes) == 43*4+128 and 0 < sizes[-1] < 128
    assert all(type(z) is int and (c-24)*G <= z < (c+24)*G for c, z in zip([1,-1,-1,-1], row))
    print(f"Tilted signed path passed evidence, CDF, odds and conditioning checks, refill sizes {sizes}")
    # Adverse control. The protective floor destroys pointwise comparison to G.
    normal = tree._Node([0]*6145, 0, 0).given(None, 0)
    assert mass(normal, 24*G-1)*(1 << 321) > mass(normal, 0)
    assert 288-F(12, G) > 414*lu
    print("Adverse control confirmed > 2^93 inflation of a Gaussian tail-to-center ratio")


if __name__ == "__main__":
    bounds = constants()
    panels()
    decoder()
    signed_edges()
    chain(*bounds)
    fork(*bounds[2:])
    print("PASS")
