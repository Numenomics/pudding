"""Audit the proof ingredients and one packet without importing the earlier study."""
import json
from fractions import Fraction as Q
import math
from pathlib import Path
import experiment as ex
from experiment import np
from mpmath import mp

if not __debug__:
    raise RuntimeError("Run without -O to enable all evidence checks")


def adverse():
    # Two positive masses, step one. Rounding the ascending prefixes emits (0,1).
    m1, m2 = Q(49, 100), Q(2, 100)
    k1, k2 = Q(1, 101), Q(100, 101)
    bad = -m1*k1+(1-m2)*k2
    good = (1-m1)*k1-m2*k2
    assert round(m1) == round(m2) == 0 and round(m1+m2) == 1
    assert bad > Q(96,100) and abs(good) < Q(1,2)
    print("ascending-prefix error", float(bad), "suffix error", float(good))
    # Verify the sharp TV factor with explicitly normalized posterior weights.
    F, G = np.array([4.3, .7]), np.array([1., 1.4])
    public = np.array([.04, .8])
    raw = np.exp((F+G)/4)/public
    def posterior(A):
        weights = raw*public*np.exp(-A/2)
        return weights/weights.sum()
    tv = abs(posterior(F)[0]-posterior(G)[0])
    assert abs(tv-math.tanh(float(np.ptp(F-G))/8)) < 1.e-14
    # If only singleton variances are allowed, aligned changes can look tiny.
    for r in (2, 16, 512):
        v = np.ones(r)/math.sqrt(8*r)
        w = v*1.1
        diff = (w*w-v*v)/1.5
        assert np.isclose(diff.sum()/diff.max(), r)


def zolo():
    mp.dps = 105
    largest = mp.mpf(0)
    for L, m in (("0.0000003", 5), ("0.8", 10), ("6", 12), ("41", 9)):
        width = mp.mpf(L)
        R = (mp.exp(width/2)+mp.sqrt(mp.expm1(width)))**2
        c = (R+1)/2
        param = 1-R**(-2)
        quarter = mp.ellipk(param)
        rate = 2*mp.pi*mp.ellipk(R**(-2))/quarter
        def node(j):
            return R*mp.ellipfun("dn", j*quarter/m, param)
        roots = [node(mp.mpf(j)+mp.mpf(".5")) for j in range(m)]
        vals = [mp.fprod(abs((node(j)-s)/(node(j)+s)) for s in roots)**2
                for j in range(m+1)]
        assert max(vals)/min(vals) < 1+mp.mpf("1e-49")
        assert mp.exp(-rate*m)/4 <= min(vals) <= 4*mp.exp(-rate*m)
        # Discrete greedy pivots from a dense mesh. Check their products against
        # the rigorous continuous lower bound instead of assuming mesh accuracy.
        grid = [R**(mp.mpf(i)/512) for i in range(513)]
        prod = [mp.mpf(1)]*len(grid)
        picked = []
        for j in range(m):
            ix = max(range(len(prod)), key=prod.__getitem__)
            assert prod[ix]**2 >= mp.exp(-rate*j)/4
            s = grid[ix]
            picked.append(s)
            prod = [y*abs((x-s)/(x+s)) for x, y in zip(grid, prod)]
        p = mp.mpf(23)
        alpha = 1-1/(p*(1+mp.log(R)))
        nodes = [s**alpha for s in picked]
        a = [c*(s+1)/(R+s) for s in nodes]
        t = [c*(s-1)/(R-s) for s in nodes]
        mat = mp.matrix([[x/(x+y) for x in a] for y in t])
        assert all(mat[i, i] >= 1/(8*p) for i in range(m))
        d = mp.det(mat)
        factored = mp.fprod(mat[j, j] for j in range(m))*mp.fprod(
            ((x-y)/(x+y))**2 for i,x in enumerate(nodes) for y in nodes[:i])
        lower = (-rate*m*(m-1)/2-m*mp.log(32*p)+m*(m-1)*mp.log(alpha))
        assert d > 0 and mp.log(d) >= lower
        largest = max(largest, abs(factored/d-1))
        assert largest < mp.mpf("1.e-44")
        # Check the analytic elimination residual at all prefix lengths.
        jprod = mp.mpf(1)
        x, y = a[1], t[-1]
        U, V = (R*x-c)/(c-x), (c+R*y)/(c+y)
        acc = mp.mpf(0)
        for s in roots:
            acc += jprod*((U+1)/(U+s))*(2*s*(R-V)/((V+s)*(R-1)))
            jprod *= (U-s)/(U+s)*(V-s)/(V+s)
            assert abs(acc + jprod*x/(x+y) - x/(x+y)) < mp.mpf("1.e-70")
        print("L", L, "m", m, "rate", mp.nstr(rate, 9), "logdet", mp.nstr(mp.log(d), 9))
    print("largest relative determinant discrepancy", mp.nstr(largest, 4))
    # Independent quadrature for the geometric-grid exponent.
    norm = mp.quad(lambda u: -mp.log(mp.tanh(u/2)), [0, 1, mp.inf])
    assert abs(norm-mp.pi**2/4) < mp.mpf("1e-70")


def mixed():
    rng = np.random.default_rng(23)
    count = 0
    for r in (1, 4, 8):
        k = 6
        a, W, _, _, _ = ex.synthetic(r, k=k)
        x = np.unique(a)
        masks = ((np.arange(2**r)[:,None] >> np.arange(r)) & 1).astype(float)
        for _ in range(4):
            q = rng.uniform(.25,.5,(2,k))/k
            u = rng.uniform(size=(2,k,r))/(8*math.sqrt(r)*k)
            v = u*math.sqrt(2*k)
            left = np.sqrt(q-(v*v).sum(axis=2))
            b = np.concatenate((left[:,:,None],v), axis=2).reshape(2,-1)
            b = np.column_stack((b,np.full((2,r), .5/math.sqrt(r))))
            assert np.max(np.sum(b*b,axis=1)) <= .75
            for t in (0., x[1], x[-1], 57*x[-1]):
                H = a/(a+t)
                G = W.T@(H[:,None]*W)
                f, cross = (b*b)@H, (b*H)@W
                g = np.diag(G)
                assert np.max(np.abs(G-np.diag(g))) < 1.e-12
                assert cross.min() >= H[-1]/math.sqrt(8*r)-1.e-14
                outcomes = f[:,None] - (cross**2/(1+g))@masks.T
                for i in (0, len(masks)//2, len(masks)-1):
                    C = np.diag(masks[i])
                    dense = np.diag(1/H)+W@C@W.T
                    obs = np.sum(b*np.linalg.solve(dense, b.T).T, axis=1)
                    assert np.max(np.abs(obs-outcomes[:,i])) < 2.e-14
                    count += 1
                diameter = np.max(np.abs(outcomes[0]-outcomes[1]))
                delta = (cross[0]**2-cross[1]**2)/(1+g)
                l1 = np.abs(cross[0]-cross[1]).sum()
                assert np.abs(delta).sum() <= 2*diameter+1.e-14
                assert l1 <= 2*math.sqrt(8*r)*diameter/H[-1]+1.e-14
    print(count, "dense covariance checks, all subset masks checked through rank 8")


def finite_qr():
    # Rebuild a nested left span, including the zero row at the left endpoint.
    x = np.geomspace(1., 40., 15)
    y = np.r_[0., np.geomspace(.001, 4.e5, 151)]
    R = (math.sqrt(40)+math.sqrt(39))**2
    c = (R+1)/2
    U, V = (R*x-c)/(c-x), (c+R*y)/(c+y)
    poles = [2.,20.,90.]*5
    basis = []
    left, right = 1-1/x, y/(1+y)
    bound = []
    K = x[:,None]/(x[:,None]+y)-1/(1+y)
    for s in poles:
        bound.append(np.sqrt(len(x))*np.abs(left).max()*np.abs(right))
        basis.append(left*(U+1)/(U+s))
        left = left*(U-s)/(U+s)
        right = right*(V-s)/(V+s)
    Qmat = np.linalg.qr(np.column_stack(basis))[0]
    assert np.max(np.abs(Qmat.T@K)-np.array(bound)) < 2.e-13


def rates():
    # Closed-form charges. The long widths use the leading expansion of lambda.
    # This stress test addresses the counting step only.
    def triangle(p, rate, cap):
        k = min(cap, math.ceil(p/rate))
        return k*(p-(k-1)*rate/2)
    for p in (10_000, 1_000_000):
        # log L=p^2. Divide all counts by L. Neglect the negligible last partial
        # block and evaluate H/L in the L->infinity limit at each p.
        w = math.sqrt(p)
        rate = math.pi**2/(w+math.log(16))
        m = math.ceil(w/rate)
        kappa = rate-math.log(4)/m
        gamma = (1-2/w)*kappa
        P = p+2*w+5*math.log(p)
        ratios = []
        for density in (1, p/(2*math.pi**2), p/math.pi**2, p):
            k = min(density,p/math.pi**2)
            predicted = k*(p-k*math.pi**2/2)
            num = triangle(P,gamma,math.ceil(density*w))/w
            ratios.append(num/predicted)
        assert all(1 < q < 1+12/w for q in ratios)
        print("normalized long-range charge, p", p, "ratios", [round(x,6) for x in ratios])
    # Very narrow range, lambda comparable to p. Continuous integral would fail.
    assert triangle(100.,150.,50) == 100.
    assert triangle(100.,60.,50) == 140.


def skeleton():
    # Exhaustive finite test grid for the maximizing minor and Schur estimate.
    from itertools import combinations
    x = np.array([1., 1.01, 2., 4., 30.])
    t = np.r_[0., np.geomspace(.1, 200., 10)]
    K = x/(x+t[:,None])
    best = [(1., (), ())]
    for m in range(1,len(x)+1):
        best.append(max((abs(np.linalg.det(K[np.ix_(rows,cols)])),rows,cols)
                        for rows in combinations(range(len(t)),m)
                        for cols in combinations(range(len(x)),m)))
    beta = 128.
    k = max(range(len(best)), key=lambda j: best[j][0]*beta**j)
    volume, rows, cols = best[k]
    A = K[np.ix_(rows,cols)]
    right = np.linalg.solve(A, K[list(rows)])
    left = np.linalg.solve(A.T, K[:,list(cols)].T).T
    assert max(np.abs(right).max(),np.abs(left).max()) <= 1.+1.e-10
    err = np.abs(K-left@A@right).max()
    assert err <= best[k+1][0]/volume+1.e-12 <= 1/beta+1.e-12
    s = np.linalg.svd(A,compute_uv=False)
    for j in range(1,k+1):
        assert np.prod(s[:j]) <= math.comb(k,j)*best[j][0]+1.e-12
    print("finite maximum-volume check, order",k,"max error",float(err))


def packet():
    saved = json.loads((Path(__file__).with_name("results.json")).read_text())
    for name, row in saved.items():
        for key in ("joint", "box", "issue"):
            stat = row[key]
            assert 0 < stat["grid_bound_tv"] <= stat.get("bound_tv", ex.EPS)+1.e-12
            assert stat.get("bound_tv", ex.EPS) <= ex.EPS
        assert row["joint"]["bits"] < row["box"]["bits"] < row["issue"]["bits"]
        if "test_tv" in row:
            assert row["test_tv"] <= row["joint"]["bound_tv"]
            assert row["solve_error"] < 2.e-8
    assert saved["boston"]["joint"]["bits"] == 1394
    assert saved["r128"]["joint"]["bits"] == 28273
    assert saved["schools"]["raw"]["fixed"] == 48 < saved["schools"]["joint"]["bits"]
    a, W, z, E, _ = ex.synthetic(4)
    plan = ex.setup(a, W, E)
    truth = ex.features(plan, z, W, E)
    msg, stats = ex.train(plan, truth, E, True)
    assert abs(len(msg)-saved["r4"]["joint"]["bits"]) <= 15
    ex.audit(plan, truth, msg, True, E)
    try:
        ex.decode(plan, msg[:-1], True)
    except ValueError:
        pass
    else:
        raise AssertionError("truncation was silently accepted")
    # Reject the zero signal using the same signed-error audit.
    assert ex.continuum(plan[0], truth, E) > 4*math.atanh(ex.EPS)
    print("new r4 packet", stats, "truncation rejected, zero approximation rejected")


if __name__ == "__main__":
    adverse()
    zolo()
    mixed()
    finite_qr()
    rates()
    skeleton()
    packet()
    print("all checks passed")
