"""Recompute independent checks and audit saved evidence. Run without -O."""
from controls import np, synthetic, Stein, Center, Experiment, ROOT, full_draws
from sharp import check_coeffs, tv
from fractions import Fraction as Q
import csv
import math
import sys
from pathlib import Path
from study19 import psis_block, measure, error, quad
from summarize import summarize
from moments import repeated, integrate
from indicator import trial

HERE = Path(__file__).parent


def interval():
    # Balanced n=60, exact h=1/4. The prototype picks floating-point R and C.
    # Prove domination for those very numbers using rational Bernstein bounds.
    e = Experiment(np.ones((60,1)),np.arange(60)%2,1.,'affine')
    assert e.rate==1. and e.g[0]==0.
    R,C = Q(float(e.R)),Q(float(e.C))
    lower = Q('1.7320508075688772')
    assert lower**2 < 3
    c3 = 1/(36*lower)
    h,b,H,l = Q(1,4),Q(1,8),Q(1,64),Q(1,128)
    def f(r):
        u = b+l*r
        A = (l*r)**2/2 + H*u*(r+u/2)+c3*h**3*(r+u)**3
        D = 60*c3*h**3*(3*l*r**3+3*r*u**2+u**3)
        J = Q(60,48)*h**4*u*(r+u)**3
        return r*r/2 -60*c3*h**3*r**3-A-D-J
    assert (f(R)+f(Q(0))) >= R
    vals = [f(t)-t+C for t in (j*R/4 for j in range(5))]
    # Recover the exact degree-four Bernstein ordinates from values on a grid.
    mat = [[math.comb(4,k)*Q(j,4)**k*(1-Q(j,4))**(4-k) for k in range(5)]
           +[vals[j]] for j in range(5)]
    for i in range(5):
        mat[i] = [x/mat[i][i] for x in mat[i]]
        for k in range(5):
            if k!=i:
                mat[k] = [a-mat[k][i]*b for a,b in zip(mat[k],mat[i])]
    v = [a[-1] for a in mat]
    def bound(v,d):
        if min(v)>0:
            return d,min(v)
        assert d<48 and max(v)>0
        L,U = [],[]
        while v:
            L.append(v[0])
            U.append(v[-1])
            v = [(x+y)/2 for x,y in zip(v,v[1:])]
        a,x = bound(L,d+1)
        b,y = bound(U[::-1],d+1)
        return max(a,b),min(x,y)
    depth,minimum = bound(v,0)
    print('Bernstein certificate, depth',depth,'gap >=',float(minimum),
          'secant >=',float((f(R)+f(Q(0)))/R))
    assert 0<minimum<Q(1,10**8)


def tail_bug():
    data = np.ones((8,1)),(np.arange(8)==0).astype(float),.01
    e = Experiment(*data,'full')
    m,z = e.run(8192,101,archive=True)
    err = float(abs(m[-1]-z.mean(0))[0])
    patched = full_draws(Experiment(*data,'full'),8192,101)
    assert err>.15 and len(e.archive[1])>500
    assert abs(patched.mean()-m[-1,0])<1e-12
    # Independent one-dimensional quadrature in the original coordinates.
    theta = np.linspace(-35.,15.,50001)
    mass = np.exp(theta-8*np.logaddexp(0.,theta)-.005*theta**2)
    truth = (mass@theta/mass.sum()-e.theta[0])/e.root[0,0]
    assert abs(truth-patched.mean())<.05
    print('Tail fixture, saved winners',len(e.archive[1]),'raw',z.mean(),
          'patched',patched.mean(),'reference',truth)


def psis():
    sys.path.insert(0,str(ROOT/'papers/12-aegis-amortized-exact/code/python/aegis_abi'))
    from diagnostics import psis_log_weights
    w = np.exp(np.random.default_rng(59).normal(size=(6,2048))*np.arange(1,7)[:,None]/10)
    fitted,kh = psis_block(w)
    dif = 0.
    for j,row in enumerate(w):
        a = psis_log_weights(np.log(row))
        assert a['status']=='ok' and a['k_hat']<.7
        dif = max(dif,abs(kh[j]-a['k_hat']),max(abs(fitted[j]-a['w_smooth'])))
    assert dif<1e-10
    print('PSIS cross-check, largest discrepancy',dif)


def evidence():
    with (HERE/'summary.csv').open() as f:
        rows = list(csv.DictReader(f))
    assert rows==[{k:str(v) for k,v in r.items()} for r in summarize()]
    assert sum(int(x['runs']) for x in rows)==986
    data = {(r['fixture'],r['method']):r for r in rows}
    assert int(data['spike','affine']['failed'])==20
    assert float(data['wells','cv4x16']['effect']) < 5e-6
    assert float(data['wells','GH9']['effect']) < 1e-10
    assert float(data['wells','affine']['effect']) > 1e-4
    with (HERE/'trials.csv').open() as f:
        saved = {r['method']:r for r in csv.DictReader(f) if r['fixture']=='sim'
                 and r['seed']=='95931'}
    sim = synthetic(800,3)
    ref = quad(Center(sim),16)
    for method in ('PSIS','det4','cv4x16','affine'):
        result,_ = measure(sim,method,2048,95931)
        for k,x in error(result,ref).items():
            assert abs(float(saved[method][k])-x)<1e-9,(method,k)
    with (HERE/'moments.csv').open() as f:
        saved = list(csv.DictReader(f))
    assert len(saved)==27
    for K in (1,2,4):
        r = [a for a in saved if a['fixture']=='repeat' and int(a['K'])==K]
        ratio = float(r[-2]['rms_v'])/float(r[-1]['rms_v'])
        assert abs(ratio/2**((K+1)/2)-1)<.05
    with (HERE/'indicator.csv').open() as f:
        case = next(row for row in csv.DictReader(f) if row['n']=='1024')
    audit = trial(1024)
    assert audit['snis_rmse'] < audit['unweighted_floor']/10
    assert abs(float(case['snis_rmse'])-audit['snis_rmse']) < 1e-12
    print('Saved aggregates, failures and four trial reruns passed')


def controls():
    c = Center(repeated(256))
    t = integrate(c,4,22)
    assert t['ctrl_integral']<1e-10 and t['max_ex2']<1e-4
    # Hand-evaluate a nontrivial random-product path including its dependence.
    s = Stein(c,4)
    z = np.random.default_rng(41).normal(size=(4,2))
    mu,_,v = s.unbiased_moments(z[0])
    u = [s.unbiased_moments(a)[1] for a in z[1:]]
    x,y,b = [(s.u-a)/s.b for a in u]
    r = (1+x+2*x*y+4*x*y*b)/s.b
    expected = (mu+v)*r[:,None]-mu
    log = c.logp-np.log(s.b)+x+x*y+4*x*y*b/3
    a,l = s.estimate(z,[3])
    assert max(abs(a-expected).ravel())<1e-13 and max(abs(l-log))<1e-13
    print('Integrated control, max absolute centering error',t['ctrl_integral'])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    interval()
    tail_bug()
    psis()
    controls()
    evidence()
    top = check_coeffs()
    original,tuned = tv(65536)
    target = math.sqrt(2/math.pi)*math.log(2)/24
    assert original>3*tuned and abs(tuned-target)<5e-7
    print('Independent diagonal and log-Jacobian expansions agree through',len(top),
          'terms. Tuned TV/h³',tuned)
