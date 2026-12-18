"""Audit the recorded evidence and reconstruct the fragile steps on small fixtures."""
import csv
import math
from time import process_time
from sampler import HERE, np, build, expit, generated, chord
from frames import TwoFrames, constants, log_ceiling, logtarget, basis
from beta_control import ProductBeta
from lifted import Lifted, simplex
from summarize import summarize
from scipy.special import gammaincinv, gammaln, hyp0f1
from scipy.stats import binom
from design import signs
from tilt import direction


def rows(name):
    with (HERE/name).open() as stream:
        return list(csv.DictReader(stream))


def audit_results():
    raw = rows('trials.csv')
    assert len(raw)==90 and len({(r['case'],r['seed'],r['arm']) for r in raw})==90
    rates = {}
    for r in raw:
        N,n = int(r['budget']),int(r['returned'])
        f = float(r['floor'])
        assert float(r['setup_s'])>0 and float(r['production_s'])>=0
        assert 0<=n<=N and 0<=int(r['full'])<=N
        if r['arm']=='imh':
            assert n==N and 0<=int(r['moves'])<N and math.isnan(f)
            continue
        if r['status']!='ok':
            assert n==0 and f==0 and r['case']=='zero'
            continue
        assert 0<=f<=1 and binom.cdf(n,N,f)>1.e-9, r
        rates[r['case'],r['seed'],r['arm']] = f
    for seed in range(71401,71409):
        # Same Jensen lower bound on Z. Ratio of floors is the exact acceptance ratio.
        f = lambda arm: rates['iid32',str(seed),arm]
        assert f('rows')/f('dense')>1.05 and .995<f('sign')/f('dense')<1.005
    with (HERE/'summary.csv').open() as stream:
        current = list(csv.reader(stream))[1:]
    assert current==[list(map(str,r)) for r in summarize(HERE/'trials.csv')]
    saved = rows('frames.csv')
    assert len(saved)==12 and sum(int(r['N'] or 0) for r in saved)==12288
    for r in saved:
        p = int(r['p'])
        t = constants(p)
        assert int(r['n'])==40*p*p
        assert abs(float(r['floor'])-t['floor'])<1.e-10
        assert abs(float(r['log_cap_axis'])-log_ceiling(t,p))<1.e-8
        assert abs(float(r['log_cap_half'])-log_ceiling(t,p//2))<1.e-8
        if r['N']:
            assert float(r['min_slack'])>=-1.e-8 and binom.cdf(int(r['outputs']),int(r['N']),t['floor'])>1.e-9
    assert float(saved[8]['floor'])>.945 and float(saved[8]['log_cap_axis'])<-6.9
    print('90 trial records, 12 frame rows and recomputed summary verified')


def check_issue(rng):
    # Independently enumerate the original four-wise example at d=8, M=1.
    d = 8
    Xs = signs(d)
    X = np.c_[np.tile([1.]*4+[0.]*6,d*d),np.repeat(Xs,10,axis=0)]
    y = np.tile([1.,1.,1.,0.,1.,1.,1.,0.,0.,0.],d*d)
    p = expit(X[:,0]*math.log(3))
    n = len(X)
    h = .075*n
    V = X/np.sqrt(np.r_[h,np.full(d-1,3*h)])
    assert np.max(abs(V.T@(p-y)))<1.e-11
    np.testing.assert_allclose(V.T@((p*(1-p))[:,None]*V),np.eye(d),atol=1.e-12)
    z = rng.normal(size=(64,d))
    cub = (V@z.T)**3
    np.testing.assert_allclose((p*(1-p)*(1-2*p))@cub,
                               -z[:,0]*np.sum(z*z,axis=1)/(2*math.sqrt(h)),atol=1.e-11)
    assert np.all(((V@z.T)**4).sum(0)<=192*(10/(27*n))*np.sum(z*z,axis=1)**2)
    # Weighted Poisson sign/axis moments against an independent special function.
    kappa = 4.
    tilt = np.zeros((50000,d))
    tilt[:,0] = kappa
    u,_,lam,penalty = direction(tilt,rng)
    weights = np.exp(-penalty)
    mass = math.exp(-lam[0])*hyp0f1(d/2,kappa**2/4)
    first = math.exp(-lam[0])*kappa/d*hyp0f1(1+d/2,kappa**2/4)
    assert abs(weights.mean()-mass)<.004 and abs((weights*u[:,0]).mean()-first)<.008
    # Size-biased reflection objective evaluated under the original Gaussian.
    v = rng.normal(size=(120000,33))
    med = 2*gammaincinv(17,.5)
    pdf = math.exp(16*math.log(med/2)-med/2-gammaln(17))/2
    exact = math.sqrt(2/math.pi)*4*med*pdf
    obs = abs(v[:,0])*abs(np.sum(v*v,axis=1)-med)
    assert abs(obs.mean()-exact)<6*obs.std()/math.sqrt(len(obs))
    print('Coded cubic, directional identity and reflection objective verified')


def test_mixture(rng):
    # Numerical angular integration for a deliberately nonisotropic fit.
    X,y = generated(2,34092,n=180)
    s = build(X,y,'rows')
    m = 8192
    a = 2*np.pi*np.arange(m)/m
    U = np.c_[np.cos(a),np.sin(a)]
    j = np.full(m,s.N-1)
    f = np.exp(s.log_angular(j,U))
    x = s.a[-1]
    c = 1.+x/(1-x)*(s.f@s.e)**2
    k = s.tau[-1]*(np.arange(len(c))<s.real)
    weight = s.w*c/(s.d*np.sqrt(1-x)*(1-k*c)**1.5)
    assert abs(f.mean()-weight.sum())<1.e-9
    obs = s.draw_axes(np.full(60000,s.N-1),rng)
    ux = (U@s.e)**2
    assert abs(((obs@s.e)**2).mean()-f@ux/f.sum())<.009
    assert abs(((obs@s.e)**4).mean()-f@(ux**2)/f.sum())<.009
    # Check every accept/reject decision against the full log likelihood.
    for arm in ('dense','shift','sign','cheap','rows'):
        fit = build(X,y,arm)
        x,nfull,_ = fit.sample(1024,rng,verify=True)
        assert x.shape[0]>0
    # Chord lower bound includes negative displacements and varying signs.
    t = rng.normal(size=10000)
    L = .001+6*rng.random(len(t))
    delta = L*rng.uniform(-1,1,len(t))
    assert np.min((expit(t+delta)-expit(t))/delta-chord(t,L))>-1.e-9
    print('Angular quadrature, size-biased draw moments and all five exact arms verified')


def test_frames(rng):
    p = 8
    s = TwoFrames(p)
    t = s.t
    # Rebuild the design literally, independently of the grouped log likelihood.
    slopes = np.vstack((s.F,-s.F))*math.sqrt(p)
    X = np.c_[np.tile([1.]*4+[0.]*6,4*p),np.repeat(slopes,10,axis=0)]
    y = np.tile([1.,1.,1.,0.,1.,1.,1.,0.,0.,0.],4*p)
    v = X/np.sqrt(np.r_[t['h'],np.full(p,3*t['h'])])
    z = rng.normal(size=(80,p+1))
    offset = X[:,0]*math.log(3)
    p0 = expit(offset)
    ell = p*((np.logaddexp(0.,offset)-y*offset).sum()-
             np.logaddexp(0.,(offset+z@v.T)*(1-2*y)).sum(1))
    np.testing.assert_allclose(ell,logtarget(z,s.F,t),atol=1.e-10)
    cubic = p*((p0*(1-p0)*(1-2*p0))@((v@z.T)**3))
    np.testing.assert_allclose(cubic,-6*t['g']*z[:,0]*np.sum(z*z,axis=1),atol=1.e-10)
    D = p*v.T@((v*v).sum(1)[:,None]*v)/192
    assert abs(np.linalg.eigvalsh(D)[-1]-t['C'])<1.e-12
    np.testing.assert_allclose(s.f.T@(s.w[:,None]*s.f),np.eye(p+1),atol=1.e-12)
    u = np.vstack((np.eye(p+1),z/np.linalg.norm(z,axis=1)[:,None]))
    quartic = p*((u@v.T)**4).sum(1)/192
    np.testing.assert_allclose(quartic,t['C']*((u@s.f[:s.real].T)**4@s.w[:s.real]),atol=1.e-12)
    assert np.min(s.log_angular(np.zeros(len(u),dtype=int),u)-t['R']**4*quartic-
                  np.log(np.cosh(t['g']*t['R']**3*u[:,0])))>=-1.e-10
    # Adversarial directions for random hidden subspaces at equal observable projection.
    for p in (8,32,128):
        s = TwoFrames(p)
        for m in (p,p//2):
            Q,_ = np.linalg.qr(rng.normal(size=(p,m)))
            proj = Q@Q.T
            j = np.argmax(np.diag(proj))
            w = proj[:,j]/np.sqrt(proj[j,j])
            y = rng.normal(size=p)@(np.eye(p)-proj)
            y /= max(1.,np.linalg.norm(y)/np.sqrt(p-m+1))
            w *= 1. if y[j]>=0 else -1.
            z = np.r_[.4,y+math.sqrt(m)*w]
            gain = logtarget(z[None,:],s.F,s.t)[0]+z@z/2
            assert np.linalg.norm(z)<s.t['R']
            assert gain>=z[j+1]**4/(1620*p)-.4**2/6-1.e-8
        x,_,slack = s.sample(128,rng)
        assert slack>-1.e-8 and len(x)>90
    print('Grouped likelihood, quartic weights, envelope and adversarial directions verified')


def test_beta(rng):
    # Scalar bounds over a much wider logit range than the typical set.
    for p in (4,8,32):
        for fit in (ProductBeta(p),Lifted(basis(p)),Lifted(simplex(p))):
            gap = fit.gap(np.r_[math.log(3),np.linspace(-18.,18.,1601)])
            assert abs(gap[0])<1.e-9 and gap.min()>-1.e-9
            x,slack = fit.sample(512,rng)
            assert len(x)>400 and slack>-1.e-8
        s = Lifted(simplex(p))
        # Verify the Gaussian compensation on independent, off-proposal vectors.
        b = rng.uniform(-5.,5.,500)
        y = rng.normal(size=(500,p+1))*6.
        w = y@s.Q
        v = y-w@s.Q.T
        grad = s.shape(b)[:,None]/(2*s.scale)*np.tanh((w@s.Q.T)/(2*s.scale))
        L = s.shape(b)/(4*s.scale**2)
        U = lambda t: s.shape(b)*np.log(np.cosh(t/(2*s.scale))).sum(1)
        assert np.min(U(y-v)+(grad*v).sum(1)+L*(v*v).sum(1)/2-U(y))>-1.e-9
    for name in ('beta.csv','lifted.csv'):
        table = rows(name)
        assert len(table)==(6 if name=='beta.csv' else 12)
        for r in table:
            p = int(r['p'])
            fit = (ProductBeta(p) if name=='beta.csv' else
                   Lifted((basis if r['frame']=='basis' else simplex)(p)))
            assert abs(fit.floor-float(r['floor']))<1.e-8
            assert float(r['min_slack'])>-1.e-8
            assert binom.cdf(int(r['outputs']),int(r['N']),fit.floor)>1.e-9
    print('Beta envelopes, Gaussian compensation and all 18 control records verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    start = process_time()
    rng = np.random.default_rng(763820)
    audit_results()
    check_issue(rng)
    test_mixture(rng)
    test_frames(rng)
    test_beta(rng)
    print(f'PASS in {process_time()-start:.3f} CPU seconds after imports')
