"""One-thread matched-input study. See README for the full cost model."""
from controls import (ROOT, Center, Stein, Experiment, probabilities, synthetic,
                      wells, np, expit, full_draws)
import csv
import time
import sys
import json
import zipfile
from pathlib import Path


def nes():
    path = ROOT/'apin/upstream/posteriordb/posterior_database/data/data/nes_logit_data.json.zip'
    with zipfile.ZipFile(path) as f:
        data = json.loads(f.read(f.namelist()[0]))
    y = np.array(data['vote'],dtype=float)
    return np.column_stack([np.ones(len(y)),np.array(data['income'])-3]),y,.1


def grid(d,q):
    x,w = np.polynomial.hermite.hermgauss(q)
    ids = np.indices((q,)*d).reshape(d,-1).T
    return np.sqrt(2)*x[ids],np.prod(w[ids],1)/np.pi**(d/2)


def quad(c,q):
    """Stabilized Gauss-Hermite integration, all tilts on the same grid."""
    z,w = grid(c.d,q)
    s = np.zeros(c.n)
    num = np.zeros((c.n,c.d))
    m = np.zeros(c.d)
    den = 0.
    for j in range(0,len(z),128):
        b = z[j:j+128]
        a = c.a @ b.T
        dw = c.q[:,None]*np.expm1(a)
        r = (np.log1p(dw)-c.q[:,None]*a-.5*c.w[:,None]*a*a).sum(0)
        mass = w[j:j+len(b)]*np.exp(-r-b@c.g)
        m += mass @ b
        den += mass.sum()
        s += dw @ mass
        num += dw @ (mass[:,None]*b)
    return (num-s[:,None]*(m/den))/(den+s[:,None]),c.logp-np.log1p(s/den)


def refits(data,c,order=12):
    """Individually refit and integrate at independent centers, direct raw losses."""
    from sampler import fit
    X,y,prec = data
    theta0,L0,*_ = fit(X,y,prec)
    z,w = grid(c.d,order)
    out = np.empty((len(y)+1,c.d))
    score = np.empty(len(y))
    # Equal design-label pairs give identical refits.
    ids,inv = np.unique(np.column_stack([X,y]),axis=0,return_index=True,
                        return_inverse=True)[1:]
    for i in [*ids,-1]:
        keep = np.arange(len(y)) != i
        a,b = X[keep],y[keep]
        center,root,*_ = fit(a,b,prec)
        theta = center+z@root.T
        loss = .5*prec*(theta**2).sum(1)
        for k in range(0,len(z),128):
            h = theta[k:k+128]@a.T
            loss[k:k+len(h)] += np.logaddexp(0.,h).sum(1)-h@b
        ratio = (z*z).sum(1)/2-loss
        mass = w*np.exp(ratio-ratio.max())
        mass /= mass.sum()
        out[i] = np.linalg.solve(L0,mass@theta-theta0)
        if i >= 0:
            score[i] = np.log(mass@expit((2*y[i]-1)*(theta@X[i])))
    return out[ids[inv]]-out[-1],score[ids[inv]]


def psis_block(w):
    # Zhang-Stephens fit as in the repository's Aegis-ABI routine, vectorized.
    # All rows in the fixtures have non-tied, nondegenerate tails.
    n,S = w.shape
    m = int(np.ceil(min(S/5,3*np.sqrt(S))))
    ii = np.argpartition(w,-m-1,axis=1)[:,-m-1:]
    tail = np.take_along_axis(w,ii,1)
    order = np.argsort(tail,axis=1)
    tail = np.take_along_axis(tail,order,1)
    ix = np.take_along_axis(ii,order[:,1:],1)
    x = tail[:,1:]-tail[:,:1]
    scale = x[:,[-1]]
    assert (x>0).all()
    u = x/scale
    L = 30+int(np.sqrt(m))
    b = 1+(1-np.sqrt(L/(np.arange(L)+.5)))/(3*u[:,[int(m/4+.5)-1]])
    k = np.log1p(-b[:,:,None]*u[:,None,:]).mean(2)
    ll = m*(np.log(-b/k)-k-1)
    weights = np.exp(ll-ll.max(1,keepdims=True))
    bh = (b*weights).sum(1,keepdims=True)/weights.sum(1,keepdims=True)
    kh = np.log1p(-bh*u).mean(1,keepdims=True)
    sigma = -kh/bh*scale
    kh = (m*kh+5)/(m+10)
    fitted = tail[:,:1]+sigma*np.expm1(-kh*np.log1p(-(np.arange(m)+.5)/m))/kh
    out = w.copy()
    np.put_along_axis(out,ix,np.minimum(fitted,tail[:,[-1]]),axis=1)
    return out/out.sum(1,keepdims=True),kh.ravel()


def importance(c,z,psis):
    # Exploit repeated design–label pairs, including NES's ten unique types.
    _,ids,inv = np.unique(np.column_stack([c.a,c.q]),axis=0,return_index=True,
                         return_inverse=True)
    out = np.empty((len(ids),c.d))
    score = np.empty(len(ids))
    maxk = -np.inf
    for j in range(0,len(ids),96):
        i = ids[j:j+96]
        w = 1+c.q[i,None]*np.expm1(c.a[i]@z.T)
        if psis:
            alpha,kh = psis_block(w)
            maxk = max(maxk,kh.max())
        else:
            alpha = w/w.sum(1,keepdims=True)
        out[j:j+len(i)] = alpha@z-z.mean(0)
        score[j:j+len(i)] = c.logp[i]+np.log((alpha/w).sum(1))
    return (out[inv],score[inv]),(maxk if psis else '')


def is2(c,z):
    mu = z.mean(0)
    second = z.T@z/len(z)
    third = np.einsum('ni,nj,nk->ijk',z,z,z)/len(z)
    w = c.q/2
    u = c.s@mu+w*np.sum((c.u@second)*c.u,axis=1)
    v = c.s@second+w[:,None]*np.einsum('ni,nj,ijk->nk',c.u,c.u,third)
    return (v-u[:,None]*mu)/(1+u[:,None]),c.logp-np.log1p(u)


def measure(data,method,S,seed):
    start = time.perf_counter()
    setup = None
    samples = kmax = proposals = exceptions = splits = ''
    frames = ''
    if method.startswith(('GH','det','refit')):
        c = Center(data)
        if method.startswith('GH'):
            setup = time.perf_counter()
            result = quad(c,int(method[2:]))
        elif method.startswith('det'):
            st = Stein(c,int(method[3:]))
            setup = time.perf_counter()
            result = st.deterministic()
        else:
            setup = time.perf_counter()
            result = refits(data,c,int(method[5:]))
    elif method in ('shift','affine'):
        e = Experiment(*data,method)
        setup = time.perf_counter()
        x,_ = e.run(S,seed,archive=True)
        p = probabilities(e,730000+seed)
        if (p<=0).any() or (p>1).any():
            raise ValueError('invalid predicted probability')
        result = x[:-1]-x[-1],np.log(p)
        samples = S
        splits = e.counts['split_frames']
        proposals,exceptions = e.counts['candidates'],e.counts['exceptions']
    else:
        e = Experiment(*data,'full')
        c = Center(data,e)
        if method.startswith('cv'):
            K,M = map(int,method[2:].split('x'))
            st = Stein(c,K)
            setup = time.perf_counter()
            depth = np.random.default_rng(seed+128901).geometric(.5,size=M)
            frames = M
            samples = int(M+depth.sum())
            z = full_draws(e,samples,seed)
            result = st.estimate(z,depth)
        else:
            setup = time.perf_counter()
            samples = S
            z = full_draws(e,S,seed)
            if method == 'IS2':
                result = is2(c,z)
            else:
                assert method in ('PSIS','SNIS')
                result,kmax = importance(c,z,method=='PSIS')
        proposals,exceptions = e.counts['candidates'],e.counts['exceptions']
    end = time.perf_counter()
    assert all(np.isfinite(v).all() for v in result)
    return result,dict(ms=1000*(end-start),setup=1000*(setup-start),draws=samples,
                       candidates=proposals,scans=exceptions,split=splits,kmax=kmax,
                       replicas=frames)


def error(result,ref):
    a,b = [u-v for u,v in zip(result,ref)]
    return dict(effect=np.sqrt(np.mean(a*a)),point=np.sqrt(np.mean(b*b)),
                total=b.sum(),max_effect=abs(a).max(),max_point=abs(b).max())


def run():
    path = Path(__file__).parent
    fields = ('fixture method seed status n d hmax ms setup draws candidates scans split '
              'kmax replicas effect point total max_effect max_point').split()
    with (path/'trials.csv').open('w',newline='') as f:
        writer = csv.DictWriter(f,fieldnames=fields,lineterminator='\n')
        writer.writeheader()
        for name,data,high,low in [('wells',wells(),26,18),('nes',nes(),24,16),
                                    ('sim',synthetic(800,3),16,12),
                                    ('spike',synthetic(1000,3,spike=10),24,18)]:
            c = Center(data)
            start = time.perf_counter()
            ref = quad(c,high)
            print(name,'reference',high,'ms',1000*(time.perf_counter()-start),
                  'total',ref[1].sum(),'vs',low,error(quad(c,low),ref),flush=True)
            meta = dict(fixture=name,n=c.n,d=c.d,hmax=np.linalg.norm(c.u,axis=1).max())
            methods = ['affine','shift','IS2','SNIS','PSIS','det1','det2','det4','det6',
                       'cv4x1','cv4x16','GH5','GH9']
            if name in ('wells','nes'):
                methods += ['cv6x16','refit10']
            for rep in range(20):
                seed = 95931+rep
                for method in np.random.default_rng(seed+9762).permutation(methods):
                    if (method in ('refit10',) and rep>0
                        or method=='PSIS' and rep>=8 or method=='det6' and rep>=8):
                        continue
                    tic = time.perf_counter()
                    row = dict(**meta,method=method,seed=seed)
                    try:
                        result,t = measure(data,method,2048,seed)
                        row.update(**t,**error(result,ref),status='ok')
                    except ValueError as ex:
                        row.update(ms=1000*(time.perf_counter()-tic),status=str(ex))
                    writer.writerow(row)
                f.flush()
            print(name,'finished',flush=True)


if __name__ == '__main__':
    run()
