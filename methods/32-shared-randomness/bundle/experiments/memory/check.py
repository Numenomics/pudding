"""Independent finite tests for sparse conditionals and product mixtures."""
from gaussian import (np,mask,fit,oracle,eval_F,dual,spiked,band,vecchia,best_product)
from study import exact_memory
from radon import load,basis,stats,witness
from labels import build
from pathlib import Path
import math
import csv

def rows(name):
    with open(name+'.csv') as f:
        return list(csv.DictReader(f))

def finite():
    rng=np.random.default_rng(515)
    for n in (4,7,10):
        for k in range(10):
            U=rng.normal(size=(n,n))
            B=np.linalg.cholesky(np.eye(n)+U@U.T/n)
            P=[np.where(rng.random(i)<.35)[0].tolist() for i in range(n)]
            a=(1.15,2.,4.)[k%3]
            A,_=fit(B,P,a,tol=1.e-14)
            # Directly integrate the Gaussian exponent in original coordinates.
            C=B@B.T
            H=a*np.linalg.inv(C)+(1-a)*A.T@A
            f=(-a*np.linalg.slogdet(C)[1]/2+(1-a)*np.log(A.diagonal()).sum()
               -.5*np.linalg.slogdet(H)[1])/(a-1)
            assert abs(f-eval_F(A,B,a))<2e-10
            assert abs(f-dual(A,B,P,a)[0])<2e-10
            np.testing.assert_allclose(vecchia(np.linalg.inv(H),P),A,atol=2e-6)
            # Test a nonstationary point, to catch gradients that just return zero.
            I,J=mask(P)
            T=A*.97
            Δ=np.zeros_like(A)
            Δ[I,J]=rng.normal(size=len(I))
            Δ/=np.linalg.norm(Δ)
            _,g,h=oracle(T,B,I,J,a,True)
            e=1.e-6
            f1,g1,_=oracle(T+e*Δ,B,I,J,a,True)
            f0,g0,_=oracle(T-e*Δ,B,I,J,a,True)
            assert abs((f1-f0)/(2*e)-g@Δ[I,J])<2.e-7
            np.testing.assert_allclose((g1-g0)/(2*e),h@Δ[I,J],atol=5.e-7,rtol=3.e-7)
    for n in (2,4,10,20):
        for beta in (.25,1.,2.,8.):
            A,_=fit(spiked(n,beta),band(n,0),2.,tol=1.e-14)
            np.testing.assert_allclose(A.diagonal()**-2,best_product(n,beta),atol=2.e-6)
    r=rows('comparison')
    assert len(r)==240 and max(abs(float(j['gap'])) for j in r)<1.e-10
    for j in r:
        v=[float(j[k]) for k in ('kl','global_scale','row_scale','fitted','dual')]
        assert all(y<=x+1e-10 for x,y in zip(v,v[1:]))
    for j in rows('infinite'):
        assert float(j['primal'])>=float(j['dual'])-1.e-11
    r=rows('pilot')
    for j in r:
        x=float(j['empirical'])
        assert abs(float(j['ratio'])-x/float(j['ess']))<1e-11
        assert abs(x-float(j['mean_weight'])**2/float(j['estimate_second']))<1e-11
    assert len(r)==2080
    assert abs(np.median([float(j['ratio']) for j in r if (j['M'],j['n'])==('4096','4194304')])-16.45964)<1e-5
    print("30 arbitrary graph tilted/regression/finite-difference checks, 16 diagonal optima, 240 saved fits and 2080 pilots")
    print("MA exact rational comparisons",*(float(x) for x in exact_memory()))

def verify_radon():
    for name,s in (('mn',[.72,.324,.255]),('all',[.902,.517,.377])):
        p=load(name)
        s=np.array(s)
        U,_,_=basis(p,s)
        k,x=stats(p,s)
        e,V=np.linalg.eigh(U@U.T)
        np.testing.assert_allclose(e[:-3:-1],k,rtol=2e-12)
        n=len(U)
        C=np.eye(n)+U@U.T
        for b in (1,4,16):
            val,t=witness(k,x,b)
            ids=np.argsort(-x)
            T=np.eye(n)+t*np.outer(V[:,-1],V[:,-1])
            f=sum(np.linalg.slogdet(T[np.ix_(ii,ii)])[1]
                  for ii in [np.ravel(np.c_[2*j,2*j+1]) for j in np.array_split(ids,np.arange(b,len(ids),b))])
            S=np.linalg.solve(C,T)
            L=.5*(f-np.linalg.slogdet(C)[1]+np.linalg.slogdet(S)[1])+n-np.trace(S)
            assert abs(max(L,0)-val)<2e-9
    print("Six full matrix posterior tests agree with the rank-two calculation")

def verify_labels():
    r=rows('labels')
    assert len(r)==24
    for row in r:
        D=int(row['blocks'])
        order=2 if row['order']=='2' else 'inf'
        d,core,tail,intervals=build(D,order,row['level'])
        assert len(tail)+len(core)+1==int(row['labels'])
        assert d['guarantee']==float(row['guarantee'])
        assert d['guarantee']>(.999 if d['level']=='tight' else .5)
        points=np.linspace(-intervals[0][0],intervals[0][0],1201)
        ratio=sum(a*2*np.exp(points**2/8-(points-u)**2/2) for u,a in core)
        assert np.min(ratio)>=1.-2.e-13
        for j,(a,b,rho) in enumerate(intervals):
            u,v=tail[2*j+1]
            assert u>0
            x=np.linspace(a,b,21)
            if order=='inf':
                z=-math.log(2)-x*x/8+.5*(x-u)**2
            else:
                z=(math.log(b-a)-math.log(4*math.sqrt(2*math.pi))-x*x/4+.5*(x-u)**2)/2
            if v>1.e-280:
                logv=math.log(v)
            else:
                c2=.5 if order==2 else .25
                logv=-(c2-rho**2)*a*a*.5
                logv=logv-math.log(2) if order=='inf' else (logv+math.log((b-a)/(4*math.sqrt(2*math.pi))))/2
            assert np.max(z)<=logv+1.e-13*b*b+1.e-13
        assert abs(D*math.log(8)/2-d['cutoff']**2/16+20)<1e-11*D
    print("24 finite mixture designs, core and tail checks")
if __name__=="__main__":
    finite()
    verify_radon()
    verify_labels()
    print("PASS sparse Gaussian and label checks")
