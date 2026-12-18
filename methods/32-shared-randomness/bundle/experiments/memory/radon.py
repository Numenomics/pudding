"""Apply a Gaussian test witness to the conditional county-effect posterior."""
from gaussian import np
import csv
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'tensor-cuts/explorations/methods/02'))
from model import load
from reference import global_law

def basis(p,s):
    L,m,V=global_law(p,s[None,:])
    n,t,u,y,z,r=p.T
    D=np.stack([n,t,t,u],axis=1).reshape(len(p),2,2)/s[0]**2
    W=np.diag(1./s[1:]**2)
    D+=W
    root=np.linalg.cholesky(D)
    U=np.linalg.solve(root,W@np.linalg.cholesky(V[0])).reshape(-1,2)
    return U,D,V[0]

def witness(k,x,bag):
    # k contains the two spikes. Align a trial Gaussian with the larger one.
    # Grouping the largest leverages together minimizes the log sum by majorization.
    groups=np.add.reduceat(-np.sort(-x),np.arange(0,len(x),bag))
    def slope(a):
        return .5/(1+a)+.5*np.sum(groups/(1+a*groups))-1/(1+k[0])
    lo=0.
    hi=1.
    while slope(hi)>0:
        hi*=2.
    for _ in range(64):
        mid=(lo+hi)*.5
        if slope(mid)>0:lo=mid
        else:hi=mid
    a=lo
    L=.5*(np.log1p(a)+np.log1p(a*groups).sum())-a/(1+k[0])
    L+=np.sum(k/(1+k)-np.log1p(k))
    return max(0.,L),a

def stats(p,s):
    U,D,V=basis(p,s)
    v,g,o=np.linalg.svd(U,full_matrices=False)
    k=g*g
    group=(v[:,0]**2).reshape(-1,2).sum(1)
    assert abs(group.sum()-1)<1e-10
    return k,group

def main():
    with open('radon.csv','w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow("data noise intercept slope groups_per_block beta1 beta2 mass trial_var log_bound ess_ceiling one_channel_ess".split())
        for name,t in (('mn',[.72,.324,.255]),('all',[.902,.517,.377])):
            p=load(name)
            for factor in (.1,.5,1.,1.5,2.):
                s=np.multiply(t,[1.,1.,factor])
                k,x=stats(p,s)
                for b in (1,2,4,8,16):
                    L,a=witness(k,x,b)
                    achieved=np.sqrt(max(0.,1-k[1]**2))
                    out.writerow([name,*s,b,*k,max(x),1+a,L,np.exp(-L),achieved])
                    if factor==1:
                        print(name,b,'spikes',*k,'product cap',np.exp(-L),'one channel',achieved)
if __name__=="__main__":
    main()
