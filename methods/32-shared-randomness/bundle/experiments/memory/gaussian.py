"""Optimal sparse conditional Gaussian proposals and dual certificates.

Use normalized coordinates B with Sigma=B B'. A is a sparse lower triangular
precision factor of q. Each row may use the target coordinate and its parents.
"""
import os
for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[var]='1'
import numpy as np
from math import log,sqrt

def band(n,b):
    return [list(range(max(0,i-b),i)) for i in range(n)]

def mask(P):
    return np.array([(i,j) for i,a in enumerate(P) for j in [*a,i]],int).T

def vecchia(C,P):
    """Normalized residuals of the Gaussian row-wise conditional distributions."""
    L=np.zeros_like(C)
    for i,parents in enumerate(P):
        assert len(set(parents))==len(parents) and all(0<=j<i for j in parents)
        L[i,i]=1.
        if parents:
            L[i,parents]=-np.linalg.solve(C[np.ix_(parents,parents)],C[parents,i])
        L[i,:]/=np.sqrt(L[i,:i+1]@C[i,:i+1])
    return L

def eval_F(A,B,alpha):
    """Exact population D_alpha for these two Gaussian laws, up to float."""
    R=A@B
    n=len(B)
    e=np.linalg.eigvalsh(R.T@R)
    assert e[0]>0
    z=e-1
    if alpha==1:
        return .5*(z-np.log1p(z)).sum()
    if alpha==np.inf:
        return np.inf if z[-1]>1.e-11 else -.5*np.log(e).sum()
    if z[-1]*(alpha-1)>=1:
        return np.inf
    return -.5*(np.log1p(z)+np.log1p(-(alpha-1)*z)/(alpha-1)).sum()

def normalized(A,B):
    return A/np.linalg.svd(A@B,compute_uv=False)[0]

def rescale(A,B,alpha):
    """Genuinely optimized global rescaling of a fixed factor."""
    e=np.linalg.eigvalsh((A@B).T@(A@B))
    if alpha==np.inf:
        return normalized(A,B)
    lo,hi=0.,alpha/((alpha-1)*e[-1])
    for _ in range(54):
        scale=(lo+hi)*.5
        den=alpha-(alpha-1)*scale*e
        if den.min()<=0 or np.mean(scale*e/den)>1.:
            hi=scale
        else:
            lo=scale
    return A*np.sqrt(lo)

def oracle(A,B,I,J,alpha,hess):
    n=len(B)
    D=np.diag(A)
    if D.min()<=0:
        return np.inf,None,None
    R=A@B
    K=np.eye(n)+(alpha-1)*(np.eye(n)-R.T@R)
    try:
        H=np.linalg.cholesky(K)
    except np.linalg.LinAlgError:
        return np.inf,None,None
    f=-np.log(R.diagonal()).sum()-np.log(H.diagonal()).sum()/(alpha-1)
    if not hess:
        return f,None,None
    tmp=np.linalg.solve(H,B.T)
    T=tmp.T@tmp
    U=A@T
    V=U@A.T
    g=U[I,J]-(I==J)/D[I]
    c=I[:,None]
    r=J[:,None]
    M=((c==I)+(alpha-1)*V[c,I])*T[r,J]
    M+=(alpha-1)*U[c,J]*U[I,r]
    M[np.diag_indices(len(I))]+=(I==J)/D[I]**2
    return f,g,.5*(M+M.T)

def fit(B,P,alpha,diag_only=False,tol=3e-13):
    """Reference Newton solver. Dense Hessian in the free factor parameters."""
    A=vecchia(B@B.T,P)
    idx=mask(P)
    I,J=idx
    if diag_only:
        base=A.copy()
        eye=np.eye(len(B))
        W=eye[I]*base[I,J,None]
    stages=[]
    cur=1.
    while cur<alpha:
        cur=min(2*cur,alpha)
        stages.append(cur)
    count=0
    for a in stages:
        A=rescale(A,B,a)
        for it in range(65):
            count+=1
            f,g,H=oracle(A,B,I,J,a,True)
            assert np.isfinite(f)
            if diag_only:
                v=W@np.linalg.solve(W.T@H@W,-W.T@g)
            else:
                v=np.linalg.solve(H,-g)
            diff=-(v@g)
            if diff<tol:
                break
            step=1.
            for ls in range(52):
                Y=A.copy()
                Y[I,J]+=step*v
                h=oracle(Y,B,I,J,a,False)[0]
                if h<=f-.05*step*diff+1.e-14*max(1.,abs(f)):
                    A=Y
                    break
                step*=.5
            else:
                if diff>1e-8:
                    raise RuntimeError(('line search',a,it,f,diff))
                break
            if step<1.e-5 and diff<1.e-7:
                break
        else:
            raise RuntimeError(('max iterations',a,diff))
    return A,count

def dual(A,B,P,alpha):
    """Variational lower certificate for every conditional density on P.

    At the output A use the tilted Gaussian as the trial distribution.
    Also return the order-infinity lower certificate, using the same trial.
    """
    R=A@B
    n=len(A)
    M=np.eye(n)+(alpha-1)*(np.eye(n)-R.T@R)
    T=np.linalg.inv(M)
    T=.5*(T+T.T)
    cov=B@T@B.T
    W=vecchia(cov,P)
    cond=-np.log((W@B).diagonal()).sum()
    s,ld=np.linalg.slogdet(T)
    assert s>0
    tr=np.trace(T)
    finite=cond+(ld+alpha*(n-tr))/(2*(alpha-1))
    # Rescale auxiliary covariance to trace n for a tighter infinite-order bound.
    infinity=cond+n*.5*np.log(n/tr)
    return finite,infinity

def spiked(n,beta):
    return np.linalg.cholesky(np.eye(n)+(beta/n)*np.ones((n,n)))

def moving(n,a):
    return np.eye(n)+a*np.eye(n,k=-1)

def best_product(n,beta):
    v=n-(n+1)*beta
    D=np.hypot(v,np.sqrt(8*n*beta))
    z=2*beta/(D+v) if v>=0 else (D-v)/(4*n)
    return 1+z

def critical(n,b,u=0.):
    """Sparse near-optimum for beta=1+u/r."""
    r=np.sqrt(n/(b+.5))
    c=(u+np.hypot(u,4.))/8.
    factor=c/(r*(b+.5))
    A=np.eye(n)*(1-.5*factor)
    for j in range(1,b+1):
        A-=factor*np.eye(n,k=-j)
    return A
