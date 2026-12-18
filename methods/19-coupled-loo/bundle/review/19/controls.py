"""Simultaneous LOO controls using only full posterior draws and exact scores.

The monomial basis is common to all observations. The matrix solve follows
the formal order of the coefficient of each input monomial, not just its degree.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS',
          'NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
from math import factorial, prod
from pathlib import Path
import sys
import numpy as np
from scipy.special import expit

ROOT = Path(__file__).resolve().parents[3]
OLD = ROOT/'tensor-cuts/explorations/frontier/06'
sys.path.insert(1,str(OLD))
from sampler import Experiment, fit
from study import synthetic, wells
from predict import probabilities


def full_draws(e, total, seed):
    """Repair the full-only comparator when an early tail candidate wins."""
    assert e.method == 'full'
    reported, z = e.run(total, seed, archive=True)
    for t, patch in e.archive[1].items():
        z[t] = patch[-1]
    np.testing.assert_allclose(z.mean(0), reported[-1], rtol=0., atol=1e-10)
    return z


class Center:
    """Shared data of the reference posterior in whitened coordinates."""
    def __init__(self, data, e=None):
        X,y,prec = data
        self.n,self.d = X.shape
        self.y = y
        if e is None:
            theta,root,self.g,self.t,self.p,_,self.passes = fit(X,y,prec)
            self.u = X @ root
        else:
            self.g,self.passes = e.g,e.passes
            self.t,self.p,self.u = e.t[:-1],e.p[:-1],e.U[:-1]
        self.a = self.u*(1-2*y[:,None])
        self.q = abs(self.p-y)
        self.logp = -np.logaddexp(0., self.t*(1-2*y))
        self.w = self.p*(1-self.p)
        self.s = self.a*self.q[:,None]

    def grad(self,z):
        delta = self.u@z
        return z+self.g+self.u.T@(expit(self.t+delta)-self.p-self.w*delta)


def monomials(x,indices):
    """All x^alpha with row samples x and column multi-indices."""
    table = np.ones((len(x),len(indices)))
    for j in range(x.shape[1]):
        k = indices[:,j]
        xp = np.ones((len(x),k.max()+1))
        for r in range(1,k.max()+1):
            xp[:,r] = xp[:,r-1]*x[:,j]
        table *= xp[:,k]
    return table


def compositions(d,n):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(d-1,n-i):
                yield (i,*rest)


class Stein:
    """Compute one reusable triangular Gaussian Stein inverse through order K."""
    def __init__(self, c, K):
        self.c,self.K = c,K
        d = c.d
        mon = [a for k in range(K+2) for a in compositions(d,k)]
        ix = {a:i for i,a in enumerate(mon)}
        ids = np.array(mon)
        deg = ids.sum(1)
        m = len(mon)
        basis = ids[1:np.sum(deg<=K)]
        self.ids = ids
        self.F = monomials(c.a,basis)*(c.q[:,None]/np.array(
            [prod(factorial(k) for k in a) for a in basis]))
        eye = np.eye(d,dtype=int)

        # Identity x.B-div B = x^alpha - E_N[x^alpha].  Columns of
        # inv are polynomial vector fields, stored as (coordinate, degree index).
        inv = np.zeros((d,m,m))
        const = np.zeros(m)
        const[0] = 1.
        div = np.zeros((m,d,m))
        for l,alpha in enumerate(ids[1:],1):
            k = deg[l]
            for j in np.flatnonzero(alpha):
                beta = ix[tuple(alpha-eye[j])]
                inv[j,beta,l] += alpha[j]/k
                div[beta,j,l] = alpha[j]
                if alpha[j] > 1:
                    a = ix[tuple(alpha-2*eye[j])]
                    weight = alpha[j]*(alpha[j]-1)/k
                    inv[:,:,l] += weight*inv[:,:,a]
                    const[l] += weight*const[a]

        # Gradient = z + sum_{r>=1} G_r(z).  G_1 includes the nonzero
        # centering error. G_K is needed for the unweighted full mean.
        grad = [None]
        cp = [c.p]
        for k in range(1,K+2):
            cp.append((cp[-1]-sum(cp[j]*cp[k-1-j] for j in range(k)))/k)
        for r in range(1,K+1):
            rows = ids[deg==r+1]
            mult = np.array([factorial(r+1)/prod(factorial(k) for k in a) for a in rows])
            coeff = c.u.T @ (monomials(c.u,rows)*cp[r+1][:,None])*mult
            gmul = np.zeros((m,d,m))
            if r==1:
                for l in range(m):
                    gmul[l,:,l] = c.g
            for l in np.flatnonzero(deg<=K-r):
                loc = [ix[tuple(beta+ids[l])] for beta in rows]
                gmul[loc,:,l] += coeff.T
            grad.append(gmul.reshape(m,-1))

        # Columns: z_j, then [z^alpha, z*z^alpha] for each alpha.
        p = d+(1+d)*len(basis)
        rhs = np.zeros((K+1,m,p))
        for j in range(d):
            rhs[0,ix[tuple(eye[j])],j] = 1.
        for l,alpha in enumerate(basis):
            off = d+l*(d+1)
            rhs[sum(alpha),ix[tuple(alpha)],off] = 1.
            for j in range(d):
                rhs[sum(alpha),ix[tuple(alpha+eye[j])],off+1+j] = 1.
        self.B = np.zeros((d*m,p))
        self.constants = np.zeros(p)
        for r in range(K+1):
            assert not np.any(rhs[r,deg>r+1])
            self.constants += const @ rhs[r]
            b = inv.reshape(d*m,m) @ rhs[r]
            self.B += b
            for k in range(1,K-r+1):
                rhs[r+k] -= grad[k] @ b
        self.div = div.reshape(m,d*m) @ self.B
        self.B = self.B.reshape(d,m,p)
        self.mu,self.u,self.v = self.unpack(self.constants)
        self.b = 1+self.u
        if self.b.min() <= 0:
            raise ValueError('nonpositive series center')

    def unpack(self,col):
        d = self.c.d
        uv = self.F @ col[d:].reshape(-1,d+1)
        return col[:d],uv[:,0],uv[:,1:]

    def unbiased_moments(self,z):
        c = self.c
        x = np.prod(z**self.ids,axis=1)
        field = np.einsum('j,jmp->mp',c.grad(z),self.B)
        m,u,v = self.unpack(x @ (field-self.div))
        direct = c.q*np.expm1(c.a@z)
        return z-m, direct-u, direct[:,None]*z-v

    def deterministic(self):
        return ((self.v-self.u[:,None]*self.mu)/self.b[:,None],
                self.c.logp-np.log1p(self.u))

    def estimate(self,z,depth):
        # Each replicate takes one numerator draw and N>=1 independent
        # denominator draws. Use the same powers across all scores and means.
        c = self.c
        delta = np.zeros_like(c.u)
        logs = np.zeros(c.n)
        j = 0
        for n in depth:
            mu,_,v = self.unbiased_moments(z[j])
            j += 1
            r = np.ones(c.n)
            l = np.zeros(c.n)
            term = np.ones(c.n)
            for k in range(1,n+1):
                _,u,_ = self.unbiased_moments(z[j])
                j += 1
                term *= (1 if k==1 else 2)*(self.u-u)/self.b
                r += term
                l += term/k
            delta += (v*r[:,None]+(r-self.b)[:,None]*mu)/self.b[:,None]
            logs += l
        assert j == len(z)
        return (delta/len(depth), c.logp-np.log1p(self.u)+logs/len(depth))
