"""Logistic rejection samplers, including a mixture for the quartic term.
Proof in README.md. Real-arithmetic algorithms tested with ordinary float64.
"""
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
import math
import sys
from pathlib import Path
import numpy as np
from scipy.special import expit, gammainc, gammaincc, gammaincinv, gammainccinv, gammaln, logsumexp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tensor-cuts/explorations/angular"))
from tilt import Angular, fit, gaussian_mass, coefficients
from global_fit import Global
from models import generated, mnist, model


def chord(t, length):
    """Minimum average logistic curvature over displacements of length <= length."""
    p = expit(-abs(t))
    # (sigmoid(abs(t)+length)-sigmoid(abs(t)))/length
    delta = -np.expm1(-length)
    return p*(1-p)*np.divide(delta, length, out=np.ones_like(delta), where=length>0)/(1-p*delta)


def logcosh(x):
    return np.logaddexp(x, -x) - math.log(2.)


def unit(x):
    return x / np.linalg.norm(x, axis=1)[:, None]


def local_weights(t, cap_proj, panels=32):
    factor = np.zeros(len(t))
    for j in range(panels):
        arg = np.maximum(0., abs(t)-cap_proj*((j+1)/panels))
        mx = expit(arg)*expit(-arg)
        factor += ((panels-j)**3-(panels-j-1)**3)*np.maximum(0., mx*(6*mx-1.))
    return factor*(8/panels**3)


def cubic(V, t, h):
    """Flatten symmetric matrices using Frobenius-isometric coordinates."""
    n,d = V.shape
    p = expit(t)
    dw = p*expit(-t)*(1-2*p)
    i,j = np.triu_indices(d)
    scale = np.where(i == j, 1., math.sqrt(2.))
    ell = 3/(d+2)*((h*dw)@V)
    T = np.zeros((d,len(i)))
    for k in range(0,n,512):
        sl = slice(k,k+512)
        U = V[sl]
        T += (U.T*dw[sl])@(U[:,i]*U[:,j])
    eye = np.eye(d)
    T -= (ell[:,None]*(i==j)+eye[:,i]*ell[j]+eye[:,j]*ell[i])/3
    T *= scale
    A = math.sqrt((1-1/d)*np.linalg.eigvalsh(T@T.T)[-1])/6 + 1.e-11
    return ell, A


class Fit(Angular):
    """All rejection arms use the same whitening, tangent, local bounds and cap."""
    def __init__(self, X, y, arm, trim=None, steps=8):
        self.arm = arm
        self.d = d = X.shape[1]
        self.center,self.B,self.V,self.t,self.g = fit(X,y,steps)
        self.setup = steps
        self.y = y
        self.v0 = np.logaddexp(0.,(1-2*y)*self.t).sum()
        self.cap = math.sqrt(d)+4.
        h = (self.V**2).sum(1)
        keep = np.ones(len(h),bool) if trim is None else h <= trim*np.median(h)
        if not np.all(keep):
            w = expit(self.t[keep])*expit(-self.t[keep])
            Xk = X[keep]
            self.B = np.linalg.cholesky(np.linalg.inv(Xk.T@(w[:,None]*Xk)))
            self.V = X@self.B
            self.g = self.V.T@(expit(self.t)-y)
        self.drop = int((~keep).sum())
        left = self.V[~keep]
        self.missing = np.linalg.eigvalsh(left.T@left)[-1]/8+1.e-11
        V = self.V[keep]
        t = self.t[keep]
        h = np.sum(V*V,axis=1)
        factor = local_weights(t,self.cap*np.sqrt(h))
        self.upper_fourth = np.linalg.eigvalsh(V.T@(h[:,None]*V))[-1]/576+1.e-11
        self.penalty = h@h/192+np.sum(left*left)/8
        self.L = math.log(2)*(d/2-1)+gammaln(d/2)
        if arm in ('dense','shift','sign'):
            q,ell,A,flat,B,_ = coefficients(V,t,factor)
            self.terms = q,ell,A,flat,B,self.penalty
            self.q,self.A,self.B4,self.ell = q,A,B,ell
            if arm != 'sign':
                self.configure(True,64)
                return
        else:
            H = V.T@((expit(t)*expit(-t))[:,None]*V)
            self.q = abs(np.linalg.eigvalsh(H-np.eye(d))).max()/2+1.e-11
            self.ell,self.A = cubic(V,t,h)
            D = V.T@((factor*h/192)[:,None]*V)
            lam,O = np.linalg.eigh(D)
            self.B4 = C = lam[-1]+1.e-11
            if arm == 'rows':
                # Unit vectors f_i and weights w_i with sum w_i f_i f_i' = I.
                active = (h>0)&(factor>0)
                self.f = np.vstack((V[active]/np.sqrt(h[active,None]),O.T))
                self.w = np.r_[factor[active]*h[active]**2/(192*C),1-lam/C]
                self.real = len(self.w)-d
                assert min(self.w)>=0.
                assert np.max(abs(self.f.T@(self.w[:,None]*self.f)-np.eye(d)))<1.e-10
            # Directional derivative bound independent of quartic and cubic.
            wc = chord(self.t, self.cap*np.linalg.norm(self.V,axis=1))
            self.chord = np.linalg.eigvalsh(self.V.T@(wc[:,None]*self.V))[0]-1.e-11
            if arm == 'cheap':
                self.terms = self.q,self.ell,self.A,0.,C,self.penalty
                self.configure(True,64)
                return
            assert arm == 'rows'
        self.prepare_sign()

    def bound(self,R):
        if R > self.cap:
            return None
        env = super().bound(R)
        if self.arm != 'cheap':
            return env
        slope = self.chord*R-np.linalg.norm(self.g)-1.e-11
        if slope<=0. or (env is not None and slope<=env[3]):
            return env
        Q = gammaincc(self.d,slope*R)
        if Q<=0.:
            return env
        edges = np.linspace(0,R,self.N+1)
        b = edges[1:]
        kap = b*(np.linalg.norm(self.g)+np.linalg.norm(self.ell)*b**2/6)
        c = self.q*b*b+self.A*b**3+self.B4*b**4+kap**2/(2*self.d)
        inside = gaussian_mass(self.d,np.ones(self.N),edges[:-1],b)+c
        tail = -R*R/2+c[-1]+slope*R+gammaln(self.d)-self.d*math.log(slope)+math.log(Q)
        lm = np.r_[inside,tail]
        return logsumexp(lm),edges,c,slope,Q,lm

    def inputs(self,N,rng):
        if self.arm in ('dense','shift','cheap'):
            z,m,lo,hi,inside = super().inputs(N,rng)
            lo -= np.sum(z*z,axis=1)*self.missing
            return z,m,lo,hi,inside
        return self.sign_inputs(N,rng)

    def log_density(self,z):
        out = []
        size = min(128, max(1, 500000//len(self.t)))
        for j in range(0,len(z),size):
            t = z[j:j+size]@self.V.T + self.t
            out.append(self.v0-np.logaddexp(0.,(1-2*self.y)*t).sum(axis=1))
        return np.concatenate(out) if out else np.array([])

    def prepare_sign(self):
        d = self.d
        self.rowmix = rows = self.arm == 'rows'
        self.Ax = np.linalg.norm(self.ell)/6
        self.e = -self.ell/(self.Ax*6) if self.Ax else np.eye(d)[0]
        self.G = np.linalg.norm(self.g)
        self.p = d/2+int(rows)
        if rows:
            self.cor2 = (self.f@self.e)**2
        # Fixed width shells. Reuse earlier shell masses for each possible cutoff.
        b = self.cap-np.arange(0.,self.cap-.01,.125)[::-1]
        edges = np.r_[0.,b]
        lm = gaussian_mass(d,np.ones(len(b)),edges[:-1],b)
        tau = self.B4*b**4/self.p if rows else np.zeros(len(b))
        eta = (self.Ax*b**3)**2/(2*self.p)
        # When eta is large, use log cosh(x) <= |x| <= 1/(2c)+c*x^2/2.
        a = np.minimum(eta,np.maximum(0.,.85-tau))
        excess = np.zeros(len(b))
        need = (eta>a)&(a>0)
        excess[need] = eta[need]/(2*a[need])
        base = self.q*b*b + self.G*b + self.A*b**3 + excess
        if not rows:
            base += self.B4*b**4
        mixture = []
        best = math.inf
        for j,r in enumerate(b):
            if tau[j] >= .85:
                break
            if rows:
                # determinant lemma, with W = I-a ee'.
                c = 1.+(a[j]/(1.-a[j]))*self.cor2
                t = np.ones_like(c)
                t[:self.real] -= tau[j]*c[:self.real]
                assert np.min(t)>0
                mass = self.w*c/(d*math.sqrt(1.-a[j])*t**1.5)
                norm = mass.sum()
                mixture.append(np.cumsum(mass)/norm)
                mixture[-1][-1] = 1.
            else:
                norm = 1/math.sqrt(1.-a[j])
            charge = base[j]+math.log(norm)
            lm[j] += charge
            if r < math.sqrt(d):
                continue
            s = (1-2*self.q)*r-3*(self.A+self.Ax)*r**2-4*self.B4*r**3-self.G
            s = max(s,r*getattr(self,'chord',0.)-self.G)-1.e-11
            if s<=0:
                continue
            Q = gammaincc(d,s*r)
            if Q<=0:
                continue
            tail = -.5*r*r + charge + s*r + gammaln(d)-d*math.log(s) + math.log(Q)
            mass = np.r_[lm[:j+1],tail]
            logU = logsumexp(mass)
            if logU<best:
                best = self.logU = logU
                self.N = j+1
                self.R,self.slope,self.Q = r,s,Q
                self.prob = np.exp(mass-logU)
        if not math.isfinite(best):
            raise ValueError('no valid sign envelope')
        self.edges = edges[:self.N+1]
        self.base,self.tau,self.a = base[:self.N],tau[:self.N],a[:self.N]
        self.cdf = mixture[:self.N]
        self.floor = math.exp(self.L-self.logU-self.penalty-self.q*d)

    def draw_axes(self,j,rng):
        """Draw unsigned directions. Each selected mixture row size-biases one normal."""
        a = self.a[j]
        b = 1/np.sqrt(1-a)-1
        g = rng.normal(size=(len(j),self.d))
        if self.rowmix:
            idx = np.empty(len(j),dtype=int)
            unif = rng.random(len(j))
            for k in np.unique(j):
                select = j==k
                idx[select] = np.searchsorted(self.cdf[k],unif[select])
            f = self.f[idx]
            v = f+(b*(f@self.e))[:,None]*self.e
            L = 1.-self.tau[j]*(idx<self.real)*np.sum(v*v,axis=1)
            v = unit(v)
            size_biased = np.sqrt(rng.chisquare(3,len(j))/L)*rng.choice([-1.,1.],len(j))
            g += (size_biased-np.sum(v*g,axis=1))[:,None]*v
        return unit(g+(b*(g@self.e))[:,None]*self.e)

    def log_angular(self,j,u):
        w = 1.-self.a[j]*(u@self.e)**2
        if not self.rowmix:
            return -self.p*np.log(w)
        result = np.empty(len(j))
        block = max(1,300000//len(self.w))
        for start in range(0,len(j),block):
            sl = slice(start,start+block)
            x = (u[sl]@self.f.T)**2
            y = self.tau[j[sl],None]*x
            y[:,self.real:] = 0.
            result[sl] = np.log((x*(w[sl,None]-y)**(-self.p))@self.w)
        return result

    def sign_inputs(self,N,rng):
        idx = rng.choice(self.N+1,p=self.prob,size=N)
        inside = idx<self.N
        j = np.minimum(idx,self.N-1)
        rad = np.empty(N)
        left,right = self.edges[idx[inside]]**2/2,self.edges[idx[inside]+1]**2/2
        upper = left>self.d/2
        x = np.where(upper,gammaincc(self.d/2,left),gammainc(self.d/2,left))
        y = np.where(upper,gammaincc(self.d/2,right),gammainc(self.d/2,right))
        t = rng.random(len(x))
        p = x*(1-t)+y*t
        rad[inside] = np.sqrt(2*np.where(upper,gammainccinv(self.d/2,p),gammaincinv(self.d/2,p)))
        rad[~inside] = gammainccinv(self.d,(1-rng.random((~inside).sum()))*self.Q)/self.slope
        u = self.draw_axes(j,rng)
        s = np.minimum(rad,self.R)
        b = self.Ax*s**3*(u@self.e)
        flip = np.where(rng.random(N)<expit(2*b),1.,-1.)
        u *= flip[:,None]
        b *= flip
        center = -.5*s*s+b-self.slope*(rad-s)
        env = center+self.base[j]+self.log_angular(j,u)-logcosh(b)
        common = center-s*(u@self.g)
        lower = common-(self.q+self.missing)*s*s-self.A*s**3-self.upper_fourth*s**4
        lower[~inside] = -np.inf
        upper = common+self.q*s*s+self.A*s**3+self.B4*s**4
        if not self.rowmix:
            assert np.min(env-upper)>-1.e-9
        else:
            upper = np.minimum(upper,env)
        return rad[:,None]*u,env,lower,upper,inside


class Shift(Global):
    """Existing shifted Gaussian proposal with local/tangent-safe squeeze."""
    def sample(self,n,rng,verify=False):
        s = self.src
        d,R,a = self.d,self.R,self.scale
        u = rng.normal(size=(n,d))
        tail = rng.random(n)<self.ptail
        z = self.mean+u/np.sqrt(a)+(u@self.unit)[:,None]*self.unit*(
            1/np.sqrt(a-self.beta)-1/np.sqrt(a))
        radius = gammainccinv(d,(1-rng.random(tail.sum()))*self.Q)/self.slope
        z[tail] = u[tail]*(radius/np.linalg.norm(u[tail],axis=1))[:,None]
        r = np.linalg.norm(z,axis=1)
        logU = np.where(tail,self.tangent-self.slope*(r-R),
             self.penalty-a*r*r/2-z@self.h+.5*self.beta*(z@self.unit)**2)
        active = tail|(r<=R)
        c = -r*r/2-z@s.g-r*r*(z@s.ell)/6
        upper = np.where(tail,logU,c+s.q*r*r+s.A*r**3+s.B4*r**4)
        lower = np.where(tail,-np.inf,c-(s.q+s.missing)*r*r-s.A*r**3-s.upper_fourth*r**4)
        assert np.min(logU[active]-upper[active],initial=0.)>-1.e-9
        cut = logU-rng.exponential(size=n)
        direct = active&(cut>lower)&(cut<=upper)
        keep = active&(cut<=lower)
        truth = s.log_density(z[direct])
        assert np.all(truth<=upper[direct]+1e-8) and np.all(truth>=lower[direct]-1.e-8)
        keep[direct] = truth>=cut[direct]
        if verify:
            full = s.log_density(z)
            assert np.all(full[active]<=upper[active]+1e-8) and np.all(full[active]>=lower[active]-1e-8)
            assert np.array_equal(keep,active&(full>=cut))
        return s.center+z[keep]@s.B.T,int(direct.sum()),int(tail.sum())


class IMH:
    """A cost reference only. Repeated states do not count as independent samples."""
    def __init__(self,X,y):
        self.center,self.B,self.V,self.t,self.g = fit(X,y,steps=8)
        w = expit(self.t)*expit(-self.t)
        self.mean = -self.g-.5*((w*(1-2*expit(self.t))*(self.V**2).sum(1))@self.V)
        self.y = y
        self.v0 = np.logaddexp(0.,(1-2*y)*self.t).sum()
        self.R = self.floor = float('nan')

    def sample(self,n,rng):
        x = self.mean+rng.normal(size=(n,len(self.mean)))
        score = Fit.log_density(self,x)+.5*np.sum((x-self.mean)**2,axis=1)
        cutoff = -rng.exponential(size=n)
        prev = 0
        jumps = 0
        for j in range(1,n):
            if score[j]-score[prev]>=cutoff[j]:
                prev = j
                jumps += 1
            else:
                x[j] = x[prev]
        self.moves = jumps
        return self.center+x@self.B.T,n,0


def build(X,y,arm,trim=None):
    if arm == 'imh':
        return IMH(X,y)
    src = Fit(X,y,arm,trim=trim)
    return Shift(src) if arm == 'shift' else src
