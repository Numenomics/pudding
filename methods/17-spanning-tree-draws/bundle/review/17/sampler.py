"""Dense complete graph reference implementations, ordinary floating point."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS",
            "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

from dataclasses import dataclass
from math import log, log1p, exp
import numpy as np
from scipy.linalg import cholesky, cho_solve


@dataclass
class Work:
    attempts: int = 0
    factors: int = 0
    solves: int = 0
    walks: int = 0
    points: int = 0
    matvecs: int = 0
    fallback: int = 0


class Complete:
    def __init__(self, n):
        self.n = n
        self.i, self.j = np.triu_indices(n, 1)
        self.m = len(self.i)

    def degrees(self, x, active=None):
        i, j = (self.i, self.j) if active is None else (self.i[active], self.j[active])
        return np.bincount(i, x, self.n) + np.bincount(j, x, self.n)

    def adjacency(self, x):
        a = np.zeros((self.n, self.n))
        a[self.i, self.j] = a[self.j, self.i] = x
        return a

    def summary(self, x, work, leverage=False, d=None):
        if d is None:
            d = self.degrees(x)
        mat = self.adjacency(x)
        np.fill_diagonal(mat, -d)
        f = cholesky(-mat[:-1, :-1].T, lower=True, overwrite_a=True, check_finite=False)
        work.factors += 1
        ld = 2*np.log(f.diagonal()).sum()
        if not leverage:
            return ld
        inv = np.zeros_like(mat)
        inv[:-1, :-1] = cho_solve((f, True), np.eye(self.n-1), check_finite=False)
        work.solves += 1
        diag = inv.diagonal()
        h = x*(diag[self.i] + diag[self.j] - 2*inv[self.i, self.j])
        if not (np.all(h > 0) and abs(h.sum()-(self.n-1)) < 1e-7*self.n):
            raise ArithmeticError("unstable grounded solve")
        return ld, h

    def tree(self, x, rng, work):
        # Last exits on Wilson walks. One implementation shared by all methods.
        n = self.n
        cdf = self.adjacency(x)
        np.cumsum(cdf, axis=1, out=cdf)
        done = np.zeros(n, bool)
        done[-1] = True
        succ = np.empty(n-1, int)
        for start in range(n-1):
            u = start
            while not done[u]:
                v = cdf[u].searchsorted(rng.random()*cdf[u, -1], side="right")
                if v == n or v == u:
                    raise ArithmeticError("invalid weighted walk")
                succ[u] = v
                u = v
            u = start
            while not done[u]:
                done[u] = True
                u = succ[u]
        work.walks += 1
        u = np.arange(n-1)
        i, j = np.minimum(u, succ), np.maximum(u, succ)
        return i*(2*n-1-i)//2 + j-i-1

    def bounds(self, w):
        """Two-sided leverage estimates in O(n^2)."""
        n, i, j = self.n, self.i, self.j
        d = self.degrees(w)
        b = self.degrees(w*w)/(d*d) - 1/n
        radius = np.sqrt(np.maximum(0, b))
        a = w*(1/d[i] + 1/d[j] - 2*w/(d[i]*d[j]))
        gap = n*w.min()
        hi = np.minimum(1, a + w*(radius[i]+radius[j])**2/gap)
        return a, hi, gap


class Trees:
    """law='old' is issue #17, 'diag' uses exact h and 'local' brackets h."""
    def __init__(self, g, a, b, k, law, work):
        self.g, self.a, self.b, self.work = g, a, b, work
        self.stages = []
        w = a/b
        for t in range(k):
            # First tree needs no test and no determinant when sampling.
            if t == k-1:
                self.stages.append((w, None, None, None, None))
                break
            if law == "local":
                lo, hi, gap = g.bounds(w)
                logz = None
            else:
                logz, hi = g.summary(w, work, True)
                lo, gap = hi, g.n*w.min()
            tilt = hi/a if law == "old" else np.log1p(hi/a)
            self.stages.append((w, lo, gap, tilt, logz))
            w = w*np.exp(tilt)
        self.stages.reverse()

    def screen(self, stage, cnt):
        w, lo, gap, tilt, ld = self.stages[stage]
        active = np.flatnonzero(cnt)
        j = cnt[active]
        y = j/self.a[active]
        z = w[active]*y
        d = self.g.degrees(z, active)
        lower = lo[active]@y - tilt[active]@j - .5*(d@d+2*(z@z))/gap**2
        if not np.isfinite(lower) or lower > 1e-8:
            raise ArithmeticError("invalid screen")
        return lower

    def compare(self, stage, cnt, x):
        w, lo, gap, tilt, ld = self.stages[stage]
        if ld is None:
            ld = self.g.summary(w, self.work)
            self.stages[stage] = w, lo, gap, tilt, ld
        val = self.g.summary(x, self.work) - ld - tilt@cnt
        if not np.isfinite(val) or val > 1e-8:
            raise ArithmeticError("invalid continuation")
        return val

    def attempt(self, rng):
        cnt = np.zeros(self.g.m, np.int32)
        for stage, (w, *_) in enumerate(self.stages):
            x = w
            if stage:
                u = -rng.exponential()
                x = w*(1+cnt/self.a)
                if u > self.screen(stage, cnt):
                    if u > self.compare(stage, cnt, x):
                        return None
            cnt[self.g.tree(x, rng, self.work)] += 1
        return rng.gamma(self.a+cnt, 1/self.b)


def rfun(u):
    """Integral of t/(1-u*t) on [0,1], evaluated away from 0."""
    return (-log1p(-u)-u)/u**2 if u != 0 else .5


def row_hit(B, row, threshold, upper, work):
    """Is threshold below z' r(B) z for unit z proportional to B[:, row]?"""
    z = B[row].copy()
    z /= np.linalg.norm(z)
    total = 0.
    for j in range(2, 20002, 2):
        nxt = B@z
        work.matvecs += 1
        total += (z@z)/j + (z@nxt)/(j+1)
        if threshold <= total:
            return True
        if threshold > total + upper*(nxt@nxt):
            return False
        z = nxt
    raise ArithmeticError("unresolved series comparison")


def certify(W, d, tiny):
    """Truncated row sums give a lower bound on every pairwise overlap."""
    n = len(d)
    for t in (.5, .08, tiny):
        overlap = 2*(np.minimum(W, (d*(t/n))[:, None]).sum(axis=1)/d).min()-t
        if overlap > 0 and overlap >= .25*tiny and 1-overlap < 1:
            return 1-overlap
    return None


class DegreeTest:
    """Degree tangent and either full, screened or Poisson spectral correction."""
    def __init__(self, g, d0, power, mode, work, tiny):
        self.g, self.s, self.mode, self.work = g, power, mode, work
        self.d0, self.vol, self.tiny = d0, d0.sum(), tiny
        self.coef = 1/d0[g.i] + 1/d0[g.j] - 2/self.vol
        self.base = np.log(d0).sum()-log(self.vol)+1

    def loss(self, x):
        d = self.g.degrees(x)
        r = d/self.d0-1
        vol = d.sum()/self.vol-1
        loss = (r-np.log1p(r)).sum() - (vol-log1p(vol))
        if not np.isfinite(loss) or loss < -1e-8:
            raise ArithmeticError("invalid degree loss")
        return d, loss

    def spectral(self, x, d):
        return np.log(d).sum()-log(d.sum())+1-self.g.summary(x, self.work, d=d)

    def accept(self, x, rng):
        d, loss = self.loss(x)
        t = rng.exponential()/self.s-loss
        if t < 0:
            return False
        if self.mode == "full":
            return t >= self.spectral(x, d)
        g = self.g
        if self.mode == "screen":
            norm2 = 2*((x/d[g.i])@(x/d[g.j])) - 1
            if t < rfun(-1)*norm2:
                return False
            if norm2 < 1 and t >= rfun(max(.01, np.sqrt(max(norm2, 0))))*norm2:
                return True
            return t >= self.spectral(x, d)
        assert self.mode == "coin"
        W = g.adjacency(x)
        rho = certify(W, d, self.tiny)
        if rho is None:
            self.work.fallback += 1
            return t >= self.spectral(x, d)
        u = np.sqrt(d)
        B = W
        B /= u[:, None]
        B /= u[None, :]
        B -= np.outer(u, u)/d.sum()
        masses = np.einsum("ij,ij->i", B, B)
        norm2 = masses.sum()
        rho = min(rho, max(.01, np.sqrt(norm2)))
        low, high = rfun(-1), rfun(rho)
        if t < low*norm2:
            return False
        # The old t has now served its purpose. Thin the remaining Poisson process.
        for _ in range(rng.poisson(self.s*(high-low)*norm2)):
            row = rng.choice(g.n, p=masses/norm2)
            self.work.points += 1
            if row_hit(B, row, rng.uniform(low, high), high, self.work):
                return False
        return True


class Degrees(DegreeTest):
    def __init__(self, g, a, b, power, mode, work):
        mu = a/b
        d0 = g.degrees(mu)
        scale = max(1., 2*power*np.max((1/d0[g.i]+1/d0[g.j]-2/d0.sum())/b))
        tiny = (mu.min()/mu.max())*exp(-1-log(8)/a.min())/8
        super().__init__(g, d0*scale, power, mode, work, tiny)
        self.rate = b-power*self.coef
        self.logupper = power*(self.base-(g.n-1)) + a@np.log(b/self.rate)


class Tangent:
    """A full logdet tangent, fixed at the means when feasible, or optimized."""
    def __init__(self, g, a, b, s, optimize, work):
        self.g, self.s, self.work = g, s, work
        y = a/b
        for i in range(100):
            ld, h = g.summary(y, work, True)
            update = (a+s*h)/b
            if (not optimize and np.all(s*h < b*y)) or np.max(abs(update/y-1)) < 1e-10:
                break
            y = update
        self.rate = b-s*h/y
        if np.any(self.rate <= 0):
            raise ArithmeticError("invalid tangent rate")
        self.base, self.coef = ld-(g.n-1), h/y
        self.logupper = s*self.base + a@np.log(b/self.rate)

    def accept(self, x, rng):
        loss = self.base + self.coef@x - self.g.summary(x, self.work)
        if not np.isfinite(loss) or loss < -1e-8:
            raise ArithmeticError("invalid tangent loss")
        return rng.exponential() >= self.s*loss


class Sampler:
    """Method is (integer procedure, residual procedure). 'none' leaves all power."""
    def __init__(self, n, a, b, s, integer, residual):
        g, work = Complete(n), Work()
        self.g, self.a, self.work = g, a, work
        k = 0 if integer == "none" else int(s)
        f = s-k
        self.test = None
        if f:
            if residual in ("tangent", "optimized"):
                self.test = Tangent(g, a, b, f, residual == "optimized", work)
            else:
                self.test = Degrees(g, a, b, f, residual, work)
                self.test.tiny /= 1+k/a.min()
            b = self.test.rate
        self.scale = 1/b
        self.trees = Trees(g, a, b, k, integer, work) if k else None

    def draw(self, rng, limit=100000):
        for _ in range(limit):
            self.work.attempts += 1
            x = self.trees.attempt(rng) if self.trees else rng.gamma(self.a, self.scale)
            if x is not None and (not self.test or self.test.accept(x, rng)):
                return x
        raise RuntimeError("proposal budget exhausted")
