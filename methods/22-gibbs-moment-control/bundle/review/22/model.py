"""Small dense reference implementation. The model uses two consecutive color blocks."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

from math import comb
from typing import NamedTuple
import numpy as np


class Model(NamedTuple):
    h: np.ndarray
    b: np.ndarray
    j: np.ndarray

    @property
    def n(self):
        return len(self.b) // 2

    def validate(self):
        n = self.n
        if (len(self.h) != 2*n or self.b.shape != self.h.shape or self.j.shape != (2*n, 2*n)
                or self.j[:n, :n].any() or self.j[n:, n:].any()
                or not np.array_equal(self.j, self.j.T)):
            raise ValueError("This implementation requires two equally sized independent colors")
        if np.linalg.norm(self.j[:n, n:], 2) >= 1:
            raise ValueError("Improper target")


def orchard(tau):
    # Sufficient statistics from tensor-cuts/explorations/frontier/10/moments.py.
    sums = np.array([3.259001984471233, -2.0863182356721395, 0.3533837683090254,
                     -1.16276041599134, -2.0345187749365796, -4.40906899826078,
                     0.9715892572937086, -1.9270551480252358, -12.318044219902376,
                     -9.902130441601328, -2.485225943234145, 0.4830642517544755,
                     3.7023949194542696, 3.448010661297316, 3.882922970731782,
                     6.153261238687898])
    design = np.ones((8, 8))
    design[np.arange(8), [1, 6, 2, 5, 0, 7, 3, 4]] = 0
    design[np.arange(8), [6, 5, 3, 1, 7, 4, 0, 2]] = 0
    prec = 24 + tau**-2
    j = np.zeros((16, 16))
    j[:8, 8:] = (-4 / prec) * design
    return Model(4*sums/np.sqrt(prec), np.full(16, np.log(2/(3*tau*np.sqrt(prec)))), j+j.T)


def synthetic(scale, rank1=False):
    # The all-ones case violates the quadratic rank criterion.
    h = np.array([-.65, 1.24, -.35, 1.05, -.8, .57])
    b = np.array([-.7, -.52, -.95, .15, -.4, -.83])
    j = np.zeros((6, 6))
    k = np.array([[.57, -.31, .19], [.2, .5, -.27], [.3, .11, .42]])
    j[:3, 3:] = scale * (.21*np.ones_like(k) if rank1 else k)
    return Model(h, b, j+j.T)


def masks(model):
    """Gaussian integration over all masks, including empty. Used only for scoring."""
    model.validate()
    h, b, j = model
    d = len(b)
    prob = np.zeros(d)
    denom = 0.
    for offset in range(0, 2**d, 512):
        seq = np.arange(offset, min(offset+512, 2**d))
        z = ((seq[:, None] >> np.arange(d)) & 1).astype(float)
        # Inactive entries padded with independent N(0,1).
        l = np.linalg.cholesky(np.eye(d) - z[:, :, None] * j * z[:, None, :])
        y = np.linalg.solve(l, (z*h)[:, :, None])[:, :, 0]
        w = np.exp(z@b + .5*(y*y).sum(1) - np.log(np.diagonal(l, axis1=1, axis2=2)).sum(1))
        denom += w.sum()
        prob += w@z
    return prob/denom


def chain(model, seed, reps, kept, burn):
    """Return one complete state per sweep in chain-major order."""
    model.validate()
    h, b, j = model
    n = model.n
    gen = np.random.default_rng(seed)
    x = np.zeros((reps, 2*n))
    draws = np.empty((reps, kept, 2*n))
    left, right = slice(0, n), slice(n, 2*n)
    for it in range(-burn, kept):
        for a, other in [(left, right), (right, left)]:
            t = h[a] + x[:, other] @ j[other, a]
            slab = gen.random(t.shape) < 1/(1+np.exp(-b[a]-.5*t*t))
            x[:, a] = slab*(t + gen.standard_normal(t.shape))
        if it >= 0:
            draws[:, it] = x
    return draws


def stats(t, b):
    p = 1/(1+np.exp(-b-.5*t*t))
    q = p*(1-p)
    return p, p*t, p+q*t*t, q*t*(3+(1-2*p)*t*t)


def center(model):
    h, b, j = model
    a = np.zeros_like(h)
    for _ in range(24):
        a = stats(h + j@a, b)[1]
    return a


def cumulants(t, p, m, v, k3, degree):
    # Differentiate log(1+exp(b+t^2/2)). Cumulant k+1 is the kth derivative of m.
    ks = [None, m, v, k3]
    dp = [p]
    for k in range(1, degree):
        dp.append(ks[k]*(1-p) - sum(comb(k-1, s)*ks[k-s]*dp[s] for s in range(1, k)))
        if k >= 3:
            ks.append(t*dp[k] + k*dp[k-1])
    return ks


def extra(model, x, a, d, m, v, k3, kind):
    """Precontrol and conditional expectation pairs for each of L², L M, L N."""
    h, b, j = model
    _, _, v0, c0 = stats(h + j@a, b)
    H = (j*v0) @ j
    l, lh = (x-a)@H, (m-a)@H
    values = [(l*l, lh*lh + v@(H*H))]
    if kind == 'B':
        return values
    mu, w = (m-a)@j, v@(j*j)
    S = j*c0
    U = ((j*j)*c0) @ j
    # E[L_i M_i] = E[L_i] E[M_i] + 2 sum S_ij mu_j Cov(L_i,d_j)
    #              + sum S_ij cum(L_i,d_j,d_j).
    cross = np.zeros_like(l)
    for i, row in enumerate(S):
        ids = np.flatnonzero(row)
        cross[:, i] = 2*np.sum((mu[:, ids]*row[ids])*(v@(j[ids]*H[i]).T), axis=1)
    val_m = (d*d)@S.T
    exp_m = (mu*mu+w)@S.T
    values.append((l*val_m, lh*exp_m + cross + k3@(H*(S@(j*j))).T))
    values.append((l*((x-a)@U.T), lh*((m-a)@U.T) + v@(H*U).T))
    return values


def design(model, x, degree, kind='plain'):
    """Columns grouped by color of the RAW feature. Rows are full sweeps."""
    model.validate()
    n = model.n
    h, b, j = model
    t = h+x@j
    p, m, v, k3 = stats(t, b)
    if degree == 0:
        return p, None, None
    a = center(model)
    d = (x-a)@j
    if kind.startswith('trig'):
        _, kind, N, step = kind.split('-')
        # Conditional characteristic function. Group repeated edge weights across sites.
        values = np.unique(j[j != 0])
        mu = (m-a)@j
        terms = [(d, mu)]
        if degree == 2:
            terms.append((d*d, mu*mu+v@(j*j)))
        for k in range(1, int(N)+1):
            omega = k*float(step)
            f = np.exp(1j*omega*d)
            g = np.ones_like(f)
            for weight in values:
                arg = omega*weight
                s = (1 + p*(np.exp(-.5*arg**2+1j*arg*t)-1))*np.exp(-1j*arg*a)
                for i in range(len(h)):
                    for r in np.flatnonzero(j[i] == weight):
                        g[:, i] *= s[:, r]
            terms += [(f.real, g.real), (f.imag, g.imag)]
    else:
        ks = cumulants(t, p, m, v, k3, degree)
        ck = [None, (m-a)@j] + [ks[k]@(j**k) for k in range(2, degree+1)]
        moments = [1]
        terms = []
        power = 1
        for k in range(1, degree+1):
            moments.append(sum(comb(k-1, s-1)*ck[s]*moments[k-s] for s in range(1, k+1)))
            power = power*d
            terms.append((power, moments[k]))
    bonus = []
    if kind in ('B', 'cubic'):
        bonus = extra(model, x, a, d, m, v, k3, kind)
    out = []
    for c in (0, n):
        block = slice(c, c+n)
        opp = slice(n-c, 2*n-c)
        parts = [(f[:, opp], g[:, opp]) for f, g in terms]
        parts += [(f[:, block], g[:, block]) for f, g in bonus]
        if kind in ('full', 'learn'):
            # Every pair product of different raw fields, conditional via the covariance.
            r, s = np.triu_indices(n, 1)
            r, s = r+n-c, s+n-c
            mu = (m-a)@j
            parts.append((d[:, r]*d[:, s], mu[:, r]*mu[:, s]+v@(j[r]*j[s]).T))
        out.append(tuple(np.concatenate(pair, axis=1) for pair in zip(*parts)))
    phi, cond = [np.concatenate(pair, axis=1) for pair in zip(*out)]
    return p, phi, phi-cond


def solve(G, R):
    return np.linalg.solve(G + 1.e-7*np.eye(len(G)), R)


def regress(y, phi, z, method):
    """Fit OLS, the direct sample analogue of the long-run equations or a residual update."""
    s = np.maximum(1e-15, z.std(axis=0))
    u = (z-z.mean(0))/s
    g = y-y.mean(0)
    if method in ('ols', 'residual'):
        beta = solve(u.T@u, u.T@g)
        if method == 'ols':
            return beta/s[:, None]
        g = g-u@beta
    else:
        beta = np.zeros((z.shape[1], y.shape[1]))
    for a in np.split(np.arange(z.shape[1]), 2):
        f = phi[:, a]/s[a]
        f -= f.mean(0)
        q = u[:, a]
        beta[a] += solve(q.T@q, f.T@g)
    return beta/s[:, None]


def learned(model, x, y, phi, z, degree, train):
    """One rank-one feature per output, directions from training-only full quadratic fits."""
    h, b, j = model
    n = model.n
    a = center(model)
    _, m, v, _ = stats(h+x@j, b)
    coef = regress(y[train], phi[train], z[train], 'ols')
    base = degree*n
    r, s = np.triu_indices(n, 1)
    width = base + len(r)
    raw, ctrl = [], []
    for side in range(2):
        shift = side * width
        sub = slice(shift, shift+base)
        raw.append(phi[:, sub])
        ctrl.append(z[:, sub])
        # Include the diagonal from the field-square coefficients. Eigenvector per output.
        W = np.zeros((n, n, n))
        ix = slice(n*side, n*side+n)
        W[:, np.arange(n), np.arange(n)] = coef[shift+n:shift+2*n, ix].T
        W[:, r, s] = W[:, s, r] = .5*coef[shift+base:shift+width, ix].T
        lam, vec = np.linalg.eigh(W)
        dirs = vec[np.arange(n), :, np.argmax(np.abs(lam), axis=1)]
        M = dirs @ j[n*(1-side):n*(2-side)]
        sq = ((x-a)@M.T)**2
        raw.append(sq)
        ctrl.append(sq - ((m-a)@M.T)**2 - v@(M*M).T)
    return np.concatenate(raw, axis=1), np.concatenate(ctrl, axis=1)


def estimate(model, draws, degree, kind, method):
    reps, kept, width = draws.shape
    x = draws.reshape(-1, width)
    y, phi, z = design(model, x, degree, kind)
    out = y.reshape(draws.shape).mean(1)
    if not degree:
        return out
    split = reps//2
    for run, hold in [(slice(None, split), slice(split, None)), (slice(split, None), slice(None, split))]:
        train = slice((run.start or 0)*kept, (run.stop or reps)*kept)
        if 'learn' in kind:
            raw_degree = degree + (2*int(kind.split('-')[2]) if 'trig' in kind else 0)
            f, u = learned(model, x, y, phi, z, raw_degree, train)
        else:
            f, u = phi, z
        slopes = regress(y[train], f[train], u[train], method)
        out[hold] -= u.reshape(reps, kept, -1)[hold].mean(1)@slopes
    if not np.isfinite(out).all():
        raise FloatingPointError("Nonfinite predictions")
    return out
