"""Reproduce the timing and approximation experiments. See README for the designs."""
from sampler import Complete, Degrees, Sampler, Work, np
from scipy.linalg import solve_triangular
from time import process_time
from dataclasses import asdict
import csv
import subprocess
import sys


def terrain(stride):
    raw = subprocess.check_output(
        ["Rscript", "--vanilla", "-e", "cat(as.vector(datasets::volcano))"], text=True
    )
    grid = np.fromstring(raw, sep=" ").reshape((87, 61), order="F")
    row, col = np.indices(grid.shape)[:, ::stride, ::stride].reshape(2, -1)
    n = len(row)
    i, j = np.triu_indices(n, 1)
    y = (grid[row, col] - grid[row[-1], col[-1]]) / 25
    distance = np.hypot(row[i]-row[j], col[i]-col[j])
    m = (.25+np.exp(-distance/20))/n
    return n, np.ones_like(m), 1/m+.5*(y[i]-y[j])**2, .5


def synthetic(n, fields, alpha):
    g = Complete(n)
    rng = np.random.default_rng(20261216+97*n+fields)
    mu = np.exp(rng.uniform(-.6,.6,g.m))
    a = np.full(g.m, float(alpha))
    x = rng.gamma(a, mu/a)
    q = -g.adjacency(x)
    np.fill_diagonal(q, g.degrees(x))
    f = np.linalg.cholesky(q[:-1, :-1])
    y = np.zeros((n, fields))
    y[:-1] = solve_triangular(f.T, rng.normal(size=(n-1, fields)), lower=False)
    b = a/mu+.5*((y[g.i]-y[g.j])**2).sum(axis=1)
    return n, a, b, fields/2


def timed(problem, law, seed, draws):
    n, a, b, s = problem
    rng = np.random.default_rng(seed)
    t0 = process_time()
    sampler = Sampler(n, a, b, s, *law)
    setup = process_time()-t0
    total = used = 0.
    for _ in range(draws):
        start = process_time()
        x = sampler.draw(rng)
        used += process_time()-start
        total += b@x
        del x
    # Under every power, the radial law is known by homogeneity.
    shape = a.sum()+s*(n-1)
    z = (total-draws*shape)/np.sqrt(draws*shape)
    if abs(z) > 5.5 or not np.isfinite(z):
        raise AssertionError("radial mean disagrees with exact Gamma law")
    return [n, len(a), s, a[0], *law, seed, draws, *asdict(sampler.work).values(),
            setup, used, setup+used, z]


def times():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["data","n","edges","power","shape","integer","residual","seed","draws",
                 *asdict(Work()),"setup_s","draw_s","total_s","radial_z"])
    real = [("none",x) for x in ("coin","full","screen","tangent","optimized")]
    integer = [(x,"none") for x in ("old","diag","local")]
    hybrid = [("old","tangent"), ("old","optimized"), ("local","coin"), ("local","screen")]
    for data, problem, count, methods in [
        ("terrain6", lambda: terrain(6), 80, real),
        ("terrain3", lambda: terrain(3), 25, real),
        ("terrain2", lambda: terrain(2), 12, real),
        ("sim", lambda: synthetic(128,8,1), 24, integer+[("none","tangent")]),
        ("sim", lambda: synthetic(256,8,1), 18, integer),
        ("sim", lambda: synthetic(600,4,2), 8, integer),
        ("sim", lambda: synthetic(160,9,1), 16, hybrid),
        ("sim", lambda: synthetic(400,5,2), 12, hybrid+real[:1]),
        ("sim", lambda: synthetic(64,8,.5), 10, integer),
    ]:
        instance = problem()
        for ix in range(3):
            for law in methods[ix:]+methods[:ix]:
                out.writerow([data,*timed(instance, law, 1711+ix, count)])
                sys.stdout.flush()
        del instance


def approximate():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow("n power shape reps acc_mean acc_se asymptotic_acc tv_plugin rel_ess logZ_residual".split())
    rng = np.random.default_rng(907)
    for n, reps in [(16,6000),(32,3600),(64,2400),(128,1500),(256,750),(512,256)]:
        g = Complete(n)
        a = np.ones(g.m)
        base = (n-2)*np.log(n)
        V = 2*(n-1)/n
        # The equal-means degree shift is uniform so the same samples can be rescaled.
        loss = np.empty(reps)
        radii = np.empty(reps)
        for t in range(reps):
            x = rng.exponential(size=g.m)
            radii[t] = x.sum()
            loss[t] = base + (2/n)*(x.sum()-g.m) - g.summary(x, Work())
        for s in (.5,2,4):
            q = Degrees(g,a,a,s,"full",Work())
            shift = 1/q.rate[0]
            # Replace x with shift*x under the tilted product.
            # The linear correction needs x.sum(), so use the saved centered radii.
            logacc = -s*(q.base-base + loss + (q.coef[0]*shift-2/n)*radii - (n-1)*np.log(shift))
            if np.max(logacc) > 1e-8:
                raise ArithmeticError
            w = np.exp(logacc)
            res = q.logupper+np.log(w.mean())-s*base-s*(s-1)*V/2
            out.writerow([n,s,1,reps,w.mean(),w.std(ddof=1)/np.sqrt(reps),
                          np.exp(-s*(q.base-base+V/2)),
                          .5*np.abs(w/w.mean()-1).mean(),w.mean()**2/np.mean(w*w),res])
        sys.stdout.flush()


if __name__ == "__main__":
    {"times":times, "approximate":approximate}[sys.argv[1]]()
