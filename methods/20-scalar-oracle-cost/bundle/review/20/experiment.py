"""Value-only iid batch experiments for a common, opaque, scalar log likelihood.

The independent referee evaluates every trial after sampling for a pathwise
comparison. No referee calls are available to the interpolation algorithms.
"""
import csv
from math import ceil, exp, expm1, lgamma, log, log1p
import sys
from time import perf_counter

import numpy as np


def fixture(case):
    # d = 1 - 1/rho. Positive factors are 1-d*y at y=1-x.
    rng = np.random.default_rng(20261216)
    if case == "sparse":
        d = np.r_[1 - np.exp(-rng.uniform(8, 24, 5)), rng.uniform(0, .003, 91)]
        cap = 1.
    elif case == "dense":
        d = rng.uniform(.10, .75, 512)
        cap = .75
    elif case == "small":
        d = 1 - np.exp(-rng.uniform(0, 12, 12))
        cap = 1.
    else:
        raise ValueError(case)
    return d, cap


def oracle(d, beta):
    def value(y):
        return -2.3 + beta*np.log1p(-y*d).sum()
    return value


def plan(kind, m_out, s, n, beta, cap):
    """Minimize analytic bounds over a small fixed grid. No oracle access."""
    rate = s/log(2)
    if rate <= 0 or kind == "density" and beta != 1:
        raise ValueError("This benchmark requires a nonconstant target and a valid power")
    c = m_out*(1 + 2*s)
    best = None
    for mult in (.75, 1., 1.25, 1.5):
        edge = min(1., mult*log(2*m_out)/rate)
        if kind == "log" and cap == 1:
            edge = min(edge, 1 - 1/(8*m_out))
        tail = c*(exp(-rate*edge)-exp(-rate))/rate
        for growth in ((.8, 1.2, 1.6, 2., 2.4, 2.8) if kind == "log" else (0.,)):
            b = edge
            panels = []
            cost = 2 + tail
            while b > 0:
                a = max(0., b-growth*(1/cap-b)) if growth else 0.
                w = b-a
                if kind == "log":
                    q = w*cap/(4*(1-cap*b))
                    scale = min(n*beta, 2*s/cap)
                    def bound(m):
                        return 2*scale*q**m/m
                    weight = exp(-rate*a)
                else:
                    def bound(m):
                        return 0. if m > n else 2*exp(m*log(s*w/2)-lgamma(m+1))
                    weight = 1.
                score, m, err = min((m+2*c*w*weight*(e := bound(m)), m, e)
                                    for m in range(1, min(n+1 if kind=="density" else 96, 96)+1))
                panels.append((a, b, m, err))
                cost += score
                b = a
            if best is None or cost < best[0]:
                best = cost, panels
    return best


def sample(value, n, beta, cap, kind, count, seed):
    start = perf_counter()
    rng = np.random.default_rng(seed)
    top = value(0.)
    s = top-value(.5)
    rate = s/log(2)
    predicted, panels = plan(kind, count, s, n, beta, cap)
    setup = 2
    table = []
    for a,b,m,err in panels:
        angles = np.pi*(np.arange(m)+.5)/m
        nodes = np.cos(angles)
        weights = (-1.)**np.arange(m)*np.sin(angles)
        points = a + (b-a)*.5*(1+nodes)
        vals = np.array([value(y)-top for y in points])
        if kind == "density":
            vals = np.exp(vals)
        # Heuristic absolute guard only. Exactness in the paper assumes real arithmetic.
        slack = 5.e-13*(1 + np.abs(vals).max())
        table.append((a,b,nodes,weights,vals,err+slack))
        setup += m
    build = perf_counter()-start
    proposals = extra = hits = 0
    trace = []
    while hits < count:
        batch = min(2048, count-hits)
        y = -np.log1p(expm1(-rate)*rng.random(batch))/rate
        levels = -rate*y + np.log(rng.random(batch))
        threshold = levels if kind == "log" else np.exp(levels)
        accept = np.zeros(batch,dtype=bool)
        fallback = np.ones(batch,dtype=bool)
        for a,b,nodes,weights,vals,err in table:
            ix = np.flatnonzero((y>=a)&(y<b))
            if len(ix):
                t = 2*(y[ix]-a)/(b-a)-1
                with np.errstate(divide="ignore", invalid="ignore"):
                    w = weights/(t[:,None]-nodes)
                    approx = (w*vals).sum(axis=1)/w.sum(axis=1)
                accept[ix] = threshold[ix] < approx
                fallback[ix] = (~np.isfinite(approx)) | (np.abs(threshold[ix]-approx)<=err)
        for j in np.flatnonzero(fallback):
            accept[j] = levels[j] <= value(y[j])-top
        proposals += batch
        extra += int(fallback.sum())
        hits += int(accept.sum())
        trace.append((y,levels,accept))
    elapsed = perf_counter()-start
    # Hold a single batch of outputs in memory for independent verification.
    return trace, dict(panels=len(panels),setup=setup,fallback=extra,calls=setup+extra,
                       trials=proposals,predicted=round(predicted,4),
                       build_ms=round(1e3*build,3),total_ms=round(1e3*elapsed,3))


def audit(trace, d, beta, count):
    # Evaluate all log factors independently, without a shift, in chunks.
    start = perf_counter()
    fails = hits = 0
    total = 0.
    for y,levels,accept in trace:
        for i in range(0,len(y),512):
            sl = slice(i,i+512)
            exact = beta*np.log(1.-y[sl,None]*d).sum(axis=1)
            truth = levels[sl] <= exact
            fails += int((truth != accept[sl]).sum())
            total += (1-y[sl][truth]).sum()
            hits += int(truth.sum())
    if fails or hits != count:
        raise ArithmeticError(f"{fails} decisions disagree, {hits} successes for {count}")
    return dict(mean=round(total/hits,12),wrong=fails,audit_ms=round((perf_counter()-start)*1e3,3))


def run():
    writer = None
    for case in ("sparse","dense","small"):
        d,cap = fixture(case)
        n = len(d)
        for power,beta in (("unit",1.),("mean",1./n)):
            for count in (1024,65536):
                for seed in range(4):
                    methods = ["log","density"] if power=="unit" else ["log"]
                    for kind in methods[::1 if seed%2==0 else -1]:
                        trace,cost = sample(oracle(d,beta),n,beta,cap,kind,count,seed)
                        row = dict(case=case,n=n,power=power,count=count,seed=seed,method=kind,
                                   **cost,**audit(trace,d,beta,count))
                        if writer is None:
                            writer = csv.DictWriter(sys.stdout,fieldnames=row.keys(),lineterminator="\n")
                            writer.writeheader()
                        writer.writerow(row)


if __name__ == "__main__":
    run()
