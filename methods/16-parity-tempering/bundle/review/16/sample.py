"""One marked positive row plus exact rejection for all negative rows.

Floating-point illustration only. The interval argument in finite.py does not
use this implementation. Run from this directory, with no external packages.
"""
from bisect import bisect_right
from itertools import accumulate
from math import exp, fsum, log, log1p, prod
from random import Random
from time import perf_counter
from resource import getrusage, RUSAGE_SELF
import csv
import sys
from finite import row_distribution


def mask(row):
    x = 0
    for j in row:
        x ^= 1 << j
    return x


def parity(x):
    return x.bit_count() & 1


def generate(k, fixed, rng):
    e = k//16
    temp,_,_,lengths = row_distribution(k,e,fixed)
    short = lengths[0][0]
    rows = []
    for _ in range(2*k):
        if fixed:
            rows.append(rng.sample(range(k),short))
        else:
            d = short + 2*(rng.random() < float(lengths[1][1].l))
            rows.append([rng.randrange(k) for _ in range(d)])
    return rows, [1]*e + [0]*(2*k-e), float(temp.l)


def solve(k,checks,t,rng):
    # Return a uniformly random solution or failure. Lowest column is the pivot.
    pivots = {}
    failed = False
    for a,b in checks:
        if rng.random() >= t:
            continue
        while a:
            p = a & -a
            if p not in pivots:
                pivots[p] = a,b
                break
            c,d = pivots[p]
            a,b = a^c,b^d
        else:
            failed = True
            if b:
                return None,True
    x = rng.getrandbits(k)
    for p in sorted(pivots,reverse=True):
        a,b = pivots[p]
        if parity(x&a) != b:
            x ^= p
    return x,failed


def cancel(row,x):
    return sum((x >> j)&1 for j in row)//2


def order_plan(k,rows,y,t):
    r = (1-t)/(1+t)
    signed = [0]*k
    for row,b in zip(rows,y):
        for j in row:
            signed[j] += 1-2*b
    odds = [r**n for n in signed]
    p = [w/(1+w) for w in odds]
    log_atom = len(rows)*log1p(t) - k*log(2) + sum(y)*log(r)
    base = exp(log_atom + fsum(log1p(w) for w in odds))
    gamma = r**(-2)-1
    weights = [1.]
    tables = [None]
    for row,b in zip(rows,y):
        if b:
            continue
        # Enumerate distinct variables of one row, preserving raw multiplicities.
        indices = sorted(set(row))
        words, masses = [],[]
        for code in range(1<<len(indices)):
            word = sum(1<<j for i,j in enumerate(indices) if code>>i & 1)
            c = cancel(row,word)
            if c:
                words.append(word)
                masses.append(c*prod(p[j] if word>>j&1 else 1-p[j] for j in indices))
        if masses:
            cdf = list(accumulate(masses))
            weights.append(gamma*cdf[-1])
            tables.append((sum(1<<j for j in indices),words,cdf))
    cum = list(accumulate(weights))
    return base*cum[-1],p,cum,tables,[row for row,b in zip(rows,y) if b]


def choice(cdf,rng):
    return min(len(cdf)-1,bisect_right(cdf,rng.random()*cdf[-1]))


def draw(k,t,checks,plan,rng,counts):
    r = (1-t)/(1+t)
    mass,p,cum,tables,negative = plan
    while True:
        counts['attempts'] += 1
        if rng.random()*(1+mass) < 1:
            counts['solves'] += 1
            x,deficient = solve(k,checks,t,rng)
            counts['deficient'] += deficient
            if x is None:
                counts['inconsistent'] += 1
                return rng.getrandbits(k)
            return x
        x = sum(1<<j for j,u in enumerate(p) if rng.random()<u)
        mark = tables[choice(cum,rng)]
        if mark is not None:
            support,words,cdf = mark
            x = (x & ~support) | words[choice(cdf,rng)]
        if rng.random() < r**(2*sum(cancel(row,x) for row in negative)):
            return x
        counts['rejected'] += 1


def counters():
    return dict(attempts=0,solves=0,deficient=0,inconsistent=0,rejected=0)


def fixture(draws=50000):
    """Exhaustive law on a deliberately inconsistent matrix, competing branches."""
    k,t = 5,0.44
    rows = [[0,0,1],[0,1,2],[1,2,3],[2,3,4],[0,2,4],
            [0,1,2],[0,3,4],[1,1,3],[0,2,3],[1,3,4]]
    y = [1,1]+[0]*8
    m = len(y)
    checks = [(mask(row),b) for row,b in zip(rows,y)]
    n = 1<<k
    r = (1-t)/(1+t)
    dist = [0.]*n
    fail = 0.
    residual = [sum((parity(a&x)^b)<<j for j,(a,b) in enumerate(checks)) for x in range(n)]
    for s in range(1<<m):
        prob = t**s.bit_count() * (1-t)**(m-s.bit_count())
        good = [i for i,z in enumerate(residual) if not (s&z)]
        if not good:
            good = range(n)
            fail += prob
        for i in good:
            dist[i] += prob/len(good)
    atom = (1+t)**m * r**sum(y) / n
    truth,exact,unchecked = [],[],[]
    for x in range(n):
        truth.append((1+t)**m*r**residual[x].bit_count()/n)
        hits = [sum((x>>j)&1 for j in row) for row in rows]
        h = sum((1-2*b)*v for b,v in zip(y,hits))
        cp = sum(v//2 for b,v in zip(y,hits) if not b)
        cm = sum(v//2 for b,v in zip(y,hits) if b)
        u = atom*r**h*(1+(r**(-2)-1)*cp)
        unchecked.append(u)
        exact.append(u*r**(2*cm))
        assert exact[-1] <= truth[-1]+1e-12
    plan = order_plan(k,rows,y,t)
    assert abs(plan[0]-fsum(unchecked)) < 1e-12
    def norm(a):
        return [v/fsum(a) for v in a]
    def mixture(a):
        return norm([u+v for u,v in zip(dist,a)])
    def tv(a,b):
        return 0.5*fsum(abs(u-v) for u,v in zip(a,b))
    rng = Random(134)
    count = counters()
    observed = [0]*n
    for _ in range(draws):
        observed[draw(k,t,checks,plan,rng,count)] += 1
    law = mixture(exact)
    report = dict(draws=draws,**count,expected_attempts=(1+plan[0])/(1+fsum(exact)),
                  observed_vs_law=tv(law,norm(observed)),law_vs_truth=tv(law,norm(truth)),
                  skipped_rejection_vs_law=tv(law,mixture(unchecked)),thin_vs_truth=tv(dist,norm(truth)),
                  failure_mass=fail)
    return report


def refine(k,rows,y,x,indices):
    score = [0]*k
    for i in indices:
        row = rows[i]
        if len(set(row)) != len(row):
            continue
        vote = 1-2*(parity(mask(row)&x)^y[i])
        for j in row:
            score[j] += vote
    return x ^ sum(1<<j for j,v in enumerate(score) if v<0)


def anchors():
    # The hidden word is set to zero by symmetry. Its value is never passed
    # to the update. The exact same external word is available to each method.
    rng = Random(160003)
    writer = None
    for k in (512,2048,8192):
        N = 32
        for fixed in (False,True):
            for u in (round(0.10*k/log(k)),k//4):
                t0 = perf_counter()
                errors = [[],[],[]]
                for _ in range(N):
                    rows,y,_ = generate(k,fixed,rng)
                    anchor = sum(1<<j for j in rng.sample(range(k),u))
                    ix = list(range(2*k))
                    rng.shuffle(ix)
                    start = len(ix)//10
                    first = refine(k,rows,y,anchor,ix[:start])
                    split = refine(k,rows,y,first,ix[start:])
                    full = refine(k,rows,y,anchor,ix)
                    twice = refine(k,rows,y,full,ix)
                    for a,x in zip(errors,[split,full,twice]):
                        a.append(x.bit_count())
                rec = dict(k=k,design='distinct' if fixed else 'raw',start_errors=u,trials=N)
                for tag,a in zip(['split','full','twice'],errors):
                    rec[tag+'_exact'] = a.count(0)
                    rec[tag+'_mean_errors'] = sum(a)/N
                rec['total_seconds'] = round(perf_counter()-t0,5)
                if writer is None:
                    writer = csv.DictWriter(sys.stdout,fieldnames=rec,lineterminator='\n')
                    writer.writeheader()
                writer.writerow(rec)
                sys.stdout.flush()


def trial(k,fixed,arm,seed,N):
    rng = Random(seed)
    t0 = perf_counter()
    rows,y,t = generate(k,fixed,rng)
    checks = [(mask(row),b) for row,b in zip(rows,y)]
    t1 = perf_counter()
    if arm == 'signed':
        plan = order_plan(k,rows,y,t)
    if arm == 'balls':
        # Exact unnormalised mass through radius two and a mass-one thin branch.
        r = (1-t)/(1+t)
        cols = [0]*k
        for i,(a,_) in enumerate(checks):
            while a:
                lowbit = a & -a
                cols[lowbit.bit_length()-1] |= 1<<i
                a ^= lowbit
        e = sum(y)
        noise = sum(b<<i for i,b in enumerate(y))
        words = [0]
        cdf = [1.]
        for i in range(k):
            for j in range(i+1):
                words.append((1<<i) | (1<<j))
                v = cols[i] ^ noise ^ (cols[j] if i!=j else 0)
                cdf.append(cdf[-1] + r**(v.bit_count()-e))
    t2 = perf_counter()
    counts = counters()
    small = zeros = 0
    for _ in range(N):
        if arm == 'signed':
            x = draw(k,t,checks,plan,rng,counts)
        elif arm == 'balls' and rng.random()*(1+cdf[-1]) >= 1:
            counts['attempts'] += 1
            x = words[choice(cdf,rng)]
        else:
            while True:
                counts['attempts'] += 1
                counts['solves'] += 1
                x,dep = solve(k,checks,t,rng)
                counts['deficient'] += dep
                counts['inconsistent'] += x is None
                if arm == 'rank' and dep:
                    counts['rejected'] += 1
                    continue
                if x is None:
                    x = rng.getrandbits(k)
                break
        small += 3 <= x.bit_count() <= 32
        zeros += x == 0
    t3 = perf_counter()
    return dict(k=k,design='distinct' if fixed else 'raw',seed=seed,arm=arm,N=N,
                **counts,three_to_32=small,zero=zeros,input_s=round(t1-t0,6),
                setup_s=round(t2-t1,6),draw_s=round(t3-t2,6),total_s=round(t3-t0,6))


def benchmark():
    writer = None
    for k,fixed in ((512,False),(1024,True)):
        for seed in range(16000,16004):
            arms = ['signed','rank','balls']
            Random(seed).shuffle(arms)
            for arm in arms:
                rec = trial(k,fixed,arm,seed,64)
                if writer is None:
                    writer = csv.DictWriter(sys.stdout,fieldnames=rec,lineterminator='\n')
                    writer.writeheader()
                writer.writerow(rec)
                sys.stdout.flush()


if __name__ == '__main__':
    s = perf_counter()
    if sys.argv[1:] == ['anchors']:
        anchors()
    elif sys.argv[1:] == ['benchmark']:
        benchmark()
    else:
        print(fixture())
    q = getrusage(RUSAGE_SELF)
    print(f'wall {perf_counter()-s:.3f}s cpu {q.ru_utime+q.ru_stime:.3f}s peak {q.ru_maxrss} KiB',
          file=sys.stderr)
