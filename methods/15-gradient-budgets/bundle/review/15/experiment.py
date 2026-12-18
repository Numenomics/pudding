"""Finite counterchecks for the oracle review. Python standard library only."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, exp, expm1, factorial, fsum, log, log10, log1p, prod, sqrt
from collections import Counter
import json


def step_test(m):
    """C² log steps, exact rational masses, 2m+1 baselines, no quadrature."""
    # width 1/(4m) per transition, average of smoothstep = 1/2.
    # use a common denominator for the signed increments
    d = 4096 * m**2
    den = 8*m*d**m
    increments = []
    for signs in product([-1, 1], repeat=m):
        running = d**m
        area = 0
        for sign in signs:
            new = (running//d)*(d+sign)
            area += running + new
            running = new
        area += 2*m*running
        increments.append((prod(signs), area-den//2))
    moment = lambda k: Q(sum(p*u**k for p, u in increments), 2**m * den**k)
    moments = [moment(k) for k in range(2*m+1)]
    # H_j has a right tail of length 1/4 plus the following transitions.
    lower = factorial(m) * prod(Q(2*m + 2*(m-j) + 1, 8*m*d)
                                for j in range(1, m+1))
    # True normalized probability of the event times parity, divided by A*y.
    def full(y):
        return sum(Q(p*den*y.denominator, den*y.denominator + y.numerator*u)
                   for p, u in increments) / 2**m

    ygrid = [Q(1, 2) + Q(i, 4*m) for i in range(2*m+1)]
    poly = [sum((-y)**k*mk for k, mk in enumerate(moments)) for y in ygrid]
    best = max(range(len(ygrid)), key=lambda i: abs(poly[i]))
    y = ygrid[best]
    exact = full(y)
    r = Q(max(abs(u) for p, u in increments), den)
    tail = r**(2*m+1)/(1-r)
    certificate = lower / 22**(2*m) - tail
    if not (min(moments) >= 0 and moments[m] >= lower and
            abs(exact - poly[best]) <= tail and abs(exact) >= certificate > 0):
        raise AssertionError('step coefficient or interpolation failed')
    signal = y * exact / 4
    return dict(m=m, y=str(y), moment_over_lower=float(moments[m]/lower),
                log10_abs_delta=log10(abs(float(signal))),
                log10_certified=log10(float(certificate/8)),
                tail_over_certificate=float(tail/certificate))


def sign_game(D, oracle):
    """Optimal mean fraction of block parities guessed, two calls, three signs."""
    # Encoding -1 as 1, +1 as 0.  A transition returns its bit and prefix
    # Hamming weight (locally or aggregated). Endpoints/plateaus are dominated.
    actions = list(product(range(3), repeat=D))
    size = 1 << (3*D)
    parity = [tuple(1 - 2*(((x >> (3*i)) & 7).bit_count() & 1)
                    for i in range(D)) for x in range(size)]

    def answer(x, a):
        key = count = 0
        for i, j in enumerate(a):
            local = (x >> (3*i)) & 7
            key = 2*key + ((local >> j) & 1)
            k = (local & ((1 << j)-1)).bit_count()
            if oracle == 'F':
                key = 3*key + k
            elif oracle == 'S':
                count += k
        return key*(2*D+1) + count

    table = {a: [answer(x, a) for x in range(size)] for a in actions}
    # Each leaf may choose the Bayes-optimal label separately for every block.
    def score(worlds, column):
        leaves = {}
        for x in worlds:
            k = column[x]
            if k not in leaves:
                leaves[k] = [0]*D
            totals = leaves[k]
            for i, s in enumerate(parity[x]):
                totals[i] += s
        return sum(sum(map(abs, row)) for row in leaves.values())

    adaptive = fixed = 0
    # Sorting only the first query is valid by exchangeability of blocks.
    for a in combinations_with_replacement(range(3), D):
        first = {}
        for x, label in enumerate(table[a]):
            first.setdefault(label, []).append(x)
        best = [0]*len(first)
        for column in table.values():
            values = [score(w, column) for w in first.values()]
            fixed = max(fixed, sum(values))
            best = list(map(max, best, values))
        adaptive = max(adaptive, sum(best))
    prob = lambda val: str((1+Q(val, D*size))/2)
    return dict(blocks=D, oracle=oracle, worlds=size, fixed=prob(fixed),
                adaptive=prob(adaptive))


def conditional_game(D):
    """Weight of the central aggregate under one or two unread signs per block."""
    # tilt (1-chi/2) with chi the product of unread signs, all observed signs
    # absorbed in the label. For pairs a block's integer sum/2 is -1,0,1.
    counts = Counter({0: 1})
    for i in range(D):
        nxt = Counter()
        for k, v in counts.items():
            for j, weight in [(-1, 1), (0, 6), (1, 1)]:
                nxt[k+j] += v*weight
        counts = nxt
    return dict(blocks=D, single=float(Q(3, 4)**(D//2)),
                pair=float(Q(counts[0], 2**D*comb(2*D, D))))


def projection_test():
    """Rank-two synthetic transcript. Compare direct conditioning with convolution."""
    # Six blocks, two hidden per block, two prefix sums. The two masks per
    # block are nested because both queries traverse prefixes of the same list.
    masks = [(3, 1), (3, 2), (3, 0), (1, 1), (2, 0), (3, 2)]
    labels = [1, -1, 1, 1, -1, 1]
    cols = [(k & 1, k >> 1) for pair in masks for k in pair]
    aa = sum(a*a for a, b in cols)
    ab = sum(a*b for a, b in cols)
    bb = sum(b*b for a, b in cols)
    det = aa*bb - ab*ab
    tau = 0.08
    observed = (0.1, 1.15)

    def norm2(x, y):
        return (bb*x*x - 2*ab*x*y + aa*y*y)/det

    def likelihood(x, y):
        return exp(-norm2(observed[0]-x, observed[1]-y)/(2*tau**2))

    # Untruncated Gaussian likelihood, with a bound on discarded mass below.
    den, num, mass, moment = [], [], [], []
    for sig in product([-1, 1], repeat=len(cols)):
        x = sum(c[0]*s for c, s in zip(cols, sig))
        y = sum(c[1]*s for c, s in zip(cols, sig))
        w = prod(1 - label*sig[2*i]*sig[2*i+1]/2
                 for i, label in enumerate(labels))
        den.append(likelihood(x, y))
        num.append(w*den[-1])
        mass.append(w)
        moment.append(w*norm2(x, y))
    ratio = fsum(num)/fsum(den)
    mean = fsum(moment)/fsum(mass)
    # Independent convolution with exact integer multiplicities.
    def push(tilt):
        counts = Counter({(0, 0): 1})
        for i, label in enumerate(labels):
            nxt = Counter()
            for (x, y), v in counts.items():
                a, b = cols[2*i:2*i+2]
                for s, t in product([-1, 1], repeat=2):
                    nxt[x+s*a[0]+t*b[0], y+s*a[1]+t*b[1]] += v*(2-tilt*label*s*t)
            counts = nxt
        return fsum(v*likelihood(*xy) for xy, v in counts.items())/8**len(labels)
    p0, p1 = push(0), push(1)
    # For Gaussian jitter the density contribution removed by truncation,
    # relative to the peak, is <= 2N exp(-1/(2 tau^2)).
    # For each coordinate use the Gaussian tail with conditional variance
    # tau^2(1-Pjj) and combine its exponent with the projection likelihood.
    loss = 2*len(cols)*exp(-1/(2*tau**2))
    if not (fsum(mass) == 2**len(cols) and mean <= 4 and
            abs(ratio-p1/p0) < 1e-12 and min(p0, p1) > loss):
        raise AssertionError('projection calculation failed')
    return dict(rank=2, signs=len(cols), projected_second_moment=mean,
                ratio=ratio, convolution_abs_diff=abs(ratio-p1/p0),
                truncation_abs_bound=loss*(1+ratio)/(p0-loss))


def cap_test():
    """Finite trial law with nonconstant Poisson counts. No simulation."""
    q = (0.2, 0.3, 0.5)
    lam = (0.05, 0.25, 0.6)
    residual = (0.01, 0.22, 0.15)
    keep = (0.92, 0.55, 0.88)
    weights = [q[i]*keep[i]*exp(-residual[i]) for i in range(3)]
    rho = sum(weights)
    p = [a/rho for a in weights]
    results = []
    for early in [False, True]:
        failed, reached, success = [], [], []
        out = [0.]*3
        pgf_fail = pgf_error = 0.
        s = 1.4
        for j in range(81):
            f, row = 0., []
            for i, (prob, l, r, a) in enumerate(zip(q, lam, residual, keep)):
                pmf = exp(-l)*l**j/factorial(j)
                ok = prob*a*pmf*(1-r/l)**j
                row.append(ok)
                if early:
                    if j == 0:
                        f += prob*(1-a)
                    else:
                        tail = fsum(exp(-l)*l**k/factorial(k) for k in range(j, 101))
                        f += prob*a*tail*(1-r/l)**(j-1)*r/l
                else:
                    f += prob*pmf - ok
            failed.append(f)
            success.append(row)
            pgf_fail += f*s**j
            # First survivor at cost j, summed over any number of zero-cost retries.
            part = [(row[i] + fsum(failed[k]*reached[j-k][i] for k in range(1, j+1)))
                    / (1-failed[0]) for i in range(3)]
            reached.append(part)
            out = list(map(sum, zip(out, part)))
            if j in [2, 4, 6, 8]:
                fallback = 1-sum(out)
                new = [out[i]+fallback*q[i] for i in range(3)]
                chi = sum((x-y)**2/y for x, y in zip(new, p))
                h2 = sum((sqrt(x)-sqrt(y))**2 for x, y in zip(new, p))/2
                D = 10**6
                results.append(dict(early=early, budget=j, fallback=fallback,
                                    joint_atom_TV=-expm1(D*log1p(-fallback)),
                                    joint_H=sqrt(-expm1(D*log1p(-h2))),
                                    chi2_root=sqrt(chi)))
        for i in range(3):
            pgf = fsum(row[i]*s**j for j, row in enumerate(reached))/p[i]
            formula = rho*exp((s-1)*(lam[i]-residual[i]))/(1-pgf_fail)
            pgf_error = max(pgf_error, abs(formula-pgf))
        if pgf_error > 2e-13 or max(abs(x-y) for x, y in zip(out, p)) > 2e-14:
            raise AssertionError('conditional cap PGF failed')
        for d in results[-4:]:
            d['pgf_abs_diff'] = pgf_error
    return results


def main():
    data = dict(steps=[step_test(m) for m in [2, 3, 4, 6, 8, 10]],
                games=[sign_game(D, oracle) for D in [2, 3, 4] for oracle in 'GSF'],
                conditioning=[conditional_game(D) for D in [4, 16, 64, 256]],
                projected=projection_test(), cap=cap_test())
    print(json.dumps(data, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
