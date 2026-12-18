"""Finite charge-tilting and stochastic correction tests. No sampled errors."""
from math import comb, exp, factorial, fsum
import json


def tilted_cap(k):
    q = (0.2, 0.3, 0.5)
    lam = (0.05, 0.25, 0.6)
    residual = (0.01, 0.22, 0.15)
    keep = (0.92, 0.55, 0.88)
    s = 1.5
    rho = sum(w*a*exp(-r) for w, a, r in zip(q, keep, residual))
    guaranteed = 0.4
    C = sum(w*(exp((s-1)*l)-guaranteed*exp(-l)) for w, l in zip(q, lam))
    if not 0 < C < 1:
        raise AssertionError('tilted geometric envelope fails')
    pmf = lambda l, j: exp(-l)*l**j/factorial(j)
    # First evaluate P[overflow | location] via finite renewal recursion.
    f = [sum(w*pmf(l, j)*(1-a*(1-r/l)**j)
             for w, l, a, r in zip(q, lam, keep, residual)) for j in range(k+1)]
    direct = []
    for l, r in zip(lam, residual):
        success = []
        for j in range(k+1):
            success.append((rho*pmf(l-r, j) + fsum(f[h]*success[j-h]
                                                   for h in range(1, j+1)))/(1-f[0]))
        direct.append(1-fsum(success))
    # Now enumerate the estimator under the tilted sampling measure.
    # m is the mark count in an attempted failure.  Subtract the guaranteed
    # zero-cost successes before drawing this trial and test for actual failure.
    cutoff = 52
    failed = []
    for j in range(cutoff+1):
        mass = 0.
        for w, l, a, r in zip(q, lam, keep, residual):
            # Unnormalized mass of (state, count) given no guarantee.
            base = w*exp((s-1)*l)*pmf(s*l, j)
            if j == 0:
                base *= 1-guaranteed
                prob_fail = (1-a)/(1-guaranteed)
            else:
                prob_fail = 1-a*(1-r/l)**j
            mass += base*prob_fail/C
        failed.append(mass)
    through = [1.] + [0.]*cutoff
    mixture = [0.]*(cutoff+1)
    for count in range(100):
        for j in range(cutoff+1):
            mixture[j] += (1-C)*C**count*through[j]
        through = [fsum(through[j-h]*failed[h] for h in range(j+1))
                   for j in range(cutoff+1)]
    estimate = []
    for l, r in zip(lam, residual):
        mean = s*(l-r)
        value = fsum(mixture[j]*pmf(mean, h)*s**(-j-h)
                     for j in range(cutoff+1)
                     for h in range(max(0, k+1-j), cutoff+1))
        # One Bernoulli-rho trial and an independent Poisson no-veto test.
        estimate.append(value*rho/(1-C)*exp((s-1)*l)*exp(-(s-1)*r))
    error = max(abs(x-y) for x, y in zip(direct, estimate))
    if error > 3e-14:
        raise AssertionError('tilted overflow identity failed')
    return dict(cap=k, C=C, direct=direct, tilted=estimate, max_abs_error=error)


def repair(D=192, u=0.003):
    """Exact finite sums up to floating rounding, all ratios indexed by Hamming weight."""
    p = [comb(D, j)/2**D for j in range(D+1)]
    ratio = lambda j, v: (1+v)**j * (1-v)**(D-j)
    q = [w * ratio(j, u/2) for j, w in enumerate(p)]
    # For X with j positive signs, Z_i = u Y_i, where P(Y_i=X_i)=3/4.
    # Compute the conditional law of the number of positive Y_i.
    conditional = []
    for j in range(D+1):
        law = [1.]
        for k in range(D):
            prob = 0.75 if k < j else 0.25
            law = [a*(1-prob)+b*prob for a, b in zip(law+[0.], [0.]+law)]
        conditional.append(law)
    tv = lambda a, b: fsum(abs(x-y) for x, y in zip(a, b))/2
    output = []
    for a in [0.01, 0.1, 0.2]:
        for noisy in [False, True]:
            # Baseline uses exact pointwise capped/target ratios for free.
            val = [1-(1-a)*ratio(j, u if noisy else u/2) for j in range(D+1)]
            capped = [min(2*a, max(0., v)) for v in val]
            weight = ([fsum(x*y for x, y in zip(law, capped)) for law in conditional]
                       if noisy else capped)
            avg = fsum(w*x for w, x in zip(weight, p))
            eps = fsum(w*abs(x-y) for w, x, y in zip(p, val, capped))
            new = [(1-a)*x+a*w*y/avg for x, w, y in zip(q, p, weight)]
            if abs(fsum(new)-1) > 1e-12 or tv(new, p) > eps+1e-13:
                raise AssertionError('invalid signed correction bound')
            output.append(dict(blocks=D, u=u, branch=a, noisy=noisy, raw_tv=tv(p, q),
                               corrected_tv=tv(new, p), clipping_l1=eps,
                               acceptance=avg/(2*a), expected_extra_vectors=2*a*a/avg))
    return output


if __name__ == '__main__':
    print(json.dumps(dict(tilt=[tilted_cap(k) for k in [2, 4, 8]], repair=repair()),
                     indent=2, allow_nan=False))
