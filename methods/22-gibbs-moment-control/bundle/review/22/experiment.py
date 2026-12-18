"""One fixed protocol after exploratory work. Times are single-process CPU seconds."""
from model import Model, np, chain, estimate, masks, orchard
from time import process_time
import resource
import csv


def heldout():
    # A new strong, incomplete crossed design. Four or five edges per group.
    rng = np.random.default_rng(20261216)
    group = np.arange(8)
    d = np.zeros((8, 8))
    for delta in [0, 1, 3, 5]:
        d[group, (group+delta)%8] = 1
    d[::2, (group[::2]+2)%8] = 1
    h = rng.normal(size=16)
    h -= h.mean()
    b = rng.uniform(-1.6, -.2, size=16)
    j = np.zeros((16, 16))
    j[:8, 8:] = .96*d/np.linalg.norm(d, 2)
    return Model(h, b, j+j.T)


def protocols():
    out = {'RB': (0, 'plain', 'ols'), 'P4B': (4, 'B', 'ols'),
           'P5': (5, 'plain', 'ols'), 'P5B': (5, 'B', 'ols'),
           'P5C': (5, 'cubic', 'ols'), 'P8': (8, 'plain', 'ols')}
    for code, kind in [('P6', '{}'), ('F', 'trig-{}-2-1.6')]:
        for suffix, style in [('', 'plain'), ('B', 'B'), ('Q', 'full'), ('L', 'learn'), ('C', 'cubic')]:
            out[code+suffix] = (6 if code == 'P6' else 2, kind.format(style), 'ols')
    out['FBdirect'] = (2, 'trig-B-2-1.6', 'direct')
    out['FBupdate'] = (2, 'trig-B-2-1.6', 'residual')
    return out


def pilot():
    # Retiming budget for the prior exploratory frequency search, including one failed run
    # (now repaired), charged to each Fourier method when reported as a tuned procedure.
    tried = [(2, 2, 1.), (1, 3, 1.), (1, 3, .8), (1, 4, .8), (2, 3, 1.), (2, 3, .75), (2, 3, 1.2),
             (2, 2, 1.3), (2, 2, 1.6), (2, 2, 1.9), (1, 3, 1.4), (1, 3, 1.7),
             (1, 4, 1.5), (1, 4, 1.25)]
    for kind in ['plain', 'B', 'cubic', 'full']:
        for degree, N, step in tried:
            yield f'pilot-{kind}-{degree}-{N}-{step}', (degree, f'trig-{kind}-{N}-{step}', 'ols')


def main():
    with open('results.csv', 'w', newline='') as raw, open('reference.csv', 'w', newline='') as ref:
        score = csv.writer(raw)
        truth_out = csv.writer(ref)
        score.writerow(['case', 'batch', 'seed', 'method', 'setup_chain', 'fit_evaluate', 'mse_chain', 'mse_pool', 'max_abs'])
        truth_out.writerow(['case', 'norm', 'reference_cpu']+[f'p{i}' for i in range(16)])
        for ix, (case, fn) in enumerate([('broad', lambda: orchard(1.)), ('weak', lambda: orchard(.15)),
                                         ('transfer', heldout)]):
            model = fn()
            start = process_time()
            truth = masks(model)
            timing = process_time()-start
            truth_out.writerow([case, np.linalg.norm(model.j, 2), timing, *truth])
            ref.flush()
            for batch in range(-1 if ix == 0 else 0, 16):
                seed = 408 if batch == -1 else 9030541+100*ix+batch
                start = process_time()
                model = fn()
                x = chain(model, seed, 64, 128, 64)
                common = process_time() - start
                cases = list(pilot()) if batch == -1 else list(protocols().items())
                np.random.default_rng(seed+2555).shuffle(cases)
                for name, args in cases:
                    start = process_time()
                    result = estimate(model, x, *args)
                    secs = process_time() - start
                    err = result-truth
                    score.writerow([case, batch, seed, name, common, secs, np.mean(err**2),
                                    np.mean(err.mean(0)**2), np.max(abs(err))])
                raw.flush()
            print(case, 'complete', flush=True)


if __name__ == '__main__':
    # Bound the entire Linux process, including libraries, on the shared host.
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (384*1024**2, hard))
    main()
    print('peak RSS (KiB)', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
