"""Recompute the aggregate table and paired bootstrap from saved batches."""
from experiment import protocols, np
import csv


def load():
    with open('results.csv') as fd:
        rows = list(csv.DictReader(fd))
    pilots = [row for row in rows if int(row['batch']) < 0]
    assert len(pilots) == 56
    tune = float(pilots[0]['setup_chain']) + sum(float(r['fit_evaluate']) for r in pilots)
    data = {}
    seen = set()
    for r in rows:
        i = int(r['batch'])
        if i < 0:
            continue
        case, name = r['case'], r['method']
        key = (case, name, i)
        assert key not in seen and 0 <= i < 16
        seen.add(key)
        records = data.setdefault(case, {}).setdefault(name, np.full((16, 3), np.nan))
        records[i] = [float(r['setup_chain'])+float(r['fit_evaluate']), float(r['mse_chain']), float(r['mse_pool'])]
    assert set(data) == {'broad', 'weak', 'transfer'}
    for case in data.values():
        assert set(case) == set(protocols())
        for arr in case.values():
            assert np.all(np.isfinite(arr)) and arr.min() > 0
    return data, tune


def aggregate(data, tune):
    for case, methods in data.items():
        for name in protocols():
            times, per, pooled = methods[name].T
            total = times.mean()
            tuned = total + (tune/16 if name.startswith('F') else 0.)
            yield (case, name, total, np.sqrt(per.mean()), np.sqrt(pooled.mean()),
                   total*per.mean(), total*pooled.mean(), tuned*per.mean(),
                   tuned*pooled.mean(), np.max(per)/np.sum(per))


def compare(data):
    idx = np.random.default_rng(41333).integers(0, 16, (10000, 16))
    for case, methods in data.items():
        for rival, test in [('P5', 'P4B'), ('P6', 'P6B'), ('P6Q', 'P6C'), ('P6B', 'P6C'),
                            ('P5', 'FB'), ('P6B', 'FB'), ('F', 'FB'), ('FQ', 'FB'),
                            ('FL', 'FB'), ('FB', 'FC'), ('FB', 'FBupdate'), ('P6C', 'FC')]:
            a, b = methods[rival], methods[test]
            for i, unit in [(1, 'chain'), (2, 'pool')]:
                def score(q):
                    return q[..., 0].mean(-1)*q[..., i].mean(-1)
                wins = np.count_nonzero(a[:, 0]*a[:, i] > b[:, 0]*b[:, i])
                ratio = score(a)/score(b)
                lo, hi = np.quantile(score(a[idx])/score(b[idx]), [.025, .975])
                yield case, rival, test, unit, ratio, lo, hi, wins


if __name__ == '__main__':
    data, tune = load()
    print(f'Fourier exploratory charge = {tune:.4g} CPU s')
    with open('summary.csv', 'w', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(['case', 'method', 'batch_cpu', 'rmse_chain', 'rmse_pool', 'cpu_mse_chain',
                         'cpu_mse_pool', 'tuned_chain', 'tuned_pool', 'max_batch_fraction_chain'])
        writer.writerows(aggregate(data, tune))
    with open('pairs.csv', 'w', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(['case', 'rival', 'test', 'unit', 'ratio', 'lo', 'hi', 'wins'])
        writer.writerows(compare(data))
