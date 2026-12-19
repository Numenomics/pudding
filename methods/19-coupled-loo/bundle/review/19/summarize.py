from collections import defaultdict
from statistics import median,mean
import csv
from pathlib import Path


def summarize():
    table = defaultdict(list)
    with Path(__file__).with_name('trials.csv').open() as f:
        for r in csv.DictReader(f):
            table[r['fixture'],r['method']].append(r)
    for (name,method),rows in sorted(table.items()):
        ok = [r for r in rows if r['status']=='ok']
        out = dict(fixture=name, method=method, runs=len(rows), failed=len(rows)-len(ok),
                   ms=median(float(r['ms']) for r in rows))
        for col in ['setup','draws','candidates','scans','split','kmax','effect',
                    'point','total','max_effect','max_point']:
            a = [float(r[col]) for r in ok if r[col]]
            if not a:
                val = ''
            elif col in ('effect','point','total'):
                val = mean(x*x for x in a)**.5
            elif col.startswith('max') or col=='kmax':
                val = max(a)
            elif col=='setup':
                val = median(a)
            else:
                val = mean(a)
            out[col] = val
        yield {k:format(v,'.6g') if isinstance(v,float) else v for k,v in out.items()}


if __name__ == '__main__':
    import sys
    rows = list(summarize())
    writer = csv.DictWriter(sys.stdout,fieldnames=rows[0].keys(),lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
