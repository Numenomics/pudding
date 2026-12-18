"""Recompute the median component timings and throughput from the raw trials."""
import csv
import statistics
from pathlib import Path
from collections import defaultdict


def summarize(path):
    groups = defaultdict(list)
    with path.open() as stream:
        for row in csv.DictReader(stream):
            groups[row['case'],row['arm']].append(row)
    for (case,arm),data in sorted(groups.items()):
        def med(f):
            return statistics.median(f(r) for r in data)
        def sec(r):
            return float(r['setup_s'])+float(r['production_s'])
        def per_draw(r,cold):
            n = int(r['returned'])
            return 1000*(sec(r) if cold else float(r['production_s']))/n if n else float('inf')
        yield [case,arm,len(data),sum(r['status']!='ok' for r in data),
               med(lambda r:int(r['budget'])),med(lambda r:int(r['returned'])),
               med(lambda r:int(r['full'])),round(med(lambda r:float(r['floor'])),6),
               round(med(lambda r:1000*float(r['setup_s'])),2),
               round(med(lambda r:1000*float(r['production_s'])),2),
               round(med(lambda r:per_draw(r,True)),5),
               round(med(lambda r:per_draw(r,False)),5)]


if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    with (root/'summary.csv').open('w') as stream:
        wr = csv.writer(stream,lineterminator='\n')
        wr.writerow('case arm cases declined budget returned full floor setup_ms draw_ms cold_ms_per_return warm_ms_per_return'.split())
        wr.writerows(summarize(root/'trials.csv'))
