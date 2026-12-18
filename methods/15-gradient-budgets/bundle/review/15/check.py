"""Audit saved claims and independently re-run small fixtures in a few seconds."""
import json
from math import isclose, prod
from itertools import product
from pathlib import Path
import experiment
import correction


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def compare(x, y, field='saved'):
    if isinstance(x, list):
        require(len(x) == len(y), field)
        for i, (a, b) in enumerate(zip(x, y)):
            compare(a, b, field+'.'+str(i))
    elif isinstance(x, dict):
        require(x.keys() == y.keys(), field)
        for key in x:
            compare(x[key], y[key], field+'.'+key)
    elif isinstance(x, float):
        require(isclose(x, y, rel_tol=1e-10, abs_tol=1e-13), field)
    else:
        require(x == y, field)


root = Path(__file__).parent
saved = json.loads((root/'results.json').read_text())
extra = json.loads((root/'correction.json').read_text())
# Direct constructive attack, using signs, with no transition table.
hits = 0
for w in product([-1, 1], repeat=9):
    a, b, c = w[:3], w[3:6], w[6:]
    total = b[0]+c[0]  # 1-based action (1,2,2)
    if total:
        second = sum(a[:2])+sum(b[:2])+sum(c[:2])  # (3,3,3)
        amid = second-a[0]-total-b[1]-c[1]
        answers = (a[0]*amid*a[2], total//2*b[1]*b[2], total//2*c[1]*c[2])
    else:
        second = sum(a[:2])+sum(c[:2])  # (3,1,3)
        cfirst = -b[0]
        amid = second-a[0]-cfirst-c[1]
        answers = (a[0]*amid*a[2], 1, cfirst*c[1]*c[2])
    hits += sum(v == prod(row) for v, row in zip(answers, [a, b, c]))
require(hits*12 == 11*512*3, 'constructive attack failed')
known = {'G': ('1/2', '1/2'), 'S': ('7/8', '11/12'), 'F': ('1', '1')}
require(len(saved['games']) == 9, 'missing games')
for row in saved['games']:
    if row['blocks'] == 3:
        compare(row, experiment.sign_game(3, row['oracle']))
        require((row['fixed'], row['adaptive']) == known[row['oracle']], 'wrong optimum')
require(saved['games'][7]['adaptive'] == '13/16', 'wrong D=4 optimum')
compare(saved['steps'], [experiment.step_test(m) for m in [2,3,4,6,8,10]])
require(-55.731 < saved['steps'][-1]['log10_abs_delta'] < -55.730, 'sign cancellation')
compare(saved['conditioning'], [experiment.conditional_game(d) for d in [4,16,64,256]])
t = saved['conditioning'][-1]
require(t['single'] < 2e-16 and t['pair'] > 1.4, 'wrong parity conditioning')
compare(saved['projected'], experiment.projection_test())
require(saved['projected']['truncation_abs_bound'] < 1e-22, 'invalid jitter bound')
compare(saved['cap'], experiment.cap_test())
require(saved['cap'][-1]['joint_H'] < 0.001 and saved['cap'][-1]['joint_atom_TV'] > .93,
        'cap sensitivity control failed')
compare(extra, dict(tilt=[correction.tilted_cap(k) for k in [2,4,8]], repair=correction.repair()))
r = extra['repair'][-1]
require(1e-10 < r['corrected_tv'] < 2e-10 and r['raw_tv'] > .008, 'repair failed')
print('PASS: 512 sign worlds, adaptive score 11/12 vs fixed 7/8, exact step moments,')
print('      total conditioning, cap PGF, tilted overflow and clipped correction.')
