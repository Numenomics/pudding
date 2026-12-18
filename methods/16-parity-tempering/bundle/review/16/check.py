"""Audit tables, moments, signed implementation and projection argument."""
import ast
import csv
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from math import comb

from finite import I, bounds, printable, pair_moments, hit_counts
from sample import fixture, mask, parity

here = Path(__file__).resolve().parent


def read(name):
    with (here/name).open() as f:
        return list(csv.DictReader(f))


def moments():
    # Direct average over ordered words and individual rows. No shell transform.
    k,e,r = 5,2,F(2,5)
    positive = 2*k-e
    for fixed in (False,True):
        rows = list(map(mask,combinations(range(k),3) if fixed else product(range(k),repeat=3)))
        odd = [sum(hit_counts(k,h,[(3,I(1))],fixed)[1::2],I(0)) for h in range(k+1)]
        theory = pair_moments(k,e,I('0.4'),odd,2)
        for i,j in product(range(3),repeat=2):
            def words(h):
                return list(map(mask,combinations(range(k),h)))
            direct = F(0)
            for x,y in product(words(i),words(j)):
                a = [parity(w&x)+parity(w&y) for w in rows]
                direct += (sum(r**n for n in a)/len(a))**positive * (sum(r**(-n) for n in a)/len(a))**e
            assert F(theory[i,j].l) <= direct <= F(theory[i,j].h)
    print('18 signed shell pair moments enclosed by independent enumeration')


def tilted_flow():
    # Exact two-replica arithmetic. One pair of contradictory rows.
    m,k = 6,3
    rows = (1,1,7,4,2,7)
    bad = [sum((parity(a&x)^(i==0))<<i for i,a in enumerate(rows)) for x in range(1<<k)]
    def normalise(a):
        return [v/sum(a) for v in a]
    def csw(t):
        p = 2*t/(1+t)
        pi = normalise([(1-p)**b.bit_count() for b in bad])
        kernel = []
        for b in bad:
            v = [F(0)]*len(pi)
            for s in range(1<<m):
                if s&b:
                    continue
                good = [i for i,c in enumerate(bad) if not c&s]
                w = p**s.bit_count() * (1-p)**(m-b.bit_count()-s.bit_count()) / len(good)
                for j in good:
                    v[j] += w
            assert sum(v)==1
            kernel.append(v)
        cross = F(0)
        for i,j in product(range(len(pi)),repeat=2):
            flow = pi[i]*kernel[i][j]
            assert flow == pi[j]*kernel[j][i]
            if (i==0) != (j==0):
                cross += flow
        return pi,kernel,cross

    a,K,q = csw(F(1,5))
    b,_,_ = csw(F(1,2))
    ix = range(len(a))
    M = 7
    base = {(i,j):a[i]*b[j] for i,j in product(ix,repeat=2)}
    tilt = {z:p*M**z.count(0) for z,p in base.items()}
    norm = sum(tilt.values())
    tilt = {z:p/norm for z,p in tilt.items()}
    for (i,j),v in tilt.items():
        prob = min(1,base[j,i]/base[i,j])
        assert v*prob == tilt[j,i]*min(1,base[i,j]/base[j,i])
    after = {(i,j):sum(tilt[u,j]*K[u][i] for u in ix) for i,j in tilt}
    tv = sum(abs(after[z]-p) for z,p in tilt.items())/2
    assert 0 < tv <= M*q
    assert sum(tilt[i,0] for i in ix) == M*b[0]/(1+(M-1)*b[0])
    print('Exact signed CSW, exchange invariance, tilt and marginal identities passed')


def interpolated_checks():
    # A parity triangle disagrees with a singleton observation of bit zero.
    # Split each signed row into the retained parity and its own unary costs.
    rows = [(7,0),(1,1)]
    for parity_power in range(5):
        single_power = 4-parity_power
        augmented = [(a,b,parity_power) for a,b in rows]
        augmented += [(i,b,single_power) for a,b in rows for i in [1,2,4] if i&a]
        base = F(2,3)
        mass = []
        for x in range(8):
            v = sum(parity(a&x)^b for a,b in rows)
            H = sum((1-2*b)*(a&x).bit_count() for a,b in rows)
            mass.append(base**(parity_power*(v-1)+single_power*H))
        pi = [v/sum(mass) for v in mass]
        flow = [[F(0) for _ in pi] for _ in pi]
        for x,p in enumerate(pi):
            satisfied = [(a,b,pow_) for a,b,pow_ in augmented if parity(a&x)==b]
            for flags in product(range(2),repeat=len(satisfied)):
                w = p
                retained = []
                for flag,(a,b,pow_) in zip(flags,satisfied):
                    w *= 1-base**pow_ if flag else base**pow_
                    if flag:
                        retained.append((a,b))
                good = [j for j in range(8) if all(parity(a&j)==b for a,b in retained)]
                for j in good:
                    flow[x][j] += w/len(good)
        for i in range(8):
            assert sum(flow[i]) == pi[i]
            assert all(flow[i][j]==flow[j][i] for j in range(8))
    print('Five exact parity-to-product joint distributions satisfy detailed balance')


def tables():
    old = {256:('0.17666711997','0.23980761960'),512:('0.02189611101','0.25417242506'),
           1024:('0.00659061457','0.25963745732'),2048:('0.00235321997','0.26337583729')}
    seen=set()
    for row in read('bounds.csv'):
        k,e,fixed = int(row['k']),int(row['errors']),row['design']=='distinct'
        seen.add((k,e,fixed))
        actual = {key:str(val) for key,val in printable(bounds(k,e,fixed)).items()}
        assert row == actual, (row,actual)
        if not fixed and not e:
            assert (row['original_upper'],row['original_lower']) == old[k]
        if (k,e,fixed)==(512,0,False):
            assert float(row['pair_upper']) < .017 < .052 < float(row['pairs_lower'])
            assert float(row['rank_lower']) > .706
        if (k,e,fixed)==(1024,64,True):
            assert float(row['pair_upper']) < .000483 < .00329 < float(row['pairs_lower'])
    assert seen == {(k,e,f) for k in old for e in [0,k//16] for f in (False,True)}
    print('All 16 directed rows and all eight original endpoints match')


def experiments():
    found = fixture()
    stored = ast.literal_eval((here/'fixture.txt').read_text())
    for key,v in found.items():
        assert abs(v-stored[key]) < 1e-10
    assert found['observed_vs_law'] < .015
    assert abs(found['attempts']/found['draws']-found['expected_attempts'])<.01
    assert found['skipped_rejection_vs_law'] > .09 and found['law_vs_truth']>.15
    anchor = read('anchors.csv')
    assert len(anchor)==12
    near = [a for a in anchor if int(a['start_errors']) < int(a['k'])//4]
    assert len(near)==6 and sum(int(a['twice_exact']) for a in near)==187
    assert sum(int(a['twice_exact']) for a in anchor)==187
    logs = read('trials.csv')
    assert len(logs)==24
    for r in logs:
        assert int(r['attempts'])==int(r['N'])+int(r['rejected'])
        assert abs(sum(float(r[key]) for key in ('input_s','setup_s','draw_s'))-float(r['total_s'])) < 3e-6
    for k,target in [('512',10),('1024',3)]:
        for arm in ('signed','balls','rank'):
            group = [r for r in logs if r['k']==k and r['arm']==arm]
            assert {int(r['seed']) for r in group} == set(range(16000,16004))
            assert sum(int(r['three_to_32']) for r in group)==(target if arm=='signed' else 0)
    print('Signed draw fixture replayed, anchor and run summaries match')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required. Run without -O.')
    moments()
    tilted_flow()
    interpolated_checks()
    experiments()
    tables()
