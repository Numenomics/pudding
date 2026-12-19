"""Audit the recorded experiment and check finite examples without C++ or packages."""
import csv
from itertools import product
from math import cosh, exp, isclose, isfinite, log, sqrt, tanh
from pathlib import Path
from statistics import mean, stdev

ROOT = Path(__file__).resolve().parent
J_VALUES = (0., .12, .28, .38)
METHODS = ("exchange1", "forest1", "exchange16", "forest4", "bethe", "score", "exact")
BLOCKS, PAIRS, W, H = 64, 128, 10, 32


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def near(a, b, tol=1e-10):
    require(isclose(a, b, rel_tol=tol, abs_tol=tol), f"{a} differs from {b}")


def law(fields, bonds):
    weights = {}
    for x in product((-1, 1), repeat=len(fields)):
        weights[x] = exp(sum(i*j for i, j in zip(fields, x)) +
                         sum(j*x[s]*x[t] for s, t, j in bonds))
    return [(x, w/sum(weights.values())) for x, w in weights.items()]


def examples():
    # A triangle with the queried edge selected as the chord.
    j = .05
    r, p = tanh(2*j), 1-exp(-4*j)
    pi = law([0]*3, [(0, 1, j), (1, 2, j), (0, 2, j)])
    c = sum(w*x[0]*x[2] for x, w in pi)
    f2 = o2 = ef = eo = 0.
    for (x, a), (y, b) in product(pi, repeat=2):
        d = [(s-t)//2 for s, t in zip(x, y)]
        if not (d[0] and d[2]):
            continue
        direct = p if d[0] == d[2] else 0
        via = p**2 if d[0] == d[1] == d[2] else 0
        oracle = 2*(direct+(1-direct)*via)
        m1, m2 = 2*r, 4*r*r
        if d[1]:
            m1 = 2*(direct+(1-direct)*r*r)
            m2 = 4*(direct+(1-direct)*r**4)
        ef += a*b*m1
        eo += a*b*oracle
        f2 += a*b*m2
        o2 += a*b*oracle**2
    near(ef, c)
    near(eo, c)
    vf, vo, vb = f2-c*c, o2-c*c, 2*c-c*c
    require(vo < vf < vb, "triangle variance ordering")
    print(f"Triangle J=.05 variances  forest={vf:.9f}  infinite={vo:.9f}  one={vb:.9f}")

    # Conditional diagonal and the readout e_1^T C (1,-2).
    j = .6
    pi = law([0]*2, [(0, 1, j)])
    vf = vh = 0.
    t, r = tanh(j), tanh(2*j)
    for (x, a), (y, b) in product(pi, repeat=2):
        off = 2*r*all(s != z for s, z in zip(x, y))
        target = 1-2*t
        vf += a*b*(1-x[0]*y[0]-2*off-target)**2
        vh += a*b*(1-t*t*x[1]*y[1]-2*off-target)**2
    require(vh > vf and 1+t*t < 2*r, "diagonal correction controls")
    print(f"Dimer J=.6 directional variances  forest={vf:.9f}  corrected={vh:.9f}")

    # Directly enumerate the conditional crossing argument under nonmatching pins.
    edges = [(0, 1, .17), (1, 2, .28), (2, 3, .24), (3, 0, .19)]
    def pinned(a, b):
        return law([.13, -.18+.31*a, .08, .11+.42*b], edges)
    def crossing(p1, p2):
        plus = minus = prod = 0.
        for (x, a), (y, b) in product(p1, p2):
            d = [(s-t)//2 for s, t in zip(x, y)]
            prod += a*b*d[0]*d[2]
            probs = [(1-exp(-4*j))*(d[i] == d[k] != 0) for i, k, j in edges]
            for mask in product((False, True), repeat=4):
                if not ((mask[0] and mask[1]) or (mask[2] and mask[3])):
                    continue
                q = a*b
                for bit, prob in zip(mask, probs):
                    q *= prob if bit else 1-prob
                if d[0] == 1:
                    plus += q
                else:
                    minus += q
        return plus, minus, prod
    hi, lo = pinned(1, 1), pinned(-1, -1)
    pos, neg, prod = crossing(hi, lo)
    require(pos+neg <= prod+1e-12, "nonnegative biases on different components")
    for a, b, c, d in product((-1, 1), repeat=4):
        x, y, z = crossing(pinned(a, b), pinned(c, d))
        require(max(x, y) <= pos+1e-12, "opposing boundary failed")
        if (a, b) == (c, d):
            near(x+y, z)
    print(f"Cycle, 16 pairs of boundary conditions  opposing connectivity={pos+neg:.9f}  E[D0 D2]={prod:.9f}")


def walsh(x):
    step = 1
    while step < len(x):
        for s in range(0, len(x), 2*step):
            for i in range(s, s+step):
                x[i], x[i+step] = x[i]+x[i+step], x[i]-x[i+step]
        step *= 2


def contraction(j, rows):
    # Independent reference, carrying four moments in a single forward pass.
    # The row transition is a convolution on the Boolean cube, diagonal in Walsh basis.
    states = list(product((-1, 1), repeat=W))
    q = len(states)
    spectrum = [(2*cosh(j))**W*tanh(j)**s.bit_count()/q for s in range(q)]
    acc = [[1.]*q]+[[0.]*q for _ in range(3)]
    weights = [(1+i%7)/7 if not r["v"] else 0. for i, r in enumerate(rows)]
    for y in range(H):
        if y:
            for a in acc:
                walsh(a)
                for k, c in enumerate(spectrum):
                    a[k] *= c
                walsh(a)
        row = rows[y*W:(y+1)*W]
        for k, s in enumerate(states):
            e = sum(a*b["h"] for a, b in zip(s, row))+j*sum(a*b for a, b in zip(s, s[1:]))
            w = exp(e)
            u = sum(a*weights[y*W+i] for i, a in enumerate(s))
            v = sum(a*b["v"] for a, b in zip(s, row))
            z, a, b, c = (r[k] for r in acc)
            acc[0][k] = w*z
            acc[1][k] = w*(a+u*z)
            acc[2][k] = w*(b+v*z)
            acc[3][k] = w*(c+u*b+v*a+u*v*z)
        norm = sum(acc[0])
        for a in acc:
            for k in range(q):
                a[k] /= norm
    z, a, b, c = map(sum, acc)
    near(a/z, sum(w*r["mean"] for w, r in zip(weights, rows)), 1e-9)
    near(c/z-a*b/z**2, sum(w*r["truth"] for w, r in zip(weights, rows)), 1e-9)


def audit_reference(j, rows):
    require([r["i"] for r in rows] == list(range(W*H)), "bad site list")
    for i, r in enumerate(rows):
        x, y = i%W, i//W
        exposure = .75+.05*((3*x+5*y)%11)
        near(r["h"], .5*(log(1.5)*r["count"]-exposure))
        near(r["v"], -.5*exposure if 2 <= x <= 6 and 9 <= y <= 18 else 0.)
        near(r["truth"], r["fd"], 3e-8)
        if not j:
            near(r["truth"], r["v"]/cosh(r["h"])**2)
        # Reconstruct the edge Hessian from the exact means and test its solve.
        d = sqrt(1-r["mean"]**2)
        lhs = r["bethe_oracle"]/d
        for k in (i-1, i+1, i-W, i+W):
            if k < 0 or k >= len(rows) or abs(k%W-x)+abs(k//W-y) != 1:
                continue
            u = rows[k]
            e = sqrt(1-u["mean"]**2)
            a = 1-tanh(2*j)*r["mean"]*u["mean"]
            b = tanh(2*j)*d*e
            rho = b/(a+sqrt(a*a-b*b))
            lhs += rho*(rho*r["bethe_oracle"]/d-u["bethe_oracle"]/e)/(1-rho*rho)
        near(lhs, d*r["v"])
    contraction(j, rows)


def se(v):
    return stdev(v)/sqrt(len(v))


def main():
    examples()
    tiny = [[float(v) for v in row.split()] for row in (ROOT/"tiny.txt").read_text().splitlines()]
    require(tuple(row[0] for row in tiny) == J_VALUES, "missing exhaustive checks")
    for j, p, c in tiny:
        require(0 <= p < 1e-13 and 0 <= c < 1e-12, f"invalid sampler or response, J={j}")
    with (ROOT/"reference.csv").open() as f:
        ref = [{k: float(v) for k, v in row.items()} for row in csv.DictReader(f)]
    with (ROOT/"blocks.csv").open() as f:
        blocks = [{k: v if k == "method" else float(v) for k, v in r.items()}
                  for r in csv.DictReader(f)]
    require(len(ref) == len(J_VALUES)*W*H, "missing reference")
    require(len(blocks) == len(J_VALUES)*len(METHODS)*BLOCKS, "missing blocks")
    print("All signals and squared losses in spin units. Times are mean microseconds.")
    for j in J_VALUES:
        rows = [r for r in ref if r["J"] == j]
        audit_reference(j, rows)
        out = [r for r in rows if not r["v"]]
        sig = sum(r["truth"]**2 for r in out)
        full = sum(r["truth"]**2 for r in rows)
        print(f"\nJ={j:g}   signal_out={sig:.9g}   signal_all={full:.9g}")
        if j:
            floor = sum(r["truth"]**2*(2/(1-r["mean"]**2)-1) for r in out)/(sig*PAIRS)
            bias = sum((r["bethe_oracle"]-r["truth"])**2 for r in out)/sig
            print(f"relative pair floor={floor:.9f}   Bethe at exact means={bias:.9f}")
        print("method        out_loss   out_se    full_loss  input   setup   sample    post   total  failures")
        losses = {}
        for m in METHODS:
            group = [r for r in blocks if r["J"] == j and r["method"] == m]
            require([r["block"] for r in group] == list(range(BLOCKS)), f"block mismatch {j} {m}")
            for r in group:
                near(r["signal_out"], sig)
                near(r["signal_all"], full)
                require(0 <= r["loss_out"] <= r["loss_all"] < 1e6, "invalid loss")
                require(all(isfinite(r[k]) and r[k]>=0 for k in r if k.endswith("_us")), "bad times")
                if m == "exact":
                    near(r["loss_all"], 0.)
                if not j:
                    near(r["loss_out"], 0.)
            times = [mean(r[k+"_us"] for r in group) for k in ("input", "setup", "sample", "post")]
            losses[m] = v = [r["loss_out"]/(sig if j else 1) for r in group]
            all_loss = mean(r["loss_all"] for r in group)/full
            print(f"{m:11} {mean(v):10.7f} {se(v):9.7f} {all_loss:10.7f}",
                  *(f"{x:7.1f}" for x in [*times, sum(times)]), int(sum(r["failed"] for r in group)))
        if j:
            for a, b in (("exchange16", "forest4"), ("forest4", "score"), ("forest4", "bethe")):
                diffs = [x-y for x, y in zip(losses[a], losses[b])]
                print(f"{a} minus {b}   {mean(diffs):.8f} +/- {se(diffs):.8f}")
                direction = -1 if b == "bethe" and j == .38 else 1
                require(direction*mean(diffs)>3*se(diffs), "changed paired comparison")
            require(mean(losses["score"])+3*se(losses["score"])<floor, "score no longer below pair floor")
    print("\nPASS")


if __name__ == "__main__":
    main()
