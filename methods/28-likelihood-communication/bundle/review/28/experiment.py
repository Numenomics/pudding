"""Finite design experiment for #28. Run with python3 -B experiment.py."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

import json
import math
import sys
import time
from pathlib import Path
from collections import Counter
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EPS = 1.e-4
LEVELS = range(-18, 5)
RICE = (0, 1, 2, 3, 4, 5, 6, 8)
TIMER = time.process_time


def gamma(n):
    bits = f"{n+1:b}"
    return "0"*(len(bits)-1) + bits


class Reader:
    def __init__(self, bits):
        self.bits = bits
        self.pos = 0

    def take(self, n):
        if not n:
            return 0
        self.pos += n
        if self.pos > len(self.bits):
            raise ValueError("truncated")
        return int(self.bits[self.pos-n:self.pos], 2)

    def gamma(self):
        zeros = self.bits.index("1", self.pos) - self.pos
        self.pos += zeros
        return self.take(zeros+1)-1


def measured_data(name):
    """Same model as the issue. Original responses also have exact small alphabets."""
    if name == "schools":
        raw = json.loads((ROOT/"apin/models/data/eight_schools.json").read_text())
        y = np.array(raw["y"], float)
        S = np.array(raw["sigma"], float)
        A = np.diag(S*S)+25.
        U = np.column_stack((np.ones(len(y)), 1/S))
        E, alphabet, codes = 16., 64, (y+32).astype(int)
        assert np.all(codes == y+32)
    else:
        raw = np.loadtxt(ROOT/"papers/13-single-pass-genbayes/code/python/data/boston.csv",
                         delimiter=",", skiprows=1)
        X = np.delete(raw[:, :-1], 11, axis=1)
        X = (X-X.mean(0))/X.std(0)
        sq = (X*X).sum(1)
        A = np.exp(-(sq[:, None]+sq[None, :]-2*X@X.T)/24.)+.002*np.eye(len(X))
        y = (raw[:, -1]-22.)/10.
        U = np.column_stack((np.ones(len(y)), X[:, 5], X[:, 7]))
        E, alphabet, codes = 16384., 501, np.rint(10*raw[:, -1]).astype(int)
        assert np.all(codes/10 == raw[:, -1])
    assert np.all((0 <= codes) & (codes < alphabet))
    counts = Counter(codes)
    n, d = len(y), len(counts)
    # Choose occupied values, positive counts (composition), then permutation.
    choices = (math.comb(alphabet, d) * math.comb(n-1, d-1) *
               (math.factorial(n)//math.prod(math.factorial(m) for m in counts.values())))
    exact = dict(fixed=n*(alphabet-1).bit_length(), radix=(alphabet**n-1).bit_length(),
                 hist= (min(alphabet, n)-1).bit_length()+(choices-1).bit_length())
    a, V = np.linalg.eigh(A)
    W = np.linalg.qr((V.T@U)/np.sqrt(a[:, None]), mode="reduced")[0]
    z = (V.T@y)/np.sqrt(a)
    return a, W, z, E, exact


def synthetic(rank, k=32, width=8.):
    """Repeated eigenvalues, anchor included at the largest one."""
    rng = np.random.default_rng(12837+rank)
    a = np.repeat(np.exp(np.linspace(0., width, k)), rank+1)
    a = np.r_[a, np.full(rank, a[-1])]
    W = np.zeros((len(a), rank))
    W[:k*(rank+1)].reshape(k, rank+1, rank)[:, 1:] = np.eye(rank)/math.sqrt(2*k)
    W[-rank:] = np.eye(rank)/math.sqrt(2)
    b = rng.normal(size=len(a))
    b[:-rank] *= .8/np.linalg.norm(b[:-rank])
    b[-rank:] = .5/math.sqrt(rank)
    E = 64.
    return a, W, b*math.sqrt(E), E, dict(binary64=64*len(a))


def setup(a, W, E):
    # Repeated eigenspaces are public. Use the same scalar grid for both codecs.
    x, group = np.unique(a, return_inverse=True)
    t = np.r_[0., np.exp(np.linspace(math.log(x[0])-15, math.log(x[-1])+15, 1025)),
              1.e20*x[-1]]
    K = x/(x+t[:, None])
    U, s, V = np.linalg.svd(K, full_matrices=False)
    peak = np.max(np.abs(U), axis=0)*s
    # Mode j has cross moment E W^T diag(V[j,group]) b inside this ellipsoid.
    axes, bases = [], []
    for row in V:
        D = row[group, None]*W
        values, basis = np.linalg.eigh(D.T@D)
        axes.append(E*np.sqrt(np.maximum(values, 0.)))
        bases.append(basis)
    return x, group, V, peak, E*np.abs(V).max(axis=1), np.array(axes), np.array(bases)


def features(plan, z, W, E):
    x, group = plan[:2]
    targets = np.zeros((len(x), W.shape[1]+1))
    np.add.at(targets, group, np.column_stack((z*z, math.sqrt(E)*z[:, None]*W)))
    return targets


def modes(plan, level):
    _, _, _, peak, scalar, axes, bases = plan
    for j in range(len(peak)):
        step = EPS*2.**(level/2)/max(1.e-200, float(peak[j]))
        if scalar[j] > step/2:
            yield j, None, step, np.array([scalar[j]])
        active = axes[j] > step/12
        if np.any(active):
            yield j, bases[j][:, active], step/6, axes[j, active]


def parameters(delta, axes, option):
    step = delta/math.sqrt(len(axes))
    for a in axes:
        if option is None:
            # Scalar intervals have to cover the full projected coordinate range.
            offset = math.ceil(float(a)/step)
            yield step, (2*offset).bit_length(), offset
        else:
            width = max(0, math.floor(math.log2(float(a)/delta))-RICE[option])
            yield step, width, None


def encode(plan, projected, level, option):
    pieces = [f"{level+18:05b}"]
    if option is not None:
        pieces.append(f"{option:03b}")
    for j, basis, delta, axes in modes(plan, level):
        values = projected[j, :1] if basis is None else projected[j, 1:]@basis
        for y, (step, width, offset) in zip(values, parameters(delta, axes, option), strict=True):
            z = round(float(y)/step)
            if offset is not None:
                assert abs(z) <= offset
                pieces.append(f"{z+offset:0{width}b}")
            else:
                q, rem = divmod(abs(z), 1 << width)
                pieces.append(gamma(q))
                if width:
                    pieces.append(f"{rem:0{width}b}")
                if z:
                    pieces.append("1" if z < 0 else "0")
    return "".join(pieces)


def decode(plan, bits, vector):
    _, _, V, _, _, axes, _ = plan
    stream = Reader(bits)
    level = stream.take(5)-18
    option = stream.take(3) if vector else None
    if level not in LEVELS:
        raise ValueError("invalid level")
    out = np.zeros((len(V), axes.shape[1]+1))
    for j, basis, delta, radii in modes(plan, level):
        values = []
        for step, width, offset in parameters(delta, radii, option):
            if offset is None:
                n = (stream.gamma() << width) + stream.take(width)
                if n and stream.take(1):
                    n = -n
            else:
                n = stream.take(width)-offset
            values.append(n*step)
        if basis is None:
            out[j, 0] = values[0]
        else:
            out[j, 1:] = basis@values
    if stream.pos != len(bits):
        raise ValueError("trailing bits")
    return V.T@out


def envelope(a, errors):
    """Real-arithmetic geometric series. The implementation uses binary64."""
    # Intervals [0, a_min/4] then [l, 1.25*l] to >= 8 a_max.
    # All ratios <= 1/8, including the tail in 1/t.
    lo = a[0]/4
    m = math.ceil(math.log(8*a[-1]/lo, 1.25))
    points = np.r_[0., lo*1.25**np.arange(m+1)]
    center = (points[:-1]+points[1:])/2
    half = np.diff(points)/2
    basis = np.vstack((a/(center[:, None]+a), a/points[-1]))
    ratio = np.vstack((-half[:, None]/(center[:, None]+a), -a/points[-1]))
    assert np.abs(ratio).max() <= .1250000001
    mass = np.abs(errors[:, 0]).sum()+6*np.linalg.norm(errors[:, 1:], axis=1).sum()
    terms = max(1, math.ceil(math.log(max(1., 1024*mass/EPS), 8)))
    bounds = np.zeros((len(points), 2))
    for _ in range(terms):
        coeff = basis@errors
        bounds[:, 0] += np.abs(coeff[:, 0])
        bounds[:, 1] += np.linalg.norm(coeff[:, 1:], axis=1)
        basis *= ratio
    # Uniform tail including both the scalar and vector channel bounds.
    return bounds, mass*8.**(-terms)


def continuum(a, errors, E):
    b, rem = envelope(a, errors)
    return float((b[:, 0]+6*b[:, 1]+rem+(b[:, 1]+rem/6)**2/E).max())


def train(plan, targets, E, vector):
    projected = plan[2]@targets
    candidates = []
    failures = 0
    for level in LEVELS:
        # Same reconstruction across all eight entropy settings.
        options = range(len(RICE)) if vector else (None,)
        msg = min((encode(plan, projected, level, g) for g in options), key=len)
        decoded = decode(plan, msg, vector)
        bound = continuum(plan[0], targets-decoded, E)
        if bound > 4*math.atanh(EPS):
            failures += 1
        else:
            candidates.append((len(msg), bound, level, msg))
    if not candidates:
        raise ArithmeticError("no packet met tolerance")
    size, bound, level, msg = min(candidates)
    return msg, dict(bits=size, rejected=failures, level=level,
                     bound_tv=math.tanh(bound/4))


def audit(plan, targets, packet, vector, E):
    rec = decode(plan, packet, vector)
    errors = targets-rec
    x = plan[0]
    times = np.r_[0., np.exp(np.linspace(math.log(x[0])-18, math.log(x[-1])+18, 1789))]
    test = x/(x+times[:, None])@errors
    v = np.linalg.norm(test[:, 1:], axis=1)
    bound = np.abs(test[:, 0])+6*v+v*v/E
    cert = continuum(x, errors, E)
    assert bound.max() <= cert+1.e-9 and cert <= 4*math.atanh(EPS)
    return math.tanh(bound.max()/4)


def baseline(a, W, z, E):
    # Load the archived checked scalar code read-only. Collapse exact repetitions
    # before fitting the grid, also for the polarization baseline.
    sys.path.insert(0, str(ROOT/"tensor-cuts/explorations/methods/09"))
    import prototype as old
    t0 = TIMER()
    r = W.shape[1]
    x, group = np.unique(a, return_inverse=True)
    t = np.r_[0., np.exp(np.linspace(math.log(x[0])-15, math.log(x[-1])+15, 1025)),
              x[-1]*1.e20]
    K = x/(x+t[:, None])
    svd = np.linalg.svd(K, full_matrices=False)
    tol = math.tanh(.25*min(E/r,4*math.atanh(EPS)/(2+6*math.sqrt(r))))
    public = np.zeros((len(x), r))
    np.add.at(public, group, W*W)
    t1 = TIMER()
    q = np.zeros((len(x), r+1))
    np.add.at(q, group, np.column_stack((z,z[:, None]-math.sqrt(E)*W))**2)
    pieces = []
    for col in q.T:
        msg = old.checked(x, col, tol, t, K, svd)[1]
        pieces.append(old.gamma(len(msg))+msg)
    packet = "".join(pieces)
    t2 = TIMER()
    pos = 0
    curves = []
    for _ in range(r+1):
        m, pos = old.ungamma(packet, pos)
        curves.append(old.receive(x, packet[pos:pos+m], tol, K, svd, t))
        pos += m
    assert pos == len(packet)
    f = curves[0]
    v = (f[:, None]+E*(K@public)-np.column_stack(curves[1:]))/2
    t3 = TIMER()
    err_f = f-K@q[:,0]
    cross = (q[:, [0]]+E*public-q[:,1:])/2
    err_v = np.linalg.norm(v-K@cross, axis=1)
    err = np.abs(err_f)+6*err_v+err_v**2/E
    assert err.max() < 4*math.atanh(EPS)
    return dict(bits=len(packet), setup=t1-t0, encode=t2-t1, decode=t3-t2,
                grid_bound_tv=math.tanh(err.max()/4))


def check_energy(a, W, z, E, plan, exact, packet):
    # Independently solve the actual n-by-n covariance for moderate cases.
    # A two-point prior can realize the returned TV on this finite test set.
    r = W.shape[1]
    rng = np.random.default_rng(9071)
    decoded = decode(plan, packet, True)
    diffs = []
    worst = 0.
    for j in range(41):
        t = 0. if j == 0 else math.exp(rng.uniform(math.log(a[0])-6,math.log(a[-1])+6))
        H = a/(a+t)
        G = W.T@(H[:, None]*W)
        theta = rng.normal(size=r)
        theta /= max(1.,np.linalg.norm(theta))
        B = rng.normal(size=(r,r))
        C = B@B.T
        C /= np.linalg.eigvalsh(C)[-1]
        if j%4 == 0:
            C = np.diag(rng.integers(2, size=r).astype(float))
        if j%4 == 1:
            C *= 0.
        M = np.linalg.solve(np.eye(r)+C@G, C)
        def form(y):
            u = y[1:]/E-G@theta
            return y[0]-2*y[1:]@theta+E*(theta@G@theta-u@M@u)
        K = plan[0]/(plan[0]+t)
        observed = form(K@exact)
        if j < 8:
            h = z-math.sqrt(E)*W@theta
            direct = h@np.linalg.solve(np.diag(1+t/a)+W@C@W.T, h)
            worst = max(worst, abs(direct-observed))
        diffs.append(form(K@decoded)-observed)
    tv = math.tanh(np.ptp(diffs)/8.)
    assert worst < 2.e-8 and tv < EPS
    return dict(solve_error=worst, test_tv=tv)


def main():
    report = {}
    fixtures = ("r4", "r32", "r128")
    if "--synthetic" not in sys.argv:
        fixtures += ("schools", "boston")
    for name in fixtures:
        t0 = TIMER()
        args = synthetic(int(name[1:])) if name.startswith("r") else measured_data(name)
        a, W, z, E, raw = args
        t1 = TIMER()
        assert z@z <= E and np.linalg.norm(W.T@W-np.eye(W.shape[1])) < 1.e-9
        plan = setup(a, W, E)
        t2 = TIMER()
        targets = features(plan, z, W, E)
        t3 = TIMER()
        row = dict(n=len(a), r=W.shape[1], distinct=len(plan[0]), raw=raw,
                   data=t1-t0, setup=t2-t1, features=t3-t2)
        for vector, label in ((False, "box"), (True, "joint")):
            start = TIMER()
            packet, table = train(plan, targets, E, vector)
            stop = TIMER()
            decode(plan, packet, vector)
            done = TIMER()
            row[label] = dict(**table, encode=stop-start, decode=done-stop,
                              grid_bound_tv=audit(plan, targets, packet, vector, E))
        if len(a) < 1000:
            row.update(check_energy(a, W, z, E, plan, targets, packet))
        if "--synthetic" not in sys.argv:
            row["issue"] = baseline(a, W, z, E)
        report[name] = row
        print(name, row, flush=True)
    path = HERE/("synthetic.json" if "--synthetic" in sys.argv else "results.json")
    path.write_text(json.dumps(report, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
