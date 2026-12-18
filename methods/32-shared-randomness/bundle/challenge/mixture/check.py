"""Audit the saved certificates without importing the generator or either source report."""
from pathlib import Path
import math
import csv

HERE = Path(__file__).parent
if not __debug__:
    raise RuntimeError("Run without -O so the checks are active")


def close(actual, expected, tolerance=5.e-12):
    assert math.isfinite(actual) and math.isfinite(expected)
    assert abs(actual - expected) <= tolerance * max(1., abs(expected)), (actual, expected)


def rows(name):
    with (HERE / name).open(newline="") as stream:
        return [{k: float(v) for k, v in rec.items()} for rec in csv.DictReader(stream)]


def cell_ratio(a, b, u, z, m):
    # Direct composite Simpson integration of the original density ratio.
    # Integrate up to 24 for the last cell. The remaining integrand is
    # log-concave with log derivative z-4t/3, giving a tangent tail bound.
    def f(t):
        return math.exp(-t*t/6 + (t-u)*(z-(t+u)/2))
    stop = min(24., b)
    assert 0 <= a < stop
    steps = 2 * max(4, math.ceil((stop-a) * 1000))
    h = (stop-a)/steps
    s = f(a) + f(stop) + math.fsum((2+2*(j % 2))*f(a+j*h) for j in range(1, steps))
    if b == math.inf:
        assert m*f(stop)/(4*stop/3-z) < 1.e-70
    return m*s*h/(3*math.sqrt(6*math.pi))


def audit_cells():
    data = rows("cells.csv")
    centers = {}
    worst = 0.
    for m in (8, 32, 128, 512, 2048):
        limit = math.sqrt(8*math.log(m/2))
        edge = 0.
        centers[m] = []
        for rec in data:
            if rec["m"] != m:
                continue
            a, b, u = rec["left"], rec["right"], rec["mean"]
            assert edge == a and a < u < b
            ends = [cell_ratio(a, b, u, z, m) for z in (-limit, limit)]
            assert max(ends) < 1-5.e-10, (m, rec, ends)
            close(ends[0], ends[1], 1.e-10)
            error = abs(math.log(max(ends)) - rec["log_cost"])
            assert error < 1.e-10, (m, rec, error)
            worst = max(worst, error)
            edge = b
            centers[m].append(u)
        assert edge == math.inf and 2*len(centers[m]) == m+2
    assert len(data) == sum(map(len, centers.values()))
    print(f"{len(data)} cells, maximum endpoint log discrepancy {worst:.3g}")
    return centers


def audit_table(centers):
    data = rows("certificates.csv")
    seen = set()
    for rec in data:
        m, k = rec["m"], int(rec["log2_L"])
        assert k == rec["log2_L"] and (m,k) not in seen
        seen.add((m,k))
        broad_log_penalty = 2**k * math.log(8) / 2
        remote = math.sqrt(16*(broad_log_penalty + math.log(m/2)))
        start = math.sqrt(8*math.log(m/2))
        left = start
        shifts = []
        # Solve the boundary equations anew without cosh or acosh.
        while left < remote:
            gap = .5*math.sqrt(max(0., (left-start)*(left+start)))
            mean = left + gap
            right = 8*mean/3-left
            close((right-mean)**2/right**2, .25*(1-(start/right)**2))
            assert right > left and len(shifts) < 256
            shifts.append(mean)
            left = right
        h = len(shifts)
        ncore = 2*len(centers[m])
        K = ncore+2*h+1
        assert (ncore,h,K) == (rec["core"],rec["pairs"],rec["labels"])
        close(rec["eq_lower"], m/K)
        at_zero = 2*(2*math.fsum(math.exp(-u*u/2) for u in centers[m]+shifts)
                     + math.exp(-broad_log_penalty)) / K
        close(rec["eq_upper"], at_zero)
        close(rec["tail_residual"], 2*h-math.log(2**k/math.log(m))/math.log(3))
        # Free weights. Interpolate the boundary points affinely in 3**j,
        # then use the smaller of the two endpoint exponents.
        radii = [start+(remote-start)*(3**j-1)/(3**h-1) for j in range(h+1)]
        t = (1.5*start-.5*radii[1])/2
        assert 0 < t < start/2
        logs = []
        for r, s in zip(radii, radii[1:]):
            close(1.5*r-t, .5*s+t)
            logs.append(-math.log(2)-.5*min(t*(r-t), t*(s-t)))
        close(rec["min_log_raw"], min(logs))
        assert rec["floors"] == sum(w < -30 for w in logs)
        mass = (ncore+1)/m + 2*math.fsum(max(math.exp(w), math.exp(-30)) for w in logs)
        close(rec["free_lower"], 1/mass)
        assert rec["eq_lower"] <= at_zero < rec["free_lower"] <= 1
        if (m,k) == (32,20):
            assert K == 49 and at_zero < .669 and 1/mass > .833
    assert seen == {(m,k) for m in centers for k in (10,20,40,80,160,320,640)}
    print(f"{len(seen)} designs, both tail grids and all bounds verified")


def check_switch():
    # Discrete unnormalized weights in seventeenths, and three outcomes.
    # Verify the full joint law at each root bin in integer arithmetic.
    weights = (1, 2, 4, 10)
    laws = ((26, 3, 1), (6, 2, 22), (14, 14, 2), (1, 25, 4))
    K = len(laws)
    assert set(map(sum, laws)) == {30}
    for j in range(K):
        assert sum(weights[(j+r)%K] for r in range(K)) == 17
    wrong = 0
    for r in range(K):
        for y in range(3):
            desired = sum(w*law[y] for w,law in zip(weights,laws))
            got = 0
            naive = 0
            for j in range(K):
                h = (j+r)%K
                got += weights[h]*laws[h][y]
                naive += laws[h][y]
            assert got == desired
            wrong += abs(desired*K - naive*17)
    assert wrong > 0
    # Check the Gaussian regression separately with a nonsymmetric test vector.
    for n, v in ((2, 3.), (13, 4.), (67, 8.5)):
        x = [math.sin(1.3*(i+1))+.7 for i in range(n)]
        var = 1+(v-1)/n
        resid = [a-(v-1)*x[0]/(n+v-1) for a in x[1:]]
        vp = v/var
        full = math.log(v)+sum(t*t for t in x)-(1-1/v)*sum(x)**2/n
        split = math.log(var)+x[0]**2/var + math.log(vp) + sum(t*t for t in resid)
        split -= (1-1/vp)*sum(resid)**2/(n-1)
        close(split, full)
    print(f"Exact 4-label switch, TV of an unweighted-root switch {wrong/(2*K*K*17*30):.6f}")


def check_predictable_affinity():
    # Nonlinear directed binary kernels. The final coordinate may also take
    # an atom outside the reference support. Do not normalize its common part.
    n = 9
    weighted, affinity, excessive = [], [], []
    exceptional_p, exceptional_q = 0., 0.
    for bits in range(1 << n):
        path = [(bits >> i) & 1 for i in range(n)]
        q, compensator, energy = 1., 1., 0.
        for i, bit in enumerate(path):
            p = .86 if i == 0 or (path[0] ^ path[i-1]) else .03
            retained = .1 if i == n-1 and path[0] else 1.
            probs = (retained*p, retained*(1-p))
            a = math.sqrt(probs[0]/2) + math.sqrt(probs[1]/2)
            energy += 2*(1-a)
            q *= probs[bit]
            compensator *= a
        root = math.sqrt(q/2**n)
        excessive.append(root*math.exp(energy))
        affinity.append(root/compensator)
        weighted.append(root*math.exp(energy/2))
        if energy >= 2.:
            if q > 2**-n:
                exceptional_p += 2**-n
            else:
                exceptional_q += q
    close(math.fsum(affinity), 1.)
    assert 0 < math.fsum(weighted) < 1 < math.fsum(excessive)
    assert 0 < max(exceptional_q, exceptional_p) < math.exp(-1)
    print(f"512 paths, compensated square-root expectation {math.fsum(weighted):.9f}")


def check_finite_orders():
    # Compute log p^a/(w q)^(a-1) directly, then integrate the first cell.
    # At a != 2, using a/v for the squared covering radius fails this test.
    m, weight, v, d = 32, 1/49, 4., 1.15
    boundary = math.sqrt(2*v*d*math.log(m))
    for a in (1.5, 2., 4.):
        s = a-1
        c = math.sqrt(a/(s*v))
        end = boundary * (1+c*c)/(1-c*c)
        height = -.5*math.log(2*math.pi) - a/2*math.log(v) - s*math.log(weight) - a*d*math.log(m)
        curvature = s*(1-c*c)/2
        def direct(z):
            lp = -.5*(math.log(2*math.pi*v) + z*z/v)
            lq = math.log(weight) - .5*(math.log(2*math.pi) + (z-boundary)**2)
            return a*lp - s*lq
        for i in range(17):
            z = boundary + (end-boundary)*i/16
            close(direct(z), height-curvature*(z-boundary)*(end-z))
        step = (end-boundary)/16384
        scaled = step*math.fsum(math.exp(direct(boundary+(i+.5)*step)-height)
                                for i in range(16384))
        assert 0 < scaled < 4/(curvature*(end-boundary))
    print("Forward moment identity and integral bound checked at orders 1.5, 2 and 4")


if __name__ == "__main__":
    audit_table(audit_cells())
    check_switch()
    check_predictable_affinity()
    check_finite_orders()
