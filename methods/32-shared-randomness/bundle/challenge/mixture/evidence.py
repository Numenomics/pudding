"""Rejection certificates for the rank-one model. No imports from the reports."""
import csv
import math
from pathlib import Path
from time import process_time

HERE = Path(__file__).parent
V, T = 4., 8.
C = 1 / math.sqrt(V)
LAM = (1 + C) / (1 - C)
G = math.log(LAM)
MASS = (8, 32, 128, 512, 2048)
EXPONENTS = (10, 20, 40, 80, 160, 320, 640)
SAFETY = 1.e-9
BISECT = 50


def gauss_interval(left, right, center, variance):
    # Intervals on one side of the mode need differences of small tails.
    scale = math.sqrt(2 * variance)
    a, b = (left - center) / scale, (right - center) / scale
    if a < 0:
        a, b = -b, -a
    return .5 * (math.erfc(a) - math.erfc(b))


def cell(left, right, bound):
    """Dominating mean for this cell on [-bound,bound], adjusted at both ends."""
    tau = 1 - 1 / V
    lo = math.log(gauss_interval(left, right, -tau * bound, tau))
    hi = math.log(gauss_interval(left, right, tau * bound, tau))
    mean = min(bound, (hi - lo) / (2 * bound))
    # m*phi_v(bound)=phi_1(0).
    worst = max(lo + .5 * (bound + mean)**2, hi + .5 * (bound - mean)**2)
    return mean, worst


def central(m):
    """Greedy partition of the positive mixing axis. Reflect to cover both signs."""
    bound = math.sqrt(2 * V * math.log(m / math.sqrt(V)))
    left = 0.
    cells = []
    calls = 0
    while True:
        mean, cost = cell(left, math.inf, bound)
        calls += 1
        if cost <= -SAFETY:
            cells.append((left, math.inf, mean, cost))
            break
        lo, hi = left, 4 * bound
        for _ in range(BISECT):
            mid = (lo + hi) / 2
            calls += 1
            if cell(left, mid, bound)[1] <= -SAFETY:
                lo = mid
            else:
                hi = mid
        assert lo > left and hi < 4 * bound
        mean, cost = cell(left, lo, bound)
        calls += 1
        cells.append((left, lo, mean, cost))
        left = lo
    return bound, cells, calls


def comparison(k, m, bound, cells):
    # At z=0 with all orthogonal coordinates zero, q/p bounds acceptance above.
    dimension = 2 ** k
    limit = math.sqrt((dimension * math.log(T) + 2 * math.log(m / math.sqrt(V)))
                      / (1 / V - 1 / T))
    h = math.ceil(math.acosh(limit / bound) / G)
    slots = 2 * len(cells) + 2 * h + 1
    core_at_zero = math.fsum(math.exp(-.5 * u**2) for _, _, u, _ in cells)
    tail_at_zero = 0.
    for j in range(h):
        u = bound * (math.cosh(j * G) + C * math.sinh(j * G))
        tail_at_zero += math.exp(-.5 * u**2)
    ratio = math.sqrt(V) * (2 * (core_at_zero + tail_at_zero)
                            + math.exp(-.5 * dimension * math.log(T))) / slots
    # Alternative using free weights, same core, h shifts per sign and broad label.
    # Margin t constant through the tail. Reach H at step h.
    margin = C * bound * (1 - (limit / bound - 1) / math.expm1(h * G))
    assert 0 < margin < C * bound
    radii = [bound]
    log_masses = []
    for _ in range(h):
        z = radii[-1]
        log_masses.append(-.5 * math.log(V) - C * margin * z + .5 * margin**2)
        radii.append(((1 + C) * z - 2 * margin) / (1 - C))
    assert abs(radii[-1] / limit - 1) < 1.e-12
    mass = (2 * len(cells) + 1) / m + 2 * math.fsum(math.exp(max(w, -30.)) for w in log_masses)
    return dict(log2_L=k, m=m, core=2 * len(cells), pairs=h, labels=slots,
                eq_lower=m / slots, eq_upper=ratio, free_lower=1 / mass,
                min_log_raw=min(log_masses), floors=sum(w < -30 for w in log_masses),
                tail_residual=2 * h - (k * math.log(2) - math.log(math.log(m))) / G)


def save(name, rows):
    with (HERE / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    start = process_time()
    nodes, results = [], []
    calls = 0
    for m in MASS:
        bound, cells, count = central(m)
        calls += count
        nodes.extend(dict(m=m, left=a, right=b, mean=u, log_cost=w)
                     for a, b, u, w in cells)
        results.extend(comparison(k, m, bound, cells) for k in EXPONENTS)
    save("cells.csv", nodes)
    save("certificates.csv", results)
    print(f"{len(nodes)} positive cells, {calls} cell calls, {len(results)} designs")
    print(f"{sum(row['pairs'] for row in results)} positive intervals per method")
    print(f"{process_time() - start:.3f} CPU seconds")


if __name__ == "__main__":
    main()
