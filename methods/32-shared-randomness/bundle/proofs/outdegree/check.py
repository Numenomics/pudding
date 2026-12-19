"""Exact finite algebra for the outdegree report. No sampling or parameter search."""

from fractions import Fraction as F
from itertools import product


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def water_level_and_intervals():
    # Normalized coordinate counts are (1/2, 1/2). Squared loading masses
    # are (1/8, 7/8). Products below exponentiate twice a log budget.
    levels = (F(1, 4), F(7, 4))
    weights = tuple(a / 2 for a in levels)
    water = F(3, 4)
    optimal = tuple(min(F(1), water / a) for a in levels)
    require(sum(weights) == 1, "loading normalization")
    require(sum(a * p for a, p in zip(weights, optimal)) == F(1, 2),
            "reverse water-filling constraint")
    threshold = 1 / (optimal[0] * optimal[1])
    match = (F(1), F(1, 3))
    cost = 1 / (match[0] * match[1])
    require(threshold == F(7, 3) < cost == 3 < F(7, 2) < 4, "budget order")
    k = sum(a * (1 - p) for a, p in zip(weights, match))
    norm2 = sum(a * (1 - p - k)**2 for a, p in zip(weights, match))
    require(k == F(7, 12) and norm2 == F(7, 144), "mean and contrast")
    print("Water level 3/4. Exponentiated double budgets 7/3 < 3 < 7/2 < 4.")

    # lambda = 3 + 2 sqrt(2). Bound V below by replacing lambda with lo.
    lo, right, delta = F(1457, 250), F(35, 6), F(1, 24)
    require(3 < lo < right and (lo - 3)**2 < 8 < (right - 3)**2,
            "strict interval extension")
    bounds = []
    for endpoint, interval in ((F(1), (F(1), F(2))), (right, (F(2), right))):
        for y in interval:
            v_low = (y - 1) * (lo - y) / 2
            w = 2 * k * endpoint * y - k * endpoint**2 - y**2 / 2
            bound = v_low - delta**2 + delta * w / endpoint
            require(bound > F(1, 1000), "quadratic margin at an endpoint")
            bounds.append(bound)
        # Both quadratic coefficients are negative. The minimum over
        # this whole real interval is attained at one of its endpoints.
        require(-1 - delta / endpoint < 0, "concavity")
        for p in match:
            a = 1 - p - k
            require(-delta * a + delta / endpoint * (endpoint * a) == 0,
                    "contrast cancellation")
    require(norm2 > 0 and lo < right, "uncorrected contrast is nonzero")
    print("Extended ratio 35/6. Minimum certified lower bound in (19):", min(bounds))


def exact_masks():
    # Polynomial identity (14) after substituting c^2=t+(1-t)u^2.
    for f, t, d in product((0, 1), repeat=3):
        for u in (-1, 0, 1):
            left = f + (1 - f) * (2 * u - u*u) - 2*u*d
            right = t + (1 - t)*u*u + (f - t)*(1 - u)**2
            right -= 2*u*(d - (1 - t)*(1 - u))
            require(left == right, "masked tilt identity")
    # At p=1/2, clear denominators by writing y*e=h*delta.
    # Multidegree at most (2,2,1) in h, delta and ell.
    for h, delta, ell in product((-1, 0, 1), (-1, 0, 1), (1, 2)):
        y, ye, a = 1 - delta, h * delta, F(1 - h*h, 2)
        for side in (-1, 1):
            d = F(1 - side * h, 2)
            price = a*y*y - 2*d*y + 2*d*d + side*2*d*ye - (ell-1)*ye*ye
            require(price == (a - (ell - 1)*h*h)*delta*delta, "half-mask join")
    print("Polynomial interpolation passed for (14) and both half-mask joins.")


def local_words():
    # Three roots, one always matched, two with match probability 1/3.
    # Each cyclic orbit has a representative whose first entry is zero.
    q = 3
    k = (3, 1, 1)
    omega = F(1, 16)
    for bins in product(range(q), repeat=3):
        joint = central = matches = 0
        for a, b in product(range(q), repeat=2):
            word = (0, a, b)
            means = [0, 0, 0]
            squares = [0, 0, 0]
            for label in range(q):
                root_ratio = 1
                all_hit = True
                for i, size in enumerate(k):
                    hit = (bins[i] - word[i] - label) % q < size
                    if size < q:
                        root_ratio *= ((1-omega)*q/size if hit else omega*q/(q-size))
                    all_hit &= hit
                    # u_0=2, signed tail increment -5.
                    shift = 2 if hit else -3
                    means[i] += shift
                    squares[i] += shift**2
                joint += root_ratio
                if all_hit:
                    matches += 1
                    central += root_ratio
            require(means == [6, -4, -4] and squares == [12, 22, 22],
                    "per-coordinate log-density coefficients")
        require(joint == q**3 and matches == 3, "mixed root marginal and hits")
        require(central / joint == (1 - omega)**2, "central recovery")
        require(F(matches, q**3) < central / joint, "no reweighting control")
    print("All 27 bin vectors passed. Reweighted central mass 225/256 vs 1/9.")


def rejection_example():
    # g/(g+3 log 3) < 7/20 iff (3+2 sqrt(2))^13 < 3^21.
    a, b = 1, 0
    for _ in range(13):
        a, b = 3*a + 4*b, 2*a + 3*b
    require(3**21 > a and (3**21 - a)**2 > 2*b*b, "flat rejection ratio")
    print("Flat rejection construction beats 7/20 by exact quadratic comparison.")


if __name__ == "__main__":
    water_level_and_intervals()
    exact_masks()
    local_words()
    rejection_example()

