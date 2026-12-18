"""Recompute the forest audit, an exact conditional hub test and pilot bounds."""
import csv
from math import cosh, erf, exp, fsum, pi, sin, sqrt
from pathlib import Path
from stars import D, grid


def require(test, *msg):
    if not test:
        raise AssertionError(msg)


def product(n, beta):
    # Optimize the common marginal variance 1+x for a product D2 fit.
    v = n-(n+1)*beta
    x = 2*beta/((v*v+8*n*beta).sqrt()+v)
    obj = n*(1+x).ln()-((n-1)*(1+2*x).ln()+(1+beta).ln()
                        +(1+2*x-beta).ln())/2
    return obj, x


def forest():
    rows = list(grid())
    with Path(__file__).with_name("results.csv").open() as f:
        saved = list(csv.DictReader(f))
    require(len(rows) == len(saved) == 76, "missing row")
    for a, b in zip(rows, saved):
        for key, x in a.items():
            x, value = D(x), D(b[key])
            require(x == value or (value.is_finite() and abs(value-x) < D("2e-10")),
                    "bad cell", key, value, x)
        if a["g"] == 1:
            # Conditioning on every root leaves an isotropic spike on the leaves.
            beta = D(a["leaves"])/(a["n"]+a["b"])
            optimum, x = product(a["leaves"], beta)
            require(abs(a["optimum"]-optimum) < D("1e-22"), "one group")
            nu = (1+beta)/(1+2*x-beta)
            require(abs(a["pilot_slope"]-(nu-1)/(2*a["r"])) < D("1e-11"),
                    "one group slope")
    largest = [x for x in rows if x["g"] == 65536]
    d2 = [x for x in largest if x["a"] == "2"]
    err = max(abs(x["profile"]-x["optimum"]) for x in d2)
    slope = max(abs(x["predicted_slope"]-x["pilot_slope"]) for x in d2)
    require(err < D("0.000003") and slope < D("0.000017"), "D2 profile", err, slope)
    require(max(abs(x["profile"]-x["optimum"]) for x in largest) < D(".00021"),
            "other orders")
    require(max(x["priced"]-x["optimum"] for x in largest) < D(".000002"),
            "discounted proposal")
    require(max(x["optimum"]-x["envelope"] for x in d2) > D(".36"), "hub effect absent")
    fails = [x for x in rows if x["naive"].is_infinite()]
    require(len(fails) == 27 and all(x["priced"].is_finite() for x in rows),
            "adverse controls", len(fails))
    print("76 forests,", len(fails), "infeasible naive proposals, 0 infeasible discounted")
    print("max |duality gap|", max(abs(x["dual_gap"]) for x in rows))
    print("largest g D2 max errors in cost and slope", float(err), float(slope))


def pilot():
    # Bound a finite pilot without generating M values.
    n = 2**59
    r = 2**30
    value, x = product(n, D(1))
    top = 1/x
    small = 1/(1+2*x)
    center = ((n-1)*(small-1-small.ln())-top.ln())/2
    variance = (n-1)*(small-1)**2/2
    radius = 1024
    h = 32
    side = float(variance)/radius**2

    def cdf(t):
        return erf(sqrt(float((D(t)-center)/(top-1))))

    low = cdf(r//2-h-radius)-side
    high = cdf(r//2+1+h+radius)+side
    mean_tol, low_tol, mid_tol = 1e-5, 1e-4, .001
    # E W^2 < 1e5 and M > 1e40, so the first-moment failure is < 1e-25.
    require(value.exp() < 10**5 and r//2 > 100, "first moment")
    failure = 1e-25+exp(-h)*(1+1/low_tol**2)+(high-low)/mid_tol
    lower = (low-low_tol)/(1+mean_tol)**2
    upper = (high+low_tol+mid_tol)/(1-mean_tol)**2
    limit = erf(1/sqrt(2))
    require(.6825 < lower < limit < upper < .6839 and failure < .003,
            "pilot", lower, upper, failure)
    print("finite pilot e/e_hat bounds", lower, upper, "failure at most", failure)


def bit():
    # Integrate the one-dimensional second moment by midpoint quadrature.
    mesh = 2**-10
    second = (exp(.5)/sqrt(2*pi))*mesh*fsum(
        1/cosh((i+.5)*mesh) for i in range(40*2**10))
    exact = sqrt(8/(pi*exp(1)))
    require(abs(1/second-exact) < 1e-12 and exact > .96788, "one-bit mixture")
    # Asymmetric shifts (+a, -b), unequal weights. Evaluate the original
    # integral independently of the beta integral and optimized parameters.
    for a, b, w in [(2, .5, .2), (1.25, .75, .7), (.5, 1.5, .45)]:
        x = b/(a+b)
        target = pi*exp(a*b/2)/(2*sqrt(2*pi)*(a+b)*sin(pi*x)*w**x*(1-w)**(1-x))
        dz = 1/256
        brute = dz/(2*sqrt(2*pi))*fsum(
            1/(w*exp(a*z-a*a/2)+(1-w)*exp(-b*z-b*b/2))
            for z in ((i+.5)*dz for i in range(-25600, 25600)))
        require(abs(brute-target) < 1e-12 and brute > second, "asymmetric mixture")
    print("one-bit ESS", 1/second, "and 3 asymmetric controls")


if __name__ == "__main__":
    forest()
    pilot()
    bit()
