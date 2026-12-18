"""Standard-library audit. Work with exact rational arithmetic except exp/log bounds."""
import csv
from fractions import Fraction as Q
from math import exp, floor, fsum, hypot, log, pi, prod
from pathlib import Path
from statistics import median


def require(test, message):
    if not test:
        raise AssertionError(message)


def solve(a, b):
    # Independent Gaussian elimination. Only small nonsingular Cauchy systems.
    mat = [list(row)+[rhs] for row,rhs in zip(a,b)]
    for j in range(len(b)):
        pivot = mat[j][j]
        require(pivot != 0, "zero pivot")
        mat[j] = [v/pivot for v in mat[j]]
        for i in range(len(b)):
            if i != j:
                mat[i] = [v-mat[i][j]*p for v,p in zip(mat[i],mat[j])]
    return [row[-1] for row in mat]


def dot(a,b):
    return sum(u*v for u,v in zip(a,b,strict=True))


def algebra():
    for k in (2,4,8,12):
        # Rational half step q, so t_i=q^(2i) and h=-1/(2 log q).
        q = Q(8*k-1,8*k)
        h = -1/(2*log(float(q)))
        t = [q**(2*i) for i in range(1,k+1)]
        a = [[x/(x+v) for v in t] for x in t]
        p = [prod((x+v)/(x-v) for v in t if v!=x) for x in t]
        inv = [[4*x/(x+v)*u*w for v,w in zip(t,p)] for x,u in zip(t,p)]
        for i,row in enumerate(inv):
            for j,col in enumerate(zip(*a)):
                require(dot(row,col)==int(i==j), "wrong Cauchy inverse")
        require(log(float(max(sum(map(abs,row)) for row in inv))) <= log(4*k)+pi*pi*h,
                "geometric row bound")
        # Rational spherical direction by stereographic projection.
        z = [Q((-1)**i*(i+1),k) for i in range(k-1)]
        r = dot(z,z)
        theta = [2*v/(1+r) for v in z]+[(1-r)/(1+r)]
        require(dot(theta,theta)==1,"wrong sphere")
        delta = Q(1,80*k*k)  # <= 1/(16kh) for this mesh

        def base(x):
            return prod(1+x/v for v in t)

        def poly(x):
            # Expand the perturbation independently with one factor removed.
            return base(x)+delta*sum(th*x/v*prod(1+x/u for u in t if u!=v)
                                     for th,v in zip(theta,t))

        require(poly(0)==1,"anchor")
        for i in range(k+1):
            x = -q**(2*i+1)
            require(poly(x)*base(x)>0, "root escaped interval")
            # Verify a bound over the entire sphere via the norm of the row.
            require(delta**2*sum((x/(x+v))**2 for v in t) < Q(1,4)**2,
                    "some direction may flip a sign")

        # Repeated factors raised to a common 1/n power.
        # n=3k, so P factors repeat 3 times. Ratios taken to k cancel that power.
        # Use the kth powers of the ratios directly to keep the arithmetic exact.
        g = [(poly(x)/poly(0)/base(x)-1)/delta for x in t]
        require(solve(a,g)==theta,"origin decoder")

        # Tilt toward x=1 with n-k padding factors. Unknown normalizer cancels.
        n = 9*k
        def num(x, polynomial):
            return polynomial(x)*(1+x)**(n-k)
        xx = [1-Q(i,2*n) for i in range(1,k+1)]
        c = [[1/(x+v) for v in t] for x in xx]
        centered = [num(x,poly)/num(Q(1),poly)*num(Q(1),base)/num(x,base)-1 for x in xx]
        coeff = solve(c,[-u/(delta*(1-x)) for u,x in zip(centered,xx)])
        recovered = [u*(1+v)/v for u,v in zip(coeff,t)]
        scale = poly(Q(1))/base(Q(1))
        require([v*scale for v in recovered]==theta,"right-end decoder")
    print("Exact inverse, all-direction root brackets and both decoders passed at k = 2, 4, 8, 12")


def asymptotics():
    exponent = 1/16+pi*pi/200-1/8
    require(exponent < -.013, "original decoder lost its asymptotic margin")
    require(floor(log(2**20)**2/6400)==0, "wrong finite-scale caveat")
    # Validate direct finite bounds on the original geometric grid in log space.
    for L in (160,320,640,1280,2560):
        k,h = floor(L*L/6400),L/200
        partial = [0.]
        for d in range(1,k):
            q = exp(-d/h)
            partial.append(partial[-1]+log((1+q)/(1-q)))
        maxlogp = max(partial[i]+partial[k-1-i] for i in range(k))
        require(2*maxlogp<=pi*pi*h, "mesh inverse amplification")
    print(f"Original exponent {exponent:.8f}. Product bound verified through k = {k}")


def original_box_error():
    # The signs of inverse entries factor into row and column signs. A single
    # alternating input attains all the absolute row sums simultaneously.
    for bits, expected in ((256, .01013306846), (512, .002383718646),
                           (1024, 1.814535465e-5), (2048, 1.169789024e-9)):
        ell = bits*log(2)
        k,h = floor(ell**2/6400),ell/200
        partial = [0.]
        for d in range(1,k):
            q = exp(-d/h)
            partial.append(partial[-1]+log((1+q)/(1-q)))
        p = [exp(partial[i]+partial[-1-i]) for i in range(k)]
        t = [exp(-(i+1)/h)/2 for i in range(k)]
        box = 5*exp(-ell/8)
        row = [box*8*k*z/a*fsum(w/(a+b) for w,b in zip(p,t)) for z,a in zip(p,t)]
        error = hypot(*row)
        require(abs(error/expected-1)<1.e-7, "lost a factor in the original decoder")
        print(f"M = 2^{bits}, k = {k}, worst linear error for +/-5 eta = {error:.7g}")


def negative_control():
    # Unit-power degree two on [0,1] would interpolate exactly.
    # A geometric mean of x and 1 is sqrt(x), so that fiction changes a decision.
    x = Q(1,16)
    pred = (7*x-4*x*x)/3
    truth = Q(1,4)
    require(pred == Q(9,64) and pred < Q(3,16) < truth and truth**2==x,
            "missing adverse control")
    print("Invalid degree-2 shortcut on sqrt(x) rejects at 3/16, true density accepts")


def runs():
    with Path(__file__).with_name("results.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    data = {}
    dims = {"small":12, "sparse":96, "dense":512}
    for r in rows:
        key = r["case"], r["power"], int(r["count"]), int(r["seed"]), r["method"]
        require(key not in data, "duplicate run")
        require(int(r["n"])==dims[key[0]], "dimension mismatch")
        require(int(r["calls"])==int(r["setup"])+int(r["fallback"]), "unpaid queries")
        require(int(r["setup"])>=2+int(r["panels"]) and int(r["trials"])>=key[2],
                "missing setup or proposals")
        require(0 <= int(r["fallback"]) <= int(r["trials"]), "bad fallback count")
        require(int(r["wrong"])==0 and 0<float(r["mean"])<1, "oracle comparison failed")
        require(float(r["total_ms"])>=float(r["build_ms"])>=0, "unpaid setup time")
        data[key] = r
    expected = {(c,p,m,s,a) for c in dims for m in (1024,65536) for s in range(4)
                for p,a in (("unit","density"),("unit","log"),("mean","log"))}
    require(set(data)==expected,"incomplete matrix")
    for (c,p,m,s,a), row in data.items():
        ref = data[c,p,m,s,"log"]
        require((ref["trials"],ref["mean"])==(row["trials"],row["mean"]), "paths disagree")
    for case,reference in (("sparse",(15,68,55.5)),("dense",(24,7,17)),("small",(15,34.5,74.5))):
        counts = tuple(median(int(data[case,p,65536,s,a]["calls"]) for s in range(4))
                       for p,a in (("unit","density"),("unit","log"),("mean","log")))
        require(counts==reference, "wrong reported call medians")
        print(case, counts)
    trials = sum(int(r["trials"]) for r in rows)
    require(trials==2760282, "wrong replay count")
    print(f"{len(rows)} rows, {trials} logged proposal comparisons, no discrepancies")


if __name__ == "__main__":
    algebra()
    asymptotics()
    original_box_error()
    negative_control()
    runs()
