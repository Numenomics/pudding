"""Finite forest of stars, solved without a dense matrix or the subject code.

Each group has b roots (a clique) and L leaves which see all b roots.
The only coupled modes are the normalized root and leaf sums. All calculations
use Python Decimal. A tilt certificate tests optimality against all densities.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
from time import process_time
import csv

getcontext().prec = 54
HALF = D("0.5")
ZERO = D(0)


def det(m):
    x, k, y = m
    return x*y-k*k


def inv(m):
    x, k, y = m
    d = det(m)
    return y/d, -k/d, x/d


def solve3(h, grad):
    # Positive definite Hessian so every pivot is positive.
    m = [row + [-z] for row, z in zip(h, grad)]
    for i in range(3):
        if m[i][i] <= 0:
            raise ArithmeticError("nonpositive pivot")
        m[i] = [v/m[i][i] for v in m[i]]
        for j in range(3):
            if i != j:
                m[j] = [a-m[j][i]*b for a, b in zip(m[j], m[i])]
    return [row[-1] for row in m]


class Forest:
    def __init__(self, g, b, leaves, a, u):
        self.g, self.b, self.L = g, b, leaves
        self.n, self.d = g*(b+leaves), b+HALF
        self.r = (self.n/self.d).sqrt()
        self.a, self.u = D(a), D(u)
        self.s = self.a-1
        self.ell = self.a/self.s
        self.beta = 1/self.s+self.u/self.r
        gamma = self.a*self.beta/(1+self.beta)
        self.sub = [gamma*x/(b+leaves) for x in (b, D(b*leaves).sqrt(), leaves)]
        self.constant = -self.ell*(1+self.beta).ln()/2
        self.evals = 0

    def matrices(self, K):
        x, k, y = K
        H = self.a-self.s*x, -self.s*k, self.a-self.s*y
        J = tuple(v-w for v, w in zip(H, self.sub))
        return H, J

    def cost(self, K):
        self.evals += 1
        H, J = self.matrices(K)
        if min(K[0], det(K), J[0], det(J)) <= 0:
            return D("Infinity"), None, None
        # The weights in the loop multiply -log determinant.
        value = self.constant
        grad = [ZERO]*3
        hess = [[ZERO]*3 for _ in range(3)]
        second = ((0, 0, 1), (0, -2, 0), (1, 0, 0))
        for (x, k, y), mult, slope in (
                (K, D(self.g)/2, D(1)),
                (H, (self.g-1)/(2*self.s), -self.s),
                (J, 1/(2*self.s), -self.s)):
            delta = x*y-k*k
            value -= mult*delta.ln()
            deriv = (y, -2*k, x)
            for i in range(3):
                grad[i] -= mult*slope*deriv[i]/delta
                for j in range(3):
                    hess[i][j] += mult*slope**2*(
                        deriv[i]*deriv[j]/delta-second[i][j])/delta
        for y, mult, slope in ((K[2], D(self.g)/2, D(1)),
                               (H[2], self.g/(2*self.s), -self.s)):
            weight = mult*(self.L-1)
            value -= weight*y.ln()
            grad[2] -= weight*slope/y
            hess[2][2] += weight*slope**2/y**2
        return value, grad, hess

    def fit(self):
        scale = min(1-1/self.r, self.ell*(1-1/self.r)/(1+self.beta))
        K = (scale, ZERO, scale)
        out = self.cost(K)
        for it in range(70):
            value, grad, hess = out
            step = solve3(hess, grad)
            diff = -sum(x*y for x, y in zip(grad, step))
            if diff < D("1e-27"):
                return K, value, it
            damp = D(1)
            for _ in range(80):
                trial = tuple(x+damp*v for x, v in zip(K, step))
                out = self.cost(trial)
                if out[0] <= value-damp*diff/8:
                    K = trial
                    break
                damp /= 2
            else:
                raise RuntimeError("line search")
        raise RuntimeError("no convergence")

    def certificate(self, K):
        # The marginal tilt in a group averages g-1 contrast pairs
        # and the single grand pair. Conditional entropy is rowwise.
        H, J = self.matrices(K)
        T = inv(J)
        x, k, y = [(v+(self.g-1)*w)/self.g for v, w in zip(T, inv(H))]
        contrast = (self.L-1)/H[2]
        leaf = (y-k*k/x+contrast)/self.L
        trace = K[0]*x+2*K[1]*k+K[2]*(y+contrast)
        gap = self.g*(trace-1-self.L-det(K).ln()-(self.L-1)*K[2].ln()
                      -x.ln()-self.L*leaf.ln())/2
        # Largest tilt variance in proposal units in the grand pair.
        tr = K[0]*T[0]+2*K[1]*T[1]+K[2]*T[2]
        nu = (tr+(tr**2-4*det(K)*det(T)).sqrt())/2
        return gap, (nu-1)/(2*self.r)

    def degrees(self):
        # (outdegree + 1/2, number of such vertices).
        return [(HALF, self.g*self.L)]+[
            (self.L+j+HALF, self.g) for j in range(self.b)]

    def profile(self, best=False):
        # The scalar prediction only. No fitted precision enters.
        masses = [(ZERO, D(1))] if best else [
            (m/(self.d*self.r), m*freq/(self.n*self.d)) for m, freq in self.degrees()]

        def derivative(t):
            phi = [1/(1+t*h/self.ell) for h, _ in masses]
            return self.ell/t+self.s*self.u-t*sum(
                w*(f+f*f) for f, (_, w) in zip(phi, masses))

        lo, hi = ZERO, D(1)
        while derivative(hi) > 0:
            hi *= 2
        for _ in range(90):
            t = (lo+hi)/2
            if derivative(t) > 0:
                lo = t
            else:
                hi = t
        m = sum(w/(1+t*h/self.ell) for h, w in masses)
        value = ((self.r*t).ln()+1-self.a*self.ell.ln()
                 +(self.s*self.u*t-t*t*m)/self.ell)/(2*self.s)
        return t, value

    def proposal(self, t, discount):
        # Omit within-root regression, negligible for the growing stars.
        scale = t/(self.a*self.d*self.r)
        h = self.L/(self.d*self.r)
        f = 1/(1+t*h/self.ell) if discount else D(1)
        k = -D(self.b*self.L).sqrt()*scale*f
        y = 1-scale/2
        return self.cost((1+k*k, k*y, y*y))[0]


def run(g, b, leaves, a, u):
    case = Forest(g, b, leaves, a, u)
    K, value, it = case.fit()
    calls = case.evals
    gap, pilot = case.certificate(K)
    t, predicted = case.profile()
    base_t, base = case.profile(best=True)
    priced = case.proposal(t, True)
    naive = case.proposal(base_t, False)
    if abs(gap) > D("1e-23") or min(priced, naive) < value-D("1e-22"):
        raise ArithmeticError((g, b, leaves, a, u, gap, value, priced, naive))
    return dict(g=g, b=b, leaves=leaves, n=case.n, a=a, u=u, r=case.r,
                optimum=value, dual_gap=gap, profile=predicted, envelope=base,
                priced=priced, naive=naive, pilot_slope=pilot, predicted_slope=t/2,
                iters=it, evaluations=calls)


def grid():
    for a, u in (("2", 0), ("1.5", -1), ("4", 1)):
        for b in (1, 7):
            for d2 in (1, 4, 16):
                for g in (16, 256, 4096, 65536):
                    yield run(g, b, g*(2*b+1)*d2//2, a, u)
    for b in (1, 7, 63, 511):
        yield run(1, b, (b+1)**4-b, "2", 0)


if __name__ == "__main__":
    start = process_time()
    with Path(__file__).with_name("results.csv").open("w", newline="") as out:
        for i, row in enumerate(grid()):
            if i == 0:
                writer = csv.DictWriter(out, fieldnames=row, lineterminator="\n")
                writer.writeheader()
            writer.writerow({k: format(x, ".17g") if isinstance(x, D) else x
                             for k, x in row.items()})
    print(i+1, "fits, CPU seconds", round(process_time()-start, 3))
