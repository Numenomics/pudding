"""Reproduce the deterministic #26 audit. All calculations use one CPU thread."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
            "GOTO_NUM_THREADS"):
    os.environ[key] = "1"

import cmath
import json
import math
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import (gammainc, gammaln, ive, roots_hermitenorm,
                           roots_jacobi)

HERE = Path(__file__).resolve().parent


def rho_for(kappa):
    return (math.sqrt(kappa) - 1) / (math.sqrt(kappa) + 1)


def box_tv(dim, t):
    if not t:
        return 0.
    left = dim * t / math.expm1(t)
    return float(gammainc(dim / 2, (left + dim * t) / 2)
                 - gammainc(dim / 2, left / 2))


def signed_transform(n, rho, real=False):
    """The issue's prescribed real or complex test, with rho^n divided out."""
    alpha = 1 - rho**2
    arg = 0 if real else .5 * math.sqrt(alpha / n)
    v = (1 - 1 / n) * cmath.exp(1j * arg)
    return v**(n / 2) * (v - 1) / (1 - (rho * v)**2)


def sign_row(n, kappa, order=256):
    """V uniform sphere coordinate. Integrate the independent log-chi noise."""
    rho = rho_for(kappa)
    alpha = 1 - rho*rho
    a = n / 2
    v, mass = roots_jacobi(order, a - 1.5, a - 1.5)
    mass /= mass.sum()
    w = np.arcsinh(rho * v / math.sqrt(alpha))
    proxy = v / np.sqrt(alpha + rho*rho*v*v) / rho
    # Conditional score divided by rho^n given V.
    def threshold_gap(y):
        return float(-2 * ((mass * proxy) @ gammainc(a, a*np.exp(2*(y - w)))))

    # y = log(||X|| sqrt(alpha*gamma/n)). Solve the single-crossing equation.
    def bessel_zero(y):
        t = rho * n / alpha * math.exp(2*y)
        return ive(a, t) / ive(a - 1, t) - rho

    root = brentq(bessel_zero, -.24, .45, xtol=2e-14)
    # Independent route to the squared optimal soft score and to the hard TV.
    const = math.log(2) + a * math.log(a) - gammaln(a)
    def density(y, power):
        f = mass * np.exp(const + n * (y - w) - a*np.exp(2*(y - w)))
        denominator = f.sum()
        if not denominator:
            return 0.
        b = float(f @ proxy) / denominator
        return float(denominator * abs(b)**power)

    def integral(power):
        return quad(density, -17, 7, args=(power,), points=[root,-1,0,1],
                    epsabs=4e-13, epsrel=4e-12, limit=200)[0]

    exact = threshold_gap(root)
    info = integral(2)
    profile = n * (1-rho**4)
    return dict(n=n, kappa=kappa, optimal_log_radius=root, real=abs(signed_transform(n,rho,True)),
                complex=abs(signed_transform(n,rho)), simple=threshold_gap(0),
                optimal=exact, info=info, tv_integral_error=abs(exact - integral(1)),
                mass_error=abs(integral(0) - 1), asym_tv=exact*math.sqrt(math.pi*profile)/2,
                asym_info=info*profile/2)


def design(n, kappa, dim):
    """Integer multiplicities for the hard Chebyshev spectrum in a single draw."""
    x = 1 + (kappa - 1)*np.sin(.5*math.pi*np.arange(n+1)/n)**2
    w = 1 / x
    w[[0, -1]] *= .5
    w /= w.sum()
    signed = w * (-1.)**np.arange(n+1)
    reserve = math.isqrt(dim // (n+1))
    counts = reserve + np.floor(w * (dim - (n+1)*reserve)).astype(int)
    counts[:dim - counts.sum()] += 1
    return x, signed, counts


def gaussian_tv(counts, r):
    """Integrate both likelihood tails (Gil-Pelaez), standardized for tiny gaps."""
    logdet = counts @ np.log(r)
    def tail(weights):
        scale = math.sqrt(2 * (counts @ (weights*weights)))
        mean = (counts @ weights - logdet) / scale
        w = weights / scale
        def integrand(t):
            if t == 0:
                return mean
            # Center by the mean before taking the characteristic function.
            z = 2*t*w
            val = -.25*(counts @ np.log1p(z*z)) + 1j*(t*mean + .5*(counts @ (np.arctan(z)-z)))
            return cmath.exp(val).imag / t
        return .5 + quad(integrand, 0, np.inf, epsabs=1e-12, epsrel=2e-12)[0]/math.pi
    return tail(r - 1) - tail((r - 1)/r)


def tuned_row(n, kappa, dim):
    _, a, counts = design(n, kappa, dim)
    rho = rho_for(kappa)
    e = 2*rho**n / (1 + rho**(2*n))
    tm = 2 * math.atanh(rho**n)
    # The degree-relaxed optimum of KL(approximate || target) on these nodes.
    direction = dim*a/counts
    def balance(x):
        return a @ (1 / (1 + x * direction))
    root, details = brentq(balance, 0, -.99/direction.min(), xtol=5e-16, full_output=True)
    opt = 1 / (1 + root*direction)
    fixed = np.exp(-np.sign(a)*tm)
    dogariu = 1 - e*np.sign(a)  # Eq. (B.4) without the balancing scale
    def kl(r):
        return float(.5*(counts @ (r - 1 - np.log(r))))
    return dict(dim=dim,n=n,kappa=kappa,smallest_group=int(counts.min()),
                w2=float(a @ direction), weighted_residual=float(a @ opt),
                fixed_kl=kl(fixed), tuned_kl=kl(opt), brent_calls=details.function_calls,
                fixed_tv=gaussian_tv(counts,fixed), tuned_tv=gaussian_tv(counts,opt),
                dogariu_tv=gaussian_tv(counts,dogariu),
                dogariu_worst=box_tv(dim,-math.log1p(-e)),
                dogariu_bound=min(1.,e*math.sqrt(dim/(8*(1-e)))),
                worst_tv=box_tv(dim,tm), limit=math.erf(e*math.sqrt(dim)/4))


def gamma_probe(a, counts, scales, order, wrong=False):
    """E G using h(Y)=exp(-Y^2/2). Separate Gaussian Fourier and beta quadratures."""
    gamma = counts / 2
    coeff = a * math.sqrt(counts.sum()/2)
    z, p = roots_hermitenorm(order)
    p /= p.sum()
    t = -1j*z[:,None] * (coeff * scales / gamma)
    cf_logs = -np.log1p(t) * gamma
    cf = np.exp(cf_logs.sum(axis=1))
    theory = (coeff @ scales) * (p @ cf.real)
    measured = 0.
    for i, shape in enumerate(gamma):
        if wrong:
            factors = 1 / (1+t[:,i])
        else:
            nodes, beta = roots_jacobi(order, 0., shape-1)
            beta /= beta.sum()
            nodes = .5*(1+nodes)
            factors = np.exp(-(shape+1)*np.log1p(t[:,i,None]*nodes)
                             - cf_logs[:,i,None]) @ beta
        measured += coeff[i]*scales[i]*(p @ (cf*factors).real)
    return float(measured), float(theory)


def probe_rows():
    x, a, counts = design(3, 4, 192)
    # Positive linear combinations of two degree-1 squares, a singular boundary,
    # and the target. On the first three laws, a @ scales vanishes.
    scales = [x/3, x*(1-x/4)**2, x*(.7*(1-x/3)**2 + .03*x**2), np.ones_like(x)]
    for name,r in zip(("constant","singular","two_noise","target"),scales):
        probe, predicted = gamma_probe(a,counts,r,128)
        control, _ = gamma_probe(a,counts,r,128,wrong=True)
        yield dict(name=name, measured=probe,predicted=predicted, no_beta=control)


def main():
    signs = [sign_row(n,k) for k in (2,25,400) for n in (3,9,17,33,65,129,257)]
    tuned = [tuned_row(n,25,d) for n,d in ((5,64),(9,1024),(13,16384),
                                           (17,262144),(21,4194304),(25,67108864))]
    logk = math.log(1e8)
    adverse = dict(kappa=1e8, fixed=box_tv(1,logk/2),
                   mixed_upper=(1+box_tv(1,logk/4))/2)
    result = dict(signs=signs, filters=tuned, gamma=list(probe_rows()), adverse=adverse)
    (HERE/"results.json").write_text(json.dumps(result, indent=2, allow_nan=False)+"\n")
    print("Saved",len(signs),"sign laws,",len(tuned),"spectra, four gamma probes and one adverse case.")


if __name__ == "__main__":
    main()
