"""Small deterministic adversarial checks. Raise even when run with python -O."""
import json
import math
from experiment import (HERE, box_tv, design, gamma_probe, np, rho_for,
                        sign_row, signed_transform, tuned_row)
from scipy.special import roots_legendre


def require(cond, detail):
    if not cond:
        raise AssertionError(detail)


def close(x, y, tol=4e-10):
    require(abs(x-y) <= tol, (x, y, tol))


def check_angles(rows):
    # SO(3) from uniform unit quaternions. The axis has eigenvalue +1.
    z, w = roots_legendre(144)
    theta = (z+1)*math.pi/2
    mu = w*(1 - np.cos(theta))/2
    close(mu.sum(), 1)
    for row in rows:
        if row["n"] != 3:
            continue
        r = rho_for(row["kappa"])
        alpha = 1 - r*r
        b = (2/3)*np.exp(.5j*math.sqrt(alpha/3))
        shift = r*r*b + 1/b - (1 + r*r)
        for y,key in [(0.,"simple"), (row["optimal_log_radius"],"optimal")]:
            h = 3*math.exp(2*y)/alpha
            signed_cdf, transform = 0., 0j
            for sign in (-1,1):
                axis = (1-sign*r)**2
                plane = 1+r*r-2*sign*r*np.cos(theta)
                cap = math.sqrt(axis*h)
                t = (z+1)*cap/2
                mass = w*cap*np.exp(-.5*t*t)/math.sqrt(2*math.pi)
                rest = np.maximum(0.,h-t*t/axis)
                cdf = mu @ (-np.expm1(-.5*plane[:,None]*rest)) @ mass
                signed_cdf -= sign*cdf
                transform += .5*sign*(mu @ (1/(1+shift/plane)))/(1+shift/axis)**.5
            close(signed_cdf/r**3,row[key])
            close(transform/r**3,signed_transform(3,r))


def check_transcript():
    # Deliberately mix information across independent blocks. Reflect on the
    # last free domain direction and replay, then charge one more query.
    rng = np.random.default_rng(26)
    for m in (1, 3, 8):
        n = 2*m+1
        matrices = []
        for _ in range(3):
            q, r = np.linalg.qr(rng.normal(size=(n,n)))
            matrices.append(q*np.sign(r.diagonal()))
        x0 = rng.normal(size=(3,n))
        def transcript(blocks):
            x = x0
            pairs, replies = [[] for _ in blocks], []
            for _ in range(m+1):
                answers = []
                for i, o in enumerate(blocks):
                    pre = o.T @ x[i]
                    pairs[i].extend((x[i],pre))
                    answers.append((1+4/9)*x[i] - (2/3)*(o@x[i] + pre))
                y = np.array(answers)
                replies.append(y)
                x = np.cos(np.roll(y.ravel(),n-1).reshape(3,n)) + .2*x + .3*y
            return pairs, np.array(replies)
        pairs, before = transcript(matrices)
        flipped = []
        for o, block_pairs in zip(matrices,pairs):
            q,_ = np.linalg.qr(np.array(block_pairs[:-2]).T,mode="complete")
            u = q[:,-1]
            alt = o - 2*np.outer(o@u,u)
            close(np.linalg.det(alt)*np.linalg.det(o),-1)
            flipped.append(alt)
        _, after = transcript(flipped)
        close(np.max(np.abs(before[:-1]-after[:-1])),0.)
        require(np.linalg.norm(before[-1]-after[-1]) > 1e-4, "extra query failed")


def erlang_tail(p,q,alpha,beta):
    # E[Pr(Gamma(p,1) > alpha + beta*Gamma(q,1))], independent gammas.
    terms = [alpha**(j-i)/math.factorial(j-i)
             * (math.comb(q+i-1,i) if q+i else 1)
             * (beta/(1+beta))**i
             for j in range(p) for i in range(j+1)]
    return math.exp(-alpha)*(1+beta)**(-q)*math.fsum(terms)


def check_corners():
    n = 0
    for t in (.03,.3,1.,2.):
        for half in (2,4,8,16,24):
            last = math.inf
            for q in range(half//2+1):
                p = half-q
                y = (p-q)*t
                value = erlang_tail(p,q,y/math.expm1(t),math.exp(-t)) - erlang_tail(
                    p,q,y/(-math.expm1(-t)),math.exp(t))
                require(0 < value < last,(half,t,p,value,last))
                if q == 0:
                    close(value,box_tv(2*half,t),2e-13)
                last = value
                n += 1
    return n


def main():
    data = json.loads((HERE/"results.json").read_text())
    rows = data["signs"]
    require(len(rows) == 21 and len(data["filters"]) == 6, "incomplete sweep")
    check_angles(rows)
    check_transcript()
    corners = check_corners()
    for r in rows:
        require(r["mass_error"] < 1e-9 and r["tv_integral_error"] < 1e-9, r)
        require(0 < r["complex"] <= r["optimal"] and r["simple"] <= r["optimal"],r)
        require(r["optimal"]**2 <= r["info"] + 1e-12,r)
        alt = sign_row(r["n"],r["kappa"],order=384)
        for key in ("optimal","simple","real","complex","info","asym_info","asym_tv"):
            close(r[key],alt[key],2e-8)
    for row in data["filters"]:
        n, kappa, d = row["n"],row["kappa"],row["dim"]
        x, a, counts = design(n,kappa,d)
        require(counts.sum() == d, "miscount")
        s = (1+kappa-2*x)/(kappa-1)
        # Chebyshev basis at the nodes, independent of barycentric formula.
        resid = (a*x) @ np.polynomial.chebyshev.chebvander(s,n-1)
        close(np.max(np.abs(resid)),0.,2e-12)
        require(row["tuned_kl"] <= row["fixed_kl"] and
                0 < row["fixed_tv"] <= row["worst_tv"]+1e-10,row)
        e = 1/math.cosh(-n*math.log(rho_for(kappa)))
        close(math.sqrt(1-e*e)*math.exp(-math.atanh(e)),1-e)
        require(row["dogariu_tv"] <= row["dogariu_worst"] + 1e-10 and
                row["worst_tv"] < row["dogariu_worst"] <= row["dogariu_bound"]+1e-10,row)
        new = tuned_row(n,kappa,d)
        for key in ("worst_tv","tuned_tv","fixed_tv","w2","limit","dogariu_tv","dogariu_worst"):
            close(row[key],new[key],5e-9)
        close(row["weighted_residual"],0.,2e-13)
    for r in data["gamma"]:
        close(r["measured"],r["predicted"],2e-11)
        if r["name"] != "target":
            close(r["measured"],0.,2e-11)
    x,a,counts = design(3,4,192)
    r = x*(.7*(1-x/3)**2 + .03*x**2)
    close(gamma_probe(a,counts,r,96)[0],0.,2e-10)
    bad = gamma_probe(a,counts,r,96,wrong=True)[0]
    require(abs(bad) > .01,"beta deletion no longer detected")
    close(bad,data["gamma"][2]["no_beta"],1e-10)
    adv = data["adverse"]
    t = math.log(adv["kappa"])/2
    close(adv["mixed_upper"],.5+.5*box_tv(1,t/2))
    close(adv["fixed"],box_tv(1,t))
    require(adv["mixed_upper"] < adv["fixed"]-.07,"randomization should win")
    print(f"PASS. SO(3) integral, adaptive replay, {corners} corners, 21 sign laws, "
          f"six spectra, gamma identity, both adverse controls. Beta deletion gives {bad:.7f}.")


if __name__ == "__main__":
    main()
