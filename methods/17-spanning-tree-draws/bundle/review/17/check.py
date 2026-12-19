"""Small independent checks. Run with python3 -B check.py, without -O."""
from sampler import Complete, Degrees, Sampler, Trees, Work, certify, np, rfun, row_hit
from itertools import combinations, product
from math import comb, exp, factorial, log, log1p
from pathlib import Path
from scipy.special import roots_genlaguerre
import csv

if not __debug__:
    raise RuntimeError("Enable assertions for this audit.")


def tree_list(g):
    inc = np.eye(g.n)[g.i]-np.eye(g.n)[g.j]
    trees = []
    for subset in combinations(range(g.m),g.n-1):
        if abs(np.linalg.det(inc[list(subset), :-1])) > .5:
            trees.append(np.isin(np.arange(g.m),subset).astype(int))
    return np.array(trees)


def paths():
    g = Complete(4)
    t = tree_list(g)
    a = np.array([.8,1.3,1.2,2.,1.4,1.8])
    b = np.array([2.4,1.8,.7,1.,2.8,1.])
    y = a/b
    mass = lambda w: np.prod(w**t,axis=1)
    assert len(t)==16
    for mode in ("old","diag","local"):
        law = Trees(g,a,b,3,mode,Work())
        logU = sum(log(mass(w).sum()) for w,*_ in law.stages)
        maxerr = prob = total = 0.
        for w,*_ in law.stages:
            lo,hi,_ = g.bounds(w)
            h = mass(w)@t/mass(w).sum()
            assert np.all(lo <= h+1e-12) and np.all(h <= hi+1e-12)
        for i,j in product(range(len(t)),repeat=2):
            c = np.zeros(g.m,int)
            lp = 0.
            for stage, ix in enumerate([i,j,None]):
                w = law.stages[stage][0]
                x = w*(1+c/a)
                if stage:
                    f = law.compare(stage,c,x)
                    assert law.screen(stage,c) <= f+1e-11 and f <= 1e-11
                    lp += f
                p = mass(x)
                lp += np.log(p if ix is None else p[ix])-log(p.sum())
                if ix is not None:
                    c += t[ix]
            target = np.prod((a/b)**(c+t) * np.prod(
                [1+(c+t>z)*z/a for z in (1,2)],axis=0),axis=1)
            maxerr = max(maxerr, np.max(abs(lp+logU-np.log(target))))
            total += target.sum()
            prob += np.exp(lp).sum()
        assert maxerr < 1e-10 and abs(prob-total*exp(-logU)) < 1e-10
        print(f"K4 {mode}: 4096 path identities, max log error {maxerr:.3g}, acceptance {prob:.7f}")


def spectral():
    rng = np.random.default_rng(900)
    work = Work()
    worst = checks = 0
    for n in (4,8,17,50):
        g = Complete(n)
        a = rng.uniform(.7,3,g.m)
        b = rng.uniform(.8,2,g.m)
        q = Degrees(g,a,b,.5,"coin",work)
        for _ in range(3):
            x = rng.gamma(a,1/q.rate)
            d,l = q.loss(x)
            W = g.adjacency(x)
            u = np.sqrt(d)
            B = W/np.outer(u,u)-np.outer(u,u)/d.sum()
            rho = certify(W,d,q.tiny)
            vals,V = np.linalg.eigh(B)
            if rho is None:
                continue
            assert np.max(abs(vals)) <= rho+1e-12
            M = rfun(rho)
            diag = (V*V)@(-np.log1p(-vals)-vals)
            val = q.spectral(x,d)
            worst = max(worst, abs(val-diag.sum()))
            target = .5*g.summary(x,work) + a@np.log(b/q.rate) - (b-q.rate)@x
            assert abs(q.logupper-.5*(l+val)-target) < 1e-10
            for i in range(n):
                true = diag[i]/(B[i]@B[i])
                assert rfun(-1)-1e-12 <= true <= M+1e-12
                for offset in (-1e-7,1e-7):
                    assert row_hit(B,i,true+offset,M,work) == (offset<0)
                    checks += 1
    assert checks > 350 and worst < 2e-10
    print(f"Spectral checks {checks} at distance 1e-7, max logdet residual {worst:.3g}")
    # Deliberately separate two dense cliques. The comparison must fall back.
    g = Complete(10)
    q = Degrees(g,np.ones(g.m),np.ones(g.m),.5,"coin",Work())
    x = np.where((g.i < 5)==(g.j < 5),2.,1e-7)
    assert certify(g.adjacency(x),g.degrees(x),q.tiny) is None
    r1 = np.random.default_rng(45)
    r2 = np.random.default_rng(45)
    for _ in range(25):
        d,l = q.loss(x)
        assert q.accept(x,r1) == (r2.exponential()/.5 >= l+q.spectral(x,d))
    assert q.work.fallback > 0
    print(f"Bottleneck fallback checks {q.work.fallback}")


def quadrature(a,b,s,order):
    grid = []
    for ai,bi in zip(a,b):
        x,w = roots_genlaguerre(order,ai-1)
        grid.append((x/bi, w/w.sum()))
    (x,y,z) = np.meshgrid(*(g[0] for g in grid), indexing="ij", sparse=True)
    (u,v,w) = np.meshgrid(*(g[1] for g in grid), indexing="ij", sparse=True)
    p = (x*y+x*z+y*z)**s*u*v*w
    return p.sum(), np.array([(p*t).sum()/p.sum() for t in (x,y,z,x*y)])


def continuous():
    a = np.array([3.5,4.,5.25])
    b = np.array([4.3,2.1,5.75])
    for s,law in [(.5,"none"),(2.5,"local")]:
        mass, mean = quadrature(a,b,s,56)
        mass2, mean2 = quadrature(a,b,s,36)
        assert abs(mass/mass2-1) < 1e-8 and np.max(abs(mean/mean2-1)) < 1e-8
        gen = Sampler(3,a,b,s,law,"coin")
        upper = gen.test.logupper
        if gen.trees:
            upper += sum(gen.g.summary(w,Work()) for w,*_ in gen.trees.stages)
        p = mass*exp(-upper)
        rng = np.random.default_rng(9003)
        samples = []
        for _ in range(4000):
            x,y,z = gen.draw(rng)
            samples.append([x,y,z,x*y])
        X = np.array(samples)
        z = np.max(np.abs(X.mean(axis=0)-mean)*np.sqrt(len(X))/X.std(axis=0))
        got = len(X)/gen.work.attempts
        assert z < 5 and abs(p-got)<5*np.sqrt(p*(1-p)/gen.work.attempts)
        print(f"Triangle s={s}: 4000 draws, max moment z {z:.3f}, acceptance {got:.5f} vs quadrature {p:.5f}")


def blocks():
    # Independently enumerate the forest partition function as a truncated EGF.
    A,B = 2,3
    g = Complete(A+B)
    trees = tree_list(g)
    for a,b,c in [(2.,.7,1.3),(.125,4.,.25)]:
        u,v,w = (.8,.4,.7)
        d,e = A*a+B*b,A*b+B*c
        H = A*d+B*e
        def mul(P,Q):
            R = np.zeros_like(P)
            for i,j in np.ndindex(P.shape):
                R[i:,j:] += P[i,j]*Q[:A+1-i,:B+1-j]
            return R
        G,L,M = np.zeros((3,A+1,B+1))
        for p,q in np.ndindex(G.shape):
            if p+q==0:
                continue
            s = p*d+q*e
            h = (p*p*d*d + q*q*e*e + p*q*(a*b*A*A + 2*a*c*A*B + b*c*B*B + a*c*H/b))/(H*s)
            val = v*(p*u+q*v)**(p-1)*(p*v+q*w)**(q-1)*s*s/d**(2*p)/e**(2*q)
            G[p,q] = val/factorial(p)/factorial(q)
            L[p,q],M[p,q] = h*G[p,q],h*h*G[p,q]
        F = np.zeros_like(G)
        F[0,0] = 1.
        term = F.copy()
        for k in range(1,A+B+1):
            term = mul(term,G)/k
            F += term
        ans = factorial(A)*factorial(B)*mul(F,M+mul(L,L))[A,B]*(b*d**(A-1)*e**(B-1))**2
        edge_type = (g.i>=A).astype(int)+(g.j>=A)
        mu = np.array([a,b,c])[edge_type]
        var = np.array([u,v,w])[edge_type]
        moment = np.stack([np.ones(g.m),mu,mu**2+var])
        ref = sum(moment[t+trees,np.arange(g.m)].prod(axis=1).sum() for t in trees)
        assert abs(ans/ref-1) < 1e-12
        print(f"Two types ac-b^2={a*c-b*b:.4g}: 15625 ordered tree pairs, relative error {abs(ans/ref-1):.3g}")


def cycle():
    # On a cycle three ordered omitted edges are all distinct, two equal or all equal.
    for n in (8,64,512):
        h = 1-1/n
        p = 1/n
        # Moments at shape=rate=1, exponents 3,2,1,0, normalized by 6.
        z = ((1-p)*(1-2*p)/27 + 3*p*(1-p)/18 + p*p/6)
        log_old = n*log(6)+log(z)-3*(n-1)*h
        log_diag = n*log(6)+log(z)-3*(n-1)*log1p(h)
        log_dual = log(z)+3*log(3)-3*p
        assert -3*p-1e-10 <= log_dual <= 1e-10 and log_old < log_diag < log_dual
        if n==8:
            count = 0.
            for i,j,k in product(range(n),repeat=3):
                js = np.bincount([i,j,k],minlength=n)
                count += np.prod([factorial(3-t)/6 for t in js])
            assert abs(count/n**3-z)<1e-12
        print(f"Cycle n={n}: exact acceptance old {exp(log_old):.5g}, diagonal {exp(log_diag):.5g}, dual {exp(log_dual):.5g}")


def saved():
    root = Path(__file__).parent
    with (root/"times.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==111
    for r in rows:
        assert int(r["draws"]) <= int(r["attempts"])
        assert abs(float(r["total_s"])-float(r["setup_s"])-float(r["draw_s"])) < 1e-7
        assert abs(float(r["radial_z"])) < 5.5
        if r["integer"]=="none" and r["residual"]=="coin":
            assert int(r["factors"])==int(r["fallback"])
    with (root/"approximation.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==18
    final = rows[-3]
    assert int(final["n"])==512 and abs(float(final["acc_mean"])-exp(-.5))<.005
    assert float(final["tv_plugin"])<.01 and float(final["rel_ess"])>.999
    from binary import finite
    with (root/"binary.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==5
    for row in rows:
        expected = finite(int(row["ratio"]))[:10]
        assert np.allclose(expected, [float(x) for x in list(row.values())[:10]],
                           rtol=2e-8, atol=1e-14)
    assert float(rows[3]["acceptance"])<.0002 and float(rows[3]["hadamard_acc"])>.999
    print("Saved timing, approximation and binary selector rows checked.")


if __name__=="__main__":
    paths()
    spectral()
    continuous()
    blocks()
    cycle()
    saved()
