"""Balanced intercept, positive coefficient probability, same computational inputs."""
from controls import np
import csv
import sys


def trial(n,size=2048,reps=512):
    h = (1+n/4)**-.5
    def V(q):
        return .5*h*h*q*q+n*np.log1p(2*np.sinh(h*q/4)**2)

    # Symmetry of the full density. Integrate both halves separately.
    x,v = np.polynomial.legendre.leggauss(16)
    z = ((np.arange(32)[:,None]+.5)+x/2).ravel()
    m = np.tile(v/2,32)*np.exp(-V(z))
    plus = m @ (1+np.exp(h*z))
    minus = m @ (1+np.exp(-h*z))
    delta = (plus-minus)/(2*(plus+minus))
    assert n>=64 and n*h**3/(36*np.sqrt(3))*4 < .25
    rng = np.random.default_rng(30124+n)
    error = []
    attempts = 0
    for start in range(0,reps,32):
        r = min(32,reps-start)
        keep = []
        left = r*size
        while left>0:
            b = max(32,round(2.2*left))
            q = rng.laplace(size=b)
            t = V(q)+1-abs(q)
            assert t.min()>=0
            good = q[rng.exponential(size=b)>=t]
            keep.append(good[:left])
            left -= len(good)
            attempts += b
        draws = np.concatenate(keep).reshape(r,size)
        w = (1+np.exp(h*draws))/2
        f = draws>0
        err = (w*f).sum(1)/w.sum(1)-f.mean(1)-delta
        error.extend(err)
    return dict(n=n,S=size,reps=reps,proposals=attempts,delta=delta,
                unweighted_floor=np.sqrt(delta*(1-delta)/size),
                snis_rmse=np.sqrt(np.mean(np.square(error))))


if __name__ == '__main__':
    rows = [trial(n) for n in (64,256,1024,4096,16384)]
    writer = csv.DictWriter(sys.stdout,fieldnames=rows[0].keys(),lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
