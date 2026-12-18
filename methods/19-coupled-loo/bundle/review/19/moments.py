"""Numerically integrate the Stein control residuals, keeping all folds."""
from controls import np, Center, Stein, synthetic, wells
from study19 import grid, nes
import csv
import sys


def integrate(c,K,order):
    z,w = grid(c.d,order)
    s = Stein(c,K)
    u2 = np.zeros(c.n)
    v2 = np.zeros_like(c.u)
    bias = np.zeros_like(c.u)
    bias0 = np.zeros(c.d)
    bias1 = np.zeros(c.n)
    mass = 0.
    for block in range(0,len(z),48):
        points = z[block:block+48]
        a = c.a @ points.T
        f = c.q[:,None]*np.expm1(a)
        r = (np.log1p(f)-c.q[:,None]*a-.5*c.w[:,None]*a*a).sum(0)
        weights = w[block:block+len(points)]*np.exp(-r-points@c.g)
        mass += weights.sum()
        for z0,wt,direct in zip(points,weights,f.T):
            mu,u,v = s.unbiased_moments(z0)
            u2 += wt*((u-s.u)/s.b)**2
            v2 += wt*(v-s.v)**2
            bias0 += wt*(mu-z0)
            bias1 += wt*(u-direct)
            bias += wt*(v-direct[:,None]*z0)
    return dict(max_ex2=u2.max()/mass,rms_x=np.sqrt(u2.mean()/mass),
                rms_v=np.sqrt(v2.mean()/mass),
                ctrl_integral=max(abs(a).max() for a in [bias0,bias1,bias])/mass)


def repeated(n):
    x,y,p = synthetic(64,2,seed=521)
    return np.tile(x,(n//64,1)),np.tile(y,n//64),p


if __name__ == '__main__':
    writer = csv.DictWriter(sys.stdout,fieldnames='fixture n K q max_ex2 rms_x rms_v ctrl_integral'.split(),
                            lineterminator='\n')
    writer.writeheader()
    for name,data,order,orders in [('wells',wells(),20,[4,6]),('nes',nes(),20,[4,6]),
                                  ('sim',synthetic(800,3),14,[4]),
                                  ('spike',synthetic(1000,3,spike=10),20,[4])]:
        c = Center(data)
        for k in orders:
            for q in (order-4,order):
                writer.writerow(dict(fixture=name,n=c.n,K=k,q=q,**integrate(c,k,q)))
                sys.stdout.flush()
    for n in (256,512,1024,2048,4096):
        c = Center(repeated(n))
        for k in (1,2,4):
            writer.writerow(dict(fixture='repeat',n=n,K=k,q=18,**integrate(c,k,18)))
