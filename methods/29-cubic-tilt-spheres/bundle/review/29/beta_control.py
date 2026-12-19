"""Exploit the exact two-basis factorization. See README for the global bounds."""
from time import process_time
import csv
from frames import basis, constants, logtarget
from sampler import HERE, np, math, expit, gammaln, logcosh
from scipy.special import betaln, digamma


def logistic(x):
    return np.log(x)-np.log1p(-x)


class ProductBeta:
    def __init__(self,p,M=1):
        self.p = p
        self.t = t = constants(p,M)
        self.m = m = M*p
        self.scale = math.sqrt(3*t['h']/p)
        self.F = basis(p)
        self.G0 = self.logZ(36*m)
        self.Gp = 3*m*(digamma(18*m+.5)-digamma(18*m))
        self.A = 12*m*p-3*p+p*self.Gp
        self.B = 4*m*p-p-p*self.Gp
        self.logU = (p*self.G0+.5*math.log(t['h'])+betaln(self.A,self.B)
                     -self.A*math.log(.75)-self.B*math.log(.25)-.5*(p+1)*math.log(2*math.pi))
        self.floor = math.exp(-self.logU-t['J'])
        assert 0<self.floor<=1

    def logZ(self,q):
        return math.log(2*self.scale*math.sqrt(math.pi))+gammaln(q/2)-gammaln((q+1)/2)

    def shape(self,b):
        return self.m*(24+64*expit(b)*expit(-b))

    def gap(self,b):
        delta = b-math.log(3)
        return self.G0+self.Gp*delta+4*(np.logaddexp(0.,b)-math.log(4)-.75*delta)-self.logZ(self.shape(b))

    def envelope(self,z):
        b = math.log(3)+z[:,0]/math.sqrt(self.t['h'])
        q = self.shape(b)
        x = z[:,1:]@self.F.T/self.scale
        logs = -q[:,None]*logcosh(x/2).reshape(len(x),2,self.p).sum(2)
        core = 4*self.m*self.p*(3*(b-math.log(3))-4*(np.logaddexp(0.,b)-math.log(4)))
        return core+self.p*self.gap(b)+np.logaddexp(logs[:,0],logs[:,1])-math.log(2)

    def sample(self,N,rng):
        b = logistic(rng.beta(self.A,self.B,N))
        a = self.shape(b)[:,None]/2
        w = self.scale*logistic(rng.beta(a,a,size=(N,self.p)))
        mark = rng.random(N)<.5
        w[mark] = w[mark]@self.F[self.p:]
        z = np.column_stack(((b-math.log(3))*math.sqrt(self.t['h']),w))
        slack = self.envelope(z)-logtarget(z,self.F,self.t)
        assert np.min(slack)>-1.e-8
        return z[slack<=rng.exponential(size=N)],float(np.min(slack))


def run():
    with (HERE/'beta.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('p d n floor logU N outputs min_slack mean0 setup_s draw_s'.split())
        for p in (8,16,32,64,128,256):
            start = process_time()
            s = ProductBeta(p)
            fit_time = process_time()-start
            rng = np.random.default_rng([71075,p])
            start = process_time()
            samples = [s.sample(128,rng) for _ in range(16)]
            x = np.concatenate([a for a,_ in samples])
            draw_time = process_time()-start
            writer.writerow([p,p+1,s.t['n'],s.floor,s.logU,2048,len(x),min(b for _,b in samples),
                             x[:,0].mean(),fit_time,draw_time])
            stream.flush()


if __name__ == '__main__':
    run()
