"""Logit-beta proposal for any p <= K <= 2p unit-norm tight frame.
It samples K independent coordinates then corrects the conditional Gaussian
bound on the K-p redundant coordinates. There is no density inversion.
"""
from beta_control import logistic, betaln, digamma
from frames import basis, constants, logtarget, log_ceiling
from sampler import HERE, np, math, expit, gammaln, logcosh
from time import process_time
import csv


def simplex(p):
    # Rows of a Householder transform of the hyperplane orthogonal to 1.
    v = np.ones(p+1)/math.sqrt(p+1)
    v[-1] += 1
    H = np.eye(p+1)-2*np.outer(v,v)/(v@v)
    return H[:,:p]*math.sqrt((p+1)/p)


class Lifted:
    def __init__(self,F,M=1):
        self.F = F
        self.K,self.p = K,p = F.shape
        self.t = t = constants(p,M,K)
        self.m = m = M*p
        self.scale = math.sqrt(3*t['h']/K)
        self.Q = Q = math.sqrt(p/K)*F
        assert p>=2 and p<=K<=2*p
        assert np.max(abs(Q.T@Q-np.eye(p)))<1.e-10
        assert np.max(abs((F*F).sum(1)-1))<1.e-10
        self.G0 = self.logZ(18*m)
        self.Gp = -3*m*(K*(digamma(9*m)-digamma(9*m+.5))/2+(K-p)/(36*m))
        self.A = 6*m*K-4.5*K+self.Gp
        self.B = 2*m*K-1.5*K-self.Gp
        assert min(self.A,self.B)>0
        self.logU = (self.G0+.5*math.log(t['h'])+betaln(self.A,self.B)
                     -self.A*math.log(.75)-self.B*math.log(.25)-.5*(p+1)*math.log(2*math.pi))
        self.floor = math.exp(-self.logU-t['J'])
        assert 0<self.floor<=1

    def logZ(self,q):
        z = math.log(2*self.scale*math.sqrt(math.pi))+gammaln(q/2)-gammaln((q+1)/2)
        return self.K*z+(self.K-self.p)/2*np.log(q/(8*math.pi*self.scale**2))

    def shape(self,b):
        return self.m*(12+32*expit(b)*expit(-b))

    def gap(self,b):
        delta = b-math.log(3)
        return self.G0+self.Gp*delta+6*self.K*(np.logaddexp(0.,b)-math.log(4)-.75*delta)-self.logZ(self.shape(b))

    def sample(self,N,rng):
        b = logistic(rng.beta(self.A,self.B,N))
        q = self.shape(b)
        L = q/(4*self.scale**2)
        a = q[:,None]/2
        y = self.scale*logistic(rng.beta(a,a,size=(N,self.K)))
        w = y@self.Q
        z = np.column_stack(((b-math.log(3))*math.sqrt(self.t['h']),w))
        projected = w@self.Q.T
        grad = q[:,None]/(2*self.scale)*np.tanh(projected/(2*self.scale))
        g = grad-(grad@self.Q)@self.Q.T
        kernel = L/2*((y-projected+g/L[:,None])**2).sum(1)
        core = 2*self.m*self.K*(3*(b-math.log(3))-4*(np.logaddexp(0.,b)-math.log(4)))
        envelope = core+self.gap(b)-q*logcosh(y/(2*self.scale)).sum(1)
        slack = envelope+kernel-logtarget(z,self.F,self.t)
        assert np.min(slack)>-1.e-8
        return z[slack<=rng.exponential(size=N)],float(np.min(slack))


def run():
    with (HERE/'lifted.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('frame p K n floor logU row_floor log_cap_axis N outputs min_slack mean0 setup_s draw_s'.split())
        for F in (basis,simplex):
            for p in (8,16,32,64,128,256):
                start = process_time()
                s = Lifted(F(p))
                fit_time = process_time()-start
                rng = np.random.default_rng([41072,p,s.K])
                start = process_time()
                samples = [s.sample(128,rng) for _ in range(16)]
                x = np.concatenate([a for a,_ in samples])
                draw_time = process_time()-start
                writer.writerow([F.__name__,p,s.K,s.t['n'],s.floor,s.logU,s.t['floor'],
                                 log_ceiling(s.t,p),2048,len(x),min(b for _,b in samples),
                                 x[:,0].mean(),fit_time,draw_time])
                stream.flush()


if __name__ == '__main__':
    run()
