"""Two orthonormal slope bases. One Gaussian shell, one exponential tail.
The first coordinate here is axis 0. No data-sized construction is needed.
"""
from time import process_time
import csv
from sampler import HERE, np, math, gammaln, gammaincc, Fit, expit, logcosh


def constants(p,M=1,K=None):
    d = p+1
    K = 2*p if K is None else K
    n = 20*M*K*p
    h = .075*n
    g = 1/(12*math.sqrt(h))
    K = n/(192*h*h)
    C = K*.4*(1+p/3)
    ratio = (.4+p/3)/(3*.4*(1+p/3))
    J = K*(.4*(1+p/3)**2+.6*(p/3)**2)
    R = 1.5*math.sqrt(d)
    s = R-3*g*R*R-4*C*R**3
    rate = s-p/R
    eta = g*g*R**6/(d+2)
    tau = 2*C*R**4/(d+2)
    assert rate>0 and eta+tau<1
    logtail = p*math.log(R)-R*R/2-math.log(rate)-(d/2-1)*math.log(2)-gammaln(d/2)
    # Row family, total weight, squared first coordinate, quartic tilt
    groups = [(1+p/3,1/(1+p/3),tau),(p*(ratio-1/3),0.,tau),(p*(1-ratio),0.,0.)]
    mass = 0.
    for total,cos2,k in groups:
        c = 1+cos2*eta/(1-eta)
        mass += total*c/(d*math.sqrt(1-eta)*(1-k*c)**1.5)
    logU = math.log(mass)+np.logaddexp(0.,logtail)
    return dict(p=p,d=d,n=n,M=M,h=h,g=g,C=C,ratio=ratio,J=J,R=R,rate=rate,
                eta=eta,tau=tau,logtail=logtail,mass=mass,logU=logU,
                floor=math.exp(-J-logU))


def log_ceiling(t,m):
    """m is the residual dimension after adding the first coordinate."""
    d,p,M = t['d'],t['p'],t['M']
    prob = .5*math.erf(1/math.sqrt(2))*gammaincc(m/2,.95**2*m/2)-gammaincc(d/2,t['R']**2/2)
    if prob<=0:
        return 0.
    gain = (.95*m/math.sqrt(p))**4/(1620*M*p)-1/6
    return min(0.,t['logU']-math.log(prob)-gain)


def basis(p):
    H = np.ones((1,1))
    while len(H)<p:
        H = np.block([[H,H],[H,-H]])
    assert len(H)==p
    return np.vstack((np.eye(p), H/math.sqrt(p)))


def logtarget(z,F,t):
    """Log likelihood relative to the mode from grouped binomial counts."""
    p,M,h = t['p'],t['M'],t['h']
    a = z[:,:1]/math.sqrt(h)
    x = (z[:,1:]@F.T)*math.sqrt(p/(3*h))
    out = np.zeros(len(z))
    for scale in (-1.,1.):
        b = a+scale*x
        # log(1+exp(log(3)+b))-log(4) = log((1+3 exp(b))/4).
        out -= (4*np.logaddexp(-math.log(4.),math.log(.75)+b)-3*b+
                6*(np.logaddexp(0.,scale*x)-math.log(2.))-3*scale*x).sum(1)
    return out*(M*p)


class TwoFrames:
    draw_axes = Fit.draw_axes
    log_angular = Fit.log_angular

    def __init__(self,p,M=1):
        self.t = t = constants(p,M)
        self.d = d = p+1
        self.p = (d+2)/2
        self.F = F = basis(p)
        self.e = np.eye(1,d)[0]
        self.a = np.array([t['eta']])
        self.tau = np.array([t['tau']])
        self.rowmix = True
        A = np.vstack((F,-F))
        self.f = np.vstack((np.column_stack((np.ones(4*p),A*math.sqrt(p/3)))/math.sqrt(1+p/3),
                            np.column_stack((np.zeros(4*p),A)),np.eye(d)[1:]))
        self.real = 8*p
        self.w = np.repeat([(1+p/3)/(4*p),(t['ratio']-1/3)/4,1.-t['ratio']],[4*p,4*p,p])
        c = 1.+(self.a[0]/(1.-self.a[0]))*self.f[:,0]**2
        k = np.ones_like(c)
        k[:self.real] -= self.tau[0]*c[:self.real]
        masses = self.w*c/(d*math.sqrt(1.-self.a[0])*k**1.5)
        assert abs(masses.sum()-t['mass'])<1.e-10
        self.cdf = [np.cumsum(masses)/masses.sum()]
        self.cdf[0][-1] = 1.

    def sample(self,N,rng):
        t = self.t
        R = t['R']
        idx = np.zeros(N,dtype=int)
        u = self.draw_axes(idx,rng)
        outer = rng.random(N)<expit(t['logtail'])
        r = np.sqrt(rng.chisquare(self.d,size=N))
        r[outer] = R+rng.exponential(size=outer.sum())/t['rate']
        active = (r<=R)|outer
        s = np.minimum(r,R)
        tilt = t['g']*s**3*u[:,0]
        flip = np.where(rng.random(N)<expit(2*tilt),1.,-1.)
        z = (r*flip)[:,None]*u
        radial = -.5*s*s-t['rate']*(r-s)-(self.d-1)*np.log(r/s)
        envelope = radial+self.log_angular(idx,u)+tilt*flip-logcosh(tilt)
        logf = logtarget(z,self.F,t)
        assert np.all(envelope[active]>=logf[active]-1.e-8)
        keep = active&(logf>=envelope-rng.exponential(size=N))
        return z[keep],int(outer.sum()),float(np.min((envelope-logf)[active]))


def main():
    with (HERE/'frames.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('p d n floor logU log_cap_axis log_cap_half N outputs tail min_slack mean0 setup_s draw_s'.split())
        for p in (8,16,32,64,128,256,1024,4096,16384,65536,262144,1048576):
            t = constants(p)
            pre = [p,t['d'],t['n'],t['floor'],t['logU'],log_ceiling(t,p),log_ceiling(t,p//2)]
            if p<=256:
                start = process_time()
                s = TwoFrames(p)
                fit_time = process_time()-start
                rng = np.random.default_rng([90217,p])
                start = process_time()
                samples = [s.sample(128,rng) for _ in range(16)]
                x = np.concatenate([a for a,_,_ in samples])
                draw_time = process_time()-start
                post = [2048,len(x),sum(b for _,b,_ in samples),min(c for _,_,c in samples),
                        x[:,0].mean(),fit_time,draw_time]
            else:
                post = ['']*7
            writer.writerow(pre+post)
            stream.flush()


if __name__ == '__main__':
    main()
