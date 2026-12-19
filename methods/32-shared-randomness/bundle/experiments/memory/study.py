"""Independent finite and asymptotic comparisons for conditional proposals."""
from gaussian import (np,band,vecchia,fit,dual,spiked,moving,eval_F,critical,best_product,
                      normalized,rescale)
from time import process_time
from fractions import Fraction as F
import csv
import math
from pathlib import Path
import sys

def compare(B,P,alpha):
    t0=process_time()
    q=vecchia(B@B.T,P)
    base=eval_F(q,B,alpha)
    scalar=eval_F(rescale(q,B,alpha),B,alpha)
    t1=process_time()
    a,it=fit(B,P,alpha,diag_only=True,tol=1.e-12)
    var=eval_F(a,B,alpha)
    t2=process_time()
    a,it=fit(B,P,alpha,tol=1.e-13)
    t3=process_time()
    opt=eval_F(a,B,alpha)
    low,inf=dual(a,B,P,alpha)
    assert low<=opt+1e-8 and opt<var+1e-8 and var<scalar+1e-8
    return base,scalar,var,opt,low,opt-low,it,t1-t0,t2-t1,t3-t2

def graphs(n,b):
    rng=np.random.default_rng(763435+n+b)
    return {'recent':band(n,b),'hub':[list(range(min(i,b))) for i in range(n)],
            'random':[sorted(rng.choice(i,min(i,b),replace=False)) for i in range(n)]}

def dag():
    with open('comparison.csv','w') as f,open('infinite.csv','w') as r:
        out=csv.writer(f,lineterminator='\n')
        line=csv.writer(r,lineterminator='\n')
        out.writerow("target n parents graph alpha kl global_scale row_scale fitted dual gap steps kl_s row_scale_s full_s".split())
        line.writerow("target n parents graph rescaled_kl primal dual gap".split())
        for n in (16,48):
            for name,B in [('weak',spiked(n,.5)),('critical',spiked(n,1)),('strong',spiked(n,2)),
                           ('moving',moving(n,.7))]:
                for b in (0,1,3,7):
                    for tag,P in graphs(n,b).items():
                        if b==0 and tag!='recent':
                            continue
                        for alpha in (1.5,2.,4.):
                            scores=compare(B,P,alpha)
                            out.writerow([name,n,b,tag,alpha,*scores])
                        if tag=='recent' and n==16:
                            a=2**15
                            q,it=fit(B,P,a,tol=1.e-11)
                            q0=normalized(vecchia(B@B.T,P),B)
                            dl,di=dual(q,B,P,a)
                            val=eval_F(normalized(q,B),B,np.inf)
                            line.writerow([name,n,b,tag,eval_F(q0,B,np.inf),val,di,val-di])
                        f.flush()

def exact_memory(n=131072):
    # All comparisons to log(2) are rational. Strict inequalities leave slack.
    # log 2 = 2 atanh(1/3).
    q=F(1,3)
    l=sum(2*q**(2*i+1)/(2*i+1) for i in range(12))
    h=l+2*q**25/(25*(1-q*q))
    m=8
    S=sum(4**i for i in range(1,m+1))
    # ln(1+x) >= x/(1+x)
    kl=F(n-m,2*(S+1))
    m=9
    x=F(1,2**m)
    s=2*x+x*x
    upper=F(n-m,2)*(x*x+(2*x*x+x**4)/(2*(1-s)))
    m=17
    lower_rej=(n-m)/(F(4*2**m,3)+m+1)
    upper_rej=F(n,2**(m+1))
    assert min(kl,lower_rej)>h and max(upper,upper_rej)<l
    return kl,upper,lower_rej,upper_rej

def moving_constants():
    # A finite Fejer construction with a conservative analytic norm bound.
    with open("moving.csv","w") as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow("a n m perron lower_Dinf refined_upper_Dinf trunc_upper_Dinf asymp_Dinf trunc_upper_D2 asymp_D2".split())
        for a in (.5,.7,.9):
            for n in (2**10,2**17,2**24):
                for m in sorted(set([math.ceil(-j*math.log(n)/math.log(a)) for j in (.25,.5,.75,1,1.25)])):
                    x=a**m
                    C=a**(-np.abs(np.subtract.outer(np.arange(m+1),np.arange(m+1))))
                    E,T=np.linalg.eigh(C)
                    lam=E[-1]
                    v=T[:,-1]
                    norm1=np.sum(abs(v))**2/lam
                    # |p|^2 <= 1 + norm1^2. First coefficient is 1-1/lambda.
                    up=n*(.5*np.log1p(norm1**2)-np.log1p(-1/lam))
                    trunc=n*np.log1p(x)
                    assert (n-m)/lam<min(up,trunc)
                    j=2*x+x*x
                    d2=(n-m)/2*(x*x+(2*x*x+x**4)/(2*(1-j)))
                    out.writerow([a,n,m,lam,(n-m)/lam,up,trunc,n*(1-a*a)*x,d2,n*(1-a*a)*x*x])

def asy():
    with open('transition.csv','w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('n parents u beta ess predicted ratio'.split())
        for n in (64,256,1024):
            for b in (0,1,4,16):
                r=np.sqrt(n/(b+.5))
                for u in (-1,0,1):
                    beta=1+u/r
                    c=(u+np.hypot(u,4.))/8.
                    E=np.exp(-eval_F(critical(n,b,u),spiked(n,beta),2))
                    pred=np.sqrt(2*(4*c-u)/r)*np.exp(-c*c)
                    out.writerow([n,b,u,beta,E,pred,E/pred])
                    assert E<=1

def pilot():
    # A common-factor direction and an independent chi-square for all other
    # directions give the exact law of the weights at any dimension n.
    rng=np.random.default_rng(20261216)
    with open('pilot.csv','w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('n M seed_block ess empirical ratio estimate_second mean_weight'.split())
        for n in (64,1024,16384,262144,4194304):
            t=best_product(n,1.)
            exact=np.exp(.5*((n-1)*np.log(1+2*(t-1))+np.log(2)+np.log(2*t-2))-n*np.log(t))
            for M in (512,4096,32768,262144):
                replicates=128 if M<262144 else 32
                for j in range(replicates):
                    t0=rng.chisquare(1,size=M)
                    t1=rng.chisquare(n-1,size=M)
                    lw=.5*(n*np.log(t)-np.log(2.)+(1-t/2)*t0+(1-t)*t1)
                    w=np.exp(lw)
                    b=np.mean(w**2)
                    est=np.mean(w)**2/b
                    out.writerow([n,M,j,exact,est,est/exact,b,np.mean(w)])
                f.flush()

def show():
    with open('comparison.csv') as f:
        rows=list(csv.DictReader(f))
    print('Finite covariance optimization',len(rows),'instances, worst primal minus dual',max(float(r['gap']) for r in rows))
    for row in rows:
        if row['n']=='48' and row['alpha']=='2.0' and row['graph']=='recent':
            print(row['target'],row['parents'],*(round(math.exp(-float(row[k])),6) for k in ('kl','global_scale','row_scale','fitted')))
    with open('pilot.csv') as f:
        rows=list(csv.DictReader(f))
    for n in (64,1024,16384,262144,4194304):
        for M in (4096,262144):
            case=[x for x in rows if int(x['n'])==n and int(x['M'])==M]
            ratio=np.median([float(x['ratio']) for x in case])
            print('pilot',n,M,len(case),float(case[0]['ess']),ratio)
    print('Finite MA witnesses',*[float(t) for t in exact_memory()])

if __name__=="__main__":
    dag()
    moving_constants()
    asy()
    pilot()
    show()
