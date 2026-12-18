"""Finite discrete proposal certificates for v=4.

Run in Python for a numerical table, or with --arb to check the construction
with directed ball arithmetic. No data and no sampling are needed.
"""
from pathlib import Path
import math
import csv
import sys
if "--arb" in sys.argv:
    from flint import ctx,arb
    ctx.prec=160
    F=arb
    pi=arb.pi()
    exp=arb.exp
    root=arb.sqrt
    log=arb.log
else:
    F=float
    pi=math.pi
    exp=math.exp
    root=math.sqrt
    log=math.log

def lattice_err(variance,h):
    q=exp(-2*pi*pi*variance/(h*h))
    return 2*q/(1-q)

def build(D,order,level):
    # D is the number of blocks. The target average has variance v.
    v=F(4)
    T=2*v
    tau=1-1/v
    if level=="tight":
        h=F(5)/4
        m=9
        B=F(10)
    elif level=="compact":
        h=F(2)
        m=3
        B=F(6)
    else:
        raise ValueError(level)
    c2=(2 if order==2 else 1)/v
    c=root(c2)
    assert c<1
    # Lower bound on q/p on [-B,B] for the finite latent grid.
    d=(m+1)*h-tau*B
    assert d>0
    lost=2*h/root(2*pi*tau)*exp(-d*d/(2*tau))/(1-exp(-h*d/tau))
    center=1-lattice_err(tau,h)-lost
    assert center>0
    core=[(j*h, h/root(2*pi*(v-1))*exp(-(j*h)**2/(2*(v-1)))/center)
          for j in range(-m,m+1)]
    C=sum(z for u,z in core)
    assert C>=F(1)
    # Broad component: each standardized block average has variance T.
    # The cutoff makes its coefficient v^{-1/2} exp(-20).
    cutoff=root(4*v*(D*log(T)/2+20))
    remote=exp(F(-20))/root(v)
    tail=[]
    intervals=[]
    a=B
    j=0
    while a<cutoff:
        assert j<300
        r=c*(1-F(2)/(j+2)**2)
        assert 0<r and r<c
        mu=a*(1+r)
        b=mu/(1-r)
        # At |z|>=a in this interval, squared distance <= r^2*z^2.
        if order==2:
            bound=root((b-a)/(v*root(2*pi)))*exp(-(c2-r*r)*(a*a)/4)
        else:
            bound=exp(-(c2-r*r)*a*a/2)/root(v)
        tail.extend([(-mu,bound),(mu,bound)])
        intervals.append((a,b,r))
        a=b
        j+=1
    assert a>=cutoff
    S=sum(z for u,z in tail)
    total=C+S+remote
    score=1/total if order!=2 else 1/(total*(1+S))
    return dict(blocks=D,order=order,level=level,labels=len(core)+len(tail)+1,
                core_count=len(core),tail_pairs=j,core_mass=C,tail_mass=S,broad_mass=remote,
                normalizer=total,guarantee=score,cutoff=cutoff),core,tail,intervals

def main():
    name='labels-arb.txt' if '--arb' in sys.argv else 'labels.csv'
    with open(name,'w') as f:
        out=csv.writer(f,lineterminator='\n')
        rows=[]
        for D in (64,1024,131072,2**20,2**32,2**48):
            for order in (2,'inf'):
                for level in ('compact','tight'):
                    data,*_=build(D,order,level)
                    if '--arb' in sys.argv:
                        print(D,order,level,data['labels'],data['guarantee'],file=f)
                        bound=(F(999)/1000 if level=='tight' else F(1)/2)
                        assert data['guarantee']>bound
                    else:
                        if not rows:
                            out.writerow(data.keys())
                        out.writerow(data.values())
                    rows.append(data)
                    if D==2**20:
                        print(D,order,level,data['labels'],data['guarantee'])
    print("checked",len(rows),"designs")
if __name__=="__main__":
    main()
