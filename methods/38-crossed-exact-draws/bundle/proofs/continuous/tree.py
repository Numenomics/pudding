"""Exact rational dyadic tree action and logit-kernel sums.

Coordinates for the tree are in [0,1] after linear rescaling of each
family's bounded fitted levels. The smooth separable kernel routines take
tanh(half-logit) values as inputs. Two families each have size g.
"""
from fractions import Fraction as F
from math import comb


class FamilyTree:
    def __init__(self, locations):
        points=tuple(map(F,locations))
        g=len(points)
        if not g or any(x<0 or x>1 for x in points):
            raise ValueError("rescale locations into [0,1]")
        size=1
        self.level=0
        while size*size<g:
            self.level+=1
            size*=2
        self.offset=size
        self.g=g
        self.indices=tuple(size+min(size-1,int(size*x)) for x in points)
        self.count=[0]*(2*size)
        for i in self.indices:
            self.count[i]+=1
        for i in range(size-1,0,-1):
            self.count[i]=self.count[2*i]+self.count[2*i+1]
        self.eigen=tuple(F(3,8)**d for d in range(self.level+1))+(F(1,g),)

    def apply(self,vec,transform=lambda x:x):
        """Apply the spectral function to this family; an empty node contributes zero."""
        vec=tuple(map(F,vec))
        if len(vec)!=self.g:
            raise ValueError("one value per leaf entry required")
        eig=tuple(transform(v) for v in self.eigen)
        a=[F(0)]*len(self.count)
        for i,x in zip(self.indices,vec,strict=True):
            a[i]+=x
        for i in range(self.offset-1,0,-1):
            a[i]=a[2*i]+a[2*i+1]
        # Expand in averages using consecutive eigenvalue differences.
        for i in range(1,len(a)):
            if self.count[i]:
                depth=i.bit_length()-1
                a[i]=a[i//2]+(eig[depth]-eig[depth+1])*a[i]/self.count[i]
        return tuple(a[i]+eig[-1]*x for i,x in zip(self.indices,vec,strict=True))

    def multiplicities(self):
        prev=0
        counts=[]
        for d in range(self.level+1):
            alive=sum(x>0 for x in self.count[2**d:2**(d+1)])
            counts.append(alive-prev)
            prev=alive
        return tuple(counts+[self.g-prev])

    def trace(self):
        return sum(n*t for n,t in zip(self.multiplicities(),self.eigen,strict=True))


def derivative_coefficients(order):
    """Polynomial in p for the order-th derivative of log(1+exp(t))."""
    if not isinstance(order,int) or order<1:
        raise ValueError("positive derivative order required")
    a=[0,1]
    for _ in range(order-1):
        next_a=[0]*(len(a)+1)
        for j,c in enumerate(a):
            next_a[j]+=j*c
            next_a[j+1]-=j*c
        a=next_a
    return tuple(a)


def mixed_terms(rows,cols,row_weights,col_weights,order):
    """Yield the successive rank contributions of (5) with supplied weights.

    row_weights and col_weights include the predictor powers. Coefficients
    and powers use exact rationals. A caller must separately enclose the tail.
    """
    r,c=tuple(map(F,rows)),tuple(map(F,cols))
    if not r or len(r)!=len(c) or any(abs(z)>=1 for z in r+c):
        raise ValueError("two nonempty families of tanh values in (-1,1)")
    poly=derivative_coefficients(order)
    rv,cv=list(map(F,row_weights)),list(map(F,col_weights))
    if len(rv)!=len(r) or len(cv)!=len(c):
        raise ValueError("inconsistent weights")
    l=0
    while True:
        t=F(0)
        for b in range(1,order+1):
            a=sum(v*(1+u)**b for v,u in zip(rv,r,strict=True))
            d=sum(v*(1-u)**b for v,u in zip(cv,c,strict=True))
            t+=F(poly[b]*comb(l+b-1,b-1),2**b)*a*d
        yield t
        rv=[v*u for v,u in zip(rv,r,strict=True)]
        cv=[v*u for v,u in zip(cv,c,strict=True)]
        l+=1
