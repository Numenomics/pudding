"""Rational version of the bandwise operator in gaussian.md.

Band width log(2), fitted levels supplied in units of log(2).
This equivalent width gives rational eigenvalues and trace at most 20.
This file implements the spectral part, not scalar rejection or perfect Gibbs.
"""
from fractions import Fraction as F
from collections import defaultdict
from tree import FamilyTree


class Bands:
    def __init__(self, levels):
        x=tuple(map(F,levels))
        if not x or len(x)%2:
            raise ValueError("two nonempty families of the same size required")
        g=len(x)//2
        groups=defaultdict(list)
        for i,z in enumerate(x):
            b=int(abs(z))
            groups[(i//g,z<0,b)].append(i)
        self.g=g
        self.blocks=[]
        self.v=[0]*len(x)
        for (_,_,b),indices in groups.items():
            w=2**(b+1)
            tree=FamilyTree(abs(x[i])-b for i in indices)
            self.blocks.append((indices,w,tree))
            for i in indices:
                self.v[i]=w
        self.moment=2+F(sum(w**256 for w in self.v),g)

    def trace(self):
        return sum(tree.trace()/v for _,v,tree in self.blocks)

    def apply(self,z,transform=lambda x:x):
        if len(z)!=2*self.g:
            raise ValueError("inconsistent dimension")
        result=[F(0)]*len(z)
        for indices,v,tree in self.blocks:
            part=tree.apply((z[i] for i in indices),lambda t:transform(t/v))
            for i,val in zip(indices,part,strict=True):
                result[i]=val
        return tuple(result)


def verify_bands():
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v,strict=True))
    iterations=0
    for g in (1,2,7,16,31,64):
        for x in (tuple(F((-1)**i*(i%9),2) for i in range(2*g)),
                  tuple(F(i**2,4*g*g) for i in range(2*g)),
                  (F(0),)*(2*g-1)+(F(5),)):
            op=Bands(x)
            assert op.trace()<=20
            for ids,v,tree in op.blocks:
                assert min(tree.eigen)>=F(1,4*len(ids))
                assert v**2*len(ids)<=op.moment*g
            for t in (F(0),F(1),F(5,2)):
                y=tuple(F((-3)**(i%4),7) for i in range(2*g))
                sy=op.apply(y,lambda e:1+t*e)
                assert op.apply(sy,lambda e:1/(1+t*e))==y
                b=op.apply(y)
                assert dot(y,b)>0
                assert sum(a*a*w for w,a in zip(op.v,y,strict=True)) <= 4*op.moment*g*dot(y,b)
                assert dot(b,b)<=dot(y,b)
                iterations+=1
    print("PASS",iterations,"weighted trees, inversions, traces and weighted domination.")
