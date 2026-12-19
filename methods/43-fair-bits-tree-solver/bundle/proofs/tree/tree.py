"""Reference implementation for one signed logistic observation per forest edge.

The algorithm sums out descendants before drawing the root. A shared, capped
arithmetic decoder then samples the full batch. The implementation uses
integers except for one exact packed product of large decimal integers.
"""
from decimal import Decimal, localcontext, Inexact, Rounded
from heapq import heapify, heappop, heappush
from arith import (S, G, H, Q, P, HALF, LOG2, RADIUS, acts, edge_values,
                   logint, logp, normalized, refine, masses, cumulative, at,
                   next_power)
from tape import Tape, LIMIT

CAP=1<<20
SPAN=2*RADIUS


def _graph(n,edges):
    if type(n) is not int or not 1<=n<=CAP:
        raise ValueError("use 1 through 2**20 sites")
    adj=[[] for _ in range(n)]
    pairs=[]
    for i,j,y,si,sj,off in edges:
        if not (all(type(k) is int for k in (i,j,y,si,sj,off))
                and 0<=i<n and 0<=j<n and i!=j and y in (0,1)
                and si in (-1,1) and sj in (-1,1) and abs(off)<=CAP*G):
            raise ValueError("invalid edge")
        pairs.append((min(i,j),max(i,j)))
        t=2*y-1
        adj[i].append((j,si*t,sj*t,off*H*t))
        adj[j].append((i,sj*t,si*t,off*H*t))
    pairs.sort()
    if any(a==b for a,b in zip(pairs,pairs[1:])):
        raise ValueError("parallel observations")
    deg=[len(row) for row in adj]
    heap=[(d,i) for i,d in enumerate(deg)]
    heapify(heap)
    parent=[None]*n
    order=[]
    while heap:
        d,i=heappop(heap)
        if deg[i]!=d:
            continue
        if d>1:
            raise ValueError("a forest is required")
        order.append(i)
        deg[i]=-1
        for e in adj[i]:
            j=e[0]
            if deg[j]>=0:
                parent[i]=e
                deg[j]-=1
                heappush(heap,(deg[j],j))
    return adj,order,parent


def _centers(adj,order):
    """Four deterministic coordinate-mode sweeps, then nearest integer."""
    x=[0]*len(order)
    for _ in range(4):
        for i in order:
            d=len(adj[i])
            lo,hi=-d*G,d*G
            terms=[(s,b+t*x[j]) for j,s,t,b in adj[i]]
            while hi-lo>1:
                k=(lo+hi)//2
                z=k*H
                score=-z+sum(s*acts(s*z+a)[1] for s,a in terms)
                if abs(score)<=H:
                    lo=hi=k
                elif score<0:
                    hi=k
                else:
                    lo=k
            x[i]=lo*H
    return [(v+S//2)//S for v in x]


def _convolve(weights,values,step):
    """Exact nonnegative cross-correlation with evenly spaced weight locations."""
    span=(len(weights)-1)*step
    if len(values)!=2*span+1 or span!=SPAN*HALF:
        raise ValueError("packed product requires the base grid")
    # Every coefficient is strictly below 10**360. Products are trapped if
    # the active arithmetic would round. No approximate convolution occurs.
    digits=360
    def field(n):
        if not 0<=n<1<<600:
            raise ArithmeticError("invalid packed coefficient")
        return str(n).zfill(digits)
    a=("0"*(digits*(step-1))).join(field(x) for x in weights)
    b="".join(field(x) for x in reversed(values))
    size=digits*(3*span+1)
    with localcontext(prec=size+2,Emax=size+2,Emin=-size-2,clamp=0) as ctx:
        ctx.traps[Inexact]=True
        ctx.traps[Rounded]=True
        buf=format(Decimal(a)*Decimal(b),"f").zfill(size)
    if len(buf)!=size:
        raise ArithmeticError("packed product size")
    return [int(buf[k:k+digits]) for k in range(2*digits*span,digits*(span-1),-digits)]


def _message(weights,m,u,si,sj):
    """Log of a normalized conditional expectation relative to the center edge."""
    w=weights if si>0 else weights[::-1]
    lattice=max(m,HALF)
    table=edge_values(u,lattice,SPAN)
    if m<=HALF:
        dot=_convolve(w,table,HALF//m)
    else:
        step=m//HALF
        dot=[sum(v*table[j+k] for j,v in enumerate(w))
             for k in range(0,SPAN*m+1,step)]
    if sj<0:
        dot.reverse()
    norm=logint(sum(w)*S)
    return [logint(z)-norm for z in dot]


def _grid_values(inbox,center,m):
    raw=refine(inbox,m)
    a=(center-RADIUS)*S
    step=S//m
    return normalized([v-(a+i*step)**2//(2*S) for i,v in enumerate(raw)])


class _Law:
    """Positive piecewise cardinal polynomials on the reporting lattice."""
    def __init__(self,center,m,values):
        self.center=center
        self.values=values
        self.m=m
        self.size=G//m
        w=masses(self.size)
        prefix=[0]
        for j in range(0,len(values)-1,Q):
            panel=sum(x*y for x,y in zip(w,values[j:j+Q+1]))
            if panel<=0:
                raise ArithmeticError("nonpositive panel")
            prefix.append(prefix[-1]+panel)
        self.prefix=prefix
        self.total=prefix[-1]

    def _poly(self,panel):
        j=panel*Q
        return cumulative(self.values[j:j+Q+1],self.size)

    def cut(self,code):
        """Unnormalized mass of all report indices strictly below code."""
        i=code-(self.center-RADIUS)*G
        if i<=0:
            return 0
        j,r=divmod(i,self.size)
        if j>=len(self.prefix)-1:
            return self.total
        return self.prefix[j]+(at(self._poly(j),r) if r else 0)

    def draw(self,tape):
        a,r=tape.current()
        t=a*self.total+self.total-1
        # Each interval is closed at its left address and open at its right.
        # Locate the last boundary with r*mass <= (a+1)*total-1.
        left,right=0,len(self.prefix)-1
        while right-left>1:
            j=(left+right)//2
            if r*self.prefix[j]<=t:
                left=j
            else:
                right=j
        p=self._poly(left)
        base=self.prefix[left]
        z,w=0,self.size
        while w-z>1:
            k=(z+w)//2
            if r*(base+at(p,k))<=t:
                z=k
            else:
                w=k
        tape.keep(r*(base+at(p,z))//self.total,r*(base+at(p,w))//self.total)
        return (self.center-RADIUS)*G+left*self.size+z


class _Node:
    def __init__(self,inbox,center,d):
        self.center=center
        self.m=next_power((d+19)//4)
        _,self.w=_grid_values(inbox,center,Q*self.m)

    def given(self,term,mid):
        if term is None:
            v=self.w
        else:
            _,si,sj,off=term
            values=edge_values(off+self.center*S*si+sj*mid,Q*self.m,RADIUS)
            if si<0:
                values.reverse()
            v=[a*b for a,b in zip(self.w,values)]
        return _Law(self.center,self.m,v)


def _half_log_2pi():
    # log(sqrt(2*pi)) to 75 decimal places, rounded downward.
    return S*918938533204672741780329736405617639861397473637783412817151540482765695927//10**75


class Forest:
    """Compile the observed forest. Edges have the same convention as sweep.py."""
    def __init__(self,n,edges):
        adj,order,parent=_graph(n,edges)
        centers=_centers(adj,order)
        grid=SPAN*HALF+1
        nrm=_half_log_2pi()
        inbox=[[0]*grid for _ in range(n)]
        self.order=order[::-1]
        self.parent=parent
        self.nodes=[None]*n
        self.roots={}
        evidence=0
        for i in order:
            d=len(adj[i])
            center=centers[i]
            m=next_power(16+(d+31)//32)
            peak,w=_grid_values(inbox[i],center,m)
            self.nodes[i]=_Node(inbox[i],center,d)
            inbox[i]=None
            evidence+=peak+logint(sum(w))-logint(S*m)-nrm
            if parent[i] is not None:
                j,si,sj,off=parent[i]
                u=off+(si*center+sj*centers[j])*S
                evidence+=logp(u)
                msg=_message(w,m,u,si,sj)
                inbox[j]=[a+b for a,b in zip(inbox[j],msg)]
            else:
                self.roots[i]=self.nodes[i].given(None,0)
        self.log_evidence_scaled=evidence

    def draw(self,bits,outputs=64):
        if type(outputs) is not int or not 1<=outputs<=64:
            raise ValueError("use one through 64 restarts")
        d=outputs*len(self.order)
        tape=Tape(bits,min(LIMIT,43*d+128))
        batch=[]
        for _ in range(outputs):
            row=[None]*len(self.order)
            for i in self.order:
                e=self.parent[i]
                if e is None:
                    law=self.roots[i]
                else:
                    mid=H*row[e[0]]+H//2
                    law=self.nodes[i].given(e,mid)
                row[i]=law.draw(tape)
            batch.append(tuple(row))
        return tuple(batch)
