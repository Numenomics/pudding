"""Two deterministic passes for all one-site CDFs on a signed logistic forest."""
from fractions import Fraction
from arith import (S, G, HALF, RADIUS, QFAC, Q, at, next_power,
                   exp_neg, edge_values, logint)
from tree import (_graph, _centers, _grid_values, _message, _convolve, _Node, SPAN)


def _collapse(w,m):
    """The functional E_w of a piecewise interpolant, up to a common scale."""
    k=SPAN*HALF
    out=[0]*(k+1)
    if m<=HALF:
        out[::HALF//m]=w
        return out
    step=m//HALF
    # Values at macro knots multiply by one common denominator. Other
    # values are evaluated by exact products / factorials, never division
    # by zero. The final right endpoint belongs to the last panel.
    den=QFAC*(step**Q)
    from math import comb
    constants=[(-1)**(Q-i)*comb(Q,i) for i in range(Q+1)]
    for j,value in enumerate(w):
        if j%step==0:
            out[j//step]+=value*den
            continue
        band,u=divmod(j,step*Q)
        prod=value
        for l in range(Q+1):
            prod*=u-step*l
        for l,c in enumerate(constants):
            out[band*Q+l]+=prod//(u-step*l)*c
    return out


def _backward(b,incoming,u,si,sj):
    """Evaluate the two ratio integrals. Signed weights are proof devices."""
    floor=min(incoming)
    total=sum(abs(i) for i in b)
    w=[x*exp_neg(y-floor)//total for x,y in zip(b,incoming)]
    if si<0:
        w.reverse()
    table=edge_values(u,HALF,SPAN)
    pos=_convolve([max(0,x) for x in w],table,1)
    if min(w)<0:
        neg=_convolve([max(0,-x) for x in w],table,1)
        pos=[x-y for x,y in zip(pos,neg)]
    if sj<0:
        pos.reverse()
    ln=logint(sum(w)*S)
    return [logint(x)-ln for x in pos]


class Marginals:
    """On the common grid, cdf(i,j) is the approximated probability X_i < j/G."""
    def __init__(self,n,edges):
        adj,order,parent=_graph(n,edges)
        centers=_centers(adj,order)
        grid=SPAN*HALF+1
        inbox=[[0]*grid for _ in range(n)]
        upward=[None]*n
        self.laws=[None]*n
        scales=[next_power(16+(len(t)+31)//32) for t in adj]
        for i in order:
            if parent[i] is None:
                continue
            j,si,sj,off=parent[i]
            _,w=_grid_values(inbox[i],centers[i],scales[i])
            u=off+(si*centers[i]+sj*centers[j])*S
            upward[i]=_message(w,scales[i],u,si,sj)
            inbox[j]=[a+b for a,b in zip(inbox[j],upward[i])]
        for j in reversed(order):
            self.laws[j]=_Node(inbox[j],centers[j],len(adj[j])).given(None,0)
            b=None
            for i,sj,si,off in adj[j]:
                if parent[i] is None or parent[i][0]!=j:
                    continue
                if b is None:
                    _,w=_grid_values(inbox[j],centers[j],scales[j])
                    b=_collapse(w,scales[j])
                u=off+(si*centers[i]+sj*centers[j])*S
                msg=_backward(b,upward[i],u,sj,si)
                inbox[i]=[x+y for x,y in zip(inbox[i],msg)]
                upward[i]=None
            inbox[j]=None

    def cdf(self,i,j):
        if type(i) is not int or not 0<=i<len(self.laws) or type(j) is not int:
            raise ValueError("use a vertex index and an integer grid boundary")
        return Fraction(self.laws[i].cut(j),self.laws[i].total)
