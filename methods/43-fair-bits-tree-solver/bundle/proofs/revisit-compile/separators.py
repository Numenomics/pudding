"""Verify bag interfaces before interning repeated integrals.

The input consists of explicit parent-before-child bags, signed shifted
edge factors (i,j,coefficient_i,coefficient_j,offset) and interval marks.
The exact audit uses two states per latent to test the contraction only.
"""
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product


def plan(parents, bags, factors, marks):
    bags = tuple(frozenset(b) for b in bags)
    if not bags or len(bags) != len(parents) or parents[0] != -1:
        raise ValueError("one root required")
    children = [[] for _ in bags]
    ports = [frozenset()]
    owner, pair_owner = {}, {}
    local = [[] for _ in bags]
    for j,b in enumerate(bags):
        if j:
            p = parents[j]
            if not 0 <= p < j:
                raise ValueError("parent must precede child")
            ports.append(b & bags[p])
            children[p].append(j)
        for x in b-ports[j]:
            if x in owner:
                raise ValueError("noncontiguous latent")
            owner[x] = j
        for x in b:
            for y in b:
                if x < y:
                    pair_owner.setdefault((x,y),j)
    if owner.keys() != marks.keys():
        raise ValueError("latent set differs")
    for x,(l,h) in marks.items():
        if not (isinstance(l,(int,F)) and isinstance(h,(int,F)) and l <= h):
            raise ValueError("invalid mark")
    pairs = set()
    for x,y,s,t,c in factors:
        pair = tuple(sorted((x,y)))
        if pair not in pair_owner or pair in pairs or s not in (-1,1) or t not in (-1,1):
            raise ValueError("invalid factor or missing bag")
        if not isinstance(c,(int,F)):
            raise ValueError("offset must be exact")
        pairs.add(pair)
        local[pair_owner[pair]].append((x,y,s,t,F(c)))

    intern = {}

    @cache
    def message(node, interface):
        if frozenset(interface)!=ports[node] or len(interface)!=len(ports[node]):
            raise ValueError("boundary identity changed")
        candidates = []
        for private in permutations(sorted(bags[node]-ports[node])):
            order = interface+private
            pos = {x:i for i,x in enumerate(order)}
            unary = tuple(marks[x] for x in private)
            edges = []
            for x,y,s,t,c in local[node]:
                if pos[x]>pos[y]:
                    x,y,s,t = y,x,t,s
                # cosh is even. Set the leading coefficient to +1.
                edges.append((pos[x],pos[y],s*t,s*c))
            lower = []
            for k in children[node]:
                actual = tuple(x for x in order if x in ports[k])
                lower.append((tuple(pos[x] for x in actual),message(k,actual)))
            candidates.append((len(interface),unary,tuple(sorted(edges)),tuple(sorted(lower))))
        key = min(candidates)
        return intern.setdefault(key,len(intern))

    root = message(0,())
    return root,tuple(intern)


def evaluate(root,nodes):
    # A finite analogue with a shared even edge potential. Repetition means
    # another multiplication. A cached result does not alias two random bits.
    @cache
    def value(j, args):
        size,unary,edges,kids = nodes[j]
        assert len(args)==size
        total = F(0)
        for rest in product((-1,1), repeat=len(unary)):
            if not all(l<=z<=h for z,(l,h) in zip(rest,unary)):
                continue
            z = args+rest
            f = F(1)
            for x,y,t,c in edges:
                f *= 1+(z[x]+t*z[y]+c)**2
            for slots,k in kids:
                f *= value(k,tuple(z[x] for x in slots))
            total += f
        return total
    return value(root,())


def test():
    parents = [-1,0,0]
    bags = [(0,1),(0,1,2),(0,1,3)]
    whole = {i:(-1,1) for i in range(4)}
    checked = 0
    for v in product((-1,1),repeat=4):
        for c in product((F(-1,2),F(1,2)),repeat=4):
            rows=[(a,b,1,v[j],c[j]) for j,(a,b) in enumerate(((0,2),(1,2),(0,3),(1,3)))]
            for last in ((-1,1),(1,1)):
                marks = {**whole,3:last}
                exact = F(0)
                for z in product((-1,1), repeat=4):
                    if z[3] < last[0]:
                        continue
                    f = F(1)
                    for x,y,s,t,g in rows:
                        f *= 1+(s*z[x]+t*z[y]+g)**2
                    exact += f
                assert evaluate(*plan(parents,bags,rows,marks)) == exact
                checked += 1
    same = [(x,y,1,-1,0) for y in (2,3) for x in (0,1)]
    root,nodes = plan(parents,bags,same,whole)
    assert len(nodes)==2 and len(nodes[root][-1])==2
    assert nodes[root][-1][0]==nodes[root][-1][1]
    fresh = evaluate(root,nodes)
    # A shared interior requires summing squared factors over ONE hidden bit.
    shared = sum(((1+(x-u)**2)*(1+(y-u)**2))**2 for x,y,u in product((-1,1),repeat=3))
    assert shared != fresh
    rejected = 0
    for bad in ([(0,1),(0,1,2),(0,1,2,3)], [(0,1),(0,2),(1,3)]):
        try:
            plan(parents,bad,same,whole)
        except ValueError:
            rejected += 1
    assert rejected==2
    print("Two-variable separators:",checked,"exact contractions, two unsafe plans rejected")
    print("Fresh independent interiors:",fresh,"one shared interior:",shared)
    return checked


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    test()
