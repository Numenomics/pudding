// Posterior covariance times v from a pair of independent posterior draws.
// Delta[i] = f_i(X_i) - f_i(Y_i). Edge coordinates use the observed order.
#pragma once
#include <algorithm>
#include <cassert>
#include <cmath>
#include <numeric>
#include <vector>

using Vec = std::vector<double>;
struct Edge {
    int a, b;
    double r, p; // tanh(K), and activation probability given the original pair
};
using Graph = std::vector<Edge>;

struct Components {
    std::vector<int> parent, size;
    explicit Components(int n) : parent(n), size(n,1) {
        std::iota(parent.begin(),parent.end(),0);
    }
    int find(int a) {
        while (parent[a] != a) {
            parent[a] = parent[parent[a]];
            a = parent[a];
        }
        return a;
    }
    bool join(int a, int b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        if (size[a] < size[b]) std::swap(a,b);
        parent[b] = a;
        size[a] += size[b];
        return true;
    }
};

// Adding all the bonds gives the full exchange-cluster comparator. Only
// sample the v-independent bond once per edge when forming the whole map.
template<class Open>
Vec exchange(const Graph &graph, const Vec &delta, const Vec &v, Open open) {
    const int n = int(v.size());
    Components d(n);
    for (const Edge &e : graph)
        if (open(e)) d.join(e.a, e.b);
    Vec totals(n), out(n);
    for (int i=0; i<n; ++i) totals[d.find(i)] += delta[i]*v[i];
    for (int i=0; i<n; ++i) out[i] = 0.5*delta[i]*totals[d.find(i)];
    return out;
}

struct Arc {
    int to, next;
    double r;
};

// Sum weights times path products on an undirected forest, in two passes.
inline Vec propagate(const Graph &tree, Components &d, Vec totals) {
    const int n = int(totals.size());
    std::vector<int> first(n,-1), parent(n,-1), order;
    std::vector<Arc> arcs;
    arcs.reserve(2*tree.size());
    order.reserve(n);
    auto add = [&](int a, int b, double r) {
        arcs.push_back({b,first[a],r});
        first[a] = int(arcs.size())-1;
    };
    for (const Edge &e : tree) {
        int a=d.find(e.a), b=d.find(e.b);
        add(a,b,e.r); add(b,a,e.r);
    }
    Vec r(n);
    for (int root=0; root<n; ++root) {
        if (first[root] < 0 || parent[root] >= 0) continue;
        size_t k=order.size();
        parent[root]=root;
        order.push_back(root);
        for (; k<order.size(); ++k) {
            int a=order[k];
            for (int j=first[a]; j>=0; j=arcs[j].next) {
                int b=arcs[j].to;
                if (b == parent[a]) continue;
                assert(parent[b]<0);
                parent[b]=a; r[b]=arcs[j].r;
                order.push_back(b);
            }
        }
    }
    for (auto k=order.rbegin(); k!=order.rend(); ++k) {
        int a=*k;
        if (parent[a]!=a) totals[parent[a]] += r[a]*totals[a];
    }
    for (int a : order)
        if (parent[a]!=a)
            totals[a] += r[a]*(totals[parent[a]] - r[a]*totals[a]);
    return totals;
}

// Iterate over chords in fixed input order. Selection must not depend
// on the orientations, satisfaction signs or on as-yet unobserved bonds.
template<class Open>
Vec forest(const Graph &graph, const Vec &delta, const Vec &v, Open open) {
    const int n=int(v.size());
    Components d(n);
    Graph tree;
    const Graph *pending=&graph;
    for (;;) {
        Components span=d;
        bool contracted=false;
        Graph keep;
        keep.reserve(std::min<size_t>(n,pending->size()));
        for (const Edge &e : *pending) {
            if (span.join(e.a,e.b)) keep.push_back(e);
            else if (d.find(e.a)!=d.find(e.b) && open(e)) {
                d.join(e.a,e.b);
                contracted=true;
            }
        }
        tree.swap(keep);
        if (!contracted) break;
        pending=&tree;
    }
    Vec totals(n), out(n);
    for (int i=0; i<n; ++i) totals[d.find(i)] += delta[i]*v[i];
    totals=propagate(tree,d,std::move(totals));
    for (int i=0; i<n; ++i) out[i]=0.5*delta[i]*totals[d.find(i)];
    return out;
}
