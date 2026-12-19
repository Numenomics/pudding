"""Finite-support oracle, using block potentials, no empirical regression or chain draws."""
from model import np, synthetic
import csv


def support(order):
    z, w = np.polynomial.hermite_e.hermegauss(order)
    z = np.r_[0., z]
    w = np.r_[1., w/np.sqrt(2*np.pi)]
    indices = np.indices((order+1,)*3).reshape(3, -1).T
    return z[indices], w[indices].prod(axis=1), (indices != 0).astype(float)


def discrete(t, b, order):
    z, w = np.polynomial.hermite_e.hermegauss(order)
    e = np.exp(b[..., None]+t[..., None]*z)*w/np.sqrt(2*np.pi)
    s = e/(1+e.sum(-1, keepdims=True))
    m = s@z
    v = s@(z*z)-m*m
    return m, v, s@(z**3)-3*m*v-m**3


def oracle(scale, rank1=False, order=6):
    model = synthetic(scale, rank1)
    h, b, j = model
    x, w, active = support(order)
    u = w*np.exp(x@h[:3]+active@b[:3])
    v = w*np.exp(x@h[3:]+active@b[3:])
    joint = u[:, None]*v[None, :]*np.exp((x@j[:3, 3:])@x.T)
    joint /= joint.sum()
    pa, pb = joint.sum(1), joint.sum(0)
    # First three PIPs are functions of B, last three are functions of A.
    T = joint/pa[:, None]
    U = joint.T/pb[:, None]
    fa = np.c_[np.zeros_like(x), (T-pa.dot(T))@active]
    fb = np.c_[(U-pb.dot(U))@active, np.zeros_like(x)]
    # Centering first avoids subtracting two almost equal vectors at weak coupling.
    R = T-pb
    S = U-pa
    ua = np.linalg.solve(np.eye(len(x))-R@S, fa+R@fb)
    ub = fb+S@ua
    a = np.zeros_like(h)
    for _ in range(24):
        a = discrete(h+j@a, b, order)[0]
    _, v0, c0 = discrete(h+j@a, b, order)

    sums = {}
    for p, q, table, y, part, other in [
            (pa, pb, joint, ua, slice(0, 3), slice(3, 6)),
            (pb, pa, joint.T, ub, slice(3, 6), slice(0, 3))]:
        D = np.diag(p) - (table/q)@table.T
        # D annihilates constants. Remove the first row and column, gauge f(x0)=0.
        root = np.linalg.cholesky(D[1:, 1:]).T
        target = root@(y[1:]-y[0])
        K = j[part, other]/scale
        field = (x-a[part])@K
        L = (field*v0[other])@K.T
        M = (field**2*c0[other])@K.T
        N = (field*c0[other])@(K*K).T
        z = np.column_stack([field**k for k in range(1, 7)])
        r, s = np.triu_indices(3, 1)
        extra = field[:, r]*field[:, s]
        for name, cols in [('P6', z), ('P6B', np.c_[z, L*L]), ('P6Q', np.c_[z, extra]),
                           ('P6C', np.c_[z, L*L, L*M, L*N])]:
            mat = root@(cols[1:]-cols[0])
            coef = np.linalg.lstsq(mat, target, rcond=1e-11)[0]
            err = target-mat@coef
            sums[name] = sums.get(name, 0.) + (err*err).sum()/6
    return {key: np.sqrt(val) for key, val in sums.items()}


def rows():
    for rank1 in (False, True):
        for order in (4, 6):
            prev = {}
            for scale in (.5, .25, .125, .0625, .03125):
                result = oracle(scale, rank1, order)
                for key, val in result.items():
                    yield (int(rank1), order, scale, key, val,
                           np.log2(prev[key]/val) if prev else '')
                prev = result


if __name__ == '__main__':
    with open('oracle.csv', 'w', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(['rank1', 'slab_nodes', 'scale', 'basis', 'root_mean_asv', 'sd_slope'])
        writer.writerows(rows())
