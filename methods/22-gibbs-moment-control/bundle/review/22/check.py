"""Audit conditional moments, exact full-sweep identity, ranks and saved experiments."""
import csv
from model import np, Model, design, synthetic, orchard, chain, estimate, masks
from experiment import heldout, protocols
from summarize import load, aggregate, compare
import oracle


def sweep():
    # Build the actual nonreversible transition on all 20 joint states. No projections
    # or formula for the optimal control weights enter this computation.
    rng = np.random.default_rng(71981)
    size_a, size_b = 4, 5
    p = np.exp(2*rng.normal(size=(size_a, size_b)))
    p /= p.sum()
    pa, pb = p.sum(1), p.sum(0)
    A, B = p/pb, p/pa[:, None]
    a, b = np.indices(p.shape).reshape(2, -1)
    mat = A[a[None, :], b[:, None]]*B[a, b][None, :]
    pi = p.ravel()
    np.testing.assert_allclose(pi@mat, pi, atol=1e-14)
    u = rng.normal(size=(size_a, 2))
    v = rng.normal(size=(size_b, 3))
    raw = np.c_[u[a], v[b]]
    z = np.c_[u[a]-(A.T@u)[b], v[b]-(B@v)[a]]
    target = rng.normal(size=size_a)[a] + rng.normal(size=size_b)[b]
    target -= pi@target
    cols = np.c_[z, target]
    g = np.linalg.solve(np.eye(len(pi))-mat+pi, cols)
    gram = cols.T@(pi[:, None]*g)
    asv = gram+gram.T-cols.T@(pi[:, None]*cols)
    np.testing.assert_allclose(asv[:2, 2:5], 0, atol=5e-14)
    np.testing.assert_allclose(asv[:2, :2], z[:, :2].T@(pi[:, None]*z[:, :2]), atol=5e-14)
    np.testing.assert_allclose(asv[2:5, 2:5], z[:, 2:].T@(pi[:, None]*z[:, 2:]), atol=5e-14)
    np.testing.assert_allclose(asv[:5, -1], raw.T@(pi*target), atol=5e-14)
    assert np.max(abs(z.T@(pi*target)-asv[:5, -1])) > .01
    print('Independent 20-state Poisson check passed')


def identities():
    model = synthetic(.6)
    h, b, j = model
    # Direct tensor quadrature for one color against fixed values of the other color.
    fixed = np.array([-.7, .45, 1.2, -.5, .2, .8])
    nodes, weights = np.polynomial.hermite_e.hermegauss(18)
    mask = np.indices((19,)*3).reshape(3, -1).T
    for side in range(2):
        part = slice(side*3, side*3+3)
        t = (h + j@fixed)[part]
        p = 1/(1+np.exp(-b[part]-.5*t*t))
        vals = np.column_stack([np.zeros(3), t[:, None]+nodes])
        w = np.column_stack([1-p, p[:, None]*weights/np.sqrt(2*np.pi)])
        sample = np.tile(fixed, (len(mask), 1))
        sample[:, part] = vals[np.arange(3), mask]
        measure = w[np.arange(3), mask].prod(axis=1)
        for degree, name in [(8, 'cubic'), (2, 'trig-full-2-1.6'), (2, 'trig-cubic-2-1.6')]:
            _, _, z = design(model, sample, degree, name)
            residual = np.split(z, 2, axis=1)[side]
            np.testing.assert_allclose(measure@residual, 0, atol=1e-12)
    bad = j.copy()
    bad[0, 1] = bad[1, 0] = .01
    try:
        design(Model(h, b, bad), fixed[None, :], 5, 'cubic')
    except ValueError:
        pass
    else:
        raise AssertionError('Triangle guard failed')
    print('Conditional quadrature passed on both colors, triangle rejected')


def ranks():
    for model in [orchard(.15), orchard(1.), synthetic(1.)]:
        h, b, j = model
        assert np.min(np.abs(1-h*h*np.tanh((b+.5*h*h)/2))) > .01
        n = model.n
        assert np.linalg.matrix_rank(j) == len(h)
        a, c = np.triu_indices(n, 1)
        for D in [j[:n, n:], j[n:, :n]]:
            assert np.linalg.matrix_rank(D[:, a]*D[:, c]) == n
    assert np.linalg.matrix_rank(synthetic(.5, True).j) == 2
    print('Quadratic ranks passed, including 8+8 Orchard')


def saved():
    data, tune = load()
    for path, rows, prefix in [('summary.csv', aggregate(data, tune), 2), ('pairs.csv', compare(data), 4)]:
        with open(path) as fd:
            record = csv.reader(fd)
            next(record)
            for original, row in zip(record, rows, strict=True):
                assert tuple(original[:prefix]) == row[:prefix]
                np.testing.assert_allclose(np.array(original[prefix:], float), row[prefix:], rtol=2e-8)
    with open('reference.csv') as fd:
        reference = list(csv.reader(fd))[1:]
    for ix, model in enumerate([orchard(1.), orchard(.15), heldout()]):
        pip = masks(model)
        np.testing.assert_allclose(pip, np.array(reference[ix][3:], float), atol=1e-12, rtol=1e-12)
        draws = chain(model, 9030541+100*ix, 64, 128, 64)
        for code in ('FB', 'P6C', 'FL'):
            e = estimate(model, draws, *protocols()[code])-pip
            np.testing.assert_allclose([np.mean(e**2), np.mean(e.mean(0)**2)],
                                       data[reference[ix][0]][code][0, 1:], rtol=2e-4)
    assert data['broad']['F'][:, 1].mean() > 1.25*data['broad']['FB'][:, 1].mean()
    assert data['weak']['P6Q'][:, 1].mean() > 3*data['weak']['P6C'][:, 1].mean()
    assert data['broad']['FBdirect'][:, 1].mean() > 25*data['broad']['FB'][:, 1].mean()
    print('Saved tables, Gaussian mask references, nine independently rerun fits passed')


def slopes():
    expected = {'P6': 4, 'P6B': 5, 'P6Q': 5, 'P6C': 6}
    with open('oracle.csv') as fd:
        record = csv.reader(fd)
        next(record)
        for original, row in zip(record, oracle.rows(), strict=True):
            rank, order, scale, name, val, slope = row
            assert original[:4] == list(map(str, row[:4]))
            np.testing.assert_allclose(float(original[4]), val, rtol=.002)
            if slope != '':
                np.testing.assert_allclose(float(original[5]), slope, atol=.005)
            if scale == .03125:
                assert abs(slope-(7 if rank else expected[name])) < .1, row
    print('Full oracle replay passed, including rank-one failure of separation')


if __name__ == '__main__':
    sweep()
    identities()
    ranks()
    slopes()
    saved()
