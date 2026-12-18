"""Finite conditional selector law in Kim and Gao (2020), complete base graph."""
from sampler import Complete, DegreeTest, Work, np
from math import log
import csv
import sys


def finite(ratio, draws=0):
    # datasets::volcano at 1-based cells (1,1),(13,21),(27,17),(41,31),(65,46),(87,61).
    y = (np.array([100.,155.,167.,172.,114.,94.])-94)/25
    g = Complete(len(y))
    eta, s = .1, .5
    logodds = log(eta/(1-eta)) - .5*(ratio-1)*(y[g.i]-y[g.j])**2
    mu = 1+(ratio-1)*np.exp(-np.logaddexp(0,-logodds))
    test = DegreeTest(g,g.degrees(mu),s,"coin",Work(),1/ratio)
    logits = logodds+s*(ratio-1)*test.coef
    surrogate = logodds+s*(2/g.n)*log(ratio)
    # Independent exhaustive enumeration. Use grounded determinants directly.
    mask = ((np.arange(2**g.m)[:,None]>>np.arange(g.m)) & 1).astype(float)
    inc = (np.eye(g.n)[g.i]-np.eye(g.n)[g.j])[:,:-1]
    q = np.einsum("bi,ij,ik->bjk",1+(ratio-1)*mask,inc,inc,optimize=True)
    truth = mask@logodds + s*np.linalg.slogdet(q)[1]
    lm = np.logaddexp.reduce(truth)
    p = np.exp(truth-lm)
    expected = p@mask.sum(axis=1)
    def compare(l):
        w = np.exp(mask@l-np.logaddexp(0,l).sum())
        assert abs(w.sum()-1)<1e-10
        return .5*np.abs(p-w).sum(), np.sum(w*mask.sum(axis=1))
    tv, count = compare(logits)
    tv2, count2 = compare(surrogate)
    logU = s*(test.base-(g.n-1)+test.coef.sum())+np.logaddexp(0,logits).sum()
    assert np.max(truth-(mask@logits-np.logaddexp(0,logits).sum())-logU)<1e-10
    acc = np.exp(lm-logU)
    discrete = logodds + s*log(1+2*(ratio-1)/g.n)
    tv3, count3 = compare(discrete)
    logH = s*(g.n-2)*log(g.n)+np.logaddexp(0,discrete).sum()
    assert np.max(truth-(mask@discrete-np.logaddexp(0,discrete).sum())-logH)<1e-10
    result = (ratio,expected,count2,count,count3,tv2,tv,tv3,acc,np.exp(lm-logH))
    if draws and ratio<=16:
        rng = np.random.default_rng(998)
        prob = np.exp(-np.logaddexp(0,-logits))
        counts = []
        tries = 0
        while len(counts)<draws and tries<100000:
            toss = rng.random(g.m)<prob
            tries += 1
            if test.accept(1+(ratio-1)*toss,rng):
                counts.append(toss.sum())
        assert len(counts)==draws
        z = (np.mean(counts)-expected)*np.sqrt(draws)/np.std(counts)
        assert abs(z)<5 and abs(draws/tries-acc)<5*np.sqrt(acc*(1-acc)/tries)
        return *result,draws,tries,z
    return *result,0,0,""


if __name__=="__main__":
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow("ratio strong_mean jensen_mean proposal_mean hadamard_mean jensen_tv proposal_tv hadamard_tv acceptance hadamard_acc draws tries z".split())
    for ratio in [2,8,16,64,256]:
        out.writerow(finite(ratio,8000))
