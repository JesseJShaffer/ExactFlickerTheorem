"""Finite rational certificates on the continuous range of geometric weights.

Tails have w(l,a)=c*z^a. All three quadratic quantities share c*c.
For a given lift the same c and z are used for both cycles.
"""
from math import comb
from fractions import Fraction as F
from wake_replay import TILTS, marks, arcs, transform, text


def injection(q, n, w):
    r = 1-F(n,w)
    value, mass, _ = transform(q,r)
    assert 2 < arcs(q)[0]
    # The two conditional event sets of short_pair_laws at u=v=1.
    h = set(marks(q))
    left = {(x+1) % q for x in h}-h
    right = {x for x in range(q) if x not in h and (x+1) % q in h}
    short = F(len(left & right),q-2)-F(len(left),q-2)*F(len(right),q-2)
    assert short == F(-4,(q-2)*(q-2))
    return r, value, mass, short


def coefficients(table):
    n, _, K, cells, pairs = table
    # Three exact diagonal sums in ascending degree, with denominator n*n.
    cov, far, en = ([0]*(2*K-1) for _ in range(3))
    tail = [sum(c for (i,j),c in pairs.items() if a <= i) for a in range(1,K+1)]
    for i,j,d,t in cells:
        cov[i+j-2] += d
        if t == "R" and d > 0:
            far[i+j-2] += d
        en[i+j-2] += tail[i-1]*tail[j-1]
    return tuple([[F(x,n*n) for x in arr] for arr in (cov,far,en)])


def bernstein(polynomial, span):
    """Coefficients on z=1+span*t in degree D, 0<=t<=1.
    First Taylor-shift to t, then t^j = sum_i C(i,j)/C(D,j) Bernstein(D,i).
    """
    D = len(polynomial)-1
    terms, step = [], F(1)
    for j in range(D+1):
        t = sum(comb(i,j)*polynomial[i] for i in range(j,D+1))
        terms.append(t*step/comb(D,j))
        step *= span
    values = [sum(comb(i,j)*terms[j] for j in range(i+1)) for i in range(D+1)]
    low = min(values)
    assert low > 0, (D,values.index(low),text(low))
    return dict(degree=D, least=text(low), index=values.index(low))


def interval_evidence(tables):
    proof = []
    for q in sorted(tables):
        if q < 17:
            continue
        n,w = tables[q][:2]
        lam = TILTS[-1]*F(n,w)
        span = lam/(1-lam/2)
        cov, far, en = coefficients(tables[q])
        if q == 17:
            parts = {"negative_base": [-c for c in cov]}
        else:
            r, value, mass, short = injection(q,n,w)
            previous = old+[F(0)]*(len(cov)-len(old))
            parts = {
                "signed_margin": [o-c+f+e*(value/8+short/5)
                                  for o,c,f,e in zip(previous,cov,far,en)],
                "payment_margin": [e*(mass/8-short/5)-f for e,f in zip(en,far)],
                "contraction": [o-c for o,c in zip(previous,cov)],
            }
        proof.append(dict(to=q, z_max=text(1+span),
                          bounds={k:bernstein(poly,span) for k,poly in parts.items()}))
        old = cov
    return proof
