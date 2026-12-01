"""Independent controls for the November 30 Run 10 smoke-test review."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "C4_Gamorial_LowFreq_v4"))
from v4_common import b_pulse_z


def owners_through(limit):
    small = []
    owners = [0] * (limit + 1)
    primes = []
    for n in range(2, limit + 1):
        for q in small:
            if q*q > n:
                break
            if b_pulse_z(q, n):
                owners[n] = q
                break
        if owners[n] == 0:
            owners[n] = n
            primes.append(n)
            if n*n <= limit:
                small.append(n)
    return owners, primes


def moments():
    rows = {}
    for signs in ([1], [1,-1], [1,-1,-1,1]):
        series = {key: [] for key in ("real_scaled", "imag_scaled", "decoded_product", "signed_decoded")}
        for j, sign in enumerate(signs):
            for n, a, b in ((1,1,1), (5,-1,1), (7,-1,-1), (11,1,-1)):
                for key, w in zip(series, (sign*a, sign*b, (sign*a)*(sign*b), sign*a*b)):
                    series[key].append((12*j+n, w))
        rows[str(12*len(signs))] = {
            k: [sum(w*n**r for n,w in terms) for r in range(5)] for k,terms in series.items()
        }
    assert rows["24"]["imag_scaled"][:3] == [0,0,288]
    assert rows["48"]["real_scaled"][:4] == [0]*4
    return rows


def angular(primes, alpha):
    kmax = 30
    scale = 2*np.log(kmax)
    cutoff = min(15000, int(np.exp(alpha*scale)))
    split = set(p for p in primes if p <= cutoff and p % 4 == 1)
    lattice = [(a*a+b*b,a,b) for a in range(2,isqrt(cutoff)+1) for b in range(1,a)
               if a*a+b*b in split]
    p,a,b = np.array(sorted(lattice)).T
    assert len(p) == len(split)
    i,j = np.triu_indices(len(p), 1)
    det = a[i]*b[j]-a[j]*b[i]
    near = kmax**2 * det**2 <= 4*p[i]*p[j]
    phi = 4*np.arctan2(b,a)
    k = np.arange(1,kmax+1)
    w = np.sin(np.pi*k/(kmax+1))**2
    w /= w.sum()
    c = np.log(p)/np.sqrt(p)/scale*(1+np.cos(np.pi*np.log(p)/(alpha*scale)))
    cs = np.cos(k[:,None]*phi)
    sn = np.sin(k[:,None]*phi)
    cc = ((cs.T*w) @ cs)[i,j]
    ss = ((sn.T*w) @ sn)[i,j]
    diff = c[i]*c[j]*(cc+ss)
    summ = c[i]*c[j]*(cc-ss)
    pair = diff+summ
    reference = w @ ((cs@c)**2-(cs*cs)@(c*c))
    assert abs(reference - pair.sum()) < 1e-12
    complete = a**4 + b**4 > 6*a*a*b*b
    sector_rows = {}
    for key,mask in {"CC":complete[i]&complete[j], "II":~complete[i]&~complete[j],
                     "cross":complete[i]!=complete[j]}.items():
        sector_rows[key] = dict(count=int(mask.sum()), difference=float(diff[mask].sum()),
                                angle_sum=float(summ[mask].sum()), signed=float(pair[mask].sum()))
    return dict(cutoff=cutoff, primes=len(p), pairs=len(i), near_pairs=int(near.sum()),
                signed_total=float(reference), signed_fraction=float(pair[near].sum()/reference),
                absolute_fraction=float(abs(pair[near]).sum()/abs(pair).sum()), sectors=sector_rows)


def staged_groups(primes, cutoff):
    groups = [[]]
    mass = Fraction(0)
    for q in primes:
        if q > cutoff:
            break
        if q <= 29:
            continue
        weight = Fraction(2,q)
        if mass+weight > Fraction(1,2):
            groups.append([])
            mass = Fraction(0)
        groups[-1].append(q)
        mass += weight
    return groups


def target(e, primes, owners):
    f = e-420
    m = e//2
    low = [p for p in primes if 5 <= p <= m]
    groups = staged_groups(primes, isqrt(e))
    at_stage = {q:j for j,group in enumerate(groups) for q in group}
    ab = [p for p in low if (m*m + (m-p)**2) % 12 == 1]
    head = [p for p in ab if owners[e-p] > 29]
    losses = [0]*len(groups)
    tail = 0
    for p in head:
        q = owners[e-p]
        if q != e-p:
            losses[at_stage[q]] += 1
            tail += q > isqrt(m)
    stage_rows = []
    remaining = len(head)
    for group, loss in zip(groups,losses):
        stage_rows.append([group[0],group[-1],remaining,loss])
        remaining -= loss
    def rate(pool):
        return Fraction(sum(owners[e-p]==e-p for p in pool), len(pool))
    assert remaining == rate(ab)*len(ab) == rate(low)*len(low)
    clip = [p for p in low if 7 < p <= f//2]
    control = [p for p in clip if all(not b_pulse_z(q,e-p) for q in (2,3,5,7))]
    donor = [p for p in clip if owners[f-p]==f-p]
    assert set(donor) <= set(control)
    return dict(E=e, stages=stage_rows, winners=remaining, upper_losses_beyond_sqrtM=tail,
                raw_enrichment=float(rate(donor)/rate(low)), matched_enrichment=float(rate(donor)/rate(control)),
                donors=len(donor), donor_hits=int(rate(donor)*len(donor)),
                control=len(control), control_hits=int(rate(control)*len(control)))


if __name__ == "__main__":
    owners, primes = owners_through(518410)
    result = dict(moments=moments(), angular={str(x):angular(primes,x) for x in (1.30,1.45)},
                  targets=[target(base+r,primes,owners) for base in (60060,518400) for r in range(0,12,2)])
    print(json.dumps(result,indent=2))
