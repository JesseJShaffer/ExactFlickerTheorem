#!/usr/bin/env python3
"""Exact first incidence of complete aligned waves; independent post-open audit.

Phase solver and CRT solver use only source primes, square-onset inequalities and
integer congruences.  No target prime labels are consulted until the reference
stage.  All widths can use either solver; large CRT unions can be expensive.
"""
from __future__ import annotations
import argparse
import json
from math import isqrt
from pathlib import Path


def ceildiv(a: int, b: int) -> int:
    return -((-a) // b)


def prime_bank(bound: int) -> list[int]:
    """Generate complete source bank by induction, with no fixed prime list."""
    bank = []
    for q in range(2, bound + 1):
        if all(q % p for p in bank if p * p <= q):
            bank.append(q)
    return bank


def rows(A: int, delta: int, first: int, last: int):
    """Each column is a union of clipped (modulus,residue,lower-index) cells."""
    assert A >= 2 and 0 <= delta < A and 1 <= first <= last
    B = (last + 1) * A + delta - 1
    bank = prime_bank(isqrt(B))
    ext = [(q, pow(A % q, q - 2, q)) for q in bank if A % q]
    locked = [q for q in bank if A % q == 0]
    columns = []
    for a in range(A):
        h = delta + a
        R = []
        for q in locked:
            if h % q == 0:
                lo = max(first, ceildiv(q*q - h, A))
                if lo <= last:
                    R.append((1, 0, lo))
        if (1, 0, first) not in R:
            for q, inv in ext:
                lo = max(first, ceildiv(q*q - h, A))
                r = (-h * inv) % q
                if lo + (r-lo) % q <= last:
                    R.append((q, r, lo))
        else:
            R = [(1, 0, first)]
        columns.append((a, R))
    return columns, len(bank)


def phase_min(A, delta, first, last):
    cols, bank_size = rows(A, delta, first, last)
    J = set(range(first, last + 1))
    for _, R in sorted(cols, key=lambda item: len(item[1])):
        H = set()
        for m,r,lo in R:
            H.update(range(lo+(r-lo)%m,last+1,m))
        J.intersection_update(H)
        if not J:
            break
    return min(J, default=None), {'source_bank_size':bank_size}


def crt_min(A, delta, first, last):
    """Exact conjunction via symbolic congruence cells; no frame-index traversal."""
    cols, bank_size = rows(A, delta, first, last)
    C = {(1,0,first)}
    joins, peak = 0, 1
    for _, R in sorted(cols, key=lambda item: len(item[1])):
        D = set()
        for m,r,lo in C:
            for q,s,l in R:
                joins += 1
                low = max(lo,l)
                if q == 1 or m % q == 0:
                    if r % q != s:
                        continue
                    M,b = m,r
                else:
                    M,b = m*q,r+m*((s-r)*pow(m%q,q-2,q)%q)
                if low+(b-low)%M <= last:
                    D.add((M,b,low))
        C = D
        peak = max(peak,len(C))
        if not C:
            break
    return min((lo+(r-lo)%m for m,r,lo in C),default=None), {
        'source_bank_size':bank_size,'crt_joins':joins,
        'peak_cells':peak,'final_cells':len(C)}


def solve(A, delta, first=1, method=phase_min, max_index=None):
    """Grow the complete square horizon, not an externally truncated bank."""
    last = max(first, 8)
    while True:
        if max_index is not None:
            last = min(last,max_index)
        if last < first:
            return None, {'searched_through':last}
        j, receipt = method(A,delta,first,last)
        if j is not None or (max_index is not None and last == max_index):
            return j, {'searched_through':last,**receipt}
        last *= 2


def direct_flags(B):
    """Independent POST-OPEN factor cover using ALL integer divisors, not the source bank."""
    blocked = bytearray(B+1)
    blocked[:2] = b'\x01\x01'
    for d in range(2,isqrt(B)+1):
        blocked[d*d:B+1:d] = b'\x01'*((B-d*d)//d+1)
    return blocked


def direct_reference(A, delta, j, first=1):
    end = (j+1)*A+delta-1
    B = end + A + 2
    while True:
        C = direct_flags(B)
        if 0 in C[end+1:]:
            break
        B *= 2
    ref = next(t for t in range(first,j+1) if all(C[t*A+delta:(t+1)*A+delta]))
    assert ref == j
    s = j*A+delta
    p = next(x for x in range(s-1,1,-1) if not C[x])
    q = next(x for x in range(end+1,B+1) if not C[x])
    ps = (n for n in range(2,B+1) if not C[n])
    x = next(ps)
    free = None
    for y in ps:
        if y-x>A and max(x+1, A) <= y-A:
            free = [x,y]
            break
        x=y
    return {'reference_first_index':ref,'enclosing_gap':[p,q],
            'enclosing_gap_length':q-p,'first_gap_admitting_some_phase':free}


def cap_lower(A, delta):
    """Necessary head-survivor capacity bound, safe after all head self-hits.
    For composite A (or delta>0) every physical position is > its head sources.
    For prime A at delta=0 the j=1 frame contains A itself, hence is not dead.
    """
    head=prime_bank(A)
    head=[p for p in head if A%p==0]
    U=[a for a in range(A) if all((a+delta)%p for p in head)]
    cap=0; Q=2
    while True:
        for q in prime_bank(Q):
            if q in head: continue
            freq={}
            for a in U:
                r=(a+delta)%q
                freq[r]=freq.get(r,0)+1
            cap+=max(freq.values(),default=0)
            if cap>=len(U):
                return {'head_sources':head,'head_slots':len(U),'first_capable_source':q,
                        'necessary_square_horizon':q*q,
                        'lower_wave_index':max(1,ceildiv(q*q+1-delta,A)-1)}
        # Recompute at doubled horizon, never charge previous sources twice.
        Q*=2; cap=0


def audit(out:Path):
    cases=[(5,d,True) for d in range(5)]+[(6,0,True),(12,0,True),(30,0,True),
           (60,0,False),(120,0,False)]
    results=[]
    # Prospective source-only solves FIRST, before any reference checks.
    for A,d,use_crt in cases:
        j,phase=solve(A,d)
        assert j is not None
        crt=None
        if use_crt:
            c,crt=crt_min(A,d,1,phase['searched_through'])
            assert c==j
        results.append({'A':A,'delta':d,'first_index':j,'start':j*A+d,
                        'end_exclusive':(j+1)*A+d,'phase':phase,'crt':crt,
                        'capacity_lower_bound':cap_lower(A,d)})
    # Separate retrospective stage.
    for r in results:
        r['reference']=direct_reference(r['A'],r['delta'],r['first_index'])
        assert r['capacity_lower_bound']['lower_wave_index']<=r['first_index']
    j,stage=solve(5,0,5,max_index=8)
    assert j is None
    # Wave [25,49) must contain each full block; j=5..8 only.
    out.write_text(json.dumps({'schema':'WAVE_FIRST_INCIDENCE_V1','phase_cases':len(results),
      'symbolic_crt_cases':sum(r['crt'] is not None for r in results),
      'target_label_queries_in_phase_and_crt_solvers':0,'results':results,
      'stage_p5_q7':{'physical_interval':[25,49],'A':5,'delta':0,'first':5,'last':8,
                     'first_dead_index':j,'receipt':stage},
      'evidence_class':'EXACT_FINITE_CERTIFICATES_AND_UNIVERSAL_REDUCTION'},indent=2)+'\n')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--width',type=int)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--first-index',type=int,default=1)
    p.add_argument('--max-index',type=int)
    p.add_argument('--method',choices=['phase','crt'],default='phase')
    p.add_argument('--output',type=Path,default=Path(__file__).with_name('WAVE_FIRST_INCIDENCE_RECEIPT.json'))
    a=p.parse_args()
    if a.width is None:
        audit(a.output)
    else:
        if not (a.width>=2 and 0<=a.offset<a.width and a.first_index>=1):
            p.error('require width >= 2, 0 <= offset < width, first-index >= 1')
        j,r=solve(a.width,a.offset,a.first_index,crt_min if a.method=='crt' else phase_min,a.max_index)
        print(json.dumps({'first_index':j,**r},indent=2))

if __name__=='__main__':main()
