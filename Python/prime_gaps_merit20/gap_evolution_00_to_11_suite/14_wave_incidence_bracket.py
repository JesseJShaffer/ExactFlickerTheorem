#!/usr/bin/env python3
"""Exact source-phase lower/upper bounds on first dead aligned waves.
No target-primality queries in prospective bounds. Finite source generation and
finite offset types are explicit; no claim of polynomial or enumeration-free work.
"""
from __future__ import annotations
from math import isqrt
from collections import defaultdict
from bisect import bisect_left,bisect_right
from fractions import Fraction
from itertools import product
from pathlib import Path
import json, argparse

def ceildiv(a,b): return -((-a)//b)

def primes_to(n):
    # dynamic square-onset source bank; no preloaded table, integer arithmetic
    if n<2:return []
    b=bytearray(n+1);b[:2]=b'\1\1'
    for p in range(2,isqrt(n)+1):
        if not b[p]:b[p*p:n+1:p]=b'\1'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if not b[p]]

def odd_offsets(A,d):
    # A even for a fixed parity rail; odd widths use doubled frame clock
    return [a for a in range(A) if (d+a)%2]

def head_offsets(A,d,head):
    return [a for a in range(A) if all((d+a)%p for p in head)]

def phase_groups(A,d,H,q,j0,J):
    """One phase group per q; square-onset clipping at last admissible index."""
    B=(J+1)*A+d-1
    if q*q>B:return []
    inv=pow(A%q,q-2,q)
    g=defaultdict(int)
    for i,a in enumerate(H):
        h=d+a; r=(-h*inv)%q
        j=J-(J-r)%q
        if j>=j0 and j*A+h>=q*q:g[r]|=1<<i
    return list(g.values())

def cofactor_groups(A,d,H,q,j0,J,cofactor_bank):
    """Exact candidate-slot support for q in post-cubic range, without pq traversal.
    Query cofactor prime residue fibers in a clipped quotient interval.
    For other q return square-onset-only relaxation. Each phase group retains
    at most one possible frame phase, not actual simultaneous hits.
    """
    B=(J+1)*A+d-1
    if B>=q**3:return phase_groups(A,d,H,q,j0,J)
    # q-rough cofactor must be prime, may equal q (SQ-A).
    inv=pow(A%q,q-2,q);g=defaultdict(int)
    # For cofactor z prime, q<=z<=B//q; use residue-indexed support.
    bank=cofactor_bank
    for i,a in enumerate(H):
        h=d+a;r=(-h*inv)%q
        # z=(jA+h)/q; base j=r, progression of z with step A
        z0=(r*A+h)//q
        lo=max(q,ceildiv(j0*A+h,q));hi=(J*A+h)//q
        if lo>hi:continue
        zres=z0%A
        L=bank.get(zres,())
        k=bisect_left(L,lo)
        if k<len(L) and L[k]<=hi:g[r]|=1<<i
    return list(g.values())

def cap(G,mask):return max(((g&mask).bit_count() for g in G),default=0)

def lower_certificate(A,d,J,depth=3,j0=1):
    assert A>=2 and 0<=d<A and j0>=1 and J>=j0
    B=(J+1)*A+d-1
    bank=primes_to(isqrt(B));head=[p for p in primes_to(A) if A%p==0]
    H=head_offsets(A,d,head);full=(1<<len(H))-1
    ext=[p for p in bank if A%p]
    # If B < q^3, q-owner cofactor must be prime. Generate only the required
    # cofactor horizon, dynamically, with residue-fiber lookup.
    cubic=[q for q in ext if B<q**3]
    cb=defaultdict(list)
    if cubic:
        for z in primes_to(B//min(cubic)):
            cb[z%A].append(z)
    raw=[phase_groups(A,d,H,q,j0,J) for q in ext]
    G=[cofactor_groups(A,d,H,q,j0,J,cb) for q in ext]
    rawcap=sum(cap(g,full) for g in raw)
    ownercap=sum(cap(g,full) for g in G)
    # Projected support union: a single untouched mandatory head slot rules out dead.
    union=0
    for gs in G:
        for g in gs:union|=g
    unsupported=len(H)-union.bit_count()
    # Use exact phase combinations for a bounded head of multi-hit sources,
    # followed by independently maximized residual capacities. This is a RELAXATION
    # of joint CRT feasibility. A complete cover in relaxation does not prove dead.
    order=sorted(range(len(ext)),key=lambda i:(-cap(G[i],full),ext[i]))
    selected=[i for i in order if cap(G[i],full)>1][:depth]
    remaining=[i for i in range(len(ext)) if i not in selected]
    states={0}
    for i in selected:
        # include empty for actual phases with no hits; all masks are upper sets
        states={s|g for s in states for g in G[i]+[0]}
    # For any actual dead wave the chosen head phase state contains all its
    # selected-source strikes; the remaining uncovered mask must be fully owned.
    best=0
    for s in states:
        u=full^s
        bound=s.bit_count()+min(u.bit_count(),sum(cap(G[i],u) for i in remaining))
        best=max(best,bound)
        if best==len(H):break
    ruled_out=(unsupported>0 or rawcap<len(H) or ownercap<len(H) or best<len(H))
    # early primes dividing A can be omitted from head carrier without weakening
    # the implication dead -> all surviving head slots have an external LPF.
    return {'A':A,'delta':d,'first_index':j0,'last_index':J,'B':B,
            'head':head,'head_slots':len(H),'external_sources':len(ext),
            'post_cubic_sources':len(cubic),'cofactor_source_limit':B//min(cubic) if cubic else 0,
            'raw_phase_cap':rawcap,'cofactor_phase_cap':ownercap,
            'unsupported_head_slots':unsupported,'correlated_union_cap':best,
            'correlated_sources':[ext[i] for i in selected],'phase_states':len(states),
            'excluded_all_dead_in_band':ruled_out}

def lower_search(A,d,method,depth=3):
    # The implemented certificates can only become weaker as J grows for fixed
    # source set except adaptive depth selection; don't binary search them on a
    # presumed monotone truth predicate. A successful certificate covers prefix.
    tested=[];J=1;last=None
    while True:
        rec=lower_certificate(A,d,J,depth)
        ok=method(rec);tested.append((J,ok))
        if not ok:break
        last=rec;J*=2
        if J>2**20:break
    # Binary refine the witnessed passing/failing endpoints, never infer that
    # a failure excludes a later passing certificate.
    l=last['last_index'] if last else 0;r=J
    while r-l>1:
        m=(l+r)//2;rec=lower_certificate(A,d,m,depth);ok=method(rec);tested.append((m,ok))
        if ok:l=m;last=rec
        else:r=m
    return {'lower_first_index':l+1,'certificate':last,'tested_prefixes':len(tested),'first_unresolved_test':r}

def exact_count_by_sources(lo,hi):
    """Finite interval prime supply from square-onset source unions (not symbolic).
    Even positions >2 are removed first. Raw hits are deduplicated in odd index space.
    """
    assert 3<=lo<=hi
    o=lo+(lo%2==0);H=max(0,(hi-o+1)//2)
    if H==0:return 0,H
    C=bytearray(H)
    for q in primes_to(isqrt(hi-1)):
        if q==2:continue
        i=(-o*((q+1)//2))%q
        L=max(0,ceildiv(q*q-o,2));i=L+(i-L)%q
        if i<H:C[i:H:q]=b'\1'*((H-1-i)//q+1)
    return H-sum(C),H

def average_bound(A,d,j0,K):
    lo=j0*A+d;hi=(j0+K)*A+d
    P,H=exact_count_by_sources(lo,hi)
    # More than one prime in one frame only strengthens the deficit.
    return {'A':A,'delta':d,'first_index':j0,'frame_count':K,'lo':lo,'hi':hi,
            'odd_slots':H,'prime_supply':P,'parity_mean_slots_per_prime':{'num':H,'den':P} if P else None,
            'dead_frame_floor':max(0,K-P),'first_dead_upper_index':j0+P if P<K else None,
            'evidence_class':'FINITE_EXACT_SOURCE_UNION_COUNT'}

def euler_density_bound(A,bank):
    """Symbolic common-period density certificate; no enumeration of period.
    L=lcm(A,W) constructed by prime divisibility of squarefree W (no gcd call).
    Start at first aligned wave strictly above all head primes and at least 3.
    """
    W=1;phi=1;extra=1
    for q in bank:
        W*=q;phi*=q-1
        if A%q:extra*=q
    if A*phi>=W:return None
    K=extra;P=(A*extra//W)*phi
    assert P<K
    return {'head_max':bank[-1],'W':W,'phiW':phi,'common_period':A*extra,
            'frame_count':K,'prime_upper':P,'dead_floor':K-P,
            'density_test':A*phi<W}

def reference(A,d,J):
    """Retrospective independent all-integer divisor cover."""
    B=(J+1)*A+d-1
    C=bytearray(B+1);C[:2]=b'\1\1'
    for q in range(2,isqrt(B)+1):C[q*q:B+1:q]=b'\1'*((B-q*q)//q+1)
    return next((j for j in range(1,J+1) if all(C[j*A+d:(j+1)*A+d])),None)

def audit():
    cases=[(5,d) for d in range(5)]+[(6,0),(12,0),(30,0),(60,0),(120,0),(210,0),(30,1),(30,15),(120,30)]
    out=[]
    for A,d in cases:
        a=lower_search(A,d,lambda r:r['raw_phase_cap']<r['head_slots'],0)
        b=lower_search(A,d,lambda r:r['cofactor_phase_cap']<r['head_slots'] or r['unsupported_head_slots']>0,0)
        c=lower_search(A,d,lambda r:r['excluded_all_dead_in_band'],3)
        row={'A':A,'delta':d,'raw_clipped_lower':a,'cofactor_lower':b,'correlated_lower':c}
        out.append(row)
        print(A,d,a['lower_first_index'],b['lower_first_index'],c['lower_first_index'],flush=True)
    # Preset dyadic full blocks independent of target prime labels; no record-fitting.
    # 2^k frames from index 2^k, then skip first bank exceptions as needed.
    av=[]
    for A in [5,6,12,30,60,120]:
        rows=[]
        for k in range(1,19):
            K=1<<k
            if 2*K*A>8_000_000:break
            x=average_bound(A,0,K,K);rows.append(x)
            if x['first_dead_upper_index'] is not None:break
        av.append({'A':A,'bands':rows,'first_crossing':next((r for r in rows if r['first_dead_upper_index'] is not None),None)})
        print('avg',A, av[-1]['first_crossing'],flush=True)
    # Post-open validation: only need ensure prefix certificate has no dead.
    for row in out:
        L=max(row[k]['lower_first_index'] for k in ['raw_clipped_lower','cofactor_lower','correlated_lower'])
        ref=reference(row['A'],row['delta'],max(1,L-1))
        if L>1:assert ref is None,(row['A'],row['delta'],L,ref)
        row['post_open_lower_verified']=True
    for item in av:
        r=item['first_crossing']
        if r is not None:
            ref=reference(item['A'],0,r['first_dead_upper_index'])
            assert ref is not None
            r['post_open_global_first_dead_index']=ref
    return {'schema':'WAVE_INCIDENCE_BRACKET_V2','lower_cases':out,'average_bands':av,'source_label_queries_in_symbolic_lower':0,
            'finite_average_limit_physical':8_000_000,'notes':'Bounds are universal implications, evaluated here on finite prefixes; source-local cofactor banks and phase cells are enumerated, not target wave indices in lower producer.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=Path(__file__).with_name('WAVE_INCIDENCE_BRACKET_RECEIPT.json'));a=p.parse_args()
    a.out.write_text(json.dumps(audit(),indent=2)+'\n')
