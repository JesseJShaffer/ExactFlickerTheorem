#!/usr/bin/env python3
"""Uniform edge price using the first moment on the lifted cofactor only."""
from collections import Counter
from itertools import combinations
from math import prod,isqrt
import json
from bisect import bisect_left,bisect_right
from verify_prime_source_phase import SCALE,directed_ratio
from verify_smoothed_shadow_pairing import log_ratio
from verify_complementary_pair_wave import (pulse,prefix_waves,source_bank,proper_flicker_rows,
    grid,profile_from_flicker,profile,root_floor,exact_species,factorial_ruler,HERE,slide)


def first_source(N,z,R,bank):
    # All moduli chosen before enumerating physical copies.
    L=N*N
    U=N*(N+2)
    head=[p for p in bank if p<=z]
    future=[p for p in bank if z<p<=N]
    def count(d):
        return sum(all(not pulse(q,v) for q in head) for v in range(1+L//d,1+U//d))
    supply=count(1)
    singles=sum(count(p) for p in future)
    pairs=debits=0
    for a,b in combinations(future,2):
        d=a*b
        if d<=N and U<d*d*(R+1):
            pairs+=count(d)
            for p in future:
                if p*d*d>U:
                    break
                debits+=count(d*p)
    return [supply,singles,pairs,debits]


def paired_mean(N,z,R,bank,frame_score):
    # Normalized by head density. All tags selected before any hit.
    U=N*(N+2)
    m=isqrt(U//(R+1))+1
    assert (m-1)*(m-1)*(R+1)<=U<m*m*(R+1)
    rho=(SCALE,SCALE)
    for p in bank[:bisect_right(bank,z)]:
        rho=(rho[0]*(p-1)//p,(rho[1]*(p-1)+p-1)//p)
    future=bank[bisect_right(bank,z):bisect_right(bank,N)]
    lo=[0]
    hi=[0]
    for p in future:
        l,u=directed_ratio(1,p)
        lo.append(lo[-1]+l)
        hi.append(hi[-1]+u)
    lower=SCALE-hi[-1]
    upper=SCALE-lo[-1]
    pair_count=debit_count=0
    for i,a in enumerate(future):
        if a*a>=N:
            break
        j0=max(i+1,bisect_left(future,(m+a-1)//a))
        j1=bisect_right(future,N//a)
        for j in range(j0,j1):
            d=a*future[j]
            k=bisect_right(future,U//(d*d))
            lower+=(SCALE-hi[k])//d
            upper+=(SCALE-lo[k]+d-1)//d
            pair_count+=1
            debit_count+=k
    means=[r*c*2*N for r in rho for c in (lower,upper)]
    center=(min(means)//SCALE,(max(means)+SCALE-1)//SCALE)
    return dict(head_ticks=rho,pair_moduli=pair_count,debit_terms=debit_count,
        normalized_ticks=[lower,upper],shell_ticks=center,first_modulus=m,
        discrepancy_ticks=[frame_score*SCALE-center[1],frame_score*SCALE-center[0]])


def band_lower(m):
    # Directed lower Riemann sum on the limiting exponent triangle.
    den=16*m
    tot=0
    for i in range(13*m,16*m):
        low=log_ratio(3*i-den,den)[0]
        cost=0 if 6*(den-i)<=den else log_ratio(6*(den-i),den)[1]
        assert low>0 and 0<=cost<SCALE
        tot+=low*(SCALE-cost)//((i+1)*SCALE)
    return dict(slices=3*m,pair_ticks=tot,bracket_ticks=SCALE-log_ratio(3,1)[1]+tot)


def sample(N,bank,stages,detailed):
    W=max(w for w in stages if w<=N)
    H=W*(N//W)
    z=root_floor(N,3)
    R=root_floor(prod([N]*3),8)
    assert prod([z+1]*3)>N and z<=R and prod([R]*8)<=prod([N]*3)<prod([R+1]*8)
    rows=proper_flicker_rows(N,bank)
    L=N*N
    U=N*(N+2)
    counts=Counter()
    examples={}
    score=[1]*(2*N)
    baseline=[1]*(2*N)
    after=[1]*(2*N)
    for x,S in rows.items():
        j=x-L-1
        if S[0]<=z:
            score[j]=baseline[j]=after[j]=0
            counts['head_hits']+=1
            continue
        score[j]-=len(S)
        baseline[j]-=len(S)
        after[j]-=len(S)
        counts['proper_sources']+=len(S)
        for a,b in combinations(S,2):
            d=a*b
            if d>N or d*d*(R+1)<=U:
                continue
            v=x//d
            assert v>N and grid(x,W,d)==[x//W,x%W,v,0]
            if d*d*(z+1)>U:
                baseline[j]+=1
            hits=[]
            for p in S:
                if d*d*p>U:
                    break
                assert p<=R and (d*p)*(d*p)<=U*R
                assert pulse(d*p,x)==pulse(p,v)
                if pulse(p,v):
                    hits.append(p)
                    if p in (a,b):
                        counts['repeat']+=1
                    assert grid(x,W,d*p)==[x//W,x%W,v//p,0]
            score[j]+=1-len(hits)
            after[j]+=int(not hits)
            counts['pair_hits']+=1
            counts['lifted_hits']+=len(hits)
            counts['repeated_debits']+=max(0,len(hits)-1)
            if detailed and hits:
                key='frequency_'+str(len(hits))
                if key not in examples:
                    full=profile_from_flicker(x,S)
                    assert full==profile(x,bank)
                    examples[key]=dict(x=x,S=S,d=d,grid=grid(x,W,d),hits=hits,
                        species=exact_species(full),full=full,
                        lifted=[grid(x,W,d*p) for p in hits])
        assert baseline[j]<=after[j]<=0 and score[j]<=after[j]
    counts['supply']=2*N-counts['head_hits']
    assert sum(score)==counts['supply']-counts['proper_sources']+counts['pair_hits']-counts['lifted_hits']
    assert sum(score)+counts['repeated_debits']==sum(after)
    if N<=512:
        assert first_source(N,z,R,bank)==[counts[k] for k in ('supply','proper_sources','pair_hits','lifted_hits')]
    if not detailed:
        return counts
    tests={}
    for label,points in (('fixed',baseline),('linear',score),('indicator',after)):
        aligned=range(W-L%W-1,len(points)-W+1,W)
        vals=[sum(points[j+r] for r in stages[W]) for j in aligned]
        t=(L//W)+1+vals.index(max(vals))
        assert L<t*W and (t+1)*W<=(N+1)*(N+1)
        tests[label]=dict(total=sum(points),H=slide(points,H),W=slide(points,W),
            best_aligned=max(vals),min_aligned=min(vals),best_start=t*W,t=t)
    return dict(N=N,ruler=list(factorial_ruler(N)),W=W,H=H,z=z,R=R,
        modulus_cap=isqrt(U*R),counts=counts,primes=2*N-len(rows),examples=examples,
        tests=tests,period=paired_mean(N,z,R,bank,sum(score)))


def main():
    ns=(512,999,2310,5000,20887,30030,100000,117091,510510)
    stages=prefix_waves()
    bank=source_bank(ns[-1])
    totals=Counter()
    frames=[]
    for n in range(2,512):
        totals.update(sample(n,bank,stages,False))
        totals['prefix_shells']+=1
    for N in ns:
        f=sample(N,bank,stages,True)
        frames.append(f)
        totals.update(f['counts'])
        print(N,f['z'],f['R'],f['counts']['repeated_debits'],f['tests']['linear'],flush=True)
    brackets=[band_lower(m) for m in (3,12,48,192,768,3072)]
    assert brackets[-1]['bracket_ticks']*1000>11*SCALE
    (HERE/'linear_edge_price_receipt.json').write_text(json.dumps(dict(all_checks_ok=True,
        native_operator_receipts=totals,frames=frames,scale=SCALE,band_lower=brackets),
        sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
