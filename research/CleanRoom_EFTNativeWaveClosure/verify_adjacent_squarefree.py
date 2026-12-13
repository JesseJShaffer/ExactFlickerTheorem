#!/usr/bin/env python3
"""Cubic lane pairs, two whole waves at promotion, and the symbolic carry threshold."""
from collections import Counter
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse, profile, exact_species
from verify_near_source_phase import root_floor
from verify_all_lane_cofactor_capacity import source_bank, prefix_waves
from verify_newton_prefix_transfer import grid
from verify_squarefree_lane_supply import reciprocal

HERE=Path(__file__).resolve().parent


def whole_pair(W,P,q,units,t,stats):
    L=t*W
    U=L+2*W
    assert W*W<=L and U<=(q*W)*(q*W) and len(units)==P
    D=P
    # The small square source clock keeps all hits, including coincidences.
    bad=set()
    small=0
    cover=0
    for p in source_bank(q+2*(D//2)-2):
        if p<q:
            continue
        d=p*p
        cover+=(U-1)//d-(L-1)//d
        if p>D:
            continue
        for k in range(L//d+1,U//d+1):
            x=k*d
            if x==U:
                continue
            assert grid(x,W,d)[2:]==[k,0]
            if x%W in units:
                bad.add(x%W)
                small+=1
    assert small<=cover and 2*(q-1)*cover<=2*W+P*(q-1)
    # The late reverse read uses all roots, including composite bases.
    large=0
    for d in range(1,U//((D+1)*(D+1))+1):
        p=root_floor(U//d,2)
        if p<=D or d*p*p<=L:
            continue
        assert d*(p-1)*(p-1)<=L
        x=p*p*d
        if x%W in units:
            assert grid(x,W,p*p)[2:]==[d,0]
            large+=1
            bad.add(x%W)
    assert large*P*P<=(q*W)*(q*W)
    live=P-len(bad)
    assert live>=P-small-large and live>0
    if W>=510510:
        assert P<=18*live
    if W<=210:
        bank=source_bank(q*W)
        direct=set()
        for r in units:
            a=profile(L+r,bank)
            b=profile(L+W+r,bank)
            assert not set(dict(a)) & set(dict(b))
            if any(e>=2 for _,e in a+b):
                direct.add(r)
            stats['independent_paired_profiles']+=1
        assert direct==bad
    stats.update(pairs=1,unit_pairs=P,clean_pairs=live)
    return dict(t=t,cover=cover,small=small,high=large,distinct_failed=len(bad),live=live)


def cubic(A,units):
    N=A*A*A
    B=source_bank(N)
    first=None
    counts=Counter()
    for r in sorted(units):
        start=(N*N-r)//A+1
        J=2*(N//A)
        bad=set()
        for p in B:
            if pulse(p,A):
                continue
            d=p*p
            phase=(-r*reciprocal(A,p)-start)%d
            bad.update(i//2 for i in range(phase,J,d))
        good=J//2-len(bad)
        assert 12*good>=N//A
        counts.update(lanes=1,paired=good)
        i=next(i for i in range(J//2) if i not in bad)
        x=A*(start+2*i)+r
        assert N*N<x and x+A<=N*(N+2)
        left,right=profile(x,B),profile(x+A,B)
        assert all(e==1 for _,e in left+right) and not set(dict(left))&set(dict(right))
        if first is None:
            first=[dict(grid=grid(a,A,f[0][0]),x=a,profile=f,species=exact_species(f))
                   for a,f in ((x,left),(x+A,right))]
    return dict(N=N,counts=counts,sample=first)


def main():
    units_by_w=prefix_waves()
    units_by_w[510510]=[r+t*30030 for r in units_by_w[30030]
                        for t in range(17) if not pulse(17,r+t*30030)]
    stats=Counter()
    W=P=1
    records=[]
    primes=source_bank(1250)
    for k,q in enumerate(primes):
        if k:
            n=k-1
            prev=primes[n]
            assert 2*n+1<=prev<q and prev>=n+2
            assert W*W<=3*prev*P*P
            f=(1<<n)*prod(range(1,n+1))
            assert P>=f
            Y=q-1
            prefix=[u for u in range(1,q) if all(e==1 for p,e in profile(u,primes[:k]))]
            assert Y<=4*len(prefix)<=4*(1<<k) and q<=(1<<(n+4))
            assert 4*(Y//4+sum(Y//(d*d) for d in range(3,Y+3)))<=3*Y
            if n>=31:
                assert f>=1<<(4*(n+4)) and 3*W<=prev*P
                stats['factorial_induction_controls']+=1
            stats['prefix_controls']+=1
        if k>=7:
            assert 3*W<=(q-1)*P
            assert 9*(W*P*P+(q-1)*(q*W)*(q*W))<=4*(q-1)*P*P*P
            if k>=8:
                assert q*q*q*q<=P
            stats['thresholds']+=1
        if W in units_by_w:
            units=set(units_by_w[W])
            frames=[whole_pair(W,P,q,units,t,stats) for t in (W,q*W,q*q*W-2)]
            item=dict(W=W,phi=P,q=q,frames=frames)
            if W<=30:
                item['cubic']=cubic(W,units)
            records.append(item)
        if k>=8:
            # The loss for one adjacent pair is eventually negligible.
            assert 4*W*W <= 9*(q-1)*P*P
        if k>=30:
            # q - 1 <= 4 * 2^k follows by counting squarefree integers below q.
            assert q<=1+(4<<k) and P>=prod([1+(4<<k)]*4)
            assert q-1>=16
            stats['induction_crosschecks']+=1
        P*=q-1
        W*=q
    print(stats)
    packet=dict(all_checks_ok=True,native_operator_receipts=stats,stages=records)
    (HERE/'adjacent_squarefree_receipt.json').write_text(json.dumps(packet,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
