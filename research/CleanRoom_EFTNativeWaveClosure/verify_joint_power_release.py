#!/usr/bin/env python3
"""Simultaneous extra-depth release. Native clock counts versus physical row reads."""
from collections import Counter
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import profile, pulse, exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_newton_prefix_transfer import grid
from verify_power_boundary_turnover import clocks
from verify_static_power_wave import depth

HERE = Path(__file__).resolve().parent


def run(A, r, t0, J, C, stats, example=False):
    """C is a list of (prime label, extra depth beyond anchor) pairs."""
    assert A > 0 and 0 < r <= A and len(set(p for p,k in C)) == len(C)
    slots = [A*t+r for t in range(t0, t0+J)]
    assert not slots or max(slots)-min(slots) == A*(J-1)
    sources = [set() for _ in slots]
    cost, full, cards = 0, 0, []
    for p,k in C:
        assert k >= 1
        h = depth(A,p)
        d = prod([p]*h)
        T = prod([p]*k)
        count = clocks(A//d,r//d,p,k,t0,J)[-1] if pulse(d,r) else 0
        full += int(count > 0)
        cost += count
        assert count <= (J+T-1)//T
        if T>=J:
            assert count <= 1
        cards.append(count)
        seen=0
        for i,x in enumerate(slots):
            if pulse(d*T,x):
                assert grid(x,A,d*T)[-1]==0
                sources[i].add(p)
                seen+=1
        assert seen == count
    missed = sum(not s for s in sources)
    excess = sum(max(0,len(s)-1) for s in sources)
    assert missed+cost == J+excess
    if all(prod([p]*k)>=J for p,k in C):
        assert missed + full == J+excess
        assert missed >= J-len(C)+excess
        stats['short_windows']+=1
        stats['strict_short_supply']+=int(missed>0 and J+excess>len(C))
        stats['collision_decisive']+=int(J<=len(C)<J+excess)
        stats['active_collision_decisive']+=int(full>=J and missed>0)
    stats.update(windows=1, copies=J, extra_hits=cost, overlap=excess, released=missed)
    if example:
        return dict(A=A,r=r,start=t0,width=J,labels=C,clock_cards=cards,
                    sources=[sorted(s) for s in sources],physical=slots,
                    clears=missed,collision=excess)
    return missed


def shell(N, cap):
    labels = source_bank(cap)
    W=prod(labels)
    assert W<=N
    lower,upper=N*N,N*(N+2)
    stats=Counter()
    samples={}
    bank=source_bank(N)
    for r in range(1,W+1):
        C=[(p,1) for p in labels if pulse(p,r)]
        t0=(lower-r)//W+1
        J=(upper-r)//W+1-t0
        assert t0>=0
        c=run(W,r,t0,J,C,stats)
        if C:
            stats['nonunit_lanes']+=1
            stats['nonunit_clears']+=c
            if len(C)>=2 and len(C)<J<=min(p for p,k in C):
                stats['multi_strict']+=1
                if 'multi' not in samples:
                    samples['multi']=run(W,r,t0,J,C,Counter(),True)
        if r in (2,4,6,35,W):
            x=W*t0+r
            hits=profile(x,bank)
            assert lower < x <= upper and {p for p,e in hits if p<=cap} == {p for p,_ in C}
            samples[str(r)]=dict(x=x,grid=grid(x,W,2),prime_ex=hits,species=exact_species(hits))
    assert stats['copies']==2*N
    # Direct square-pulse count over the entire original shell, without the lane split.
    direct=sum(all(not pulse(p*p,x) for p in labels) for x in range(lower+1,upper+1))
    assert direct==stats['released']
    return dict(N=N,W=W,bounds=[lower,upper],stats=stats,samples=samples)


def main():
    stats=Counter()
    samples=[]
    # At t=W-1 all labels lift together. At t=W they all release.
    for primes in ((2,3),(3,5,7),(5,7,11,13,17)):
        W=prod(primes)
        C=[(p,1) for p in primes]
        t=W-1
        ex=run(W,W,t,len(C),C,stats,True)
        assert ex['clears']==len(C)-1 and ex['collision']==len(C)-1
        samples.append(ex)
    # The unscaled bound can be tight. Four distinct residues collide with
    # four distinct copies, leaving none at this shorter width.
    W=5*7*11*13
    C=[(p,1) for p in (5,7,11,13)]
    t0=next(t for t in range(W) if all(pulse(p,t+1+i) for i,(p,_) in enumerate(C)))
    ex=run(W,W,t0,4,C,stats,True)
    assert ex['clears']==0
    samples.append(ex)
    for w in (6,30,210,2310):
        bank=source_bank(17)
        for A in (w,w*w,4*w,w*w*w):
            for r in (1,2,4,w,A):
                for t in (0,11,240,(1<<901)+13):
                    for J in (0,1,2,3,8,9,24):
                        C=[(p, 1 if pulse(p,A) else 2) for p in bank]
                        run(A,r,t,J,C,stats)
    shells=[shell(n,c) for n,c in ((6,3),(30,5),(210,7),(2310,11),(20887,11),
                                   (30030,13),(117091,13),(510510,17))]
    for row in shells:
        stats.update(row['stats'])
        print(row['N'],row['stats'])
    assert stats['collision_decisive']>=3
    out=dict(all_checks_ok=True, native_operator_receipts=stats,samples=samples,frames=shells)
    (HERE/'joint_power_release_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(stats)


if __name__=='__main__':
    main()
