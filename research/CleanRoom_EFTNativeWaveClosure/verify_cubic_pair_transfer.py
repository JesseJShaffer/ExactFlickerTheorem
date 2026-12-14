#!/usr/bin/env python3
"""Ordered short and upper pair payments at the cubic clear."""
import json
from collections import Counter
from itertools import combinations
from math import prod
from verify_fifth_frontier import (prefix_waves,source_bank,proper_flicker_rows,grid,GENERATORS,
    profile,profile_from_flicker,root_floor,exact_species,factorial_ruler,HERE)


def read(N,x,W,S,z,stats,examples,bank):
    if S and S[0]<=z:
        return 0
    h=len(S)
    Z=z+1
    U=N*(N+2)
    short=upper=large=small=0
    for a,b in combinations(S,2):
        d=a*b
        v=x//d
        assert N*N<x<=U and d*v==x
        if d<=N:
            short+=1
            small+=int(d*Z*Z*Z<=U)
        if d*b>N*N:
            assert d>N and b>=v
            upper+=1
            large+=int(d*Z*Z<=U)
    g=5*(1-h+short+upper)-3*small-2*large
    stats['clear']+=1
    stats['sources']+=h
    stats['short']+=short
    stats['upper']+=upper
    stats['uncertain_short']+=small
    stats['uncertain_upper']+=large
    if not S:
        assert g==5
        return g
    full=profile_from_flicker(x,S)
    depth=sum(e for _,e in full)
    assert h<=depth<=5
    if stats['clear']%191==1:
        assert profile(x,bank)==full
        stats['independent']+=1
    if depth==5:
        assert short==small==h*(h-1)//2 and upper==0
    if depth==4 and upper:
        assert upper==large and small==short and short<=(h-1)*(h-2)//2
    if depth==3 and upper:
        assert upper==h-1 and short==0
    if h>=2 and 1-h+short+upper>0:
        stats['unpaid_without_taper']+=1
    if short and upper:
        assert small==short and large==upper and h<=4 and max(S)>=Z*Z
    assert g<=0,(N,x,S,g,z)
    if g:
        stats['loss_at_depth_'+str(depth)]-=g
    if g or depth>=4:
        key=str(depth)+'_'+str(bool(upper))+'_'+str(g)
        if key not in examples:
            d=prod(S[:2])
            examples[key]=dict(x=x,grid=grid(x,W,d),modulus=d,profile=full,
                species=exact_species(full),sources=list(S),value=g)
    return g


def slide(points,W):
    v=sum(points[:W])
    mn=v
    ix=0
    fail=int(v<=0)
    for j in range(W,len(points)):
        v+=points[j]-points[j-W]
        if v<mn:
            ix=j-W+1
            mn=v
        fail+=int(v<=0)
    return [mn,ix,fail]


def probe(N,bank,stages,full):
    W=max(w for w in stages if w<=N)
    H=W*(N//W)
    rows=proper_flicker_rows(N,bank)
    L=N*N
    U=N*(N+2)
    ns=[max(2,root_floor(N,3))]
    if full:
        ns.extend(root_floor(prod([N]*a),b) for a,b in ((7,20),(3,8),(19,50)))
        ns.append(root_floor(U,5))
    ns=sorted(set(ns))
    out=[]
    for z in ns:
        assert N<prod([z+1]*3)
        seen=Counter()
        examples={}
        points=[read(N,x,W,rows.get(x,()),z,seen,examples,bank) for x in range(L+1,U+1)]
        assert sum(points)==5*(seen['clear']-seen['sources']+seen['short']+seen['upper'])-3*seen['uncertain_short']-2*seen['uncertain_upper']
        j0=W-(L%W)-1
        aligned=[sum(points[j+r] for r in stages[W]) for j in range(j0,len(points)-W+1,W)]
        assert aligned
        masked=all(p<=z for p in GENERATORS if W%p==0)
        for value,j in zip(aligned,range(j0,len(points)-W+1,W)):
            assert value>=sum(points[j:j+W])
            if masked:
                assert value==sum(points[j:j+W])
        if full:
            print(N,z,sum(points),slide(points,W),min(aligned),seen['unpaid_without_taper'],flush=True)
        out.append(dict(z=z,stats=seen,total=sum(points),mask_covers_generators=masked,
            minimum_W_shift_fail=slide(points,W),
            minimum_H_shift_fail=slide(points,H),aligned_min=min(aligned),
            aligned_max=max(aligned),examples=examples if full and z==ns[0] else {}))
    return dict(N=N,W=W,H=H,ruler=list(factorial_ruler(N)),primes=2*N-len(rows),data=out)


if __name__=='__main__':
    ns=(512,999,2310,5000,20887,30030,100000,117091,510510)
    BANK=source_bank(ns[-1])
    stages=prefix_waves()
    data=[]
    counts=Counter()
    for n in range(2,512):
        trial=probe(n,BANK,stages,False)
        if not trial['data'][0]['mask_covers_generators']:
            counts['partial_generator_prefix']+=1
        counts['prefix_shells']+=1
        counts['prefix_rows']+=2*n
    for n in ns:
        f=probe(n,BANK,stages,True)
        data.append(f)
        counts.update(f['data'][0]['stats'])
    (HERE/'cubic_pair_transfer_receipt.json').write_text(json.dumps(
        dict(all_checks_ok=True,scale=5,native_operator_receipts=counts,frames=data),
        sort_keys=True,indent=2)+'\n')

