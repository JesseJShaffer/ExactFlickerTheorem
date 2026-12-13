#!/usr/bin/env python3
"""Check the joint intersecting family on the physical Flicker carrier."""
import json
from collections import Counter
from itertools import combinations
from math import prod
from verify_linear_edge_price import (pulse,prefix_waves,source_bank,proper_flicker_rows,
    grid,profile_from_flicker,profile,root_floor,exact_species,factorial_ruler,HERE,slide)


def source_upper(N,z,R,bank):
    L=N*N
    U=N*(N+2)
    head=[p for p in bank if p<=z]
    outside=[p for p in bank if z<p<=N]
    total=near=0
    for a,b in combinations(outside,2):
        d=a*b
        if d*b<=L:
            continue
        for v in range(L//d+1,U//d+1):
            if all(not pulse(p,v) for p in head):
                assert v<=b
                total+=1
                near+=int(d*d<=U*R)
    return total,near


def check(N,bank,stages,detail):
    L=N*N
    U=N*(N+2)
    W=max(w for w in stages if w<=N)
    H=W*(N//W)
    R=root_floor(prod([N]*3),8)
    z=max(2,root_floor(N,3))
    rows=proper_flicker_rows(N,bank)
    stats=Counter()
    ex={}
    names=('short','limited','both','exact')
    arrays={key:[1]*(2*N) for key in names}
    for x,S in rows.items():
        ix=x-L-1
        for v in arrays.values():
            v[ix]=0
        if S[0]==2:
            continue
        stats['odd_composites']+=1
        s=[]
        t=[]
        base=1-len(S)
        limited=0
        for a,b in combinations(S,2):
            d=a*b
            v=x//d
            assert v*d==x
            if d<=N:
                assert v>N
                if all(p*d>v or not pulse(p,v) for p in S):
                    s.append((a,b))
                if d*d*(R+1)>U:
                    base+=1-sum(d*d*p<=U and pulse(p,v) for p in S)
            if d*b>L:
                assert d>N and b==S[-1] and v<=b and pulse(d,x)
                assert grid(x,W,d)==[x//W,x%W,v,0]
                t.append((a,b))
                limited+=int(d*d<=U*R)
        assert len(t)==len(set(a for a,b in t))
        edges=s+t
        assert all(set(f)&set(g) for f,g in combinations(edges,2))
        assert len(edges)<len(S),(N,x,S,s,t)
        assert base<=1-len(S)+len(s)
        if len(S)==3 and edges:
            stats['rank_three']+=1
        if not detail or stats['odd_composites']%251==1:
            direct=profile(x,bank)
            assert direct==profile_from_flicker(x,S)
            assert t==[(a,b) for a,b in combinations(S,2) if x//(a*b)<=b]
            assert s==[(a,b) for a,b in combinations(S,2)
                       if a*b<=N and (x//(a*b))//profile(x//(a*b),bank)[0][0]<a*b]
            stats['independent']+=1
        if s and t:
            stats['mixed']+=1
            if not set.intersection(*(set(f) for f in edges)):
                stats['mixed_triangle']+=1
                assert len(edges)==3 and len(S)>3
            tag=str(len(S))+'_'+str(len(s))+'_'+str(len(t))
            if tag not in ex:
                full=profile_from_flicker(x,S)
                ex[tag]=dict(x=x,profile=full,species=exact_species(full),upper=t,short=s,
                             grids=[grid(x,W,a*b) for a,b in edges])
        if S[0]<=z:
            continue
        stats['extra']+=len(t)
        stats['near']+=limited
        for key,val in zip(names,(base,base+limited,base+len(t),1-len(S)+len(edges))):
            assert val<=0
            arrays[key][ix]=val
    if N<=512:
        assert source_upper(N,z,R,bank)==(stats['extra'],stats['near'])
    if not detail:
        return stats
    results={}
    for name,points in arrays.items():
        offsets=range(W-L%W-1,len(points)-W+1,W)
        aligned=[sum(points[j+r] for r in stages[W]) for j in offsets]
        best=aligned.index(max(aligned))
        k=L//W+1+best
        assert offsets[best]+L+1==k*W and L<k*W and (k+1)*W<=U+1
        results[name]=dict(score=sum(points),W=slide(points,W),H=slide(points,H),
                           aligned_min=min(aligned),aligned_max=max(aligned),t=k,start=k*W)
    assert results['both']['score']==results['short']['score']+stats['extra']
    return dict(N=N,W=W,H=H,z=z,R=R,ruler=list(factorial_ruler(N)),counts=stats,examples=ex,
                primes=2*N-len(rows),results=results)


def main():
    targets=(512,999,2310,5000,20887,30030,100000,117091,510510)
    bank=source_bank(targets[-1])
    stages=prefix_waves()
    counts=Counter()
    frames=[]
    for n in range(2,512):
        counts.update(check(n,bank,stages,False))
        counts['prefix_shells']+=1
    for n in targets:
        f=check(n,bank,stages,True)
        frames.append(f)
        counts.update(f['counts'])
        print(n,dict(f['counts']),[v['score'] for v in f['results'].values()],flush=True)
    (HERE/'joint_pair_wave_receipt.json').write_text(json.dumps(dict(all_checks_ok=True,
        native_operator_receipts=counts,frames=frames),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
