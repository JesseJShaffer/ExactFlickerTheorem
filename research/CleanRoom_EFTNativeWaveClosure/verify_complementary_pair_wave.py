#!/usr/bin/env python3
"""All-depth short pairs, with their actual cofactor on the physical ruler."""
from itertools import combinations
from math import prod
from collections import Counter
import json
from verify_cubic_pair_transfer import slide
from verify_fifth_frontier import (pulse,prefix_waves,source_bank,proper_flicker_rows,
    profile,profile_from_flicker,root_floor,exact_species,grid,factorial_ruler,HERE)
from verify_prime_shadow_balance import logs


def admissible(N,x,S,W,stats):
    selected=[]
    for a,b in combinations(S,2):
        d=a*b
        if d>N:
            continue
        v=x//d
        assert W and x==d*v and v>N
        # v/d can exceed N. If a prime blocks, v is composite, so its
        # least prime blocks too and is at most N.
        blocked=False
        for p in S:
            if p*d>v:
                break
            stats['cofactor_checks']+=1
            if pulse(p,v):
                assert x%(d*p)==d*(v%p)
                blocked=True
                break
        if not blocked:
            selected.append((a,b))
    assert len(selected)<len(S)
    for t,r in combinations(selected,2):
        assert set(t)&set(r)
    if selected:
        common=set.intersection(*(set(t) for t in selected))
        if not common:
            assert len(selected)==3 and len(S)>=4
            stats['triangles']+=1
        else:
            stats['stars']+=1
    return selected


def direct(N,x,bank,S,accepted):
    assert profile_from_flicker(x,S)==profile(x,bank)
    trial=[]
    for a,b in combinations(S,2):
        if a*b>N:
            continue
        v=x//(a*b)
        assert a*b*v==x
        # Independent full signature of v, including the source above N.
        tail=profile(v,bank)
        assert prod(p for p,k in tail for _ in range(k))==v
        if v//tail[0][0]<a*b:
            trial.append((a,b))
    assert trial==accepted


def evaluate(N,bank,stages,detailed):
    W=max(w for w in stages if w<=N)
    H=W*(N//W)
    L=N*N
    U=N*(N+2)
    R=root_floor(U,5)
    stats=Counter()
    examples={}
    rows=proper_flicker_rows(N,bank)
    marks={}
    core=root_floor(N,3)
    for x,S in rows.items():
        accepted=admissible(N,x,S,W,stats)
        marks[x]=accepted
        if not detailed or stats['shadow_addresses']%191==0:
            direct(N,x,bank,S,accepted)
            stats['independent']+=1
        stats['shadow_addresses']+=1
        stats['selected']+=len(accepted)
        for a,b in accepted:
            d=a*b
            v=x//d
            assert grid(x,W,d)==[x//W,x%W,v,0]
            if R+1<=N and U<d*d*(R+1):
                assert v//d<=R
                assert (d*(v//d))*(d*(v//d))<=U*R
                stats['bounded_selected']+=1
            if detailed and S[0]>core and d*d*(core+1)<=U:
                tag='cost_bounded' if U<d*d*(R+1) else 'wide'
                examples.setdefault(tag,dict(x=x,labels=S,d=d,grid=grid(x,W,d),
                    screen=v//d,accepted=accepted,species=exact_species(profile_from_flicker(x,S))))
    if not detailed:
        return stats
    prices=[]
    for z in sorted({0,root_floor(U,8),root_floor(U,7),core,
                     root_floor(prod([N]*7),20),root_floor(prod([N]*3),8),R}):
        Z=z+1
        tick=logs(U)[1]-5*logs(Z)[0]
        cols={name:[1]*(2*N) for name in ('plain','fixed','bounded','full')}
        # Give the linear product price a separate denominator.
        linear=([tick]*(2*N) if tick>0 and Z*Z*Z>N else None)
        for x,S in rows.items():
            j=x-L-1
            if S[0]<=z:
                for c in cols.values():
                    c[j]=0
                if linear is not None:
                    linear[j]=0
                continue
            accepted=marks[x]
            nfixed=sum(a*b*a*b*Z>U for a,b in accepted)
            nbounded=sum(a*b*a*b*max(Z,R+1)>U for a,b in accepted)
            raw=[a*b for a,b in combinations(S,2) if a*b<=N]
            assert nfixed==sum(d*d*Z>U for d in raw)
            assert nfixed<=nbounded<=len(accepted)
            count=1-len(S)
            for key,credit in zip(cols,(len(raw),nfixed,nbounded,len(accepted))):
                cols[key][j]=count+credit
            if linear is not None:
                linear[j]=count*tick+sum(min(tick,max(0,logs(d)[0]-2*logs(Z)[1])) for d in raw)
                assert linear[j]<=0
        if linear is not None:
            cols['linear']=linear
        metrics={}
        for key,vals in cols.items():
            alignment=range(W-L%W-1,len(vals)-W+1,W)
            aligned=[sum(vals[j+r] for r in stages[W]) for j in alignment]
            metrics[key]=dict(total=sum(vals),W=slide(vals,W),H=slide(vals,H),
                aligned_best=max(aligned),aligned_min=min(aligned),
                aligned_start=L+1+W-L%W-1+W*aligned.index(max(aligned)),
                denominator=tick if key=='linear' else 1)
        prices.append(dict(z=z,metrics=metrics))
    return dict(N=N,W=W,H=H,U=U,ruler=list(factorial_ruler(N)),core=core,R=R,
        primes=2*N-len(rows),stats=stats,examples=examples,prices=prices)


def main():
    ns=(512,999,2310,5000,20887,30030,100000,117091,510510)
    bank=source_bank(ns[-1])
    stages=prefix_waves()
    counts=Counter()
    frames=[]
    for n in range(2,512):
        counts.update(evaluate(n,bank,stages,False))
        counts['prefix_shells']+=1
    for n in ns:
        f=evaluate(n,bank,stages,True)
        frames.append(f)
        counts.update(f['stats'])
        tag=next(t['metrics'] for t in f['prices'] if t['z']==f['core'])
        print(n,[(k,v['total'],v['W'][0],v['H'][0],v['aligned_best']) for k,v in tag.items()
                 if k!='linear'],flush=True)
    (HERE/'complementary_pair_wave_receipt.json').write_text(json.dumps(
        dict(all_checks_ok=True,native_operator_receipts=counts,frames=frames),
        sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
