#!/usr/bin/env python3
"""Reuse the same physical square shell on every fitting generated unit lane."""
from collections import Counter
import json
from verify_tapered_shadow import (HERE,defect,pulse,proper_flicker_rows,grid,
    source_bank,signed_divisors,prefix_waves,prefix_data,factorial_ruler,profile_from_flicker)

def shift_index(W,d):
    # Quotient recurrence for the rotation. Inputs are pre-cleared by the anchor.
    i,j=W,d
    a,b=1,0
    while j:
        u=i//j
        i,j=j,i-u*j
        a,b=b,a-u*b
    assert i==1
    return a-d*(a//d)

def scan(n,W,units,rows,first,mu,tot):
    h=n//W
    L=n*n
    B=h*h*h
    Z=B*h
    k,f,slot=factorial_ruler(n)
    assert k>=1 and f+slot==n
    ticks=[0]+[Z//r-B for r in range(1,h+1)]
    coef=[0]+[d*sum(ticks[d*j] for j in range(1,h//d+1)) for d in range(1,h+1)]
    assert coef[1]>0
    # Factorial shift length and generated wheel are distinct rulers.
    main=0
    active_loss=0
    for r in range(1,h+1):
        v=r
        while v>1 and pulse(first[v],W):
            v//=first[v]
        if v==1:
            main+=ticks[r]
        else:
            active_loss+=ticks[r]*r*r
    assert main>=ticks[1]
    kill=Z*(h*h-1)
    floor=12*h*h*main-kill
    tight=2*h*h*main-active_loss
    assert 0<floor<=6*tight
    frozen=not active_loss
    usable=[]
    for d in range(1,h+1):
        if not mu[d]:
            continue
        a=d
        while a>1 and not pulse(first[a],W):
            a//=first[a]
        if a==1:
            u=shift_index(W,d)
            assert pulse(d,1+d*W-u*W)
            usable.append((d,mu[d]*coef[d],u))
    counts=Counter()
    samples={}
    by_rank=Counter()
    for rem in units:
        s=rem-L
        A=L+(s-W*(s//W))
        assert L<=A<L+W and A-W*(A//W)==rem
        debit=off=survivors=read=0
        for u in range(1,2*h):
            x=A+W*u
            assert L<x<=L+2*n and x//W==A//W+u
            start=L+W*u
            wave=(L//W)+u
            phase=L-W*(L//W)
            assert wave*W+phase==start and L<start<=x<start+W<=(n+1)*(n+1)
            w=min(u,2*h-u)
            S=rows.get(x,())
            direct=sum(sign*coef[d] for d,sign in signed_divisors(S,h))
            read+=w*direct
            if not S:
                survivors+=w
                assert direct==coef[1]
                continue
            q=S[0]
            assert not pulse(q,W)
            loc=0
            for d,sign in signed_divisors(S[1:],h):
                bond=coef[d]-(coef[q*d] if q*d<=h else 0)
                assert bond>=0
                loc+=sign*bond
                if sign>0:
                    off+=w*bond
            assert loc==direct
            debit+=w*loc
            by_rank[len(S)]+=w*loc
            if 'row' not in samples and len(S)>=2:
                samples['row']=dict(phase=rem,index=u,address=x,origin=A,owner=q,
                    sources=profile_from_flicker(x,S),grid={p:grid(x,W,p) for p in S},ticks=loc)
        rotated=0
        for d,c,v in usable:
            num=h*h+defect(d,v*A,h)
            assert pulse(d,num)
            rotated+=c*(num//d)
        assert rotated==read==debit+coef[1]*survivors
        assert 12*abs(read-h*h*main)<=6*active_loss<=kill
        if frozen:
            assert read==h*h*coef[1] and main==coef[1]
        counts['active_cost_certified']+=int(2*debit<tight)
        assert not (2*debit<tight) or survivors>0
        cert=floor-12*debit
        assert cert<=12*coef[1]*survivors
        counts['weighted_prime']+=survivors
        counts['live']+=int(survivors>0)
        counts['certified']+=int(cert>0)
        counts['signed']+=debit
        counts['without_reinforcement']+=off
        counts['uncoupled_certified']+=int(12*off<floor)
        counts['base_only_certified']+=int(12*debit<12*h*h*ticks[1]-kill)
        if cert>0 and 'first' not in samples:
            samples['first']=dict(origin=A,phase=rem,cert=cert)
    den=12*h*h*main*len(units)
    assert counts['certified']<=counts['active_cost_certified']<=counts['live'] and counts['uncoupled_certified']<=counts['certified']
    assert counts['base_only_certified']<=counts['certified']
    assert (floor*len(units)>12*counts['signed'])<=bool(counts['certified'])
    tot['lanes']+=len(units)
    tot['active_cost_certified']+=counts['active_cost_certified']
    group='frozen_' if frozen else 'nonconstant_'
    tot[group+'stages']+=1
    tot[group+'lanes']+=len(units)
    tot[group+'live']+=counts['live']
    tot[group+'base_only']+=counts['base_only_certified']
    tot[group+'coupled']+=counts['active_cost_certified']
    tot[group+'OFF']+=counts['uncoupled_certified']
    tot['addresses']+=(2*h-1)*len(units)
    tot['periods']+=len(usable)*len(units)
    tot.update({k:counts[k] for k in ('live','certified','base_only_certified','uncoupled_certified')})
    tot['pooled_success']+=int(floor*len(units)>12*counts['signed'])
    tot['stages']+=1
    print(n,W,h,len(units),counts['certified'],counts['live'],12*counts['signed']*1000000//den,flush=True)
    return dict(N=n,W=W,h=h,unit_lanes=len(units),B=B,mean_main=main,weight_one=ticks[1],
        ruler=[k,f,slot],floor_times_12=floor,tight_floor_times_2=tight,frozen=frozen,prime_weight=coef[1],samples=samples,counts=counts,by_rank=by_rank)

def main():
    ns=[4,6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    first,mu=prefix_data(max(ns),bank)
    ws=prefix_waves()
    stats=Counter()
    res=[]
    for n in ns:
        rows=proper_flicker_rows(n,bank)
        for W,units in ws.items():
            if W*2<=n:
                res.append(scan(n,W,units,rows,first,mu,stats))
    measures=('stages','lanes','addresses','periods')
    rec=dict(native_operator_receipts={k:stats[k] for k in measures},
        outcomes={k:v for k,v in stats.items() if k not in measures},
        stages=res,all_checks_ok=True,operator_map=dict(
        ON='unit lane projection with all absorbed conductors and signed least-source bonds',
        OFF='drop odd partner credits or retain only the unit conductor of the mean',
        verification='independent rotated triangular counts for every free divisor on every unit lane'))
    (HERE/'tapered_lanes_receipt.json').write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()
