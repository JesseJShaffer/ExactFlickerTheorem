#!/usr/bin/env python3
"""Paired complementary banks on the retained ranks. All prices are scaled integers."""
from math import prod, factorial
from collections import Counter
import json
from verify_harmonic_pivots import HERE, pulse, proper_flicker_rows, source_bank, prefix_waves, grid, factorial_ruler

def mask_stage(a,bank,stats):
    D=1<<a
    P=tuple(p for p in bank if p<=D)
    n=1<<len(P)
    mask=n-1
    Z=factorial(D)
    G=[]
    for j in range(n):
        ss=[p for i,p in enumerate(P) if j>>i&1]
        m=prod(ss)
        f=prod(p-1 for p in ss)
        if m<=D:
            assert Z//f*f==Z
        G.append(Z//f if m<=D else 0)
    for i in range(len(P)):
        bit=1<<i
        for j in range(n):
            if bit&j:
                G[j]+=G[j-bit]
    assert (a+2)*Z<=2*G[mask]
    for j in range(n):
        assert Z<=G[j]<=min(D,1<<j.bit_count())*Z
        k=j
        while True:
            assert G[j]*Z<=G[k]*G[j-k]
            stats['disjoint_banks']+=1
            if not k:
                break
            k=(k-1)&j
    scores=[]
    for hits in range(n):
        free=mask-hits
        k=free
        score=0
        while True:
            score+=G[k]
            if not k:
                break
            k=(k-1)&free
        J=hits.bit_count()
        assert 2*score*score*(1<<(3*J))>=n*n*(2+a)*Z*Z
        stats['weighted_masks']+=1
        scores.append(score)
    return dict(D=D,bank=P,scale=Z,full=G[-1],min_twice_moment=min(
        2*t*t*(1<<(3*i.bit_count())) for i,t in enumerate(scores))),G,scores

def shell(n,bank,widths,record,G,scores,stats):
    W=max(w for w in widths if w<=n)
    D=record['D']
    assert D<=n
    P=record['bank']
    bit={p:1<<i for i,p in enumerate(P)}
    Z=record['scale']
    rows=proper_flicker_rows(n,bank)
    L=n*n
    out=[]
    for shift in (0,n//2,n):
        hist=Counter()
        sample={}
        for x in range(L+shift+1,L+shift+n+1):
            S=rows.get(x,())
            hits=sum(bit[p] for p in S if p<=D)
            hist[hits]+=1
            if hits and not sample:
                sample=dict(x=x,mask=hits,sources=S,first_grid=grid(x,W,S[0]))
            if n<500 or x<=L+shift+20:
                assert hits==sum(bit[p]*pulse(p,x) for p in P)
                stats['direct_pulse']+=1
        on=off=0
        for j,g in enumerate(G):
            c=sum(h for hits,h in hist.items() if not hits&j)
            assert c*g<=n*Z+D*D*D*D*g
            on+=c*g
            if j==len(G)-1:
                off=c*g
            stats['clipped_masks']+=1
        assert on==sum(scores[hits]*h for hits,h in hist.items())
        sparse=[]
        for J in (0,1,2,3,4,5,7,9):
            count=sum(h for hits,h in hist.items() if hits.bit_count()<=J)
            assert (count*Z*len(G))*(count*Z*len(G))*(2+D.bit_length()-1)<=2*on*on*(1<<(3*J))
            sparse.append([J,count])
        out.append(dict(shift=shift,ON=on,OFF=off,sparse=sparse,sample=sample))
        stats['addresses']+=n
    return dict(N=n,W=W,D=D,ruler=factorial_ruler(n),shifts=out)

def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    widths=prefix_waves()
    stats=Counter()
    stages=[mask_stage(a,bank,stats) for a in range(6)]
    shells=[shell(n,bank,widths,*stages[min(5,n.bit_length()-2)],stats) for n in ns]
    odds=[]
    for J in range(4,15):
        for k in (1,10,100,1000):
            M=(1<<(2*J-2))*k
            a=2*(1<<J)*M*M
            assert 2+a >= 2*(1<<J)*M*M and (1<<(J-3))*2*(1<<J)*k<=M
            odds.append(dict(rank=J,denom=k,octave=a,onset_binary_exponent=5*a))
    stats['symbolic_scales']=len(odds)
    rec=dict(all_checks_ok=True,native_operator_receipts=stats,shells=shells,
      banks=[r for r,g,s in stages],onsets=odds,operator_map=dict(
       ON='sum G(Y) over all clear subbanks including both orientations',
       OFF='single full-bank clear indicator times G(P), misses every struck row',
       scales='multiplicative Euler labels in D! ticks. Each physical x is counted once per clear subbank',
       verification='ray labels vs individual pulses. Independent row-mask and bank-mask summations.'))
    (HERE/'harmonic_masks_receipt.json').write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
    print(dict(stats))
if __name__=='__main__':
    main()
