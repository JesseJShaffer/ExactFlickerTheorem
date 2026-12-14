#!/usr/bin/env python3
"""Three short triples and the two opposed single-source indices."""
from array import array
from collections import Counter
from itertools import combinations,accumulate
from math import prod
import json
from verify_rung_pair import (HERE,times,source_bank,prefix_waves,root_floor,shift_counts,
    log_ratio,SCALE,grid,pulse,proper_flicker_rows,profile_from_flicker,profile,factorial_ruler)
from verify_pivot_boundary import physical

def scan(n,bank,cnt):
    W=max(w for w in prefix_waves() if w<=n)
    H=n//W*W
    k,f,slot=factorial_ruler(n)
    assert n==f+slot
    L=n*n
    U=L+2*n
    y=root_floor(n,19)
    z=root_floor(n,3)
    end=root_floor(U*U*U,5)
    edge=root_floor(L*L*L,5)
    top=root_floor(U*U,5)
    w,_=shift_counts(n,k,H)
    cum=[0]+list(accumulate(w))
    a,b=log_ratio(f,1)
    c,d=log_ratio(n,f)
    def norm(u):
        lo=u*(a+c)
        hi=u*(b+d)
        den=H*cum[-1]
        return [min(lo,hi)//den,-(-max(lo,hi)//den)]
    mass=Counter()
    hist=Counter()
    examples={}
    ledgers={key:array('i',[0])*(2*n) for key in ['base','raw','paid','pivot','joint']}
    rows=proper_flicker_rows(n,bank)
    for i in range(2*n):
        x=L+1+i
        raw=rows.get(x,())
        if raw and raw[0]<=y:
            continue
        freq=cum[min(len(w),i+1)]-cum[max(0,i+1-H)]
        signed=0
        if 1<len(raw)<14 and prod(raw)==x:
            signed=physical(n,x,raw,cnt,False)[0]['direct']
        ledgers['pivot'][i]=signed
        if raw and raw[0]<=z:
            ledgers['joint'][i]=signed
            mass['cold']+=freq*signed
            continue
        labels=profile_from_flicker(x,raw)
        occ=[p for p,e in labels if p<=n for _ in range(e)]
        j=len(occ)
        assert j<=5 and all(p>z and pulse(p,x) for p in occ)
        short=0
        paid=0
        strict=0
        pp=[]
        for p,r in combinations(occ,2):
            D=p*r
            if D<=n:
                short+=1
            if r>top and D<=edge:
                assert D>n
                pp.append([p,r])
                paid+=1
                strict+=int(p<r and times(D,5)<times(x,3) and times(r,5)>x*x and
                    p*D<x and x!=r*D)
        triples=[p*r*s for p,r,s in combinations(occ,3) if p*r*s<=end]
        exact=[m for m in triples if times(m,5)<=times(x,3)]
        if j==5:
            assert len(exact)>=3 and max(occ)<=top
            a0,b0,c0,d0,e0=occ
            assert a0*b0*d0 in exact and (a0*b0*e0 in exact or a0*c0*d0 in exact)
        if j==4 and paid:
            assert len(triples)==1 and paid<=2
        if j==3:
            assert paid<=2 and not triples
        raw0=1-j+short
        fee=2*len(triples)
        assert (raw0-fee+paid)<=int(not raw),(n,x,occ,triples,paid)
        assert strict-fee<=signed,(n,x,occ,triples,strict,signed)
        ledgers['base'][i]=raw0
        ledgers['raw'][i]=raw0-fee
        ledgers['paid'][i]=raw0-fee+paid
        ledgers['joint'][i]=strict-fee
        if triples or paid:
            hist[f'h{j}_tr{len(triples)}_ref{paid}']+=1
            mass[f'h{j}_fees']+=fee*freq
            mass[f'h{j}_refunds']+=paid*freq
            key=f'h{j}'
            if key not in examples:
                assert profile(x,bank)==labels
                examples[key]=dict(x=x,depths=labels,pairs=pp,triples=triples,
                    grid={p:grid(x,W,p) for p in raw})
    cnt['addresses']+=2*n
    out={}
    for name,v in ledgers.items():
        m=sum(v[:H])
        smallest=largest=m
        positive=0
        ss=0
        for i,freq in enumerate(w):
            if i:
                m+=v[H-1+i]-v[i-1]
            smallest=min(smallest,m)
            largest=max(largest,m)
            positive+=int(m>0)
            ss+=m*freq
        out[name]=dict(scaled=norm(ss),least=smallest,greatest=largest,positive=positive,shifts=len(w))
    print(n,{key:v['scaled'][0]//1000000 for key,v in out.items()},dict(hist),flush=True)
    return dict(N=n,H=H,W=W,ruler=[k,f,slot],cut=end,edge=edge,large_above=top,carrier=hist,
        examples=examples,scores=out,components={key:norm(v) for key,v in mass.items()})

def main():
    ns=[30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    cnt=Counter()
    r=[scan(n,bank,cnt) for n in ns]
    out=dict(shells=r,unit=SCALE,native_operator_receipts=cnt,all_checks_ok=True,
        operators=dict(ON='triple fee with opposed source payments',
            OFF='triple fee without same-address payments',
            placement='proper_flicker_rows, profile_from_flicker, signed pivot boundary'))
    (HERE/'rung_triples_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    main()
