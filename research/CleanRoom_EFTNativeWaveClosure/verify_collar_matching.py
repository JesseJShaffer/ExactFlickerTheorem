#!/usr/bin/env python3
"""The two possible pair charges at one physical address, including repeated factors."""
from collections import Counter
from itertools import combinations,accumulate
from math import prod
import json
from verify_port_collar import (HERE, times, ceil_root, root_floor, source_bank,
    proper_flicker_rows, pulse, factorial_ruler, prefix_waves, log_ratio,
    signed_divisors, grid, shift_counts, SCALE)
from verify_rotor_extended_pairs import profile_from_flicker

def scan(n,bank,cnt):
    W=max(w for w in prefix_waves() if w<=n)
    H=W*(n//W)
    k,f,h=factorial_ruler(n)
    L=n*n
    U=L+2*n
    A=ceil_root(times(U,5),9)
    y=root_floor(n,19)
    w,_=shift_counts(n,k,H)
    c=[0]+list(accumulate(w))
    a,b=log_ratio(f,1)
    d,e=log_ratio(n,f)
    def norm(v):
        t=c[-1]*H
        lo=v*(a+d)
        hi=v*(b+e)
        return [min(lo,hi)//t,-(-max(lo,hi)//t)]
    rows=proper_flicker_rows(n,bank)
    data={key:[0]*(2*n) for key in ('raw','ON','OFF','signed','joint','exact','repeat','matched','retained')}
    examples={}
    for i in range(2*n):
        x=L+1+i
        S=rows.get(x,())
        if not S:
            for key in ('raw','ON','OFF','exact'):
                data[key][i]=1
            continue
        q=S[0]
        odd=0
        paid=0
        if q*x>A*A:
            assert times(q,9)>x and len(S)<=8
            cnt['eligible']+=1
            for m,s in signed_divisors(S[1:],n):
                if q*m>A and x//m>A:
                    v=x//(q*m)
                    assert x==q*m*v and max(m,v)<times(q,4) and max(m,v)<=n
                    assert len(S)<=7
                    if s>0:
                        paid+=1
                    else:
                        odd+=1
            pairs=[(p,r) for p,r in combinations(S,2) if q*p*r>A and A*p*r<x]
            if pairs:
                assert len(S)<=6
                assert all(pulse(p*r,x) and p*p*r>A for p,r in pairs)
                hit=profile_from_flicker(x,S)
                assert sum(h[1] for h in hit)<=6
                repeated=any(h[1]>1 for h in hit)
                assert repeated==any(pulse(p*p,x) for p in S)
                live=[t for t in pairs if any(set(t).isdisjoint(v) for v in pairs)]
                fee=len(pairs) if repeated else len(live)
                if repeated:
                    assert len(pairs)<=10
                    cnt['repeated']+=1
                else:
                    if paid>odd:
                        assert len(S)==5 and prod(S)==x and live
                    if prod(S)==x and len(S)==5:
                        unmatched=[t for t in pairs if q not in t]
                        assert all(t in live for t in unmatched)
                        assert len(unmatched)%2==0
                    cnt['released']+=len(pairs)-fee
                assert paid-odd<=fee<=len(pairs)
                cnt['raw_pairs']+=len(pairs)
                cnt['matched_pairs']+=len(live)
                data['repeat'][i]=int(repeated)*len(pairs)
                data['matched'][i]=len(live) if not repeated else 0
                for label,on in [('loose',fee<len(pairs)),('matched',not repeated and paid>odd),('repeat',repeated and paid>odd)]:
                    if on and label not in examples:
                        examples[label]=dict(x=x,sources=hit,pairs=pairs,fee=fee,missed=paid-odd,
                            grid={p:grid(x,W,p) for p in S})
            else:
                assert not paid
                fee=0
        else:
            assert all(min(q*m,x//m)<=A for m,s in signed_divisors(S[1:],n))
            pairs=[]
            fee=0
        gap=paid-odd
        if len(S)>=8:
            cnt['high']+=1
            assert not gap and not fee
        data['raw'][i]=gap
        data['ON'][i]=gap-fee
        data['OFF'][i]=gap-len(pairs)
        assert data['OFF'][i]<=data['ON'][i]<=0
        selected=q>y and 1<len(S)<14 and prod(S)==x
        data['retained'][i]=-sum(s for m,s in signed_divisors(S,n)) if selected else 0
        data['joint'][i]=data['retained'][i]+int(selected)*gap-data['matched'][i]
        data['signed'][i]=data['retained'][i]+int(selected)*gap-len(pairs)
        assert data['signed'][i]<=data['joint'][i]<=data['retained'][i]
    scores={}
    for name,arr in data.items():
        num=sum(arr[:H])
        lo=num
        tot=ok=0
        for i,v in enumerate(w):
            if i:
                num+=arr[i+H-1]-arr[i-1]
            lo=min(lo,num)
            ok+=int(num>0)
            tot+=num*v
        scores[name]=dict(minimum=lo,scaled=norm(tot),positive=ok)
    cnt['addresses']+=2*n
    cnt['shifts']+=len(w)
    print(n,[(s,scores[s]['minimum'],scores[s]['scaled'][0]//1000000) for s in ['OFF','ON','joint']],flush=True)
    return dict(N=n,W=W,H=H,A=A,head=y,ruler=[k,f,h],examples=examples,scores=scores,shifts=len(w))

def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    cnt=Counter()
    rows=[scan(n,bank,cnt) for n in ns]
    check=json.loads((HERE/'port_collar_receipt.json').read_text())['shells']
    for r,t in zip(rows,check,strict=True):
        assert r['N']==t['N']
        assert r['scores']['OFF']['scaled']==t['results']['5_9']['floor']
        assert r['scores']['signed']['scaled']==t['results']['5_9']['signed']
    receipt=dict(native_operator_receipts=cnt,scale=SCALE,all_checks_ok=True,shells=rows,
        operator_map=dict(ON='same-address disjoint pair required unless a square pulse is present',
            OFF='pay each inverse pulse pair in isolation',joint='retained unsigned penalty replaced by disjoint pairs',
            verification='inverse path checked against first-owner fold and independently generated collar'))
    (HERE/'collar_matching_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()
