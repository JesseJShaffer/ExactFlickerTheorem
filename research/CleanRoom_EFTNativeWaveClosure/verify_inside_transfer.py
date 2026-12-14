#!/usr/bin/env python3
"""Reconstruct the unrestricted terminal sum starting with short marked products."""
import json
from collections import Counter,defaultdict
from math import prod
from verify_inside_triples import (HERE,FAC,WEIGHTS,profile,profile_from_flicker,
    root_floor,source_bank,prefix_waves,proper_flicker_rows,grid,pulse,signed_divisors)

def multiplier(h):
    w=WEIGHTS[1]
    edge=FAC*(w[h][0]+w[0][h])
    assert edge.denominator==1
    return int(edge)*(1-2*(h%2))

def endpoints(n,bank,y,cnt):
    # No address factorization, destination prime read or squarefree test.
    T=[]
    for d in range(2,n+1):
        f=profile(d,bank)
        if f[0][0]>y and all(e==1 for p,e in f):
            T.append((d,{p for p,e in f}))
    w=WEIGHTS[1]
    price={(i,j):int(FAC*(w[i][j]+w[j][i])) for i in range(1,8) for j in range(1,8)}
    a0=n*n
    b0=a0+2*n
    paid=defaultdict(int)
    for a,A in T:
        for c,C in T:
            if c>=a:
                break
            m=a*c
            if m<=n or not A.isdisjoint(C):
                continue
            count=0
            for b in range(a0//m+1,b0//m+1):
                if any(pulse(p,b) for p in bank if p<=y):
                    continue
                x=m*b
                assert pulse(m,x) and b<=n and a0<x<=b0
                paid[x]+=price[len(A),len(C)]
                count+=1
            cnt['ordered_by_size']+=1
            cnt['terminal_hits']+=count
    return paid

def check(n,bank,wheels,cnt):
    W=max(w for w in wheels if w<=n)
    y=root_floor(n,7)
    rows=proper_flicker_rows(n,bank)
    pay=endpoints(n,bank,y,cnt) if n<=2310 else None
    profits=Counter()
    examples={}
    old=free=debit=gain=0
    for x,src in rows.items():
        if src[0]<=y:
            continue
        h=len(src)
        d=prod(src)
        s=sum(v for _,v in signed_divisors(src,n))
        t=multiplier(h)
        raw=(t-FAC)*s
        if pay is not None:
            assert pay.pop(x,0)==raw
            cnt['between_axes']+=1
        if d<=n:
            assert raw==s==0
        if d==x and h%2==0:
            assert s==raw==0
        if d!=x and d>n:
            pf=profile_from_flicker(x,src)
            assert any(e>1 for p,e in pf) and all(p<=n for p,e in pf)
            profits['rank_'+str(h)]+=1
            if h%2 and h<14:
                assert t==0 and raw==-s*FAC
                profits['odd_erased']+=int(s!=0)
            if h==2:
                assert t*3==FAC and s==-1
            if s and h not in examples:
                p=src[0]
                examples[h]=dict(x=x,p=p,grid=grid(x,W,p),profile=pf,
                    product=d,short_score=s,free_ticks=raw,remaining_ticks=t*s)
        correction=t*s if d!=x and d>n else 0
        new=s*FAC+raw-correction
        prev=0 if d!=x or h<14 else s*FAC
        assert prev==new and (new<=0 or (d==x and h>=14))
        old+=prev
        free+=s*FAC+raw
        debit+=correction
        gain+=int(s!=0 and correction==0 and d!=x)
    if pay is not None:
        assert not pay
    assert old==free-debit
    return dict(N=n,y=y,W=W,rows=profits,examples=examples,
        old=old,unrestricted=free,debit=debit,removed_nonzero=gain)

def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    wheels=prefix_waves()
    cnt=Counter()
    data=[]
    for n in ns:
        row=check(n,bank,wheels,cnt)
        print(n,row['removed_nonzero'], row['rows'].get('odd_erased',0),flush=True)
        data.append(row)
    out=dict(shells=data,native_operator_receipts=cnt,all_checks_ok=True,unit=FAC,
        operator_map=dict(lean=['inside_rank_projection','sharpFrontierSources','pooled_head_endpoints'],
            EFT_ON='Unrestricted quotient, signed repeat correction, the same common fee omitted on both sides.',
            EFT_OFF='Original whole repeat correction. The quintet ablation runs in verify_inside_triples.',
            physical='proper_flicker_rows and full valuation checks on repeat survivors.',
            control='Independent sum over short marked factors through N=2310.'))
    (HERE/'inside_transfer_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
