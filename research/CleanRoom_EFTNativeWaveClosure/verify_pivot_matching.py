#!/usr/bin/env python3
"""Use only the precomputed short squarefree labels to identify the exact partners."""
from collections import Counter
from itertools import accumulate
from math import prod
import json
from verify_pivot_ports import (HERE,source_bank,prefix_waves,proper_flicker_rows,
    label_sets,root_floor,profile_from_flicker,pulse,grid,profile,
    shift_counts,log_ratio,SCALE,factorial_ruler)

def test(n,x,t,labels,bank,W,stats,sample):
    q=t[0]
    h=[1]
    for p in t[1:]:
        h.extend([m*p for m in h if m*p<=n])
    price={m:(-1 if len(labels[m])%2==0 else int(len(labels[m])<=3)) for m in h if n<q*m}
    paired=set()
    reduced=0
    removed=0
    for m,v in price.items():
        b=x//(m*q)
        assert 1<=b<=n and q*b>n
        tag=labels.get(b,())
        has=bool(tag) and tag[0]>q
        assert has==(b in price)
        if has:
            assert x//(b*q)==m
        if v==0:
            continue
        j=len(labels[m])
        if v==-1:
            assert j>=2 and q*q<m
            if b<q*q:
                assert has and len(tag)==1 and price[b]==1
                removed+=1
            assert b<q*q or prod([q]*5)<x
        if has and price[b]==-v:
            if v==-1:
                paired.add((m,b))
                if b<q*q or len(tag)==3:
                    kind='cube' if b<q*q else 'triple'
                    if kind not in sample:
                        assert profile(b,bank)==[(p,1) for p in tag]
                        assert profile(x,bank)==profile_from_flicker(x,t)
                        sample[kind]=dict(x=x,q=q,m=m,b=b,marks=labels[m],partner=tag,
                            grid_q=grid(x,W,q),grid_m=grid(x,W,m),grid_b=grid(x,W,b))
            continue
        if v==-1:
            assert b>=q*q and prod([q]*5)<x
        reduced+=v
    neg=sum(v<0 for v in price.values())
    assert reduced==sum(price.values()) and removed<=len(paired)<=neg
    assert len(paired)==len(set(b for m,b in paired))
    stats.update(neg=neg,matched=len(paired),cube=removed,rows=1)
    return reduced,neg,len(paired),removed

def main():
    ref=json.loads((HERE/'pivot_ports_receipt.json').read_text())['shells']
    bank=source_bank(max(z['N'] for z in ref))
    ws=prefix_waves()
    stats=Counter()
    out=[]
    for z in ref:
        n=z['N']
        W=max(w for w in ws if w<=n)
        H=W*(n//W)
        y=root_floor(n,19)
        k,f,delta=factorial_ruler(n)
        la,lb=log_ratio(f,1)
        lc,ld=log_ratio(n,f)
        weights,_=shift_counts(n,k,H)
        cum=[0]+list(accumulate(weights))
        def norm(v):
            a,b=v*(la+lc),v*(lb+ld)
            den=H*cum[-1]
            return [min(a,b)//den,-(-max(a,b)//den)]
        masses=Counter()
        examples={}
        labels=dict(label_sets(bank,y,n))
        assert all(m==prod(ps) and all(pulse(p,m) for p in ps) for m,ps in labels.items())
        for x,t in proper_flicker_rows(n,bank).items():
            if t[0]<=y:
                continue
            i=x-n*n-1
            w=cum[min(i+1,len(weights))]-cum[max(0,i+1-H)]
            s,g,h,c=test(n,x,t,labels,bank,W,stats,examples)
            masses['score']+=w*s
            masses['off_debit']+=w*g
            masses['on_debit']+=w*(g-h)
            masses['matched']+=w*h
            masses['cube']+=w*c
            masses['on_credit']+=w*(s+g-h)
            if prod([t[0]]*5)>=x:
                masses['free_of_debit']+=w*s
        assert norm(masses['score'])==z['results']['three']
        print(n,norm(masses['matched']),flush=True)
        out.append(dict(N=n,W=W,H=H,y=y,ruler=[k,f,delta],samples=examples,
            results={s:norm(v) for s,v in masses.items()}))
    r=dict(all_checks_ok=True,unit=SCALE,shells=out,native_operator_receipts=stats,
        evidence_class='pointwise injection and exact measured signed balance',
        operator_map=dict(lean=['port_signed_row','port_frame_floor','port_rank_wall','port_cube_partner'],
            code='generated prefix -> short label dictionary -> exact complementary label lookup',
            independent='full address profile and separate cofactor-first receipt',
            EFT_ON='cancel exactly paired opposite signs before estimating the two counts',
            EFT_OFF='same correction, separate credit and debit before any physical pairing'))
    (HERE/'pivot_matching_receipt.json').write_text(json.dumps(r,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
