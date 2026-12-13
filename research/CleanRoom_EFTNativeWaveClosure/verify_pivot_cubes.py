#!/usr/bin/env python3
"""Pay every cube-short even mark from a different singleton of that same address."""
from collections import Counter
import json
from itertools import accumulate
from math import prod
from verify_pivot_boundary import (HERE,source_bank,proper_flicker_rows,prefix_waves,pulse,grid,
    profile_from_flicker,profile,root_floor,factorial_ruler,shift_counts,log_ratio,SCALE)

def audit(n,x,t,cnt):
    q=t[0]
    faces=[(1,0)]
    for p in t[1:]:
        faces.extend([(m*p,j+1) for m,j in faces if m*p<=n])
    hits={m:j for m,j in faces if n<q*m}
    pos=neg=loose=shield=0
    paid={}
    dropped=set()
    for m,j in hits.items():
        assert j and m>q and pulse(m,x)
        u=x//m
        b=u//q
        assert q*b>n and q<=b<=n
        if not j%2:
            neg+=1
            assert q*q<m and n*n<m*m*m
            if u<q*q*q:
                assert b<q*q and b>q and hits[b]==1 and b not in paid
                paid[b]=m
            else:
                assert m*q*q*q<=x and prod([q]*5)<x
                loose+=1
        elif j<=3:
            pos+=1
            if j==1 and m<q*q<b:
                dropped.add(m)
            else:
                shield+=1
    assert set(paid)<=dropped
    assert shield-loose==pos-neg-len(dropped)+len(paid)
    assert shield-loose<=pos-neg<=sum(1-2*int(j%2==0) for j in hits.values())
    if x<=prod([q]*5):
        assert loose==0 and 0<=shield-loose
    cnt.update(rows=1,raw_debits=neg,paired=len(paid),sacrificed=len(dropped)-len(paid),
               retained_debits=loose,retained_credits=shield)
    return pos,neg,len(paid),len(dropped),shield-loose,paid

def run(z,bank,ws,cnt):
    n=z['N']
    y=root_floor(n,19)
    k,f,h=factorial_ruler(n)
    W=max(a for a in ws if a<=n)
    H=n//W*W
    weights,_=shift_counts(n,k,H)
    cum=[0]+list(accumulate(weights))
    a,b=log_ratio(f,1)
    c,d=log_ratio(n,f)
    def norm(v):
        p,t=v*(a+c),v*(b+d)
        den=H*cum[-1]
        return [min(p,t)//den,-(-max(p,t)//den)]
    rows=proper_flicker_rows(n,bank)
    val=Counter(T=H*cum[-1])
    sample={}
    loss=[0]*(2*n)
    for x,t in rows.items():
        i=x-n*n-1
        w=cum[min(i+1,len(weights))]-cum[max(i+1-H,0)]
        val['T']-=w
        if t[0]<=y:
            loss[i]=1
            continue
        pos,neg,paid,drop,score,match=audit(n,x,t,cnt)
        val['neg']+=w*neg
        val['paired']+=w*paid
        val['debit']+=w*(neg-paid)
        val['withheld']+=w*drop
        val['sacrifice']+=w*(drop-paid)
        val['original']+=w*(pos-neg)
        val['reduced']+=w*score
        if x<=prod([t[0]]*5):
            val['high_source']+=w*score
        if paid and not sample:
            assert profile(x,bank)==profile_from_flicker(x,t)
            v=next(iter(match))
            m=match[v]
            sample=dict(x=x,src=t,labels=profile(x,bank),q=t[0],m=m,b=v,
                grid_m=grid(x,W,m),grid_b=grid(x,W,v),grid_q=grid(x,W,t[0]))
        signed=[(1,1)]
        for p in t:
            signed.extend([(m*p,-s) for m,s in signed if m*p<=n])
        T=sum(s for m,s in signed)
        assert T+score<=0
        val['T']+=w*T
        loss[i]=1-(T+score)
    raw=H-sum(loss[:H])
    worst=H
    count=0
    for i,w in enumerate(weights):
        if i:
            raw+=loss[i-1]-loss[i+H-1]
        val['floor']+=w*raw
        count+=raw>0
        worst=min(worst,raw)
    assert val['floor']==val['T']+val['reduced']
    assert norm(val['T']+val['original'])==z['results']['floor']
    assert val['debit']==val['neg']-val['paired']
    return dict(N=n,W=W,H=H,y=y,factorial=[k,f,h],worst=worst,shifts=len(weights),positive=count,
        results={s:norm(v) for s,v in val.items()},sample=sample)

def main():
    ns=json.loads((HERE/'pivot_ports_receipt.json').read_text())['shells']
    bank=source_bank(max(z['N'] for z in ns))
    ws=prefix_waves()
    cnt=Counter()
    out=[]
    for z in ns:
        a=run(z,bank,ws,cnt)
        print(a['N'],a['worst'],a['positive'],a['results']['floor'],flush=True)
        out.append(a)
    r=dict(all_checks_ok=True,native_operator_receipts=cnt,shells=out,unit=SCALE,
        evidence_class='physical lower bound replay and same-address injection',
        operator_map=dict(lean=['portGate','fullShadowLow','port_signed_row','port_frame_floor'],
            code='proper_flicker_rows -> audit -> ordered labels -> singleton and cube pairing -> shift scan',
            EFT_ON='drop a negative and its unique singleton together, with a separately measured conservative loss',
            EFT_OFF='charge the original full debit and carry the original singleton bank',
            independent='compare against short-label quotient-first replay, including all repeats'))
    (HERE/'pivot_cubes_receipt.json').write_text(json.dumps(r,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
