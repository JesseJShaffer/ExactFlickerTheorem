#!/usr/bin/env python3
"""Test the remaining low odd ranks before any destination prime read."""
from collections import Counter
from math import prod
import json
from verify_interior_head import (HERE,profile,grid,source_bank,proper_flicker_rows,
    prefix_waves,pulse,exact_species,factorial_ruler,root_floor,profile_from_flicker,signed_divisors)
from verify_unlifted_pair_wave import log_ratio,SCALE


def shift_counts(n,k,H):
    S=2*n-H
    B=S//4+1
    M=(S-2*(B-1))//k+1
    a=[1]
    for m in [B,B]+[M]*k:
        stride=[0]*(len(a)+m-1)
        value=0
        for i in range(len(stride)):
            if i<len(a):
                value+=a[i]
            if i>=m:
                value-=a[i-m]
            stride[i]=value
        a=stride
    assert len(a)<=S+1 and sum(a)==B*B*prod([M]*k) and a==a[::-1]
    return a+[0]*(S+1-len(a)),[B,B]+[M]*k


def check(n,bank,ws,limits,unit,stats):
    L=n*n
    k,f,m=factorial_ruler(n)
    assert f+m==n
    l,h=log_ratio(f,1)
    s,t=log_ratio(n,f)
    loglo,loghi=l+s,h+t
    W=max(w for w in ws if w<=n)
    H=W*(n//W)
    assert n<=2*H and H<=n
    w,axes=shift_counts(n,k,H)
    normalization=H*sum(w)
    rows=proper_flicker_rows(n,bank)
    signals=[]
    cases=Counter()
    examples={}
    for x,src in rows.items():
        pf=profile_from_flicker(x,src)
        if pf[-1][0]>n or len(pf)%2!=1 or len(pf)<3 or any(v!=1 for p,v in pf):
            continue
        assert [p for p,v in pf]==src
        q=src[0]
        j=(len(src)-1)//2
        pivots=signed_divisors(src[1:],n)
        # Pivot cost uses no pulse above the square cutoff.
        cuts=[(d,u) for d,u in pivots if q*d>n]
        score=sum(u for d,u in cuts)
        assert score==sum(u for d,u in signed_divisors(src,n))
        if j==1:
            assert score==-2
        signals.append((x-L-1,j,q,-score))
        cases[j]+=1
        if j not in examples and cuts:
            d=cuts[0][0]
            assert pulse(q*d,x) and profile(x,bank)==pf
            examples[j]=dict(q=q,d=d,grid=grid(x,W,q*d),address=x,profile=pf,
                             score=score,species=exact_species(pf))
    result=[]
    for r,J in [(11,4),(13,5),(12,5),(16,6),(15,6),(19,7)]:
        y=root_floor(n,r)
        lim,avg=[v['combined'][str(J)] for v in limits[str(r)]]
        xvals=[0]*(2*n)
        columns=Counter()
        detached=0
        for index,j,q,net in signals:
            if q>y and j<J:
                xvals[index]=net
                columns[2*j+1]+=net
                detached+=abs(net)
        v=sum(xvals[:H])
        win=lost=weight=0
        high=low=v
        best=worst=0
        for i,num in enumerate(w):
            if i:
                v+=xvals[H+i-1]-xvals[i-1]
            if high<v:
                high,best=v,i
            if low>v:
                low,worst=v,i
            weight+=num*v
            if min(loglo*v,loghi*v)*unit>lim*SCALE*H:
                win+=1
            if max(loglo*v,loghi*v)*unit<=lim*SCALE*H:
                lost+=1
        assert win+lost<=len(w)
        stats['shifts_by_policy']+=len(w)
        stats['unresolved_by_rounding']+=len(w)-win-lost
        def price(x,z):
            return [min(loglo*x,loghi*x)//z,-(-max(loglo*x,loghi*x)//z)]
        def location(i):
            start=L+1+i
            assert L<start and start+H-1<=L+2*n
            return [i,start,start//W,start%W]
        result.append(dict(r=r,J=J,y=y,columns=columns,EFT_ON=sum(xvals),EFT_OFF=detached,
              best=location(best),worst=location(worst),clip_max=price(high,H),clip_min=price(low,H),
              crossed_threshold=lim,above_crossed=win,clips=len(w),mean=price(weight,normalization),
              stationary_threshold=avg,mean_above=min(loglo*weight,loghi*weight)*unit>avg*SCALE*normalization))
    stats['odd_proper_rows']+=len(signals)
    return dict(N=n,W=W,H=H,ruler=[k,f,m],axes=axes,multiplicity=sum(w),cases=cases,examples=examples,tests=result)


def main():
    ns=[6,30,210,512,999,2310,20887,117091,510510]
    data=json.loads((HERE/'interior_mark_receipt.json').read_text())
    bank=source_bank(max(ns))
    waves=prefix_waves()
    stats=Counter()
    frames=[check(n,bank,waves,data['prices'],data['unit'],stats) for n in ns]
    unresolved=stats.pop("unresolved_by_rounding")
    out=dict(all_checks_ok=True,unresolved_by_rounding=unresolved,native_operator_receipts=stats,frames=frames,scale=SCALE,threshold_scale=data['unit'],
        operator_map=dict(on='Signed sum of physical odd pivot crossings after the root bank',
           off='Absolute costs of the very same row scores, dropping the signs before addition',
           lean=['interior_odd_physical','interior_nine_saving','shadow_divisor_weight_pivot'],
           warning='Thresholds apply to limiting bounds. Neither a miss nor a hit settles an individual finite shell.'))
    (HERE/'interior_selection_receipt.json').write_text(json.dumps(out,indent=1,sort_keys=True)+'\n')
    for v in frames[-1]['tests']:
        print(v['r'],v['J'],v['clip_min'],v['clip_max'],v['mean'],v['above_crossed'],v['mean_above'])
    print(stats)

if __name__=='__main__':
    main()
