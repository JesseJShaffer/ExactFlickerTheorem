#!/usr/bin/env python3
"""Short squarefree labels and two nested head clears, with no primality test on the terminal."""
from array import array
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import prod
import json
from verify_pivot_boundary import (HERE,source_bank,prefix_waves,proper_flicker_rows,
    signed_divisors,pulse,grid,profile_from_flicker,factorial_ruler,log_ratio,
    shift_counts,SCALE,root_floor,profile)

def label_sets(bank,y,n):
    def walk(m,i,src):
        yield m,src
        for j in range(i,bisect_right(bank,n//m)):
            yield from walk(m*bank[j],j+1,src+(bank[j],))
    yield from walk(1,bisect_right(bank,y),())

def scan(n,bank,ws,cnt):
    k,f,r0=factorial_ruler(n)
    W=max(w for w in ws if w<=n)
    H=n//W*W
    L=n*n
    U=L+2*n
    y=root_floor(n,19)
    weights,_=shift_counts(n,k,H)
    cum=[0]+list(accumulate(weights))
    def freq(x):
        i=x-L-1
        return cum[min(i+1,len(weights))]-cum[max(0,i+1-H)]
    la,lb=log_ratio(f,1)
    lc,ld=log_ratio(n,f)
    def norm(v):
        x,z=v*(la+lc),v*(lb+ld)
        den=H*cum[-1]
        return [min(x,z)//den,-(-max(x,z)//den)]
    by_rank=Counter()
    samples={}
    total=Counter()
    marked=array('i',[0])*(2*n)
    lost=array('i',[0])*(2*n)
    signed=array('i',[0])*(2*n)
    projected=array('i',[0])*(2*n)
    roots={i:root_floor(U-1,i+2) for i in range(1,21)}
    short=bank[:bisect_right(bank,roots[1])]
    small=bank[:bisect_right(bank,y)]
    @lru_cache(maxsize=131072)
    def first(u):
        for p in short:
            if pulse(p,u):
                return p
        return roots[1]+1
    for m,t in label_sets(bank,y,n):
        j=len(t)
        fee=1-2*(j%2)
        start=L//m+1
        stop=U//m
        for u in range(start,stop+1):
            if all(not pulse(p,u) for p in small):
                signed[m*u-L-1]+=fee
        if not j:
            continue
        lo=max(y,n//m)
        hi=min(t[0]-1,roots[j])
        if hi<=lo:
            continue
        assert n<m*m and prod([n]*j)<prod([m]*(j+1))
        cnt['short_labels']+=1
        seen=set()
        for u in range(start,stop+1):
            q=first(u)
            if not lo<q<=hi:
                continue
            x=m*u
            i=x-L-1
            b=u//q
            assert pulse(q,u) and q not in t and q<=b<=n and q*m>n and q*b>n
            assert q<min(t) and prod([q]*(j+2))<x and m*q*b==x
            assert q not in seen or q==2
            assert q==2 or not pulse(2,b)
            seen.add(q)
            cnt['first_hits']+=1
            marked[i]-=fee
            wt=freq(x)
            by_rank[j]-=fee*wt
            if j%2 and j>3:
                lost[i]+=1
            if j%2 and j>1:
                projected[i]+=1
            if j>=5:
                assert prod([n]*5)<prod([m]*6) and prod([q]*7)<x
            if j>=2:
                assert n*n<m*m*m
            if j==1 and m*m*m<=L:
                total['protected_small_label']+=wt
            if j not in samples:
                samples[j]=dict(x=x,W=W,mark=m,labels=t,thresholds=[lo,hi],
                           q=q,u=u,b=b,mark_grid=grid(x,W,m),hit_grid=grid(x,W,q))
    # Independent row order. Never use the full terminal profile in the price.
    raw=proper_flicker_rows(n,bank)
    count=Counter()
    for i,(s,c) in enumerate(zip(signed,marked)):
        x=L+i+1
        t=raw.get(x,())
        expected=int(not t)
        assert s+c==expected
        if t and t[0]<=y:
            assert s==c==0
        if t and t[0]>y:
            q=t[0]
            rows=signed_divisors(t[1:],n)
            assert c==-sum(mu for m,mu in rows if n<q*m)
            if c:
                tag='complete' if prod(t)==x else 'repeat'
                count[tag]+=1
                total[tag]+=freq(x)*c
                if tag=='complete' and len(t)==5 and n<t[0]*t[-1]:
                    assert c==2
                    total['positive_quintets']+=freq(x)*c
                if tag=='repeat' and 'repeat' not in samples:
                    assert profile_from_flicker(x,t)==profile(x,bank)
                    samples['repeat']=dict(x=x,profile=profile(x,bank),q=q,grid=grid(x,W,q),correction=c)
        assert 0<=lost[i]<=projected[i]
    cnt['address_checks']+=2*n
    for j,v in by_rank.items():
        total['correction']+=v
        if j%2==0 or j==1:
            total['one']+=v
        if j%2==0 or j<=3:
            total['three']+=v
    assert total['complete']+total['repeat']==total['correction']
    total['without_stars']=total['correction']-total['positive_quintets']
    sums=[sum(a[:H]) for a in (signed,marked,lost,projected)]
    worst=[2*n]*3
    best=[-2*n]*3
    pos=[0]*3
    for i in range(2*n-H+1):
        if i:
            for z,a in enumerate((signed,marked,lost,projected)):
                sums[z]+=a[i+H-1]-a[i-1]
        t,m,g,b=sums
        for z,h in enumerate((t+m-b,t+m-g,t+m)):
            worst[z]=min(worst[z],h)
            best[z]=max(best[z],h)
            pos[z]+=h>0
        total['T']+=weights[i]*t
        total['floor']+=weights[i]*(t+m-g)
        total['exact']+=weights[i]*(t+m)
    assert total['floor']==total['T']+total['three'] and total['exact']==total['T']+total['correction']
    return dict(N=n,W=W,H=H,y=y,ruler=[k,f,r0],shifts=len(weights),counts=count,
        ports={str(j):norm(v) for j,v in by_rank.items()},results={j:norm(v) for j,v in total.items()},
        min_by_policy=worst,max_by_policy=best,positive=pos,examples={str(j):z for j,z in samples.items()})

def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    ws=prefix_waves()
    cnt=Counter()
    out=[]
    for n in ns:
        z=scan(n,bank,ws,cnt)
        print(n,z['min_by_policy'],z['positive'],flush=True)
        out.append(z)
    r=dict(all_checks_ok=True,native_operator_receipts=cnt,unit=SCALE,shells=out,
        evidence_class='finite pointwise and all permitted shifts, no inferred asymptotic',
        policies=['positive label rank 1 only','positive label ranks 1 and 3','full exact score'],
        operator_map=dict(lean=['sharpFrontierSources','properResidualHit','fullShadowLow',
            'pivotEdge','edge_charge_balance','pivot_band_complete','port_signed_row','port_cube_wall'],
            code='label_sets -> quotient rows -> first -> two nested clear flags',
            independent='square-cutoff inverse Flicker shadow, full signed subsets and distinct first owners',
            EFT_ON='charge one member of the first-hit band. Retain ranks 1 and 3 or every positive rank.',
            EFT_OFF='keep just positive rank 1, or suppress the two matched positive quintet faces'))
    (HERE/'pivot_ports_receipt.json').write_text(json.dumps(r,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
