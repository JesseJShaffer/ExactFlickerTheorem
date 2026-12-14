#!/usr/bin/env python3
"""Shorten the smaller stride and pay the missing face using only smaller inverse pulses."""
from array import array
from collections import Counter
from itertools import accumulate
from math import prod
import json
from verify_folded_ports import (HERE,SCALE,times,root_floor,source_bank,proper_flicker_rows,
    prefix_data,factorial_ruler,prefix_waves,shift_counts,grid,profile,pulse,log_ratio,signed_divisors)

def ceil_root(u,v):
    return 1+root_floor(u-1,v)

def scan(n,bank,first,mu,stats):
    W=max(w for w in prefix_waves() if w<=n)
    H=n//W*W
    k,f,slot=factorial_ruler(n)
    assert f+slot==n
    L=n*n
    U=L+2*n
    y=root_floor(n,19)
    w,_=shift_counts(n,k,H)
    cm=[0]+list(accumulate(w))
    la,ha=log_ratio(f,1)
    lb,hb=log_ratio(n,f)
    def norm(v):
        lo=v*(la+lb)
        hi=v*(ha+hb)
        den=cm[-1]*H
        ans=[min(lo,hi)//den,-(-max(lo,hi)//den)]
        assert ans[1]-ans[0]<10000
        return ans
    def ledger():
        return array('i',[0])*(2*n)
    cuts={'5_9':ceil_root(times(U,5),9),'4_7':ceil_root(times(U,4),7),
        '7_12':ceil_root(times(U,7),12),'3_5':ceil_root(times(U,3),5)}
    panels={k:{name:ledger() for name in ('short','lost','flat','refund','Y','actual','pair')} for k in cuts}
    examples={}
    for key,A in cuts.items():
        assert times(A,9)>=times(U,5)
        tab=panels[key]
        for m in range(2,min(n,(U-1)//A)+1):
            p=first[m]
            r=m//p
            if r<=p or first[r]!=r or p*m<=A:
                continue
            assert m==p*r and mu[m]==1 and times(m,3)>A*A
            lo=max(A,L//m)
            for u in range(lo+1,U//m+1):
                i=m*u-L-1
                assert pulse(m,L+i+1)
                tab['flat'][i]+=1
                stats['collar_slots']+=1
                for d in bank:
                    if d*m>A:
                        tab['pair'][i]+=1
                        break
                    if pulse(d,u):
                        stats['earlier_release']+=1
                        break
                else:
                    raise AssertionError('missing bank')
    rows=proper_flicker_rows(n,bank)
    for i in range(2*n):
        x=L+i+1
        src=rows.get(x,())
        if not src:
            for key in cuts:
                panels[key]['short'][i]=1
                assert not panels[key]['flat'][i]
            continue
        q=src[0]
        shadow=sum(s for _,s in signed_divisors(src,n))
        complete=(q>y and 1<len(src)<14 and prod(src)==x)
        # Compute all signed least-source terms independently of the collar.
        marks=[]
        for m,s in signed_divisors(src[1:],n):
            if q*m<=n:
                continue
            u=x//m
            b=u//q
            D=min(q*m,u)
            assert q*b==u and max(m,b)<=n<D and D*D<=q*x
            marks.append((D,m,s))
        assert sum(s for D,m,s in marks)==shadow
        for key,A in cuts.items():
            tab=panels[key]
            missed=0
            left=0
            for D,m,s in marks:
                if D>A:
                    if s>0:
                        p=first[m]
                        r=m//p
                        assert q<p<r and first[r]==r and m*p>A and m*A<x
                        assert times(m,3)>A*A
                        missed+=1
                    left+=s
            assert left<=missed<=tab['pair'][i]<=tab['flat'][i]
            tab['lost'][i]=missed
            tab['refund'][i]=missed-left
            tab['short'][i]=left
            tab['actual'][i]=int(complete)*(-shadow)
            tab['Y'][i]=int(complete)*(left-shadow)
            assert tab['Y'][i]-tab['pair'][i]<=tab['actual'][i]
            if left>0 and key not in examples:
                D,m,s=next(row for row in marks if row[0]>A and row[2]>0)
                examples[key]=dict(x=x,q=q,m=m,b=x//(q*m),D=D,profile=profile(x,bank),
                    A=A,coords={p:grid(x,W,p) for p in (q,m,D)},overclaim=left,
                    paid=tab['pair'][i])
    stats['addresses']+=2*n
    stats['shifts']+=len(w)
    results={}
    for key,A in cuts.items():
        tab=panels[key]
        num=0
        low=H+1
        low_y=None
        over=0
        for i in range(2*n):
            over+=int(tab['short'][i]>int(L+1+i not in rows))
        p0=tab['short']
        p1=tab['pair']
        p2=tab['Y']
        ss=sum(p0[:H])-sum(p1[:H])
        sy=sum(p2[:H])-sum(p1[:H])
        for i in range(len(w)):
            if i:
                j=H+i-1
                change=p1[i-1]-p1[j]
                ss+=p0[j]-p0[i-1]+change
                sy+=p2[j]-p2[i-1]+change
            low=min(low,ss)
            low_y=sy if low_y is None else min(low_y,sy)
            num+=int(ss>0)
        vals=Counter()
        for i in range(2*n):
            freq=cm[min(i+1,len(w))]-cm[max(0,i+1-H)]
            for name,arr in tab.items():
                if arr[i]:
                    vals[name]+=freq*arr[i]
        results[key]=dict(A=A,min_floor=low,min_signed=low_y,positive=num,
            unchecked_overclaims=over,ticks={s:norm(vals[s]) for s in tab},
            floor=norm(vals['short']-vals['pair']),signed=norm(vals['Y']-vals['pair']),
            OFF=norm(vals['short']-vals['flat']))
    print(n,[(v['floor'][0]//1000000,v['signed'][0]//1000000,v['unchecked_overclaims']) for v in results.values()],flush=True)
    return dict(N=n,W=W,H=H,shifts=len(w),ruler=[k,f,slot],results=results,examples=examples)
def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    first,mu=prefix_data(max(ns),bank)
    cnt=Counter()
    r=[scan(n,bank,first,mu,cnt) for n in ns]
    out=dict(native_operator_receipts=cnt,shells=r,unit=SCALE,all_checks_ok=True,
        operator_map=dict(ON='one inverse pulse per earlier prime at cofactor u, d*m<=A',
            OFF='flat charge with no earlier-owner release',
            verification='full uncollapsed least-source boundary at every address'))
    (HERE/'port_collar_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
