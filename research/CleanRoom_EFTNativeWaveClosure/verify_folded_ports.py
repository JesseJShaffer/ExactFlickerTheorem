#!/usr/bin/env python3
"""Reconstruct the full price from the two prefix endpoints, including repeats."""
from array import array
from bisect import bisect_right
from collections import Counter
from itertools import accumulate
from math import isqrt,prod
import json
from verify_rung_pair import (HERE,times,SCALE,grid,pulse,profile,source_bank,prefix_waves,
    log_ratio,shift_counts,root_floor,factorial_ruler,proper_flicker_rows)
from verify_pivot_boundary import signed_divisors

def prefix_data(n,bank):
    first=[0,1]
    signs=[0,1]
    for x in range(2,n+1):
        for p in bank:
            if p*p>x:
                p=x
                break
            if pulse(p,x):
                break
        assert pulse(p,x)
        v=x//p
        first.append(p)
        signs.append(0 if first[v]==p else -signs[v])
    return first,signs

def scan(n,bank,first,signs,stats):
    k,f,h=factorial_ruler(n)
    W=max(w for w in prefix_waves() if w<=n)
    H=n//W*W
    L=n*n
    U=L+2*n
    end=root_floor(times(U,3),5)
    all_end=root_floor(times(U,2),3)
    low=root_floor(times(n,7),6)
    y=root_floor(n,19)
    shifts,_=shift_counts(n,k,H)
    cum=[0]+list(accumulate(shifts))
    lo,hi=log_ratio(f,1)
    log_l,log_u=log_ratio(n,f)
    def norm(x):
        d=H*cum[-1]
        a=x*(lo+log_l)
        b=x*(hi+log_u)
        ans=[min(a,b)//d,-(-max(a,b)//d)]
        assert ans[1]-ans[0]<10000
        return ans
    size=2*n
    def ledger():
        return array('i',[0])*size
    base=ledger()
    debit=ledger()
    extra=ledger()
    top=ledger()
    no_credit=ledger()
    ycut=ledger()
    all_y=ledger()
    left=ledger()
    raw=Counter()
    examples={}
    for m in range(1,n+1):
        if signs[m]:
            for v in range(L//m+1,U//m+1):
                base[m*v-L-1]+=signs[m]
    for q in bank[:bisect_right(bank,root_floor(U,3))]:
        for m in range(max(q,n//q+1),isqrt(U//q)+1):
            if first[m]<q:
                continue
            D=q*m
            assert n<D<=all_end and m<=n
            s=signs[m] if first[m]>q else 0
            for b in range(max(m,L//D+1),min(n,U//D)+1):
                if first[b]<q:
                    continue
                x=D*b
                i=x-L-1
                t=signs[b] if first[b]>q and b!=m else 0
                charge=s+t
                assert pulse(q,x) and pulse(m,x) and pulse(b,x) and n<q*b
                assert b<=L//D+2 and D*D<=q*x
                if charge>0:
                    assert m>=q*q and times(q,5)<x and times(D,5)<times(x,3)
                stats['pairs']+=1
                if b==m:
                    stats['diagonal']+=1
                if first[m]==q or first[b]==q:
                    stats['repeat_of_first']+=1
                if s*t<0:
                    stats['opposite']+=1
                if D<=end:
                    debit[i]+=charge
                    left[i]+=s*(1+int(b!=m))
                    no_credit[i]+=max(0,s)+max(0,t)
                    if D>low:
                        top[i]+=charge
                else:
                    assert charge<=0
                    extra[i]-=charge
                mass=cum[min(i+1,len(shifts))]-cum[max(0,i+1-H)]
                raw['abs']+=mass*(abs(s)+abs(t))
                raw['net_abs']+=mass*abs(charge)
                raw['cost']+=mass*max(0,charge)
                raw['gain']+=mass*max(0,-charge)
                if q>y and s and t and charge and b!=m:
                    a1=profile(m,bank)
                    a2=profile(b,bank)
                    if len(a1)+len(a2)+1<14 and set(a1).isdisjoint(a2):
                        all_y[i]-=charge
                        if D<=end:
                            ycut[i]-=charge
                for key,on in [('debit',charge>0),('opposite',s*t<0),
                        ('late',D>end and charge<0),('diagonal',b==m and s),
                        ('repeated',first[m]==q and t)]:
                    if on and key not in examples:
                        examples[key]=dict(x=x,q=q,m=m,b=b,D=D,fees=[s,t],
                            profile=profile(x,bank),coordinates={p:grid(x,W,p) for p in (q,m,b,D)})
    # Independent converse on every row, including all exponents.
    rows=proper_flicker_rows(n,bank)
    whole=ledger()
    prices=ledger()
    ablated=ledger()
    short=ledger()
    lean_left=ledger()
    for i in range(size):
        x=L+i+1
        src=rows.get(x,())
        whole[i]=int(not src)
        if src:
            shadow=sum(s for _,s in signed_divisors(src,n))
            assert shadow==base[i]
            ref=-shadow if src[0]>y and len(src)<14 and prod(src)==x else 0
            assert all_y[i]==ref and ycut[i]<=ref
        prices[i]=base[i]-debit[i]
        assert prices[i]+extra[i]==whole[i] and extra[i]>=0,(n,x,src,prices[i],extra[i])
        short[i]=prices[i]+top[i]
        if short[i]>whole[i]:
            stats['too_short_overclaims']+=1
        ablated[i]=base[i]-no_credit[i]
        assert ablated[i]<=prices[i]
        lean_left[i]=base[i]-left[i]
        if lean_left[i]>whole[i]:
            stats['one_side_overclaims']+=1
        if not src:
            assert prices[i]==1
    stats['physical_addresses']+=size
    stats['shifts']+=len(shifts)
    values={}
    for key,a in [('exact',whole),('base',base),('fold',prices),('missed',extra),
          ('unsigned_debit',ablated),('single_side',lean_left),('Ycut',ycut),('Yexact',all_y),
          ('below_7_6',short)]:
        s=sum(a[:H])
        amax=amin=s
        agg=ok=large=0
        for i,w in enumerate(shifts):
            if i:
                s+=a[H+i-1]-a[i-1]
            agg+=w*s
            ok+=int(s>0)
            large+=int(1000000*s*(lo+log_l)>3435*H*SCALE)
            amin=min(amin,s)
            amax=max(amax,s)
        values[key]=dict(least=amin,most=amax,positive=ok,above=large,scaled=norm(agg))
    print(n,{k:v['scaled'][0]//1000000 for k,v in values.items()},flush=True)
    return dict(N=n,W=W,H=H,head=y,Flog=[k,f,h],cut=end,entire=all_end,
        shifts=len(shifts),scores=values,paired={k:norm(v) for k,v in raw.items()},examples=examples)

def main():
    ns=[2,3,5,6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    first,signs=prefix_data(max(ns),bank)
    stats=Counter()
    r=[scan(n,bank,first,signs,stats) for n in ns]
    out=dict(native_operator_receipts=stats,shells=r,all_checks_ok=True,unit=SCALE,
        operator_map=dict(ON='first-source prefix product pair at the same address',
            OFF='unsigned debit, double smaller endpoint and cut below the proved range',
            check='proper_flicker_rows and explicit squarefree subsets, full shell'))
    (HERE/'folded_ports_receipt.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
