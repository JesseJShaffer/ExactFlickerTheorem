#!/usr/bin/env python3
"""Small-axis semiprime incidences and the unpaid physical charge."""
from collections import Counter
from math import factorial
import json
from verify_harmonic_pivots import (HERE,pulse,source_bank,proper_flicker_rows,profile_from_flicker,
    grid,factorial_ruler,prefix_waves,signed_divisors,times)
def ruler_check(stats):
    z=factorial(129)
    h=[0]
    for i in range(1,130):
        h.append(h[-1]+z//i)
    for a in range(1,65):
        assert h[2*a]-h[a]<=z
        for p in range(1,129//(a+1)+1):
            assert 0<=h[p*a]-h[a]<=h[p*(a+1)]-h[a+1]
            stats['center_steps']+=1
    for a in range(1,65):
        for p in range(1,129//a+1):
            for q in range(1,129//(p*a)+1):
                assert h[p*a]+h[q*a]-2*h[a]<=h[p*q*a]-h[a]
                stats['center_products']+=1
def clip(n,bank,ws,stats):
    W=max(w for w in ws if w<=n)
    L=n*n
    B=factorial(n) if n<=512 else times(n,3)
    Z=B*n
    scale=Z*L
    g=[0]+[d*sum(Z//(d*j)-B for j in range(1,n//d+1)) for d in range(1,n+1)]
    rows=proper_flicker_rows(n,bank)
    total=low=low_pos=all2=prime=direct=0
    hits=Counter()
    seen=Counter()
    sample={}
    for x in range(L+1,L+2*n+1):
        u=min(x-L,L+2*n-x)
        S=rows.get(x,())
        raw=sum(s*g[m] for m,s in signed_divisors(S,n))
        direct+=raw*u
        if not S:
            assert raw==g[1]
            prime+=u
            continue
        total+=raw*u
        pf=profile_from_flicker(x,S)
        rank=len(pf)
        if any(e>1 for p,e in pf):
            continue
        if 3<=rank<=13 and (rank%2 or rank==4):
            low+=raw*u
            low_pos+=max(0,raw)*u
        if rank==2:
            q,r=pf[0][0],pf[1][0]
            assert S==[q] and r>n and q*r==x and raw==g[1]-g[q]
            all2+=raw*u
            hits[q]+=u
            seen[q]+=1
            if not sample or q<sample['q']:
                sample=dict(x=x,grid=grid(x,W,q),q=q,r=r,raw=raw,weight=u)
    assert total+prime*g[1]==direct
    b=max(1,(n.bit_length()-1)//6)
    D=1<<b
    checks=[]
    for a in (1,2,4,6,8,10):
        t=1<<a
        if t>n:
            continue
        head=[q for q in bank if q<=t]
        # The 32-fold prefix is indexed by the very same bank.
        mass=0
        for i in range(1,32*t+1):
            mass+=sum(g[1]-g[q] for q in head if pulse(q,i))
        assert mass==sum((g[1]-g[q])*(32*t//q) for q in head)
        assert mass<=32*t*((a+5)*Z+len(head)*n)
        on=off=exterior=0
        active=[p for p in bank if p<=D]
        for q in head:
            clear=0
            for v in range(L//q+1,(L+2*n)//q+1):
                if all(not pulse(p,v) for p in active):
                    clear+=1
            assert seen[q]<=clear
            assert clear*q*(2+b) <= 4*n+q*(2+b)*times(D,4)
            stats['clipped_fibres']+=1
            on+=hits[q]*(g[1]-g[q])
            off+=hits[q]*g[1]
            exterior+=clear*(g[1]-g[q])
        assert 0<=on<=off and on<=n*exterior
        assert total-low_pos-on<=total-low-on
        checks.append(dict(a=a,b=b,ON=on,OFF=off,weighted_head=sum(hits[q] for q in head),
          drop_signed_low=total-low-on,remaining=total-low_pos-on,clear_full=exterior,ruler_mass=mass))
    stats['addresses']+=2*n
    stats['stages']+=len(checks)
    stats['exterior']+=sum(seen.values())
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=scale,Z=Z,example=sample,
        signed=total,low=low,positive_low=low_pos,semiprimes=all2,prime=prime,head=checks)
def main():
    ns=[6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    ws=prefix_waves()
    stats=Counter()
    ruler_check(stats)
    scales=[]
    for k in (1,2,3,4,10,100):
        for a in (100,101,128,256,512,1000):
            b=9*a*k
            j=40*a*k-a-4*b
            assert j>=a*k+8 and (1<<j)>=256*a*k
            assert 4*32*(a+5)*(2*256+9)<=31*9*256*a
            scales.append([a,b,40*a*k,k,j])
    stats['power_scales']=len(scales)
    shells=[clip(n,bank,ws,stats) for n in ns]
    out=dict(shells=shells,all_checks_ok=True,scales=scales,native_operator_receipts=stats,
      operators=dict(ON='single proper strike price C(1)-C(q) on the semiprime',OFF='unpaired C(1) on same semiprime',
        verification='full support rays, depth recovery, cofactor clears and independent 32-fold prefix totals'))
    (HERE/'harmonic_semiprime_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(dict(stats))
if __name__=='__main__':
    main()
