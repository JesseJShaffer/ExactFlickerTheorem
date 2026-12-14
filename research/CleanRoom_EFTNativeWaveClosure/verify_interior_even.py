#!/usr/bin/env python3
"""Test a common even face for two adjacent odd prime-source ranks."""
from collections import Counter
from itertools import combinations
from math import comb,prod,isqrt
from fractions import Fraction as Q
import json
import verify_interior_mark as marks
from verify_interior_mark import (HERE,TICK,R,DEN,mark_cost,level,source_bank,proper_flicker_rows,
    profile_from_flicker,prefix_waves,grid,factorial_ruler,exact_species,pulse,envelope,ceildiv)
from verify_interior_head import signed_divisors,root_floor,profile


def certify(n,src,stats,tag):
    k=len(src)
    j=k//2
    h=j+j%2
    x=prod(src)
    assert k==2*j+1 and n*n<x<(n+1)*(n+1) and max(src)<=n
    counts=[sum(prod(f)<=n for f in combinations(src,i)) for i in range(k+1)]
    assert all(counts[i]+counts[k-i]==comb(k,i) for i in range(j+1))
    assert all((i+1)*counts[i+1]<=(k-i)*counts[i] for i in range(k))
    val=sum((1-2*(i%2))*a for i,a in enumerate(counts))
    assert val==sum(mu for d,mu in signed_divisors(src,n))
    assert val==sum(mu for d,mu in signed_divisors(src[1:],n) if src[0]*d>n)
    b=comb(2*j,j)
    large=counts[j+1]
    assert 2*large<=comb(k,j)
    assert large<=comb(k-1,j-1)
    stats[tag+"_intersecting"]+=1
    if j%2:
        assert val<=2*large-b
    else:
        assert val<=b-2*(large-counts[j+2])
    assert (2*h-1)*val<=(2*h-2)*counts[h]
    num,den=(h-2,h-1) if h>=4 else (3,5)
    assert den*val<=num*counts[h]
    if val>0:
        stats[tag+'_positive']+=1
    if val<0:
        stats[tag+'_negative']+=1
    stats[tag+'_rows']+=1
    return val,counts


def adversarial(stats):
    # All primes other than the largest lie very near A. For the last
    # choose either the same band or the first prime just above A*A*A.
    # This constructs physical shell rows of either sign without walking
    # through the other addresses of a hundred-digit shell.
    out=[]
    for A in (500,2000,8000):
        high=A*A*A
        banks=source_bank(isqrt(2*high)+2)
        little=[p for p in banks if A<p<A+A//3]
        b=high+1
        while any(pulse(p,b) for p in banks if p*p<=b):
            b+=1
        assert b<2*high
        assert profile(b,banks)==[(b,1)]
        for j in range(2,9):
            for i in (0,1):
                src=little[:2*j]+[b if i else little[2*j]]
                x=prod(src)
                n=isqrt(x)
                h=j+j%2
                y=root_floor(n,19)
                assert y>=2 and src[0]>y and all(pulse(p,x) for p in src)
                prof=profile_from_flicker(x,src)
                assert prof==[(p,1) for p in src]
                val,counts=certify(n,src,stats,'constructed')
                # Check the extremal subsets, then the binomial formula.
                lim=j+i
                assert prod(src[-lim-1:-1])<=n<prod(src[:lim+1])
                assert src[-1]*prod(src[-(j-i):-1])<=n<src[-1]*prod(src[:j-i])
                assert val==2*(1-2*(lim%2))*comb(2*j-1,lim)
                W=1
                for p in banks:
                    if W*p>n:
                        break
                    W*=p
                d=prod(src[:h])
                out.append(dict(N=n,x=x,profile=prof,grid=grid(x,W,d),W=W,lift=d,head=y,
                    factorial=factorial_ruler(n),species=exact_species(prof),h=h,j=j,stretch=i,
                    score=val,by_layer=counts))
    return out


def physical(stats):
    ns=(6,30,91,210,512,999,2310,20887,117091,510510)
    bank=source_bank(max(ns))
    ws=prefix_waves()
    records=[]
    for n in ns:
        W=max(w for w in ws if w<=n)
        grouped={}
        samples={}
        for x,src in proper_flicker_rows(n,bank).items():
            if len(src)<3 or len(src)%2==0 or prod(src)!=x:
                continue
            f=profile_from_flicker(x,src)
            assert f==[(p,1) for p in src]
            score,v=certify(n,src,stats,'shell')
            j=len(src)//2
            h=j+j%2
            a=grouped.setdefault(h,Counter())
            a['rows']+=1
            a['signed']+=score
            a['positive']+=max(score,0)
            a['EFT_OFF']+=v[j]*(5 if j==4 else 9)
            a['before_intersection']+=(2*h-2)*v[h]
            num,den=(h-2,h-1) if h>=4 else (3,5)
            a['EFT_ON']+=num*v[h]
            key=str(j)+('+' if score>0 else '-' if score<0 else '0')
            if key not in samples:
                d=prod(src[:h])
                assert pulse(d,x) and profile(x,bank)==f
                samples[key]=dict(x=x,W=W,grid=grid(x,W,d),d=d,profile=f,score=score,layers=v)
        for h,a in grouped.items():
            assert a['positive']*(h-1 if h>=4 else 5)<=a['EFT_ON'] and 9*a['positive']<=a['EFT_OFF']
        records.append(dict(N=n,W=W,ruler=factorial_ruler(n),grouped=grouped,examples=samples))
    return records


def directed(stats):
    upper=json.loads((HERE/'interior_head_receipt.json').read_text())['caps']
    old=json.loads((HERE/'interior_mark_receipt.json').read_text())['prices']
    U,_,_=envelope(stats)
    marks.G3=U[R]-2*TICK
    results={}
    for r in range(9,21):
        size=r*DEN
        prev=[TICK]*(size+1)
        masses={}
        for h in range(1,r):
            cur=[0]*(size+1)
            for i in range(h*DEN+1,size+1):
                cur[i]=cur[i-1]+ceildiv(prev[i-DEN],i-1)
            if h%2==0:
                masses[h]=[cur[(i+1)*r]-cur[i*r] for i in range(DEN)]
            prev=cur
        policies=[]
        for op in (0,1):
            a=upper[str(r)][op]
            base=ceildiv(562*r*a['upper_mask'],1000)
            cost={}
            before={}
            for h,bins in masses.items():
                paid=0
                for i,mass in enumerate(bins):
                    if not mass:
                        continue
                    # Ranks 2h-1 and 2h+1 share an h-label short product.
                    # Keep the smaller number h-1 of opposite labels.
                    price,z,c=mark_cost(r,h-2,i,level(i,op),base)
                    paid+=mass*price
                    stats['shared_panel_checks']+=1
                before[h]=ceildiv((2*h-2)*paid,(2*h-1)*TICK)
                num,den=(h-2,h-1) if h>=4 else (3,5)
                cost[h]=ceildiv(num*paid,den*TICK)
                assert cost[h]<=before[h]
            entries={}
            for J in range(1,min(10,r),2):
                total=a['radius']+sum(v for h,v in cost.items() if h>J)
                if J>1:
                    comp=old[str(r)][op]['combined'][str(J)]
                    if total<comp:
                        stats['improvements']+=1
                else:
                    comp=None
                entries[J]=dict(EFT_ON=total,EFT_OFF=comp,before_intersection=a['radius']+sum(v for h,v in before.items() if h>J))
            policies.append(dict(whole=a['radius'],cost=cost,totals=entries))
        results[r]=policies
    return results


def main():
    stats=Counter()
    a=directed(stats)
    for j in (1,3,5,7,9):
        print(j,[min((v[t]['totals'][j]['EFT_ON'],r) for r,v in a.items() if j<r) for t in (0,1)],flush=True)
    big=adversarial(stats)
    rows=physical(stats)
    rec=dict(all_checks_ok=True,native_operator_receipts=stats,frames=rows,constructed=big,prices=a,
        unit=TICK,operator_map=dict(on='Common even short layer h, numerator in units of 1/(h-1) for h>=4 or 1/5 for h=2',
          off='Independent middle layer cost with factor 5/9 at rank nine, numerator in units of 1/9',
          path='First-owner prime bank and full squarefree Flicker source sets, shadow_divisor_weight_pivot and short_layer_mirror',
          limits='Constructed rows are individual addresses. Directed prices assume the two analytic transfer schedules.'))
    (HERE/'interior_even_receipt.json').write_text(json.dumps(rec,sort_keys=True,indent=1)+'\n')
    print(stats)

if __name__=='__main__':
    main()
