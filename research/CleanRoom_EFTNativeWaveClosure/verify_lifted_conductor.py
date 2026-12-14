#!/usr/bin/env python3
"""Translated cofactor pulses and triangular conductor bounds for all phases on small grids."""
from math import factorial,prod
from collections import Counter
import json
from verify_tapered_shadow import (defect,source_bank,signed_divisors,HERE,grid,
    prefix_data,pulse,factorial_ruler)

def check():
    stats=Counter()
    examples=[]
    bank=source_bank(265721)
    first,_=prefix_data(265721,bank)
    def support(r):
        T=[]
        while r>1:
            p=first[r]
            if not T or T[-1]!=p:
                T.append(p)
            r//=p
        return T
    for q in (2,3,5,7,11,13):
        for n in range(2*q,5*q+1):
            h=n//q
            B=factorial(h)
            for L in range(q*h):
                gap=0
                whole=0
                price=0
                for r in range(1,h+1):
                    T=support(r)
                    faces=signed_divisors(T,r)
                    w=B*h//r-B
                    error=sum(s*defect(q*d,L,n) for d,s in faces)
                    money=sum(q*q*d*d for d,s in faces)
                    direct=sum(q*min(i,n+n-i)*prod(1-p*pulse(p,(L+i)//q) for p in T)
                              for i in range(1,2*n+1) if pulse(q,L+i))
                    assert direct-int(r==1)*n*n==error
                    assert 4*abs(error)<=money
                    gap+=w*error
                    whole+=w*direct
                    price+=w*money
                    stats['complete_ray_checks']+=1
                assert 864*abs(gap)<=216*price<=q*q*B*h*h*(29*h+468)
                assert whole==gap+B*(h-1)*n*n and 864*whole<=893*B*h*n*n
                stats['translated_clips']+=1
    for n in (30,91,210,511,512,2310,20887,30030,117091,510510,531441):
        Q=1
        while Q*Q*Q<n:
            Q*=2
        # Concentrate on sources around the cube seam and their lifted pure powers.
        E=Counter()
        for q in bank:
            if q>Q:
                break
            h=n//q
            B=factorial(n) if n<=512 else n*n*n
            price=0
            gap=0
            for r in range(1,h+1):
                T=support(r)
                faces=signed_divisors(T,r)
                w=B*h//r-B
                error=sum(s*defect(q*d,n*n,n) for d,s in faces)
                assert all(not pulse(4,d) and not pulse(9,d) for d,s in faces)
                money=sum(q*q*d*d for d,s in faces)
                assert 4*abs(error)<=money
                price+=w*money
                gap+=w*error
                E['EFT_OFF']+=w*2*q*q*r*r
                E['EFT_ON']+=w*money
                stats['conductor_checks']+=1
            assert 864*abs(gap)<=216*price<=q*q*B*h*h*(29*h+468)
            assert 864*(gap+B*(h-1)*n*n)<=893*B*h*n*n
            E['net_absolute']+=4*abs(gap)
        assert E['net_absolute']<=E['EFT_ON']<=E['EFT_OFF']
        examples.append(dict(N=n,ruler=factorial_ruler(n),totals=E,grid=grid(n*n+1,30,2)))
    # Integer comparison of the four band prices and the resulting thresholds.
    a=0
    margin=[]
    den=864*2198*1998*1798*1598
    for d in (2198,1998,1798,1598):
        a+=893*201*(den//(864*d))
        margin.append((1000*a+den-1)//den)
    assert margin[-1]<450
    report=dict(all_checks_ok=True,native_operator_receipts=stats,examples=examples,
        operators=dict(EFT_ON='Exact squarefree conductor subsets before triangle error',
          EFT_OFF='All divisors by twice the square, same translated q-ray and weight',
          source='placedRay, bPulse, phaseTriangle, conductor_exchange_total, cube_band_mass',
          prices_per_thousand=margin,scope='Exact translated tests and arithmetic comparison of asymptotic band bounds'))
    (HERE/'lifted_conductor_receipt.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    check()


