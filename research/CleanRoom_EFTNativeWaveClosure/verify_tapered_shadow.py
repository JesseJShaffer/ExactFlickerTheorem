#!/usr/bin/env python3
"""Two-shift supply on full prime-frontier rows, with exact integer taper weights."""
from collections import Counter
from math import prod
import json
from verify_port_collar import (HERE,times,pulse,grid,proper_flicker_rows,source_bank,
    signed_divisors,prefix_data,factorial_ruler,prefix_waves)
from verify_rotor_extended_pairs import profile_from_flicker

def bow(d,x):
    b=x-d*(x//d)
    return b*(d-b)

def defect(d,L,n):
    a=bow(d,L)+bow(d,L+n+n)-2*bow(d,L+n)
    assert a%2==0 and 2*abs(a)<=d*d
    return a//2

def audit_small(stats):
    for d in range(1,56):
        for L in range(d):
            for n in range(1,2*d+1):
                hits=sum((L+i+n)//d-(L+i)//d for i in range(n))
                assert defect(d,L,n)==d*hits-n*n
                stats['all_phases']+=1

def scan(n,first,sign,bank,widths,stats):
    k,f,h=factorial_ruler(n)
    w=max(t for t in widths if t<=n)
    L=n*n
    Z=times(n,4)
    scale=L*Z
    # The prefix weights are chosen before any destination reads.
    R=[0]
    for t in range(1,n+1):
        R.append(R[-1]+Z//t-Z//n)
    coef=[0]+[d*sum(Z//r-Z//n for r in range(d,n+1,d)) for d in range(1,n+1)]
    assert coef[1]==R[-1]>0
    mean=L*(Z-Z//n)
    total=0
    charge=0
    for r in range(1,n+1):
        sv=r
        support=[]
        while sv>1:
            p=first[sv]
            assert pulse(p,sv)
            if not support or support[-1]!=p:
                support.append(p)
            sv//=p
        terms=signed_divisors(support,r)
        assert sum(s for d,s in terms)==int(r==1)
        assert sum(d*d for d,s in terms)<=2*r*r
        err=sum(s*defect(d,L,n) for d,s in terms)
        assert 2*abs(err)<=r*r
        total+=(Z//r-Z//n)*err
        charge+=(Z//r-Z//n)*abs(err)
    assert 12*abs(total)<=12*charge<=Z*(n*n-1)
    independent=sum(sign[d]*coef[d]*(defect(d,L,n)+L)//d for d in range(1,n+1))
    assert independent==mean+total
    rows=proper_flicker_rows(n,bank)
    direct=0
    mass=Counter()
    depths=Counter()
    eg={}
    for i in range(1,2*n+1):
        weight=min(i,2*n-i)
        x=L+i
        S=rows.get(x,())
        value=sum(s*coef[d] for d,s in signed_divisors(S,n))
        direct+=weight*value
        if not S:
            assert value==coef[1]
            mass['prime']+=weight*value
            continue
        q=S[0]
        fee=0
        for m,s in signed_divisors(S[1:],n):
            bond=coef[m]-(coef[q*m] if q*m<=n else 0)
            assert bond>=0
            fee+=s*bond
            if s==1:
                mass['OFF_drop_odd']+=weight*bond
        assert fee==value
        mass['ON_same_source']+=weight*fee
        mass['positive_only']+=weight*max(fee,0)
        if n<300 or i in (1,n,2*n-1):
            analytic=sum((Z//r-Z//n)*prod(1-p*pulse(p,x) for p in S if pulse(p,r))
                for r in range(1,n+1))
            assert analytic==value
            stats['product_vs_subset']+=1
        factors=profile_from_flicker(x,S)
        j=sum(e for p,e in factors)
        depths[j]+=weight*fee
        if j in (2,3,4,5) and j not in eg and len(S)>=2:
            eg[j]=dict(x=x,sources=factors,grid={p:grid(x,w,p) for p in S},
                weight=weight,ticks=fee)
    assert direct==independent==mass['prime']+mass['ON_same_source']
    assert sum(depths.values())==mass['ON_same_source']
    floor=12*mean-Z*(L-1)
    assert floor>0 and 12*direct>=floor
    for key in ('ON_same_source','OFF_drop_odd','positive_only'):
        stats[key+'_below']+=int(12*mass[key]<floor)
    stats['addresses']+=2*n
    stats['conductors']+=n
    print(n,[(k,v*1000000//scale) for k,v in sorted(mass.items())],floor*1000000//(12*scale),flush=True)
    return dict(N=n,W=w,ruler=[k,f,h],ticks_per_unit=Z,prime_weight=coef[1],scale=scale,
        weighted_total=direct,nominal=mean,absolute_carry=charge,twice_six_floor=floor,
        comparison=mass,composite_by_depth=depths,examples=eg)

def main():
    ns=[2,3,4,5,6,30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    first,sign=prefix_data(max(ns),bank)
    stats=Counter()
    audit_small(stats)
    widths=prefix_waves()
    out=dict(all_checks_ok=True,native_operator_receipts=stats,
        operators=dict(ON='sum both signs after least-source pulse pairing',
          OFF='drop all odd partner products in the same least-source pairing',
          verification='full proper source rays vs independent triangular divisor projection and direct products',
          placement='x=N*N+1+i+j, 0<=i,j<N, clip width N, W phase and factorial slot separate'),
        shells=[scan(n,first,sign,bank,widths,stats) for n in ns])
    (HERE/'tapered_shadow_receipt.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
