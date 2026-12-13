#!/usr/bin/env python3
"""Read the two greatest proper sources on one physical row, before splitting odd ranks."""
from collections import Counter
from itertools import accumulate,combinations
from math import prod
import json
from verify_inside_triples import (HERE,source_bank,prefix_waves,proper_flicker_rows,
    signed_divisors,pulse,grid,profile_from_flicker,factorial_ruler,log_ratio,
    shift_counts,SCALE,root_floor,adversarial,profile)
from verify_inside_transfer import multiplier,FAC
from verify_inside_columns import cuts,partitions

def read(n,src,count):
    k=len(src)
    p,r=src[-1],src[-2]
    x=prod(src)
    assert n*n<x<(n+1)*(n+1) and n>=p>r and k>=3
    assert n*n<prod([p]*k) and n<prod([r]*(k-1))
    assert (n*n)*(n*n)<prod([p*r]*k)
    if k<=13 and k%2==0:
        d=n//(p*r)
        assert d*d*d<n*n
    direct=signed_divisors(src,n)
    val=-sum(g for _,g in direct)
    base=src[:-2]
    terms=[]
    lost=[]
    sizes=[]
    for a in (p,r):
        rest=[q for q in src if q!=a]
        hits=signed_divisors(rest,n//a)
        h=sum(g for _,g in hits)
        assert h==-sum(g for d,g in direct if pulse(a,d))
        unmarked=sum(g for d,g in direct if not pulse(a,d))
        assert h==unmarked+val
        if k%2:
            assert 2*h==val
        if k<6:
            assert all(d==1 or d in rest or any(d==t*u for t,u in combinations(rest,2)) for d,g in hits)
            assert n*n<p*p*p*p*p and n<r*r*r*r
            d=n//a
            assert (d*d*d*d*d<n*n*n if a==p else d*d*d*d<n*n*n)
        if k<=19:
            v=(multiplier(k-1)-FAC)*unmarked
            if k%2 and k<14:
                assert 2*v==(FAC-multiplier(k-1))*val
                assert abs(v)+abs(FAC*val-v)==FAC*abs(val)
            lost.append(v)
        terms.append(h)
        sizes.append(len(hits))
    if k<=5:
        for j in (0,1):
            rest=[q for q in src if q!=src[-(1+j)]]
            products=[1]
            for q in rest:
                products.extend([t*q for t in products])
            col=0
            for mask,w in enumerate(products):
                if w<=n:
                    continue
                col+=(1-2*(mask.bit_count()%2))*FAC-cuts(mask.bit_count())[0]
                col-=sum(t for c,_,t in partitions(mask) if products[c]<=w//(n+1))
            assert col==lost[j]
            count['omitted_column_tests']+=1
    a,b=terms
    defect=sum(terms)-val
    corr=0 if p*r>n else sum(v for _,v in signed_divisors(base,n//(p*r)))
    assert defect==(-2*corr if k%2==0 else 0)
    if p*r>n:
        assert prod(base)<=n
    if k<=5:
        assert defect==0 and 2*b<=val<=2*a
        assert k!=4 or (p*r>n and (a,b) in [(0,0),(1,-1)])
        if k==5:
            short=sum(c*t<=n for c in [p,r] for t in base)+int(p*r<=n)
            assert val==8-2*short
        assert (val==2)==(k==3 or (k==5 and src[0]*p>n))
    if k<=19 and (p*r>n or k%2):
        assert sum(lost)==(FAC-multiplier(k-1))*val
    count['evaluated']+=1
    count['signed_subsets']+=len(direct)
    count['short_pivot_hits']+=sum(sizes)
    return a,b,val,defect

def test(row,bank,ws,cnt):
    n=row['N']
    W=max(w for w in ws if w<=n)
    H=W*(n//W)
    y=root_floor(n,19)
    t,f,h=factorial_ruler(n)
    assert (W,H,y)==(row['W'],row['H'],row['y']) and f+h==n
    weights,axes=shift_counts(n,t,H)
    cum=[0]+list(accumulate(weights))
    lo,hi=log_ratio(f,1)
    l,u=log_ratio(n,f)
    den=cum[-1]*H
    def norm(z):
        a,b=z*(lo+l),z*(hi+u)
        return [min(a,b)//den,-(-max(a,b)//den)]
    mass=Counter()
    nrows=Counter()
    examples={}
    for x,src in proper_flicker_rows(n,bank).items():
        if src[0]<=y or prod(src)!=x:
            continue
        v=x-n*n-1
        m=cum[min(v+1,len(weights))]-cum[max(0,v+1-H)]
        a,b,val,defect=read(n,src,cnt)
        k=len(src)
        if k<=5:
            key='short_'+str(k)
            mass['Y35']+=m*(a+b)
            mass['largest_only']+=m*2*a
            mass['second_only']+=m*2*b
            mass['drop_star']+=m*(a+b)*int(k!=5 or val!=2)
            mass['separate_abs']+=m*(abs(a)+abs(b))
            mass['joint_abs']+=m*abs(a+b)
            if k==4 and a:
                key='four_cancel'
            if k==5 and val==2:
                key='five_star'
        else:
            key='higher_corrected' if defect else 'higher_exact'
        if k<14:
            mass['Y']+=m*(a+b-defect)
            mass['without_correction']+=m*(a+b)
            mass['abs_correction']+=m*abs(defect)
        nrows[key]+=1
        if key not in examples:
            p,r=src[-1],src[-2]
            assert profile(x,bank)==profile_from_flicker(x,src)
            examples[key]=dict(x=x,labels=src,grid_p=grid(x,W,p),grid_r=grid(x,W,r),
                limits=[n//p,n//r],terms=[a,b],direct=val,defect=defect)
    assert norm(mass['Y35'])==row['EFT_ON']['Y35'] and norm(mass['drop_star'])==row['EFT_OFF']['Y35']
    assert norm(mass['Y'])==row['EFT_ON']['Y']
    for key in ('Y','Y35','drop_star'):
        mass[key]+=0
    return dict(N=n,W=W,H=H,y=y,counts=nrows,normalized={k:norm(z) for k,z in mass.items()},examples=examples)

def main():
    ref=json.loads((HERE/'inside_triples_receipt.json').read_text())
    ns=[z['N'] for z in ref['shells']]
    bank=source_bank(max(ns))
    ws=prefix_waves()
    cnt=Counter()
    out=[]
    for row in ref['shells']:
        got=test(row,bank,ws,cnt)
        print(row['N'],got['normalized']['Y35'],got['counts'],flush=True)
        out.append(got)
    high=Counter()
    for v in adversarial(Counter()):
        read(v['N'],[p for p,_ in v['profile']],high)
    receipt=dict(all_checks_ok=True,unit=SCALE,shells=out,native_operator_receipts=cnt,
        constructed=high,operator_map=dict(
        lean=['sharpFrontierSources','odd_full_shadow_midpoint_peel','inside_two_pivot_read',
              'inside_two_pivot_limits','free_column_sum','inside_leave_one'],
        code='proper_flicker_rows -> ordered factor profile -> two source-specific quotient shadows',
        independent='Compare with unpaired subset signs and three-factor receipt on the same contained shifts.',
        EFT_ON='Sum both source reads before absolute value. Keep every star credit.',
        EFT_OFF='Separate their absolute costs, duplicate each single pivot, and separately suppress the star credit.'))
    (HERE/'two_pivots_receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=1)+'\n')

if __name__=='__main__':
    main()
