#!/usr/bin/env python3
"""Retain the sign at the full head product, with every valuation restored."""
from bisect import bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
import json
from verify_euler_head import (SHELLS, HERE, source_bank, prefix_waves, grid, proper_flicker_rows,
    pulse, factorial_ruler, root_floor, power_cutoff, profile_from_flicker, profile, exact_species)


def shell(n,bank,stages,prev,counts):
    L=n*n
    q=prev['q']
    z=power_cutoff(n,9,20)
    W=max(w for w in stages if w<=n)
    y=root_floor(n,12)
    assert y==prev['y'] and z==prev['z'] and q==bank[bisect_right(bank,z)]
    rows=proper_flicker_rows(n,bank)
    c=Counter()
    net=Counter()
    slots=defaultdict(Counter)
    examples={}
    vlist=[0]*(2*n)
    for x,S in rows.items():
        if not y<S[0]<=z:
            continue
        T=S[bisect_right(S,z):]
        h=len(T)
        if h>=2 and T[0]*T[1]<=n:
            continue
        assert all(a*b>n for a,b in combinations(T,2))
        assert h<=3
        counts['no_short']+=1
        if h==1:
            continue
        factors=profile_from_flicker(x,S)
        small=[p for p,e in factors if p<q for _ in range(e)]
        future=[p for p,e in factors if q<=p for _ in range(e)]
        w=prod(small)
        v=prod(future)
        assert x==w*v and w>1 and y<min(small)<=z
        assert grid(x,W,w)==[x//W,x%W,v,0]
        if h==0:
            if v==1:
                label='smooth'
                assert w==x
            else:
                label='exterior'
                assert future==[v] and v>n and w<=n
        else:
            assert n<v and w<=n and all(a<=n for a in future)
            if h==3:
                assert future==T and w*w<=n
                label='distinct_three'
            elif future==T:
                label='distinct_two'
            else:
                assert h==2 and len(future)>=3
                assert pulse(prod(T),v)==1 and w*(v//prod(T))<=n
                label='two_with_repeat'
            if label!='distinct_two':
                assert w*q<=n and len(small)<=6
        if w<=n:
            k='long' if n<w*q else 'short'
            if k=='short':
                assert len(small)<=6
            slots[w][label]+=1
        else:
            k='beyond'
        assert label in ('smooth','exterior','distinct_two') or k=='short'
        debit=1-h
        c[(k,label)]+=1
        net[k]+=debit
        vlist[x-L-1]=debit
        if (k,label) not in examples:
            assert profile(x,bank)==factors
            examples[k,label]=dict(x=x,w=w,v=v,T=T,grid=grid(x,W,w),
                           factors=factors,species=exact_species(factors),price=debit)
        counts['nonzero']+=1
    # Independent generator over all allowed w, through the N frontier. Check the
    # unfiltered quotient before looking at the stored address and its species.
    medium=bank[bisect_right(bank,y):bisect_right(bank,z)]
    def words(base,i):
        for j in range(i,len(medium)):
            w=base*medium[j]
            if w>n:
                break
            yield w
            yield from words(w,j)
    seen=set()
    matched=Counter()
    for w in words(1,0):
        assert w not in seen
        seen.add(w)
        for v in range(1+L//w,n*(n+2)//w+1):
            x=w*v
            S=rows[x]
            if any(pulse(a,v) for a in S if a<=z):
                continue
            T=[a for a in S if a>z and pulse(a,v)]
            assert v>n
            if len(T)==0:
                matched[w,'exterior']+=1
            elif len(T)==2 and T[0]*T[1]==v:
                matched[w,'distinct_two']+=1
            counts['quotient_reads']+=1
        for label in ('exterior','distinct_two'):
            assert matched[w,label]==slots[w][label]
            counts['same_product_checks']+=1
    assert set(slots)<=seen
    assert sum(vlist)==sum(net.values())==prev['comparison']['full_net']
    t=prev['totals']
    assert t['V_zero_pairs']==sum(v*(1+int(label=='distinct_three')) for (k,label),v in c.items()
                                   if label not in ('smooth','exterior'))
    overlap=sum(min(t['exterior'],t['distinct_two']) for t in slots.values())
    return dict(N=n,y=y,z=z,q=q,W=W,ruler=factorial_ruler(n),net=net,
                tallies={'_'.join(k):v for k,v in c.items()},
                examples={'_'.join(k):v for k,v in examples.items()},
                common_w_cancellation=overlap,words=len(seen),net_total=sum(net.values()))


def main():
    data=json.loads((HERE/'pair_reserve_receipt.json').read_text())
    counts=Counter()
    bank=source_bank(max(SHELLS))
    stages=prefix_waves()
    frames=[]
    for f in data['frames']:
        v=shell(f['N'],bank,stages,f['windows']['270_12'],counts)
        frames.append(v)
        print(v['N'],v['net'],v['tallies'],v['common_w_cancellation'],flush=True)
    out=dict(all_checks_ok=True,native_operator_receipts=counts,frames=frames)
    (HERE/'long_future_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(counts)


if __name__=='__main__':
    main()
