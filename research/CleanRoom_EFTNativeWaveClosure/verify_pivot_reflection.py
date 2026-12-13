#!/usr/bin/env python3
"""Construct the signed rank contribution from the two sides of the prefix only."""
from bisect import bisect_right
from collections import Counter
from itertools import accumulate
from math import prod
import json
from verify_pivot_ports import (HERE,source_bank,prefix_waves,proper_flicker_rows,
    label_sets,root_floor,profile_from_flicker,pulse,grid,profile,
    shift_counts,log_ratio,SCALE,factorial_ruler)
from verify_pivot_boundary import signed_divisors

def replay(row,bank,stats):
    n=row['N']
    L=n*n
    U=L+n+n
    W=max(w for w in prefix_waves() if w<=n)
    y=root_floor(n,19)
    H=W*(n//W)
    assert (W,H,y)==(row['W'],row['H'],row['y'])
    k,f,h=factorial_ruler(n)
    weights,_=shift_counts(n,k,H)
    cum=[0]+list(accumulate(weights))
    a,b=log_ratio(f,1)
    c,d=log_ratio(n,f)
    def norm(z):
        s=z*(a+c)
        t=z*(b+d)
        den=H*cum[-1]
        return [min(s,t)//den,-(-max(s,t)//den)]
    # The production path knows only the bank and squarefree products through n.
    prefix=dict(label_sets(bank,y,n))
    assert all(m<=n and prod(t)==m and all(pulse(p,m) for p in t) for m,t in prefix.items())
    mass=Counter()
    direct=Counter()
    sample={}
    pairs=Counter()
    bills=[0]*(2*n+1)
    for m,t in prefix.items():
        if m*m<=n:
            continue
        left=bisect_right(bank,max(y,n//m))
        right=bisect_right(bank,min(t[0]-1,U//(m*m)))
        for q in bank[left:right]:
            stride=q*m
            assert n<stride and q<m
            v=L//stride
            z=v+1+int(pulse(2,v)==0)
            stats['single_slot']+=1
            x=stride*z
            assert not pulse(2,z) and x>L and stride*(z-2)<=L and x+2*stride>U
            if x>U or z<=m:
                continue
            assert z<=n and n<q*z
            u=prefix.get(z,())
            if not u or u[0]<=q or not set(t).isdisjoint(u):
                continue
            j,l=len(t),len(u)
            rank=j+l+1
            if rank>=14:
                continue
            assert pulse(m,x) and pulse(q,x) and pulse(z,x)
            sign=(j%2)*2-1
            reverse=(l%2)*2-1
            amount=sign+reverse
            assert (amount==0)==(rank%2==0)
            stats['prefix_pairs']+=1
            pairs[(j,l)]+=1
            direct[x]+=amount
            i=x-L-1
            w=cum[min(i+1,len(weights))]-cum[max(0,i+1-H)]
            mass['joint']+=w*amount
            mass['unsigned']+=w*(abs(sign)+abs(reverse))
            mass['smaller_twice']+=2*w*sign
            mass['credit']+=w*max(0,amount)
            mass['debit']+=w*max(0,-amount)
            if amount<0:
                assert q*q<m and q*q<z and prod([q]*5)<x
            lower=amount if min(j,l)==1 or amount<0 else 0
            mass['singleton_floor']+=w*lower
            bills[i]+=lower
            kind=str(amount)
            if kind not in sample:
                sample[kind]=dict(x=x,q=q,m=m,b=z,left=t,right=u,
                    grid={str(p):grid(x,W,p) for p in (q,m,z)})
    # Verify every physical row independently in forward Flicker order.
    other=Counter()
    sources=proper_flicker_rows(n,bank)
    for x,src in sources.items():
        rank=len(src)
        if 3<=rank<14 and src[0]>y and prod(src)==x:
            other[x]-=sum(s for _,s in signed_divisors(src,n))
    for x in set(other)|set(direct):
        assert other[x]==direct[x]
    for case in sample.values():
        x=case['x']
        assert profile_from_flicker(x,sources[x])==profile(x,bank)
    stats['all_addresses']+=2*n
    vals={key:norm(mass[key]) for key in ('joint','unsigned','smaller_twice','credit',
        'debit','singleton_floor')}
    assert vals['joint']==row['normalized']['direct']
    assert mass['joint']==mass['credit']-mass['debit']>=mass['singleton_floor']
    tally=list(accumulate([0]+bills))
    worst=min(tally[s+H]-tally[s] for s in range(2*n-H+1))
    print(n,vals['joint'],vals['singleton_floor'],worst,flush=True)
    return dict(N=n,W=W,H=H,y=y,ruler=[k,f,h],results=vals,least_singleton_floor=worst,
        pairs={str(j)+','+str(l):v for (j,l),v in sorted(pairs.items())},examples=sample)

def main():
    data=json.loads((HERE/'pivot_boundary_receipt.json').read_text())['shells']
    bank=source_bank(max(t['N'] for t in data))
    stats=Counter()
    shells=[replay(t,bank,stats) for t in data]
    result=dict(all_checks_ok=True,unit=SCALE,shells=shells,native_operator_receipts=stats,
        evidence_class='finite exact prefix reconstruction with physical cross-check',
        operator_map=dict(forward='proper_flicker_rows and fullShadowLow',
          production='label_sets, odd quotient candidate, joint sign and retained singleton credit',
          ablation='joint vs unsigned and doubling the smaller product sign',
          coordinates='grid = wave, slot, cofactor, remainder for each named strike'))
    (HERE/'pivot_reflection_receipt.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    main()
