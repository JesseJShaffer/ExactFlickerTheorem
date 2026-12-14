#!/usr/bin/env python3
"""Lift the complete signed harmonic read at x/q onto its physical q-ray."""
from collections import Counter
from math import factorial,prod
import json
from verify_harmonic_pivots import (HERE,pulse,grid,factorial_ruler,source_bank,
    proper_flicker_rows,profile_from_flicker,signed_divisors)
from verify_tapered_shadow import defect,prefix_data

def labels(h,B):
    return [0]+[d*sum(B*h//r-B for r in range(d,h+1,d)) for d in range(1,h+1)]

def test(n,w,bank,checks):
    B=factorial(n) if n<=512 else n*n*n
    Z=B*n
    C=labels(n,B)
    L=n*n
    Q=1
    while Q*Q*Q<n:
        Q*=2
    Q=min(Q,n//2)
    qs=[p for p in bank if p<=Q]
    scale={q:factorial(n//q) if n<=512 else B for q in qs}
    cs={q:labels(n//q,scale[q]) for q in qs}
    H=prod(T[1] for T in cs.values())
    # Fixed before any destination is read. T[1] is the cofactor prime value.
    weights={q:(C[1]-C[q])*(H//T[1]) for q,T in cs.items()}
    assert all(t>=0 for t in weights.values())
    digits=Counter()
    sums=Counter()
    sample={}
    for x,S in proper_flicker_rows(n,bank).items():
        profile=profile_from_flicker(x,S)
        wt=min(x-L,L+2*n-x)
        P=profile[-1][0]
        early=P>n and len(profile)==2 and profile[0][1]==1 and S[0]<=Q
        if early:
            group='terminal'
        elif P>n:
            group='outer_other'
        elif any(e>1 for _,e in profile):
            group='interior_repeat'
        else:
            group='interior_'+str(len(profile))
        v=H*sum(z*C[d] for d,z in signed_divisors(S,n))
        delta=0
        absolute=0
        for q in S:
            if q>Q:
                break
            u=x//q
            assert q*u==x
            h=n//q
            T=cs[q]
            U=[p for p,e in profile if p<=h and (p!=q or e>=2)]
            terms=signed_divisors(U,h)
            raw=sum(z*T[d] for d,z in terms)
            sums[q]+=wt*raw
            delta+=weights[q]*raw
            absolute+=weights[q]*abs(raw)
            if q in U:
                checks['repeat_at_pivot']+=1
            if n<100 or (group not in sample and wt):
                assert all(pulse(q*d,x)==pulse(d,u)==1 for d,z in terms)
                assert raw==sum((scale[q]*h//r-scale[q])*prod(1-p*pulse(p,u) for p in U if pulse(p,r))
                               for r in range(1,h+1))
                sample.setdefault(group,dict(address=x,profile=profile,q=q,grid=grid(x,w,q),
                   cofactor=u,h=h,read=raw,prime_value=T[1]))
                checks['product_reads']+=1
            checks['cofactor_reads']+=1
        if early:
            assert delta==v
            checks['terminal_cancellations']+=1
        residual=v-delta
        digits[group]+=wt*residual
        digits['EFT_ON']+=wt*delta
        digits['EFT_OFF_absolute']+=wt*absolute
        digits['EFT_OFF_terminals']+=wt*(v if early else 0)
        digits['residual']+=wt*residual
        digits['positive_remaining']+=wt*max(0,residual)
        digits['positive_start']+=wt*max(0,v)
        digits['start']+=wt*v
        checks['all_composites']+=1
    # Verify all q-ray means from quotient carries on the two translated boundaries.
    for q in qs:
        h=n//q
        B=scale[q]
        T=cs[q]
        ray=0
        for r in range(1,h+1):
            v=r
            T=[]
            while v>1:
                p=first[v]
                if not T or T[-1]!=p:
                    T.append(p)
                v//=p
            face=signed_divisors(T,r)
            e=sum(z*defect(q*d,L,n) for d,z in face)
            assert 2*abs(e)<=q*q*r*r
            ray+=(B*h//r-B)*e
        assert ray+B*(h-1)*L==q*sums[q]
        assert 12*abs(ray)<=B*h*q*q*(h*h-1)
        assert 12*q*sums[q]<=13*B*h*L
        assert 864*q*sums[q]<=893*B*h*L
        checks['independent_ray_balances']+=1
        digits['price_times_864_product']+=893*(prod(qs)//q)*B*h*L*weights[q]
    assert digits['EFT_ON']==sum(weights[q]*sums[q] for q in qs)
    assert digits['start']==digits['EFT_ON']+digits['residual']
    assert digits['EFT_ON']<=digits['EFT_OFF_absolute']
    assert 864*prod(qs)*digits['EFT_ON']<=digits['price_times_864_product']
    checks['shells']+=1
    return dict(N=n,W=w,cut=Q,ruler=factorial_ruler(n),scale=H*Z*L,price_extra=864*prod(qs),
                masses=digits,examples=sample)
if __name__=='__main__':
    a=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(row['N'] for row in a))
    first,_=prefix_data(max(row['N'] for row in a)//2,bank)
    checks=Counter()
    data=[test(row['N'],row['W'],bank,checks) for row in a]
    report=dict(all_checks_ok=True,native_operator_receipts=checks,shells=data,
        operators=dict(EFT_ON='All signed q-ray cofactor reads, including every repeat',
          EFT_OFF_absolute='Drop each cofactor sign before summing on the same addressed support',
          EFT_OFF_terminals='Pay only the original measured early semiprime charge',
          source='proper_flicker_rows and profile_from_flicker, placedRay via products and signed divisors',
          method='q times d carry cross-check by translated bow differences, exact triangle',
          scale='B=N! and h! through 512 then N cubed on both rulers. Exact arithmetic for that choice of B.',
          scope='Measured physical shells only. Q rounded up to a power of two, capped at N//2.'))
    (HERE/'lifted_shadow_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')


