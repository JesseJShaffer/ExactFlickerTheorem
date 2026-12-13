#!/usr/bin/env python3
"""Adaptive all-rank square mask. Physical replays and nonempty power-height tests."""
from collections import Counter
from math import isqrt, factorial, prod
import json
from verify_harmonic_pivots import (HERE,pulse,grid,times,prefix_waves,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)

def radius(j,c):
    return 1<<(2*j+c)

def tail(j,c):
    # 12 (4*j+2*c+10) / 2^(j+c) sums 12 (2*j+c+3) / 2^(j+c).
    return 12*(4*j+2*c+10)

def cap_checks(st):
    for c in (0,1,3,6,17):
        for j in range(2001):
            assert 2*tail(j,c)-tail(j+1,c)==24*(2*j+c+3)
            st['geometric_layers']+=1
    assert 200*tail(0,17)<1<<17
    for m in [5757600,5757601,6000000,8000000,1<<70,1<<700]:
        upper=(16*65536+2*(m+1))//16
        assert 3*(2*upper+17)<=m
        st['rank_height_comparisons']+=1

def witness_rows(bank,st):
    out=[]
    for j in range(1,6):
        p=radius(j,17)+1
        while any(pulse(d,p) for d in bank if d*d<=p):
            p+=2
        assert bank[-1]*bank[-1]>p
        other=bank[:j-1]
        x=p*p*(prod(other) if other else p)
        n=isqrt(x)
        assert n*n<x<(n+1)*(n+1) and p<=n
        P=other+[p]
        pf=profile_from_flicker(x,P)
        assert len(pf)==j and pulse(p*p,x)
        assert all(pulse(d,x) for d,_ in pf)
        W=30030
        out.append(dict(N=n,x=x,profile=pf,j=j,cut=radius(j,17),W=W,
            square_grid=grid(x,W,p*p),least_grid=grid(x,W,P[0]),ruler=factorial_ruler(n)))
        st['actual_cut_witnesses']+=1
    return out

def scan(n,bank,widths,st):
    L=n*n
    W=max(w for w in widths if w<=n)
    rows=proper_flicker_rows(n,bank)
    B=factorial(n) if n<=512 else times(n,3)
    Z=B*n
    coeff=[0]+[d*sum(Z//u-B for u in range(d,n+1,d)) for d in range(1,n+1)]
    results={c:Counter() for c in (0,1,3,6,17)}
    dists=Counter()
    for x,S in rows.items():
        pf=profile_from_flicker(x,S)
        j=len(pf)
        st['row_rank']+=1
        m=n.bit_length()-1
        assert 16*j<=16*65536+2*(m+1)
        hit=[p for p,e in pf if e>=2]
        if not hit:
            continue
        q=S[0]
        dists[j]+=1
        direct=sum(s*coeff[d] for d,s in signed_divisors(S,n))
        val=unsigned=0
        for d,s in signed_divisors(S[1:],n):
            term=coeff[d]-(coeff[q*d] if q*d<=n else 0)
            assert term>=0
            val+=s*term
            unsigned+=term
        assert direct==val
        weight=min(x-L,L+2*n-x)
        for c,r in results.items():
            T=radius(j,c)
            if max(hit)<=T:
                continue
            assert any(p>T and pulse(p*p,x) for p in S)
            r['rows']+=1
            r['EFT_ON']+=weight*val
            r['EFT_OFF']+=weight*unsigned
            r['positive']+=weight*max(0,val)
            r['clip_upper']+=(1<<j)*(q-1).bit_length()
            st['applied_marks']+=1
    for c,r in results.items():
        assert r['clip_upper']*(1<<c)<=n*tail(0,c)
        assert abs(r['EFT_ON'])<=r['EFT_OFF']
        st['summed_caps']+=1
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=Z*L,rank_counts=dists,marks=results)

def main():
    st=Counter()
    cap_checks(st)
    ns=[2,3,6,30,91,210,512,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    widths=prefix_waves()
    out=dict(all_checks_ok=True,native_operator_receipts=st,
      operators=dict(EFT_ON='mask the fully signed same-address slotBond sum',
       EFT_OFF='mask the sum of individual absolute amplitudes on the same addresses',
       coverage='physical clipping with c in 0,1,3,6,17. c=17 witnesses are constructed prime-square lifts, not full large shells.',
       height='ranks use the complete factors, including the quotient prime. The prior onset is a sufficient integer condition.',
       placement='proper_flicker_rows via source_bank and profile_from_flicker. W, grid(x,W,p*p), grid(x,W,x.minFac), factorial ruler.',
       scale='B=N! through 512, then integer taper B=N cubed. Tick sums scaled by B*N cubed.'),
      witnesses=witness_rows(bank,st),shells=[scan(n,bank,widths,st) for n in ns])
    print(st,flush=True)
    (HERE/'rank_square_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
