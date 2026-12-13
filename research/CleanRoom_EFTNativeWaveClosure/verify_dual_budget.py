#!/usr/bin/env python3
"""Shared positive allocation on all physical rows for one complete and one clipped price."""
from collections import Counter
from math import prod
import json
from verify_harmonic_pivots import (HERE,grid,pulse,factorial_ruler,
   source_bank,proper_flicker_rows,profile_from_flicker,signed_divisors)

def examine(s,scale,bank,stats):
    n=s['N']
    Z=scale['Z']
    B=Z//n
    L=n*n
    # Cross-check the aggregate label price by quotient counts on a different axis.
    widths=(4,4096)
    labels={M:[0]*(2*n) for M in widths}
    for h in range(1,n//min(widths)+1):
        for v in range(L//h+1,(L+2*n)//h+1):
            x=h*v
            assert pulse(h,x)
            for M in widths:
                if M*h<=n:
                    labels[M][x-L-1]+=h
    for M in widths:
        a=labels[M]
        v=sum(a[:n])
        for j in range(n+1):
            if j in (0,1,n//2,n-1,n):
                assert v==sum(h*((L+j+n)//h-(L+j)//h) for h in range(1,n//M+1))
            assert v<=2*(n//M)*n
            if j<n:
                v+=a[j+n]-a[j]
            stats['clip_checks']+=1
    C=[0]+[d*sum(Z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    readings=Counter()
    sample={}
    for x,S in proper_flicker_rows(n,bank).items():
        P=profile_from_flicker(x,S)
        q=P[0][0]
        j=len(P)
        v=sum(z*C[d] for d,z in signed_divisors(S,n))
        wt=min(x-L,L+n+n-x)
        # Analogues below onset. The base, near and square prices are tested separately.
        cutoff=1<<(2*j+17)
        assert prod(p for p,e in P for _ in range(e//2))<=cutoff
        low=j<=5 and (any(e>1 for _,e in P) or q<=s['A'] or j%2==1 or j==4)
        ext=P[-1][0]>n and len(S)>=2
        term=(j==2 and P[0][1]==P[1][1]==1 and (q<=s['Q'] or q>s['Y']))
        base=Z*32*(s['A'].bit_length()-1) if j<=5 else 0
        if low:
            assert v<=base+n*(1<<j)
        old=min(0,v) if term or low or ext else v
        readings['old']+=wt*old
        for M in widths:
            h=labels[M][x-L-1]
            sub=B*h
            wide=sub+base
            if P[-1][0]>n and P[-1][0]<=(2*M+1)*n:
                wide+=B*M*n
            if ext:
                assert abs(v)<=wide+n*(1<<j)
            if term:
                wide+=max(0,v)
            # ON shares each charge with all channels. OFF restricts it to the original union.
            after=min(old,max(min(0,v),v-wide))
            assert min(0,v)<=after<=old and v<=after+wide+n*(1<<j)
            if after>0:
                assert j>=6 and P[-1][0]<=n
            readings['EFT_ON_'+str(M)]+=wt*after
            readings['EFT_OFF_'+str(M)]+=wt*old
            if after<old:
                assert j>=6 or (j==2 and P[-1][0]>n)
                if j>=6 and str(M) not in sample:
                    sample[str(M)]=dict(x=x,grid=grid(x,s['W'],q),profile=P,old=old,new=after,
                        small=h)
                stats['trims_'+str(M)]+=1
                key='interior' if j>=6 else 'terminal'
                readings[key+'_'+str(M)]+=wt*(old-after)
            stats['composite_checks']+=1
    assert readings['old']==s['comparison']['5']['EFT_ON']
    for M in widths:
        tag=str(M)
        assert readings['EFT_ON_'+tag]+readings['interior_'+tag]+readings['terminal_'+tag]==readings['old']
    stats['shells']+=1
    return dict(N=n,W=s['W'],ruler=factorial_ruler(n),scale=s['scale'],measured=readings,examples=sample)

if __name__=='__main__':
    a=json.loads((HERE/'packed_balance_receipt.json').read_text())['shells']
    b=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in a))
    stats=Counter()
    rows=[examine(s,u,bank,stats) for s,u in zip(a,b,strict=True)]
    report=dict(all_checks_ok=True,native_operator_receipts=stats,shells=rows,
        operators=dict(EFT_ON='Reuse each budget on all addresses. Keep the entire negative read',
         EFT_OFF='Restrict positive absorption to the packed union on the same branch and addresses',
         data='J=5, finite A,Q,Y as in packed_balance. B=N! through 512 then N cubed, at most N ticks per label',
         method='Generated prime rays, valuation readback, divisor sum, translated pulse count, grid at first owner',
         scope='Finite tests below the analytic onset. Every square price vanishes on these samples. No use of the eventual price.'))
    (HERE/'dual_budget_receipt.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
