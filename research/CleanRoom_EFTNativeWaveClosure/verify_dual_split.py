#!/usr/bin/env python3
"""Paired complementary products on actual squarefree rows and exact chain widths."""
from collections import Counter
from math import comb,prod
import json
from verify_harmonic_pivots import (HERE,grid,pulse,factorial_ruler,
    source_bank,proper_flicker_rows,profile_from_flicker)
from verify_rotor_extended_pairs import divisor_rotor_labels

def calc(s,bank,stats):
    n=s['N']
    W=s['W']
    Z=s['Z']
    B=Z//n
    err=0 if n<=512 else n
    C=[0]+[d*sum(Z//r-B for r in range(d,n+1,d)) for d in range(1,n+1)]
    def G(d):
        return C[d] if d<=n else 0
    w=Counter()
    example={}
    bins=Counter()
    for x,S in proper_flicker_rows(n,bank).items():
        j=len(S)
        if j<6:
            continue
        profile=profile_from_flicker(x,S)
        if profile[-1][0]>n:
            continue
        q,r=S[:2]
        assert q<r and q*r<=n and pulse(q*r,x)
        def A(d):
            return G(d)-G(q*d)
        joint=0
        h=j-2
        z=1<<(h-1)
        peak=max(comb(h,i) for i in range(0,h+1,2))
        assert peak<=z
        a=[0]*(h+1)
        b=[0]*(h+1)
        terms=divisor_rotor_labels(tuple(S[2:]))
        widths=[]
        for d,i in terms:
            v=A(d)-A(r*d)
            assert v>=-4*err
            joint+=(1-2*(i%2))*v
            a[i]+=A(d)
            b[i]+=v
            if i%2==0:
                widths.append((d,i,v))
        rows=divisor_rotor_labels(tuple(S))
        assert joint==sum((1-2*(i%2))*G(d) for d,i in rows)
        # Verify mean drop across adjacent floors by double counting edges.
        for i in range(h):
            assert (h-i)*(a[i]-b[i])+4*err*(h-i)*comb(h,i)>=(i+1)*a[i+1]
            stats['edge_levels']+=1
        assert joint<=peak*(A(1)+(4*h+6)*err)
        wt=min(x-n*n,n*n+2*n-x)
        w['EFT_OFF']+=wt*z*A(1)
        w['EFT_ON']+=wt*peak*A(1)
        w['signed']+=wt*joint
        w['positive']+=wt*max(0,joint)
        bins[str((j,x%12,sum(e for _,e in profile)%4))]+=wt*joint
        stats['interior']+=1
        if prod(S)!=x or j%2:
            continue
        stats['free_even']+=1
        k=(joint-1-err*(1<<j))//(z*Z)
        if k<1:
            continue
        for d,i,v in widths:
            P=q*r*d
            if v+4*err<=k*Z or not (d*(1<<k)<n and P>n*(1<<(k-1))):
                continue
            assert pulse(P,x)
            e=x//P
            assert d>1 and e>1 and 2<=i<=h-2
            assert e*(1<<(k-1))<n+2
            if j%4==0:
                assert j<=2*max(i,h-i)
            stats['splits']+=1
            if str(k) not in example:
                example[str(k)]=dict(N=n,x=x,grid=grid(x,W,P),profile=profile,d=d,e=e,
                    depth_d=i,depth_e=h-i,margin_ticks=v)
            break
        else:
            raise AssertionError((n,x,S,k))
    stats['shells']+=1
    assert sum(bins.values())==w['signed']
    print(n,w['EFT_ON']*1000000//s['scale'],w['EFT_OFF']*1000000//s['scale'],flush=True)
    return dict(N=n,W=W,scale=s['scale'],ruler=factorial_ruler(n),measurements=w,examples=example,rails=bins)

if __name__=='__main__':
    src=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in src))
    stats=Counter()
    rows=[calc(s,bank,stats) for s in src]
    assert stats['splits']>0
    rep=dict(all_checks_ok=True,native_operator_receipts=stats,shells=rows,
      operators=dict(EFT_ON='Maximal even binomial layer times first bond',
        EFT_OFF='All even faces times first bond on the same physical carrier',
        weights='Integer harmonic floor weights at factorial N through 512, N cubed above. Rounding allowance N per label',
        selection='All interior rows at rank at least six. Complementary split for free even rows above a positive integral width',
        grid='Exact Flicker prime list, power profile and physical t,r,u,rem at the joint product'))
    (HERE/'dual_split_receipt.json').write_text(json.dumps(rep,sort_keys=True,indent=2)+'\n')
