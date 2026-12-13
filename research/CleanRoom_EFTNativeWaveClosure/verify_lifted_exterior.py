#!/usr/bin/env python3
"""Re-use the finite divisor price on every q-cofactor of the same exterior address."""
from collections import Counter
from math import factorial,prod
import json
from verify_lifted_shadow import (HERE,pulse,grid,factorial_ruler,labels,source_bank,
    proper_flicker_rows,signed_divisors,profile_from_flicker)

def divisor_total(pf):
    v=1
    for p,e in pf:
        t=1
        for _ in range(e):
            t=1+p*t
        v*=t
    return v

def replay(n,w,bank,stats):
    L=n*n
    Q=min(n//2,1<<((n.bit_length()+1)//2))
    B=factorial(n) if n<=512 else n*n*n
    Z=B*n
    C=labels(n,B)
    qs=[q for q in bank if q<=Q]
    hB={q:factorial(n//q) if n<=512 else B for q in qs}
    T={q:labels(n//q,hB[q]) for q in qs}
    out=Counter()
    samples={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        P=pf[-1][0]
        if P<=n:
            continue
        weight=min(x-L,L+2*n-x)
        v=x//P
        assert v<=n and v*P==x
        U=divisor_total(pf[:-1])
        gain=0
        loss=0
        cost=0
        ratio=0
        for q in S:
            if q>Q:
                break
            h=n//q
            A=T[q]
            y=v//q
            assert q*y==v and y<=h and x//q==P*y
            active=[(p,e-int(p==q)) for p,e in pf[:-1] if p!=q or e>1]
            assert prod(p for p,e in active for _ in range(e))==y
            R=divisor_total(active)
            assert q*R<=U and n<=2*q*h
            terms=signed_divisors([p for p,e in active],h)
            val=sum(z*A[d] for d,z in terms)
            eps=0 if n<=512 else h*len(terms)
            assert -val<=hB[q]*R+eps
            if len(active)>=2:
                assert abs(val)<=hB[q]*R+eps
            else:
                assert val>=-eps
            if val< -eps and 'negative' not in samples:
                samples['negative']=dict(x=x,grid=grid(x,w,q),factors=pf,y=y,h=h,
                     lifted_read=val,divisor_total_y=R,divisor_total_v=U)
            a=C[1]-C[q]
            gain+=a*val//A[1]
            loss+=a*max(0,-val)//A[1]
            cost+=(a*(hB[q]*R+eps)+A[1]-1)//A[1]
            ratio+=(a*h*hB[q]*1000000+Z*A[1]-1)//(Z*A[1])
            stats['lifted_factorizations']+=1
        out['max_weight_sum_ceiling_millionths']=max(out['max_weight_sum_ceiling_millionths'],ratio)
        out['EFT_ON']+=weight*loss
        out['EFT_OFF']+=weight*cost
        assert loss<=cost
        out['positive_gain']+=weight*max(0,gain)
        if n>=20887:
            assert loss<=6*B*U
            stats['large_exterior_rows']+=1
        if len(S)==1 and pf[0][1]==1 and S[0]<=Q:
            assert gain==C[1]-C[S[0]]
            stats['terminals']+=1
        stats['outer']+=1
    return dict(N=n,W=w,cut=Q,scale=L*Z,ruler=factorial_ruler(n),masses=out,examples=samples)

if __name__=='__main__':
    checks=Counter()
    a=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in a))
    rows=[replay(s['N'],s['W'],bank,checks) for s in a]
    den=864*prod(2398-200*k for k in range(1,7))
    total=0
    fees=[]
    for k in range(1,7):
        total+=893*(201 if k<=4 else 202)*(den//(864*(2398-200*k)))
        fees.append((1000*total+den-1)//den)
    assert fees[-1]<=768
    report=dict(all_checks_ok=True,shells=rows,native_operator_receipts=checks,
        operators=dict(EFT_ON='Retain actual negative lifted cofactor loss on every exterior ray',
        EFT_OFF='Price every exterior q-ray by the full divisor sum before sign, same addresses',
        cumulative_prices=fees,source='Valuation profiles, full cofactor support, packed_centered_read',
        scope='Measured below onset. The factor six comparison is tested at N from 20887. Same B conventions as lifted_rank.'))
    (HERE/'lifted_exterior_receipt.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')

