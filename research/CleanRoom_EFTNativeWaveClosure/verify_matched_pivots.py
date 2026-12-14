#!/usr/bin/env python3
"""Same-address cancellation at two ordered sources. The sign is tested before projection."""
from collections import Counter
from math import factorial,prod
import json
from verify_lifted_shadow import (HERE,source_bank,labels,signed_divisors,proper_flicker_rows,
    profile_from_flicker,pulse,grid,factorial_ruler)

def support(stats):
    # Minimal last source maximizes G(h,t). For s>h all such terms are zero.
    failures=[]
    for h in list(range(2,257))+[300,400,511,640,768]:
        B=factorial(h)
        T=labels(h,B)+[0]
        one=T[1]
        worst=None
        for r in range(2,h+1):
            assert 3*r*T[r] <= (h-r)*39*B*h or 4096*r<h
            for s in range(max(r,h//r+1),h+2):
                t=max(s,1+2*h*h//(r*s))
                v=one-T[r]-T[s]-T[min(h+1,t)]
                if 2*r<=h:
                    assert 12*v>=B*h
                e=24*(h*v-r*one)-(h-r)*B*h
                if e<0 and (worst is None or e<worst[0]):
                    worst=e,r,s,t
                stats['support_minimal_t']+=1
        if worst is not None:
            failures.append([h,*worst[1:]])
    # The small-height version can fail even on an integer-factor support.
    for b in [84,85,4096,1199*2400]:
        h=1<<b
        for r in [2,h//8192,h//4096-1,h//4096,h//4096+1,h-1,h]:
            if h>=4096*r:
                # 3 r G(h,r) <= 3(8 r + h/128)
                assert 72*(1024*r+h)<=128*(h-r)
            else:
                assert 24*(b-2)>=2*(3*24*13+1)
            stats['octave_bounds']+=1
    return dict(failures=len(failures),last_relaxed_failure=failures[-1])

def read(n,w,bank,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    C=labels(n,B)
    Z=n*B
    cut=min(n//2,1<<((n.bit_length()+1)//2))
    T={q:labels(n//q,factorial(n//q) if n<=512 else B) for q in bank if q<=cut}
    buckets={}
    sample={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        if len(pf) not in (3,4) or any(e!=1 for _,e in pf):
            continue
        P=[p for p,_ in pf]
        q,r=P[:2]
        out=P[-1]>n
        if q>cut or (out and len(P)==4):
            continue
        wgt=min(x-L,L+2*n-x)
        k='exterior_three' if out else ('interior_three' if len(P)==3 else 'interior_four')
        z=buckets.setdefault(k,Counter())
        h=n//q
        A=T[q]
        Y=(factorial(h) if n<=512 else B)*h
        read=sum(s*A[d] for d,s in signed_divisors(P[1:],h))
        assert read==A[1]-sum(A[p] for p in P[1:] if p<=h)
        D=sum(s*C[d] for d,s in signed_divisors(S,n))
        a=C[1]-C[q]
        proj=a*read//A[1]
        z['EFT_OFF']+=wgt*D
        z['EFT_ON']+=wgt*(D-proj)
        z['EFT_OFF_positive']+=wgt*max(0,D)
        z['EFT_ON_positive']+=wgt*max(0,D-proj)
        z['rows']+=1
        z['max_rounding_ticks']+=wgt
        if r>h:
            assert len(P)==3 and D==a-sum(C[p] for p in P[1:] if p<=n) and proj==a
            credit=a-D
            stats['above']+=1
        else:
            assert q*r<=n and h<r*P[2]
            if len(P)==4:
                assert P[1]*P[2]*P[3]>2*h*h
            assert D<=(q-1)*r*B
            assert a*q>=(q-1)*Z
            slack=24*(h*read-r*A[1])-(h-r)*Y
            if slack<0:
                z['unqualified_slope_misses']+=1
            if h>=256:
                assert slack>=0 and D<=proj
                z['slope_passes']+=1
            # The direct credit retains every singleton of the cofactor.
            credit=a*read//A[1]-(q-1)*r*B
            stats['below']+=1
        assert D-proj<=-credit
        z['direct_credit']+=wgt*credit
        if h>=256 and wgt and k not in sample:
            u=x//q
            check=sum((Y//d-Y//h)*prod(1-p*pulse(p,u) for p in P[1:] if pulse(p,d))
                      for d in range(1,h+1))
            assert check==read and q*u==x and pulse(q,x)==1
            sample[k]=dict(x=x,grid=grid(x,w,q),profile=pf,h=h,
                cofactor=u,weight=wgt,raw=read,unit=A[1],base=D,pivot=a,net=D-proj)
            stats['independent_product']+=1
    return dict(N=n,W=w,ruler=factorial_ruler(n),Q=cut,scale=L*Z,buckets=buckets,examples=sample)

if __name__=='__main__':
    stats=Counter()
    check=support(stats)
    row=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(f['N'] for f in row))
    results=[read(f['N'],f['W'],bank,stats) for f in row]
    report=dict(all_checks_ok=True,operators=dict(
        EFT_ON='Physical full signed debit minus only the least cofactor lift at the same address',
        EFT_OFF='Same squarefree three and interior four sources with the full debit alone',
        method='slot_full_physical, harmonic_quartet_read, lifted_row and two least sources. The first power at q is removed before every cofactor read',
        ranges='Height 256 is a finite check. Uniform slope proof uses H_h-1 at least 40. B=N! and b=h! to N=512 then N cubed. One downward tick per projected lift.'),
        native_operator_receipts=stats,relaxed_support=check,shells=results)
    (HERE/'matched_pivots_receipt.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
