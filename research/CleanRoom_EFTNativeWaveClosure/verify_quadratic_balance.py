#!/usr/bin/env python3
"""Compare calibrated quadratic and linear cofactor lifts on identical addressed shells."""
from collections import Counter,defaultdict
from math import factorial
import json
from verify_lifted_shadow import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect)

def trial(n,W,bank,mu,checks):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    Z=B*n
    Q=min(n//2,1<<((n.bit_length()+1)//2))
    T=labels(n,B)
    G={q:labels(n//q,factorial(n//q) if n<=512 else B) for q in bank if q<=Q}
    groups=defaultdict(Counter)
    examples={}
    linear=Counter()
    square=Counter()
    active=proper_flicker_rows(n,bank)
    for x in range(L+1,L+2*n+1):
        w=min(x-L,L+2*n-x)
        S=active.get(x,())
        pf=profile_from_flicker(x,S)
        k=sum(e for p,e in pf)
        outer=pf[-1][0]>n
        if not S:
            group='prime'
            assert pf==[(x,1)]
        elif outer and k==2:
            group='early' if S[0]<=Q else 'late'
        elif outer:
            group='exterior_other'
        else:
            group='interior_'+str(k) if k<=6 else 'interior_higher'
        D=sum(s*T[d] for d,s in signed_divisors(S,n)) if S else 0
        lin=sq=due=0
        count=groups[group]
        for q in S:
            if q>Q:
                break
            u=x//q
            h=n//q
            C=G[q]
            A=T[1]-T[q]
            P=[p for p,e in pf if p<=h and (p!=q or e>1)]
            support=signed_divisors(P,h)
            v=sum(s*C[d] for d,s in support)
            b=sum(s*C[d]*C[d] for d,s in support)
            linear[q]+=w*v
            square[q]+=w*b
            cur=A*b//(C[1]*C[1])
            old=A*v//C[1]
            if not outer and k<=5:
                assert b>=0
                checks['interior_sign']+=1
                if k<=4:
                    assert all(p*r>h for p in P for r in P if p<r)
                    assert b>=v*C[1]
                    checks['dominates_linear']+=1
            if group not in examples and w:
                assert all(pulse(q*d,x) and pulse(d,u) for d,s in support)
                examples[group]=dict(grid=grid(x,W,q),x=x,q=q,h=h,u=u,
                    profile=pf,weight=w,prime=C[1],linear=v,squared=b)
            lin+=old
            sq+=cur
            due+=abs(cur)
            count['calibration_ticks']+=w
            checks['pivots']+=1
        if group=='early':
            assert D==lin==sq
            checks['terminal']+=1
        count['rows']+=1
        count['mass']+=w
        count['debit']+=w*D
        count['EFT_OFF']+=w*(D-lin)
        count['EFT_ON']+=w*(D-sq)
        count['positive_off']+=w*max(0,D-lin)
        count['positive_on']+=w*max(0,D-sq)
        count['unsigned_lift']+=w*due
        checks['addresses']+=1
    total=Counter()
    for row in groups.values():
        total.update(row)
    assert total['mass']==L and total['rows']==2*n
    exact_sq=exact_lin=0
    for q,C in G.items():
        # Independent phase calculation, no destination rows.
        a=b=0
        for d in range(1,len(C)):
            v=mu[d]*(L+defect(q*d,L,n))*(C[d]//d)
            a+=v
            b+=v*C[d]
        assert a==q*linear[q] and b==q*square[q]
        exact_lin+=linear[q]*(T[1]-T[q])//C[1]
        exact_sq+=square[q]*(T[1]-T[q])//(C[1]*C[1])
        checks['independent_carries']+=1
    for key,value in [('EFT_OFF',exact_lin),('EFT_ON',exact_sq)]:
        assert 0<=total[key]+value-total['debit']<=total['calibration_ticks']
    return dict(N=n,W=W,ruler=factorial_ruler(n),cut=Q,scale=Z*L,total=total,
        groups=groups,examples=examples,linear_cost=exact_lin,quadratic_cost=exact_sq)

if __name__=='__main__':
    shells=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in shells))
    first,mu=prefix_data(max(s['N'] for s in shells)//2,bank)
    checks=Counter()
    rows=[trial(s['N'],s['W'],bank,mu,checks) for s in shells]
    receipt=dict(shells=rows,all_checks_ok=True,native_operator_receipts=checks,
        operators=dict(EFT_ON='Calibrated square inside each addressed Mobius sum',
        EFT_OFF='Calibrated linear cofactor sum, identical pivot bank and profile',
        scale='N! and h! through N=512, then N cubed on both rulers. Floor once per lift and separately once per aggregate pivot.',
        check='Transmitted qd column via defect, compare both signed costs to addressed triangles.'))
    (HERE/'quadratic_balance_receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
