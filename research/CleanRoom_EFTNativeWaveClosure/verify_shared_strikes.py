#!/usr/bin/env python3
"""Compare two common cofactor pulse corrections against a fourfold reset."""
from collections import Counter,defaultdict
from math import factorial
import json
from verify_lifted_shadow import (HERE,source_bank,proper_flicker_rows,profile_from_flicker,
    labels,grid,pulse,signed_divisors,factorial_ruler,prefix_data,defect)

small=((2,56),(3,87),(5,120),(7,140))
comps=tuple((k,120) for k in (4,6,9,10,12,14,15,16))

def corrected(L,n,p,mu,h,G,Z,T):
    rays=lambda d:(n*n+defect(p*d,L,n))//(p*d)
    value=100*sum(s*G[d]*rays(d) for d,s in enumerate(mu[:h+1]) if d)
    cost=sum(k*rays(d) for d,k in T)
    assert value<=cost*Z
    return value-cost*Z

def trial(n,W,bank,mu,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    C=labels(n,B)
    cols={}
    for p in bank:
        if p*64>n:
            break
        h=n//(p*8)
        b=factorial(h) if h<=512 else h*h*h
        G=labels(h,b)
        cols[p]=(h,G,b*h)
    bins=defaultdict(Counter)
    rows=Counter()
    examples={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        k=sum(e for p,e in pf)
        outer=pf[-1][0]>n
        w=min(x-L,L+2*n-x)
        D=sum(s*C[d] for d,s in signed_divisors(S,n))
        mode='out' if outer else 'in'
        group=mode+str(min(k,7))
        if k==2 and S[0] not in cols:
            group='late'
        TOT=[D*256]*3
        for p,e in pf:
            if p not in cols:
                break
            y=x//p
            a=C[1]-C[p]
            h,G,Z=cols[p]
            M=G[1]
            vis=[r for r,j in pf if r<=h and (r!=p or j>1)]
            v=sum(G[d]*s for d,s in signed_divisors(vis,h))
            TOT[0]-=a*(256-1028*pulse(4,y))
            for i,T in enumerate((small,comps),1):
                z=100*v-Z*sum(c for d,c in T if pulse(d,y))
                rows[p,i]+=w*z
                read=256*z
                if p<=h and e>=2:
                    gap=100*G[p]+Z*sum(c for d,c in T if d==p)
                    read+=gap*(256-528*pulse(2,y//p))
                    stats['second']+=1
                due=(a*read)//(100*M)
                if k<=3:
                    assert due>=-1 and due+256*(32*n+3)+1>=256*D
                    stats['individual']+=1
                if not outer and k==4:
                    assert due>=-1,(n,x,p,pf,vis,i)
                    if i==2 and p==S[0]:
                        assert due+256*(32*n+3)+1>=256*D,(n,x,p,pf,vis,i)
                TOT[i]-=due
        if (k<=3 or k==4 and not outer) and S[0] in cols:
            assert TOT[2]<=256*(32*n+3)+k,(n,x,pf)
        row=bins[group]
        row['count']+=1
        for key,z in zip(('EFT_OFF','small','EFT_ON'),TOT):
            row[key]+=w*z
            row['positive_'+key]+=w*max(z,0)
        if S[0] in cols and group not in examples:
            examples[group]=dict(x=x,w=w,grid=grid(x,W,S[0]),proper=S,exact=pf,debit=D,after=TOT)
    for p,(h,G,Z) in cols.items():
        for i,T in enumerate((small,comps),1):
            assert rows[p,i]==corrected(L,n,p,mu,h,G,Z,T)
            stats['independent_columns']+=1
    total=Counter()
    for c in bins.values():
        total.update(c)
    return dict(N=n,W=W,ruler=factorial_ruler(n),scale=L*B*n*256,groups=bins,total=total,examples=examples)

if __name__=='__main__':
    stats=Counter()
    bank=source_bank(531441)
    _,mu=prefix_data(34000,bank)
    frames=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    output=[trial(s['N'],s['W'],bank,mu,stats) for s in frames if s['N']>=210]
    doc=dict(all_checks_ok=True,native_operator_receipts=stats,shells=output,
        operators=dict(EFT_OFF='Reset q using 4q on the identical proper-source rows',
            EFT_ON='Lift the cofactor taper at N//(8q), charge composite rays, restore the repeated pivot',
            small='Four small prime ray charges on the same lift',
            fees_hundredths=[small,comps],depth='7 includes all greater depths',
            scale='factorial through 512 on each ruler, cube above, floor each payment at 1/256 tick'))
    (HERE/'shared_strikes_receipt.json').write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
