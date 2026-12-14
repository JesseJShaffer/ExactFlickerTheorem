#!/usr/bin/env python3
"""Physical lifted rank split, integer comparisons and quotient-remainder brackets."""
from collections import Counter
from math import factorial,prod
import json
from verify_lifted_shadow import (HERE,labels,source_bank,signed_divisors,
    proper_flicker_rows,profile_from_flicker,pulse,grid,factorial_ruler)

def support_check(stats):
    # No primality assumptions. Include the endpoint a,b,c=h, every order by symmetry.
    for h in range(2,86):
        C=labels(h,factorial(h))
        for a in range(1,h+1):
            A=1+(h-1)//a
            for b in range(a,h+1):
                for c in range(b,h+1):
                    if a*b*c<2*h*h:
                        continue
                    assert A*h<=b*c and C[a]+C[b]+C[c]<=C[1]
                    stats['triple_grid']+=1

def replay(n,w,bank,stats):
    L=n*n
    B=factorial(n) if n<=512 else n*n*n
    Z=B*n
    C=labels(n,B)
    m=n.bit_length()
    cuts=(min(n//2,1<<((m+2)//3)),min(n//2,1<<((5*m+11)//12)),min(n//2,1<<((m+1)//2)))
    qs=[q for q in bank if q<=cuts[2]]
    Y={q:labels(n//q,factorial(n//q) if n<=512 else B) for q in qs}
    by=[Counter() for t in cuts]
    witness={}
    for x,S in proper_flicker_rows(n,bank).items():
        pf=profile_from_flicker(x,S)
        primes=[p for p,_ in pf]
        depth=sum(e for _,e in pf)
        wt=min(x-L,L+2*n-x)
        debit=sum(z*C[d] for d,z in signed_divisors(S,n))
        if depth==2:
            kind='terminal'
        elif primes[-1]>n:
            kind='exterior_multi'
        elif any(e>1 for _,e in pf):
            kind='repeat'
        elif depth<7:
            kind='rank_'+str(depth)
        else:
            kind='high_interior'
        part=Counter()
        for q in S:
            if q>cuts[2]:
                break
            h=n//q
            A=Y[q]
            u=x//q
            active=[p for p,e in pf if (p!=q or e>=2)]
            terms=signed_divisors(active,h)
            val=sum(z*A[d] for d,z in terms)
            assert u>n*h and u>q*h*h and pulse(q,x)
            uncertain=0 if n<=512 else h*len(terms)
            if len(active)<=2 or (len(active)==3 and prod(active)>=2*h*h):
                assert val>=-uncertain
                stats['signed_support']+=1
            if depth<=4:
                assert val>=-uncertain
                stats['low_depth']+=1
            if depth==3 and primes[-1]<=n:
                assert min(active)>h and val==A[1]
                if x==prod(primes):
                    assert debit<=C[1]-C[q]
                    stats['full_triprime']+=1
            if depth==2:
                assert len(active)==1 and min(active)>n and val==A[1]
            if val< -uncertain and kind not in witness:
                witness[kind]=dict(grid=grid(x,w,q),x=x,profile=pf,q=q,cofactor=u,
                    h=h,signed=val,den=A[1],terms=terms)
            # Floor of the signed reweight in common ticks. The total error is below one tick per term.
            cell=(C[1]-C[q])*val//A[1]
            part[q]=cell
            stats['profile_terms']+=1
        for cut,V in zip(cuts,by):
            subtotal=sum(cell for q,cell in part.items() if q<=cut)
            charge=debit-subtotal
            if depth==2 and S[0]<=cut:
                assert charge==0
            if n>=4 and cut==cuts[2] and S[0]>cut:
                assert depth<=3
            V['EFT_OFF']+=wt*debit
            V['EFT_ON']+=wt*charge
            V['shifted_positive']+=wt*max(0,charge)
            V[kind]+=wt*charge
            V['positive_'+kind]+=wt*max(0,charge)
            V['outward_ticks']+=wt*len(part)
        stats['composites']+=1
    return dict(N=n,W=w,ruler=factorial_ruler(n),cuts=cuts,scale=L*Z,rows=by,negative_examples=witness)
if __name__=='__main__':
    T=Counter()
    support_check(T)
    shells=json.loads((HERE/'rank_balance_receipt.json').read_text())['shells']
    bank=source_bank(max(s['N'] for s in shells))
    out=[replay(s['N'],s['W'],bank,T) for s in shells]
    report=dict(all_checks_ok=True,native_operator_receipts=T,shells=out,
        operators=dict(EFT_ON='Signed cofactor at all q through three dyadic cutoffs',
         EFT_OFF='Same pulses and full taper, omit the correction',
         method='Exact first owners, depth readback and signed harmonic labels. Bounds charged in integer ticks',
         scope='Cut exponents 1/3,5/12,1/2 rounded up on the binary ruler. B=N!,h! to 512 then N cubed. Each net read rounds upward by less than one tick per subtracted term.'))
    (HERE/'lifted_rank_receipt.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')

