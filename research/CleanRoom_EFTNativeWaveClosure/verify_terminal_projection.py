#!/usr/bin/env python3
"""All eligible K rows first, then recover terminal prime payments from their physical image."""
from collections import Counter
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import profile, pulse, exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_newton_prefix_transfer import grid
from verify_vaughan_first_owner_sign import signed_divisors
from verify_near_source_phase import factorial_ruler

HERE=Path(__file__).resolve().parent


def main():
    S=source_bank(43)
    profiles={n:profile(n,S) for n in range(4,100)}
    checks=Counter()
    all_rows=Counter()
    payments={}
    examples={}
    signed=0
    for rank in (2,4):
        W=30 if rank==2 else 210
        for F in combinations(S,rank):
            K=prod(F)
            for u in range(F[-1]+1,100):
                x=K*u
                all_rows[x]+=1
                t,r,cof,rem=grid(x,W,K)
                assert (cof,rem)==(u,0)
                A=1+(t+r)%9
                low=high=0
                for c,depth in profiles[u]:
                    if c<=3 or depth!=1 or pulse(c,K):
                        continue
                    assert pulse(c,x) and not pulse(c*c,x)
                    z=u//c
                    d=(K+t+c)%(A+1)
                    price=(1+t)*(c+r+K)
                    for a,sgn in signed_divisors([p for p,_ in profiles[u] if p!=c]):
                        assert grid(x,W,K*c*a)[2:]==[z//a,0]
                        if d<a<=A:
                            low+=price*sgn
                        else:
                            high+=price*sgn
                    checks['marked']+=1
                signed+=low+high
                if profiles[u]!=[(u,1)]:
                    assert not low+high
                    if low:
                        checks['opposite_nonzero']+=1
                        examples.setdefault('opposite',{'x':x,'K':K,'W':W,'grid':grid(x,W,K),
                            'factorial_ruler':factorial_ruler(isqrt(x)),'low':low,'high':high})
                    continue
                # Recover the greatest source independently by reading all of x.
                rest=x
                tags=[]
                for p in S:
                    if pulse(p,rest):
                        rest//=p
                        tags.append(p)
                if rest>1:
                    tags.append(rest)
                assert len(tags)==rank+1 and x//tags[-1]==K and tags[-1]==u
                assert x not in payments
                payments[x]=(W,rank)
                checks['prime_'+str(rank)]+=1
                examples.setdefault('rank_'+str(rank),{'x':x,'K':K,'W':W,'grid':grid(x,W,K),
                    'tags':tags,'species':exact_species([(p,1) for p in tags]),'low':low,'high':high})
    image=0
    for x,(W,j) in payments.items():
        g=next(p for p in range(99,3,-1) if profiles[p]==[(p,1)] and pulse(p,x))
        t,r=divmod(x,W)
        image+=(1+t)*(g+r+x//g)
    assert image==signed and checks['opposite_nonzero']>0
    checks['physical_addresses']=len(all_rows)
    checks['several_banks']=sum(v>1 for v in all_rows.values())
    checks['bank_rows']=sum(all_rows.values())
    checks['terminals_with_other_candidates']=sum(all_rows[x]>1 for x in payments)
    assert checks['terminals_with_other_candidates']
    data={'native_operator_receipts':checks,'all_checks_ok':True,'signed_and_projected':[signed,image],
          'examples':examples}
    (HERE/'terminal_projection_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    print(checks,signed)


if __name__=='__main__':
    main()
