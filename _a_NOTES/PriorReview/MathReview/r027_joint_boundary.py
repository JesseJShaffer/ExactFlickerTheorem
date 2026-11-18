#!/usr/bin/env python3
"""R027 sitewise sign-paired conductor tails, with optional roughness-phase grouping.
No Goldbach pair predicate is used by any certificate.
"""
import sys
sys.path[:0]=['/mnt/data/r026_work','/mnt/data/r025_work']
from r026_boundary_tail import band_site,boundary_certificate,candidate_populations
from r025_conductor_ledger import populations,sieve,z3

def certificate(E,D,flags,prs,parent=None,pops=None):
    base=parent if parent is not None else populations(E,flags,prs)
    A,B=pops if pops is not None else candidate_populations(E,flags,prs)
    old=boundary_certificate(E,D,flags,prs,base,(A,B))
    a_debt=b_debt=0;positive_source=positive_cofactor=0
    cancel_source=cancel_cofactor=0;support_source=support_cofactor=0
    # Exact negative part of each pivot-boundary signed term (valid without cross-site balancing).
    for a in A:
        d=band_site(E-a,base['act'],D)
        neg,pos=d['negative'],d['positive']
        a_debt+=max(0,neg-pos)
        cancel_source+=min(neg,pos)
        positive_source+=max(0,pos-neg)
        support_source+=(neg!=0 and pos!=0)
    for b in B:
        d=band_site(E-b,base['act'],D)
        neg,pos=d['negative'],d['positive']
        b_debt+=max(0,pos-neg)
        cancel_cofactor+=min(neg,pos)
        positive_cofactor+=max(0,neg-pos)
        support_cofactor+=(neg!=0 and pos!=0)
    charge=a_debt+b_debt
    r027=old['V_low']-charge+base['s']-base['u']
    # The exact full error equals omitted positive net contributions on each site.
    assert old['R026_lower']<=r027<=base['margin']
    assert base['margin']-r027==positive_source+positive_cofactor
    assert old['pivot_boundary_charge']-charge==cancel_source+cancel_cofactor
    return dict(E=E,z=base['z'],M=base['M'],D=D,R025_lower=old['R025_lower'],R026_lower=old['R026_lower'],
       R027_lower=r027,exact_margin_AUDIT_ONLY=base['margin'],gain=r027-old['R026_lower'],
       old_charge=old['old_charge'],R026_charge=old['pivot_boundary_charge'],R027_charge=charge,
       source_debt=a_debt,cofactor_debt=b_debt,
       source_pair_cancellations=cancel_source,cofactor_pair_cancellations=cancel_cofactor,
       source_mixed_sites=support_source,cofactor_mixed_sites=support_cofactor,
       exact_residual=base['margin']-r027,positive=r027>0)

if __name__=='__main__':
    import json,time
    examples=[128,500,10000,1000000,6006002,10000002]
    start=time.monotonic();flags,prs=sieve(max(examples))
    for E in examples:
        base=populations(E,flags,prs);pop=candidate_populations(E,flags,prs)
        for D in [base['z']**2,max(1,base['M']//16)]:
            v=certificate(E,D,flags,prs,base,pop)
            print(json.dumps({k:v[k] for k in ('E','D','R026_lower','R027_lower','gain','R026_charge','R027_charge','source_mixed_sites','cofactor_mixed_sites')}),flush=True)
    print('runtime',time.monotonic()-start)
