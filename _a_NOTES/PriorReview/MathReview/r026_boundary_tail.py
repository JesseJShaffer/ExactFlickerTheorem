#!/usr/bin/env python3
"""R026 rigorous pivot-paired squarefree-conductor tail certificate.
No Goldbach pair oracle in any certificate; source flags and upper-semiprime
factorization are distinct populations. Parent R025 remains unmodified.
"""
import sys,math,bisect
from pathlib import Path
from collections import defaultdict
sys.path.insert(0,'/mnt/data/r025_work')
from r025_conductor_ledger import z3,sieve,hit_divs,populations,certify,first_positive

def candidate_populations(E,flags,prs):
    M=E//2;z=z3(E)
    A=[a for a in range(z+1+(z%2==1),M+1,2) if flags[a]]
    B=[]
    for p in prs:
        if p<=z:continue
        if p*p>E-3:break
        i=bisect.bisect_left(prs,max(p,(M+p-1)//p));j=bisect.bisect_right(prs,(E-3)//p)
        B.extend(p*q for q in prs[i:j])
    return A,B

def band_site(n,active,D):
    """All squarefree d|rad_*(n), d>D, sum mu(d), using one fixed pivot r.
    Negative tail units from e with mu(e)>0 and D/r<e<=D.
    Positive tail units from e with mu(e)<0 in the same band.
    """
    hits=[p for p in active if n%p==0]
    if not hits:return dict(negative=0,positive=0,tail=0,collisions=0,pivot=0,band_mass=0,full_rad=1)
    r=hits[0];others=hits[1:];divs=[(1,1)];rad=r
    for p in others:
        rad*=p
        divs.extend([(v*p,-mu) for v,mu in divs[:]])
    band=[mu for e,mu in divs if D//r<e<=D] # exact D/r<e
    pos=sum(x<0 for x in band);neg=sum(x>0 for x in band)
    return dict(negative=neg,positive=pos,tail=pos-neg,collisions=len(hits),pivot=r,band_mass=len(band),full_rad=rad)

def boundary_certificate(E,D,flags,prs,parent=None,pops=None):
    d=parent if parent is not None else populations(E,flags,prs)
    if pops is None:pops=candidate_populations(E,flags,prs)
    A,B=pops
    negA=posA=negB=posB=hitA=hitB=bandA=bandB=exactA=exactB=0
    for a in A:
        t=band_site(E-a,d['act'],D)
        negA+=t['negative'];posA+=t['positive'];bandA+=t['band_mass'];hitA+=t['collisions']>0;exactA+=t['full_rad']<=D
    for b in B:
        t=band_site(E-b,d['act'],D)
        negB+=t['negative'];posB+=t['positive'];bandB+=t['band_mass'];hitB+=t['collisions']>0;exactB+=t['full_rad']<=D
    V=sum(mu*(d['A'][x]-d['B'][x]) for x,mu in d['mu'].items() if x<=D)
    old=certify(d,D)
    # tail A = posA-negA; tail B = posB-negB.
    # Safe certificate omits beneficial posA, negB.
    charge=negA+posB
    improved=V-charge+d['s']-d['u']
    exact=V+(posA-negA)-(posB-negB)+d['s']-d['u']
    assert exact==d['margin'],(E,D,exact,d['margin'])
    assert old['high_conductor_charge']>=charge,(E,D,old['high_conductor_charge'],charge)
    assert old['certified_lower']<=improved<=d['margin']
    if D>=d['M']:assert posB==negB==0
    return dict(E=E,z=d['z'],M=d['M'],D=D,P=d['P'],T=d['T'],
        R025_lower=old['certified_lower'],R026_lower=improved,
        exact_margin_AUDIT_ONLY=d['margin'],improvement=improved-old['certified_lower'],
        V_low=V,old_charge=old['high_conductor_charge'],pivot_boundary_charge=charge,
        A_negative_boundary=negA,A_positive_boundary=posA,
        B_negative_boundary=negB,B_positive_boundary=posB,
        sites_A=len(A),sites_B=len(B),hit_A=hitA,hit_B=hitB,band_A=bandA,band_B=bandB,
        rad_le_D_A=exactA,rad_le_D_B=exactB,full_margin_reconstructed=exact,
        positive=improved>0)

if __name__=='__main__':
  import json,time
  examples=[500,10000,1000000,6006002]
  t=time.monotonic(); flags,ps=sieve(max(examples))
  for E in examples:
    d=populations(E,flags,ps);ab=candidate_populations(E,flags,ps)
    for D in [d['z']**2,max(1,d['M']//16)]:
        q=boundary_certificate(E,D,flags,ps,d,ab)
        print(json.dumps({k:q[k] for k in ['E','D','R025_lower','R026_lower','exact_margin_AUDIT_ONLY','old_charge','pivot_boundary_charge','A_negative_boundary','B_positive_boundary']}))
  print('elapsed',round(time.monotonic()-t,3))
