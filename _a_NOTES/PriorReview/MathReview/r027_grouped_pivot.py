#!/usr/bin/env python3
"""R027 grouped first-pivot CRT phase cancellation, disjoint source/cofactor ledgers."""
import sys,collections
sys.path[:0]=['/mnt/data/r027_work','/mnt/data/r026_work','/mnt/data/r025_work']
from r027_joint_boundary import certificate
from r026_boundary_tail import band_site,candidate_populations
from r025_conductor_ledger import populations,sieve

def grouped_certificate(E,D,flags,prs,parent=None,pops=None):
 d=parent if parent is not None else populations(E,flags,prs)
 A,B=pops if pops is not None else candidate_populations(E,flags,prs)
 site=certificate(E,D,flags,prs,d,(A,B))
 groupA=collections.defaultdict(int);groupB=collections.defaultdict(int)
 for a in A:
  x=band_site(E-a,d['act'],D)
  if x['pivot']:groupA[x['pivot']]+=x['positive']-x['negative']
 for b in B:
  x=band_site(E-b,d['act'],D)
  if x['pivot']:groupB[x['pivot']]+=x['positive']-x['negative']
 source_charge=sum(max(0,-t) for t in groupA.values())
 cofactor_charge=sum(max(0,t) for t in groupB.values())
 V=site['R027_lower']+site['R027_charge']
 result=V-source_charge-cofactor_charge
 assert site['R026_lower']<=site['R027_lower']<=result<=d['margin']
 return dict(E=E,z=d['z'],D=D,R026_lower=site['R026_lower'],
  R027_site=site['R027_lower'],R027_group=result,exact_margin_AUDIT_ONLY=d['margin'],
  source_group_charge=source_charge,cofactor_group_charge=cofactor_charge,
  source_group_count=len(groupA),cofactor_group_count=len(groupB),
  group_gain=result-site['R027_lower'],full_gain=result-site['R026_lower'],
  source_signed_groups=dict(sorted(groupA.items())),cofactor_signed_groups=dict(sorted(groupB.items())))

if __name__=='__main__':
 import json,time
 es=[500,10000,1000000,6006002,10000002];flags,prs=sieve(max(es))
 for E in es:
  d=populations(E,flags,prs);ab=candidate_populations(E,flags,prs)
  for D in [d['z']**2,max(1,d['M']//16)]:
   t=grouped_certificate(E,D,flags,prs,d,ab)
   print(json.dumps({k:t[k] for k in ['E','D','R026_lower','R027_site','R027_group','exact_margin_AUDIT_ONLY','group_gain']},indent=None),flush=True)
