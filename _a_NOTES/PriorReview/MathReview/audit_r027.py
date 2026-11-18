#!/usr/bin/env python3
"""R027 primary nonnegative per-site signed boundary charges; bounded verification."""
import csv,json,sys,time
from pathlib import Path
O=Path('/mnt/data/r027_work')
sys.path[:0]=[str(O),'/mnt/data/r026_work','/mnt/data/r025_work']
from r027_joint_boundary import certificate
from r026_boundary_tail import candidate_populations
from r025_conductor_ledger import populations,sieve
parent=list(csv.DictReader(open('/mnt/data/r026_work/R026_Pivot_Boundary_Certificate_Grid.csv')))
Es=sorted({int(r['E']) for r in parent});assert len(Es)==216
sieveflags,prs=sieve(max(Es));lookup={(int(r['E']),int(r['D'])):r for r in parent}
rows=[];start=time.monotonic()
for index,E in enumerate(Es):
 d=populations(E,sieveflags,prs);ab=candidate_populations(E,sieveflags,prs)
 for D in sorted({d['z']**2,max(1,d['M']//16)} | ({4,5} if E==128 else set())):
  x=certificate(E,D,sieveflags,prs,d,ab)
  p=lookup[(E,D)]
  assert x['R026_lower']==int(p['R026_lower'])
  assert x['exact_margin_AUDIT_ONLY']==int(p['exact_margin_AUDIT_ONLY'])
  assert x['R026_charge']==int(p['pivot_boundary_charge'])
  assert x['R025_lower']<=x['R026_lower']<=x['R027_lower']<=x['exact_margin_AUDIT_ONLY']
  rows.append(x)
 if index%50==0:print('R027 audited',index+1,'/',len(Es),'E',E,flush=True)
path=O/'R027_Signed_Pivot_Certificate_Grid.csv'
with path.open('w',newline='') as f:
 wr=csv.DictWriter(f,fieldnames=list(rows[0]));wr.writeheader();wr.writerows(rows)
chosen={(int(v['E']),int(v['D'])):v for v in rows}
z2=[next(t for t in rows if t['E']==E and t['D']==t['z']**2) for E in Es]
assert len(z2)==216
rep=dict(status='PASS',targets=len(Es),policies=len(rows),max_E=max(Es),
  improved_policies=sum(x['gain']>0 for x in rows),z2_positive=sum(x['R027_lower']>0 for x in z2),
  z2_improved=sum(x['gain']>0 for x in z2),z2_new_positive=sum(x['R026_lower']<=0<x['R027_lower'] for x in z2),
  largest_gain=max(x['gain'] for x in rows),max_z2_gain=max(x['gain'] for x in z2),
  total_sitewise_pairs=sum(x['source_pair_cancellations']+x['cofactor_pair_cancellations'] for x in rows),
  all_parent_bounds_and_exact_margins_matched=True, all_residuals_nonnegative=True,
  seconds=round(time.monotonic()-start,3),
  cases=[x for x in z2 if x['E'] in (128,500,10000,100000,1000000,1200000,1500002,2000002,6006002,10000002)],
  counterexamples_to_universal_strict_cutoff=[x for x in rows if x['R027_lower']<=0][:20])
(O/'R027_Primary_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps({k:v for k,v in rep.items() if k not in ('cases','counterexamples_to_universal_strict_cutoff')},indent=2))
