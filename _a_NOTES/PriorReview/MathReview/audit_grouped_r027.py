#!/usr/bin/env python3
"""Primary grouped-pivot independent-regression to R026 finite certificate grid."""
from pathlib import Path
import csv,json,sys,time
O=Path('/mnt/data/r027_work');sys.path[:0]=[str(O),'/mnt/data/r026_work','/mnt/data/r025_work']
from r027_grouped_pivot import grouped_certificate
from r026_boundary_tail import candidate_populations
from r025_conductor_ledger import sieve,populations
parent=list(csv.DictReader(open('/mnt/data/r026_work/R026_Pivot_Boundary_Certificate_Grid.csv')))
Es=sorted({int(r['E']) for r in parent}); flags,prs=sieve(max(Es));lookup={(int(r['E']),int(r['D'])):r for r in parent}
rows=[];start=time.monotonic()
for i,E in enumerate(Es):
 d=populations(E,flags,prs);ab=candidate_populations(E,flags,prs)
 for D in sorted({d['z']**2,max(1,d['M']//16)}|({4,5} if E==128 else set())):
  t=grouped_certificate(E,D,flags,prs,d,ab)
  assert t['R026_lower']==int(lookup[(E,D)]['R026_lower'])
  assert t['exact_margin_AUDIT_ONLY']==d['margin']
  # Only flat fields in audit CSV; full signed groups retained in math proof script.
  rows.append({k:v for k,v in t.items() if not isinstance(v,dict)})
 if i%60==0:print('Grouped R027',i+1,'/',len(Es),'E',E,flush=True)
with (O/'R027_Pivot_Group_Certificate_Grid.csv').open('w',newline='') as f:
 wr=csv.DictWriter(f,fieldnames=list(rows[0]));wr.writeheader();wr.writerows(rows)
z2=[x for x in rows if x['D']==x['z']**2]
assert len(z2)==len(Es)
rep=dict(status='PASS',targets=len(Es),policies=len(rows),max_E=max(Es),
 improved_vs_R026=sum(x['full_gain']>0 for x in rows),improved_over_site=sum(x['group_gain']>0 for x in rows),
 z2_positive=sum(x['R027_group']>0 for x in z2),z2_improved=sum(x['full_gain']>0 for x in z2),
 z2_newly_positive=sum(x['R026_lower']<=0<x['R027_group'] for x in z2),
 max_group_gain=max(x['group_gain'] for x in rows),max_total_gain=max(x['full_gain'] for x in rows),
 exact_full_margin_reconstructed_all=True, all_bounds_valid=True,
 elapsed_seconds=round(time.monotonic()-start,3),
 examples=[x for x in z2 if x['E'] in (128,500,10000,100000,1000000,1200000,1500002,2000002,6006002,10000002)],
 negative_cases=[x for x in rows if x['R027_group']<=0][:12])
(O/'R027_Grouped_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps({k:v for k,v in rep.items() if k not in ('examples','negative_cases')},indent=2))
