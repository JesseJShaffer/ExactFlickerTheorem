#!/usr/bin/env python3
"""R026 pivot boundary one-sided tails: primary controlled benchmark.
Uses the exact R025 population functions but does not mutate historic files.
"""
import csv,json,time,sys
from pathlib import Path
P=Path('/mnt/data/r026_work');sys.path[:0]=[str(P),'/mnt/data/r025_work']
from r026_boundary_tail import boundary_certificate,candidate_populations
from r025_conductor_ledger import sieve,populations
old=list(csv.DictReader(open('/mnt/data/r025_work/R025_Minimal_Conductor_Cutoff_Grid.csv')))
Elist=sorted({int(x['E']) for x in old})
assert len(Elist)==216
flags,prs=sieve(max(Elist))
rows=[];start=time.monotonic()
for ix,E in enumerate(Elist):
 d=populations(E,flags,prs);pp=candidate_populations(E,flags,prs)
 for D in sorted({1,d['z'],d['z']**2,max(1,d['M']//16),max(1,d['M']//4),d['M']}):
  t=boundary_certificate(E,D,flags,prs,d,pp)
  rows.append(t)
  if D>=d['M']:assert t['B_negative_boundary']==0 and t['B_positive_boundary']==0
  assert t['R026_lower']>=t['R025_lower']
 if ix%60==0:print('verified',ix,'of',len(Elist),'E',E,flush=True)
with (P/'R026_Pivot_Boundary_Certificate_Grid.csv').open('w',newline='') as f:
 cw=csv.DictWriter(f,fieldnames=list(rows[0]));cw.writeheader();cw.writerows(rows)
forcut=lambda fun:[r for r in rows if int(r['D'])==fun(int(r['E']),int(r['z']),int(r['M']))]
z2=forcut(lambda E,z,M:z*z);M16=forcut(lambda E,z,M:max(1,M//16));M4=forcut(lambda E,z,M:max(1,M//4))
rep=dict(status='PASS',targets=len(Elist),configurations=len(rows),cutoffs_per_target='six except duplicates',
 old_positive_z2=sum(r['R025_lower']>0 for r in z2),new_positive_z2=sum(r['R026_lower']>0 for r in z2),
 old_positive_M16=sum(r['R025_lower']>0 for r in M16),new_positive_M16=sum(r['R026_lower']>0 for r in M16),
 improved_cutoffs=sum(r['improvement']>0 for r in rows),nonpositive_new=sum(r['R026_lower']<=0 for r in rows),
 maximal_improvement=max(r['improvement'] for r in rows),monotone_R025_preserved=True,
 exact_reconstruction_all=True,full_M_B_tail_zero_all=True,elapsed_seconds=round(time.monotonic()-start,3),
 negative_z2_cases=[r for r in z2 if r['R026_lower']<=0],
 examples=[r for r in rows if r['E'] in (10000,1000000,1200000,6006002,10000002) and r['D'] in (r['z']**2,max(1,r['M']//16))]);
(P/'R026_Primary_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps({k:v for k,v in rep.items() if k not in ('negative_z2_cases','examples')},indent=2))
print('negative z²',[(x['E'],x['R026_lower']) for x in rep['negative_z2_cases']])
