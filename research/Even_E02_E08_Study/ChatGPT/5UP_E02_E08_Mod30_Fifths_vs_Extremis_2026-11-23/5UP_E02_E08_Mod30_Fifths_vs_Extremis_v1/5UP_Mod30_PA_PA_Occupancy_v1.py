import csv,json
from pathlib import Path
from collections import defaultdict
src=Path('/mnt/data/5UP_E02_E08_FullFamily_Survey_v1/per_target_fullfamilies.csv')
out=Path('/mnt/data/5UP_Mod30_PA_PA_Fifths_occupancy_to_1M.csv')
agg=defaultdict(lambda:[[0,0] for _ in range(5)])
counts=defaultdict(int)
with src.open(newline='') as f:
 r=csv.reader(f);heads=next(r);idx={k:j for j,k in enumerate(heads)}
 rp=[[idx[f'bin{b:02d}_pairs'] for b in range(k*4,k*4+4)] for k in range(5)]
 rc=[[idx[f'bin{b:02d}_candidates'] for b in range(k*4,k*4+4)] for k in range(5)]
 for z in r:
  e=int(z[idx['E']]);fam=z[idx['family']]
  if e<98 or e>1000000:continue
  md=e%30
  for key in ((fam,md),(fam,'ALL')):
   a=agg[key];counts[key]+=1
   for k in range(5):
    a[k][0]+=sum(int(z[i]) for i in rp[k]);a[k][1]+=sum(int(z[i]) for i in rc[k])
with out.open('w',newline='') as f:
 w=csv.writer(f)
 w.writerow(['family','E_mod30','n_targets','radius_band','radius_r_over_M_low_pct','radius_r_over_M_high_pct','lower_prime_p_over_M_low_pct','lower_prime_p_over_M_high_pct','true_PA_PA_p_ge7','admissible_chords_p_ge7','true_prime_hit_rate_pct','share_of_all_PA_PA_pct'])
 for key,a in sorted(agg.items(),key=lambda x:(x[0][0],str(x[0][1]))):
  pairs=sum(v[0] for v in a)
  for k,(p,c) in enumerate(a):
   w.writerow([key[0],key[1],counts[key],f'F{k+1}',k*20,(k+1)*20,(4-k)*20,(5-k)*20,p,c,round(100*p/c,6),round(100*p/pairs,6)])
print('Written:',out)
for key,a in sorted(agg.items(),key=lambda x:(x[0][0],str(x[0][1]))):
 print(key,counts[key], 'all',sum(v[0] for v in a), 'PA PA hit% by fifth [mid to ext]:',*[round(100*p/c,4) for p,c in a], 'share% by fifth:',*[round(100*p/sum(v[0] for v in a),3) for p,c in a])
