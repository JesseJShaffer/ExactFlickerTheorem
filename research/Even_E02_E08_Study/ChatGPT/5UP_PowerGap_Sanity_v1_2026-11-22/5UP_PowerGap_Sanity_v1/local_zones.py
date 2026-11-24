from pathlib import Path
import numpy as np,math,csv,statistics,collections
D=Path('/mnt/data/5UP_PowerGap_Sanity_v1')
with (D/'anchors_comparison.csv').open() as f: a=list(csv.DictReader(f))
with (D/'matched_controls.csv').open() as f: c=list(csv.DictReader(f))
Mlist={int(x['M']) for x in a}|{int(x['M']) for x in c}
P=np.ones(2*max(Mlist)+1,dtype=bool);P[:2]=False
for p in range(2,math.isqrt(len(P)-1)+1):
 if P[p]:P[p*p::p]=False

def metrics(M):
 p=np.arange(7,M+1,2)
 pp=p[P[p]&P[2*M-p]]
 rs=(M-pp)[::-1]
 g=np.diff(rs)
 return {'near_mid_mean_gap':float(np.mean(g[:min(20,len(g))])),
         'near_ext_mean_gap':float(np.mean(g[-min(20,len(g)):])),
         'max_radius_gap':int(max(g)),
         'near_mid_first_radius':int(rs[0]),
         'q0_mean_gap':float(np.mean(np.diff(rs[rs<=M//4]))) if sum(rs<=M//4)>1 else float('nan'),
         'q3_mean_gap':float(np.mean(np.diff(rs[rs>3*M//4]))) if sum(rs>3*M//4)>1 else float('nan')}
ms={m:metrics(m) for m in sorted(Mlist)}
by=collections.defaultdict(list)
for x in c: by[int(x['anchor_M'])].append(int(x['M']))
rows=[]
for x in a:
 m=int(x['M']);b=int(x['base']);cs=[ms[j] for j in by[m]];v=ms[m]
 row={'base':b,'k':int(x['k']),'M':m,**v}
 for k in ['near_mid_mean_gap','near_ext_mean_gap','max_radius_gap','q0_mean_gap','q3_mean_gap','near_mid_first_radius']:
  vals=[u[k] for u in cs if not math.isnan(u[k])]
  med=statistics.median(vals)
  row[k+'_ctrl_median']=med
  row[k+'_ratio']=v[k]/med
 rows.append(row)
for b in [2,3,6]:
 r=[x for x in rows if x['base']==b]
 print('BASE',b,'N',len(r))
 for k in ['near_mid_mean_gap','near_ext_mean_gap','max_radius_gap','q0_mean_gap','q3_mean_gap','near_mid_first_radius']:
  ratios=[x[k+'_ratio'] for x in r]
  print(k, 'median_anchor',round(statistics.median(x[k] for x in r),2), 'med_ratio',round(statistics.median(ratios),3),'gt1',sum(x>1 for x in ratios))
with (D/'local_midpoint_extremis_gap_comparison.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0].keys()));w.writeheader();w.writerows(rows)
