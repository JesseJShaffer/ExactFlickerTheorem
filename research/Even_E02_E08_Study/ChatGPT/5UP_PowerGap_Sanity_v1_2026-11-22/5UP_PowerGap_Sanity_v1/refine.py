import csv, math, statistics, json
from collections import defaultdict
from pathlib import Path
P=Path('/mnt/data/5UP_PowerGap_Sanity_v1')
def read(p):
 with (P/p).open(newline='') as f: return list(csv.DictReader(f))
orig=read('anchors_comparison.csv'); controls=read('matched_controls.csv')

def oddfactor(n):
 ps=[]
 while n%2==0:n//=2
 d=3
 while d*d<=n:
  if n%d==0:
   ps.append(d)
   while n%d==0:n//=d
  d+=2
 if n>1:ps.append(n)
 return ps

def S(n):
 return math.prod((p-1)/(p-2) for p in oddfactor(n))
# goldbach series excludes prime 2 and includes 3; only scale comparisons, not theorem.
matched=defaultdict(list)
for row in controls: matched[int(row['anchor_M'])].append(row)
rows=[]
for o in orig:
 b=int(o['base']);m=int(o['M']);aS=S(m);cs=matched[m]
 raw=float(o['mean_radius_gap']);midS=raw*aS
 ctrl_norm=[float(z['mean_radius_gap'])*S(int(z['M'])) for z in cs]
 q=[5,7,11,13,17,19]
 sig=[z for z in cs if all((int(z['M'])%p==0)==(m%p==0) for p in q)]
 siggap=[float(z['mean_radius_gap']) for z in sig]
 # Compare full-control normalized mean radius gaps, same near size and mod6
 rows.append({'base':b,'k':int(o['k']),'M':m,'family':o['E_family'],
     'odd_support':';'.join(map(str,oddfactor(m))),'S_power':aS,
     'raw_mean_gap':raw,'raw_gap_vs_controls':float(o['ratio_gap_to_matched_control']),
     'S_adjusted_gap':midS,'S_adjusted_median_control':statistics.median(ctrl_norm),
     'S_adjusted_vs_controls':midS/statistics.median(ctrl_norm),
     'signature_controls':len(sig),'signature_median_gap':statistics.median(siggap),
     'signature_gap_ratio':raw/statistics.median(siggap),
     'median_controls_S':statistics.median([S(int(z['M'])) for z in cs]),
     'power_bracketing_prime_gap':int(o['prime_bracket_gap']),
     'bracket_vs_controls':float(o['ratio_prime_bracket_to_matched_control'])})
for b in [2,3,6]:
 r=[x for x in rows if x['base']==b]
 print('BASE',b,'n',len(r),'S',r[0]['S_power'],'rawgap_ratio_med',round(statistics.median(x['raw_gap_vs_controls'] for x in r),4),'adjusted_ratio_med',round(statistics.median(x['S_adjusted_vs_controls'] for x in r),4),'sig_ratio_med',round(statistics.median(x['signature_gap_ratio'] for x in r),4),'sig_n_range',min(x['signature_controls'] for x in r),max(x['signature_controls'] for x in r),'adjusted_sign',sum(x['S_adjusted_vs_controls']>1 for x in r),'sig_sign',sum(x['signature_gap_ratio']>1 for x in r))
for r in rows:print('R',r['base'],r['k'],r['M'], 'raw',round(r['raw_gap_vs_controls'],3),'S-adjust',round(r['S_adjusted_vs_controls'],3),'sig',round(r['signature_gap_ratio'],3),'sigN',r['signature_controls'])
with (P/'controls_factor_adjusted.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0].keys()));w.writeheader();w.writerows(rows)
(P/'factor_summary.json').write_text(json.dumps({'source':'exact PAPA computed in 5UP_PowerGap_Sanity_v1','normalization':'local factor S(M)=prod_{odd p divides M}(p-1)/(p-2), normalized mean gap = raw mean gap * S(M)','small factor matched_controls':'same M mod6, plus divisibility for 5,7,11,13,17,19','rows':rows},indent=2))
