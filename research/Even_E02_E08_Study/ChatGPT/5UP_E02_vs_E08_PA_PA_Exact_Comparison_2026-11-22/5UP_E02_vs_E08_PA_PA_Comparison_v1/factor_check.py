#!/usr/bin/env python3
"""Independent post-hoc factor-support accounting for E02-vs-E08 exact PA-PA survey."""
import csv, math, statistics, collections, json, hashlib
from pathlib import Path
P=Path(__file__).resolve().parent
rows=list(csv.DictReader(open(P/'per_target.csv',newline='')))

def oddprimefactors(n):
    factors=[]
    d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0:n//=d;e+=1
            factors.append((d,e))
        d=3 if d==2 else d+2
    if n>1:factors.append((n,1))
    return [(p,e) for p,e in factors if p%2]

def G(M):
    f=oddprimefactors(M)
    v=1.
    for p,e in f:v*=((p-1)/(p-2))
    return f,v
for r in rows:
    M=int(r['M']);fs,weight=G(M)
    r['odd_factor_support']=';'.join(map(str,[p for p,e in fs]))
    r['odd_factor_exponents']=';'.join(f'{p}^{e}' for p,e in fs)
    r['support_S']=weight
    r['corrected_norm_gap']=float(r['mean_gap_over_lnE2'])*weight
    r['min_odd_factor']=fs[0][0] if fs else 0
    r['no_prime_under_23']=int(not any(p<23 for p,e in fs))
    r['no_prime_under_50']=int(not any(p<50 for p,e in fs))

with open(P/'per_target_factor_adjusted.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def median(a):return float(statistics.median(a))
ks=range(10,23,2)
out=[]
for k in ks:
    block=[r for r in rows if int(r['anchor_k'])==k]
    power=next(r for r in block if r['cohort']=='E08_power2_odd_exponent')
    for g in ('E02','E10','E04','E08_nonpower'):
        rr=[r for r in block if r['cohort']==g]
        clean23=[r for r in rr if int(r['no_prime_under_23'])]
        clean50=[r for r in rr if int(r['no_prime_under_50'])]
        out.append({'k':k,'E_anchor':2**(k+1),'group':g,
            'control_n':len(rr),'n_no_odd_support_under_23':len(clean23),'n_no_odd_support_under_50':len(clean50),
            'power_norm_gap':float(power['mean_gap_over_lnE2']),
            'power_corrected_gap':float(power['corrected_norm_gap']),
            'ctrl_median_norm_gap':median(float(r['mean_gap_over_lnE2']) for r in rr),
            'ctrl_median_corrected_gap':median(float(r['corrected_norm_gap']) for r in rr),
            'ctrl_median_S':median(float(r['support_S']) for r in rr),
            'power_over_ctrl_raw':float(power['mean_gap_over_lnE2'])/median(float(r['mean_gap_over_lnE2']) for r in rr),
            'power_over_ctrl_adjusted':float(power['corrected_norm_gap'])/median(float(r['corrected_norm_gap']) for r in rr),
            'power_over_ctrl_clean23':(float(power['mean_gap_over_lnE2'])/median(float(r['mean_gap_over_lnE2']) for r in clean23)) if clean23 else '',
            'power_over_ctrl_clean50':(float(power['mean_gap_over_lnE2'])/median(float(r['mean_gap_over_lnE2']) for r in clean50)) if clean50 else ''})
with open(P/'factor_matched_band_comparison.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
print('POWER VS CONTROL RATIOS BY FACTOR SUPPORT:')
for g in ('E02','E10','E04','E08_nonpower'):
    z=[r for r in out if r['group']==g]
    print(g,'median raw',round(median(r['power_over_ctrl_raw'] for r in z),4),
          'median supportadjusted',round(median(r['power_over_ctrl_adjusted'] for r in z),4),
          'late >=14',round(median(r['power_over_ctrl_adjusted'] for r in z if r['k']>=14),4),
          'n clean23', [r['n_no_odd_support_under_23'] for r in z]);
    print(' ratios_adj:',[round(r['power_over_ctrl_adjusted'],3) for r in z])
manifest_path=P/'manifest.json'
manifest=json.load(open(manifest_path))
manifest['factor_control']={'method':'Post-hoc multiplicative odd support S(M)=prod_{odd prime p|M}(p-1)/(p-2); descriptive, not theorem or new PA-PA count',
 'files':['per_target_factor_adjusted.csv','factor_matched_band_comparison.csv']}
for fp in [P/'per_target_factor_adjusted.csv',P/'factor_matched_band_comparison.csv']:
    manifest['hashes'][fp.name]=hashlib.sha256(fp.read_bytes()).hexdigest()
with open(manifest_path,'w') as f:json.dump(manifest,f,indent=2)
