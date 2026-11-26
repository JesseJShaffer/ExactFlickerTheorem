import csv, statistics, math, json, collections
from pathlib import Path
P=Path(__file__).resolve().parent
R=list(csv.DictReader(open(P/'sqrt_extremis_all.csv',newline='')))
D={int(d['E']):d for d in csv.DictReader(open(P/'per_target_fullfamilies.csv',newline=''))}
F=lambda x:float(x)
I=lambda x:int(x)
agg=[]

def summ(group,name):
 def total(v):return sum(I(r[v]) for r in group)
 def median(v):return round(statistics.median(F(r[v]) for r in group),5)
 n=len(group); extN=total('n_candidates_extW'); extHit=total('n_hits_extW'); sqN=total('n_candidates_sqrtW');sqHit=total('n_hits_sqrtW')
 outN=total('n_candidates_outer');outHit=total('n_hits_outer');inN=total('n_candidates_inner');inHit=total('n_hits_inner')
 d={'label':name,'targets':n,'median_sqrt_E':median('sqrt_floor'),'median_abs_nearest_sqrt_primepair_delta':median('dist_sqrt_abs'), 'median_nearest_sqrt_rel':median('dist_sqrt_rel'), 'median_dist_ext_all_pminus3':median('dist_ext_all'), 'median_dist_ext_high_pminus7':median('dist_ext_high'),'pct_boundary_p3_primepair':100*total('ext_hit_boundary3')/n,'pct_nearest_sqrt_primepair_outerside':100*total('nearest_side_same_as_ext')/n,
    'quarter_ext_candidates':extN,'quarter_ext_hits':extHit,'quarter_sqrt_candidates':sqN,'quarter_sqrt_hits':sqHit,'ext_rate_per_candidate_pct':100*extHit/extN,'sqrt_rate_per_candidate_pct':100*sqHit/sqN,'ext_rate_per_physical_width_pct':None,'sqrt_rate_per_physical_width_pct':None,'pct_ext_quarter_nonempty':100*total('extW_nonempty')/n,'pct_sqrt_quarter_nonempty':100*total('sqrtW_nonempty')/n,
    'outer_pre_sqrt_candidates':outN,'outer_pre_sqrt_hits':outHit,'inner_post_sqrt_candidates':inN,'inner_post_sqrt_hits':inHit,'outer_rate_per_candidate_pct':100*outHit/outN,'inner_rate_per_candidate_pct':100*inHit/inN,'pct_outer_pre_sqrt_nonempty':100*total('outer_nonempty')/n,'pct_inner_post_sqrt_nonempty':100*total('inner_nonempty')/n,
    'pct_nearest_sqrt_within_quarter_window':100*total('near_sqrt_within_W_2')/n,
    'pct_nearest_sqrt_closer_than_ext':100*sum(F(r['dist_sqrt_abs'])<F(r['dist_ext_all']) for r in group)/n,
    'pct_ext_closer_than_sqrt':100*sum(F(r['dist_sqrt_abs'])>F(r['dist_ext_all']) for r in group)/n,
    'median_nearest_sqrt_p':median('near_sqrt_p')}
 Wsum=sum(I(r['W_quarter']) for r in group)
 d['ext_rate_per_physical_width_pct']=100*extHit/Wsum
 d['sqrt_rate_per_physical_width_pct']=100*sqHit/Wsum
 return {k:round(v,6) if isinstance(v,float) else v for k,v in d.items()}
for name,rs in [('All',R),('E02',[r for r in R if r['family']=='E02']),('E08',[r for r in R if r['family']=='E08']),('E02 E>=10000',[r for r in R if r['family']=='E02' and I(r['E'])>=10000]),('E08 E>=10000',[r for r in R if r['family']=='E08' and I(r['E'])>=10000])]:agg.append(summ(rs,name))
for a,b in [(98,1000),(1000,10000),(10000,100000),(100000,500000),(500000,1000001)]:
 for fam in ['E02','E08']:
  rr=[r for r in R if a<=I(r['E'])<b and r['family']==fam]
  if rr:agg.append(summ(rr,f'{fam} {a}..{b-1}'))
for fam in ['E02','E08']:
 for species in ['Core_Unit','Core_Singleton','Core_MultiPrime','Core_PurePower','Core_Mixed']:
  rr=[r for r in R if r['family']==fam and D[I(r['E'])]['oddcore_type']==species]
  if rr:agg.append(summ(rr,f'{fam} {species}'))
with open(P/'sqrt_extremis_summary.csv','w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=agg[0].keys());w.writeheader();w.writerows(agg)
for x in agg:print(x['label'],'n',x['targets'],'median_delta_sqrt',x['median_abs_nearest_sqrt_primepair_delta'],'median_delta_ext_all',x['median_dist_ext_all_pminus3'],'pct_closer_sqrt',x['pct_nearest_sqrt_closer_than_ext'],'rate p sqrt/ext',x['sqrt_rate_per_candidate_pct'],x['ext_rate_per_candidate_pct'],'rate physical sqrt/ext',x['sqrt_rate_per_physical_width_pct'],x['ext_rate_per_physical_width_pct'],'pctnonempty sqrt/ext',x['pct_sqrt_quarter_nonempty'],x['pct_ext_quarter_nonempty'],'outer/inner hits',x['outer_pre_sqrt_hits'],x['inner_post_sqrt_hits'])
print('rows',len(R),'first and last',R[0]['E'],R[-1]['E'],'data join',len(D))
json.dump({'source_domain': 'E02,E08 [98,1000000]','family':agg[:3]},open(P/'sqrt_extremis_summary.json','w'),indent=2)
