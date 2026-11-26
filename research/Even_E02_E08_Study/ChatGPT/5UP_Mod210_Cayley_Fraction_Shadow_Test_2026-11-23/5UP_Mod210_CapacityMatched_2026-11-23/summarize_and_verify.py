#!/usr/bin/env python3
"""Summarize and independently reconcile the 5UP mod210/420 fractional shadow survey.
Standard-library only; run from inside output directory after the C++ producers.
"""
from pathlib import Path
import csv, math, statistics, collections, hashlib, json, zipfile
D=Path(__file__).resolve().parent

def read(name):
    with (D/name).open(newline='', encoding='utf-8') as f:return list(csv.DictReader(f))

def write(name, rows):
    if not rows:raise ValueError(name)
    with (D/name).open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def r8(x):return round(x,8)
def weighted(rows,field):
    n=sum(int(r['targets']) for r in rows)
    return sum(int(r['targets'])*float(r[field]) for r in rows)/n

def chisq(rows,denfield='targets',hitfield='first8_eligible_success_pct'):
    n=[int(r['targets']) for r in rows]
    if denfield=='targets':
        den=n; h=[round(n[i]*float(r[hitfield])/100) for i,r in enumerate(rows)]
    else:
        den=[round(float(r[denfield])*n[i]) for i,r in enumerate(rows)]
        h=[round(float(r[hitfield])*n[i]) for i,r in enumerate(rows)]
    pp=sum(h)/sum(den)
    if not 0<pp<1:return (0.,1.)
    x=sum((h[i]-den[i]*pp)**2/(den[i]*pp*(1-pp)) for i in range(len(rows)))
    df=len(rows)-1
    # Exact upper tail for df=4 or df=6, the relevant even degrees of freedom.
    v=x/2
    pval=math.exp(-v)*sum(v**k/math.factorial(k) for k in range(df//2))
    return x/df,pval

coarse=read('mod420_family_fraction_capacity_detail.csv')
phase=read('mod210_lifted_rayphase_capacity_detail.csv')
shadow=read('mod210_shadow_11_13_corrected_capacity.csv')
assert len(coarse)==700 and len(phase)==4340 and len(shadow)==980
cmap={(r['E_family'],r['E_mod210'],r['q'],r['fraction_j']):r for r in coarse}
pm=collections.defaultdict(list)
for r in phase:pm[(r['E_family'],r['E_mod210'],r['q'],r['fraction_j'])].append(r)
assert set(cmap)==set(pm)
for k,rs in pm.items():
    x=cmap[k]
    assert sum(int(r['targets']) for r in rs)==int(x['targets'])
    for name in ['mean_min_dist','first8_eligible_success_pct','mean_hits_pm25','mean_mod210_eligible_pm25','mean_pairs_first8_slots']:
        assert abs(weighted(rs,name)-float(x[name]))<1e-5,(k,name)
assert sum(int(r['targets']) for r in coarse if r['q']=='5')==6_000_000
assert sum(int(r['targets']) for r in coarse if r['q']=='7')==9_000_000
assert sorted({r['E_mod420'] for r in coarse})==sorted({r['E_mod420'] for r in phase})

# Fraction aggregate at fixed capacity and fixed physical window.
global_summary=[]
for fam in ('E02','E08','POOLED'):
    for q in (5,7):
        for j in range(1,q):
            g=[r for r in coarse if r['q']==str(q) and r['fraction_j']==str(j) and (fam=='POOLED' or r['E_family']==fam)]
            n=sum(int(r['targets']) for r in g)
            global_summary.append({'family':fam,'q':q,'fraction':f'{j}/{q}','targets':n,
                'mean_nearest_PA_PA_distance':r8(weighted(g,'mean_min_dist')),
                'mean_prime_source_rank':r8(weighted(g,'mean_prime_source_rank')),
                'mean_mod210_eligible_slot_rank':r8(weighted(g,'mean_eligible_slot_rank')),
                'any_PA_PA_among_first8_eligible_pct':r8(weighted(g,'first8_eligible_success_pct')),
                'any_PA_PA_among_first16_eligible_pct':r8(weighted(g,'first16_eligible_success_pct')),
                'PA_PA_hits_per8_eligible_positions':r8(weighted(g,'mean_pairs_first8_slots')),
                'PA_PA_hits_per16_eligible_positions':r8(weighted(g,'mean_pairs_first16_slots')),
                'PA_PA_hits_in_physical_pm25':r8(weighted(g,'mean_hits_pm25')),
                'mod210_eligible_positions_pm25':r8(weighted(g,'mean_mod210_eligible_pm25')),
                'prime_lower_sources_pm25':r8(weighted(g,'mean_prime_sources_pm25')),
                'PA_PA_per_mod210_eligible_pm25_pct':r8(100*weighted(g,'mean_hits_pm25')/weighted(g,'mean_mod210_eligible_pm25')),
                'PA_PA_per_prime_lower_source_pm25_pct':r8(100*weighted(g,'mean_hits_pm25')/weighted(g,'mean_prime_sources_pm25')),
                'PA_PA_proximity_pm25_success_pct':r8(weighted(g,'success_pm25_pct'))})
write('global_fraction_capacity_summary.csv',global_summary)

# 35 matching mod210 groups aggregated over E02 + E08 (same E%210 but different mod12).
lane_summary=[]
for R in range(2,210,6):
    for q in (5,7):
        for j in range(1,q):
            g=[x for x in coarse if int(x['E_mod210'])==R and int(x['q'])==q and int(x['fraction_j'])==j]
            assert len(g)==2
            lane_summary.append({'E_mod210':R,'q':q,'fraction':f'{j}/{q}','targets':sum(int(x['targets']) for x in g),
                'q_divides_E':int(R%q==0),
                'E02_near8_pct':r8(float(next(x for x in g if x['E_family']=='E02')['first8_eligible_success_pct'])),
                'E08_near8_pct':r8(float(next(x for x in g if x['E_family']=='E08')['first8_eligible_success_pct'])),
                'E08_minus_E02_near8_pp':r8(float(next(x for x in g if x['E_family']=='E08')['first8_eligible_success_pct'])-float(next(x for x in g if x['E_family']=='E02')['first8_eligible_success_pct'])),
                'pooled_first8_success_pct':r8(weighted(g,'first8_eligible_success_pct')),
                'pooled_PA_PA_hits_pm25':r8(weighted(g,'mean_hits_pm25')),
                'pooled_eligible_positions_pm25':r8(weighted(g,'mean_mod210_eligible_pm25')),
                'pooled_hit_per_eligible_pct':r8(100*weighted(g,'mean_hits_pm25')/weighted(g,'mean_mod210_eligible_pm25'))})
write('mod210_35_lane_fraction_paired.csv',lane_summary)

# Resonance effect: compare before and after capacity denominator.
resonance=[]
for q in (5,7):
 for j in range(1,q):
  for flag in (0,1):
   g=[r for r in coarse if int(r['q'])==q and int(r['fraction_j'])==j and int(int(r['E_mod210'])%q==0)==flag]
   n=sum(int(r['targets']) for r in g)
   resonance.append({'q':q,'fraction':f'{j}/{q}','q_divides_E':flag,'targets':n,'mean_hits_pm25':r8(weighted(g,'mean_hits_pm25')),
     'mean_eligible_pm25':r8(weighted(g,'mean_mod210_eligible_pm25')),
     'PA_PA_per_mod210_eligible_pct':r8(100*weighted(g,'mean_hits_pm25')/weighted(g,'mean_mod210_eligible_pm25')),
     'first8_eligible_success_pct':r8(weighted(g,'first8_eligible_success_pct'))})
write('resonance_capacity_normalization.csv',resonance)

# Phase chi-square across 5 or 7 phase bins for identical E mod420 and fixed fractional j/q.
shadowmap={(r['family'],r['E_mod420'],r['fraction_j'],r['ray_subphase']):r for r in shadow}
phase_heterogeneity=[]
for (fam,r210,q,j),rs in sorted(pm.items(),key=lambda a:(int(a[0][2]),a[0][0],int(a[0][1]),int(a[0][3]))):
    rs=sorted(rs,key=lambda r:int(r['ray_subphase']))
    raw_chi,raw_p=chisq(rs,'mean_mod210_eligible_pm25','mean_hits_pm25')
    k8_chi,k8_p=chisq(rs)
    rn={'family':fam,'E_mod210':int(r210),'E_mod420':int(rs[0]['E_mod420']),
        'q':int(q),'fraction':f'{j}/{q}','phase_cycles':len(rs),'targets':sum(int(x['targets']) for x in rs),
        'raw_window_pm25_chi_square_per_df':r8(raw_chi),'raw_window_pm25_upper_tail_p':raw_p,
        'equal8_slots_chi_square_per_df':r8(k8_chi),'equal8_slots_upper_tail_p':k8_p,
        'phase_range_mod210_eligible_pm25':r8(max(float(x['mean_mod210_eligible_pm25']) for x in rs)-min(float(x['mean_mod210_eligible_pm25']) for x in rs)),
        'phase_range_raw_PA_PA_per_eligible_pp':r8(max(float(x['PA_PA_per_eligible_pm25_pct']) for x in rs)-min(float(x['PA_PA_per_eligible_pm25_pct']) for x in rs)),
        'extra_upper_frozen_prime':(13 if int(q)==7 and int(j)==1 else 11 if int(q)==7 and int(j)==3 else ''),
        'after_upper_frozen_prime_chi_square_per_df':'','after_upper_frozen_prime_p':''}
    if rn['extra_upper_frozen_prime']:
        corr=[]
        for x in rs:
            y=shadowmap[(fam,x['E_mod420'],j,x['ray_subphase'])]
            corr.append({'targets':x['targets'],'cap':y['mean_eligible_no_upper_extra_prime'],'hits':x['mean_hits_pm25']})
        chi,pval=chisq(corr,'cap','hits')
        rn['after_upper_frozen_prime_chi_square_per_df']=r8(chi)
        rn['after_upper_frozen_prime_p']=pval
    phase_heterogeneity.append(rn)
write('residual_phase_heterogeneity_diagnostics.csv',phase_heterogeneity)

shadow_examples=[]
for r in shadow:
    if (r['family']=='E08' and int(r['E_mod420']) in (164,176) and ((int(r['E_mod420'])==164 and int(r['fraction_j'])==3) or (int(r['E_mod420'])==176 and int(r['fraction_j'])==1))):
        shadow_examples.append(r)
write('selected_11_13_shadow_examples.csv',shadow_examples)

# Structured totals of diagnostics: exploratory p-values apply to repeated targets only as a heuristic.
diag=[]
for q in (5,7):
 for j in range(1,q):
  x=[r for r in phase_heterogeneity if r['q']==q and r['fraction']==f'{j}/{q}']
  alpha=.05/len(phase_heterogeneity)
  diag.append({'q':q,'fraction':f'{j}/{q}','group_count':len(x),'per_group_df':q-1,
   'mean_raw_window_chi_square_per_df':r8(statistics.mean(r['raw_window_pm25_chi_square_per_df'] for r in x)),
   'raw_5pct_nominal_flag_count':sum(r['raw_window_pm25_upper_tail_p']<.05 for r in x),
   'raw_global_Bonferroni_flag_count':sum(r['raw_window_pm25_upper_tail_p']<alpha for r in x),
   'mean_equal8_chi_square_per_df':r8(statistics.mean(r['equal8_slots_chi_square_per_df'] for r in x)),
   'mean_corrected_window_chi_square_per_df':r8(statistics.mean(r['after_upper_frozen_prime_chi_square_per_df'] for r in x)) if any(r['after_upper_frozen_prime_chi_square_per_df']!='' for r in x) else '',
   'corrected_global_Bonferroni_flag_count':sum(r['after_upper_frozen_prime_p']<alpha for r in x if r['after_upper_frozen_prime_p']!=''),
   'mean_phase_eligible_slot_spread':r8(statistics.mean(r['phase_range_mod210_eligible_pm25'] for r in x))})
write('residual_phase_effect_summary.csv',diag)

# Best fraction in a given locked E mod420 and q, contrasting physical vs prime-source preference.
bests=[]
for fam in ('E02','E08'):
 for r210 in range(2,210,6):
  for q in (5,7):
   g=[r for r in coarse if r['E_family']==fam and int(r['E_mod210'])==r210 and int(r['q'])==q]
   assert len(g)==q-1
   slot=max(g,key=lambda r:float(r['first8_eligible_success_pct']))
   prime=min(g,key=lambda r:float(r['mean_prime_source_rank']))
   physical=min(g,key=lambda r:float(r['mean_min_dist']))
   bests.append({'family':fam,'E_mod210':r210,'E_mod420':int(g[0]['E_mod420']),'q':q,'targets':int(g[0]['targets']),
      'best_first8_eligible_fraction':f"{slot['fraction_j']}/{q}",
      'best_mean_prime_source_rank_fraction':f"{prime['fraction_j']}/{q}",
      'best_nearest_physical_distance_fraction':f"{physical['fraction_j']}/{q}"})
write('preferred_fractions_at_fixed_mod210.csv',bests)

# Summarize exact counts and provenance; source files remain untouched.
results={
 'input_rows_each_q':1666665,'comparison_targets_high_range':1500000,
 'fractions_per_target':10,'PA_PA_fractional_comparisons':15000000,
 'E_mod210_lanes':35,'E_mod420_family_lanes':70,
 'fraction_capacity_detail_rows':len(coarse), 'lifted_fraction_phase_rows':len(phase),
 'corrected_upper_shadow_phase_rows':len(shadow),
 'q5_original_phase_diagnostics_mean_chi2_per_df':statistics.mean(r['raw_window_pm25_chi_square_per_df'] for r in phase_heterogeneity if r['q']==5),
 'q7_j1_before_after':[next(x for x in diag if x['q']==7 and x['fraction']=='1/7')[k] for k in ('mean_raw_window_chi_square_per_df','mean_corrected_window_chi_square_per_df')],
 'q7_j3_before_after':[next(x for x in diag if x['q']==7 and x['fraction']=='3/7')[k] for k in ('mean_raw_window_chi_square_per_df','mean_corrected_window_chi_square_per_df')],
}
(D/'verification.json').write_text(json.dumps(results,indent=2))
print(json.dumps(results,indent=2))
print('Best fraction counts in 70 phase groups:',collections.Counter((x['q'],x['best_first8_eligible_fraction']) for x in bests))
