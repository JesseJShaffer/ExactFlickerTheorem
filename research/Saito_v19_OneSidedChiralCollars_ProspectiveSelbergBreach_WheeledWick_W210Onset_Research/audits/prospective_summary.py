from pathlib import Path
import json
from collections import Counter
from fractions import Fraction
def summary(folder):
    def read(i):return json.loads((folder/f'F{i}.json').read_bytes())
    f1,f2,f3,f4,f5,f6,f7,f8=(read(k) for k in range(1,9))
    grids=[*f1['grid_A'],*f1['grid_B']]
    def priority(r):
        n,w,g,l,side,k=r['N'],r['W'],r['track'],r['level'],r['collar'],r['k']
        if g=='B':return n<=4096 and ((side=='BUF'and k in (1,2,4))or(side=='BUF+'and k in (2,3,4)))
        return ((side=='BUF'and 1<=k<=4)or(side=='BUF+'and 2<=k<=5)) and (l<=2 or n<=8192)
    required=[r for r in grids if priority(r)]
    assert len(required)==832 and sum(r['track']=='B' for r in required)==288
    budgets=f2['rows'];assert len(budgets)==204 and all(r['ticks'][1]-r['ticks'][0]<=1 for r in budgets)
    std=[];selected=[];proposed=[];alt=[];saddles=[];counts=Counter();missing=[];floors=[]
    for r in f3['rows']:
        t=r['combined_full_ticks'];n,b=r['N'],r['base']
        sh=t[1]-t[0];std.append([n,b,sh]);al=r.get('candidate',{}).get('g')
        if al:
            v=al.get('independent_full_ticks',al['full_ticks'])
            lows=[al['full_ticks'][0],v[0]]
            highs=[al['full_ticks'][1],v[1]]
            if 'saturated_lower_tick' in al:lows.append(al['saturated_lower_tick'])
            aw=min(highs)-max(lows);proposed.append([n,b,aw])
        if r.get('alternative_repriced'):alt.append([n,b])
        if r['within_32']:
            tr=r['tracks']['p2'];counts[tr['verdict']]+=1
            selected.append([n,b,sh if tr['sel']=='standard' else aw])
            if tr['global_ratio'][1]-tr['global_ratio'][0]<=1:saddles.append([n,b])
            if tr['integer_prime_floor']>0:floors.append([n,b,tr['integer_prime_floor']])
        if sh>1:missing.append([n,b,sh])
    on=[r for r in f1['first_zeros'] if r['exact_first_zero'] is not None]
    check=lambda rows:sum(z[-1]<=1 for z in rows)
    case=[r for r in f5['rows'] if r['N']==262144 and r['K']==9]
    sizes=[(s['z_cube_minus_U']>0,s['z_cube_minus_Q_square']>0)for r in case for s in r['shapes']]
    trend=[]
    for w in (1,6,30):
        series=sorted((r['N'],r['first'])for r in f6['ascending_grid'] if r['W']==w)
        for k in range(3):
            ratios=[Fraction(ms[k],n) for n,ms in series];steps=list(zip(ratios,ratios[1:]))
            trend.append([w,k,sum(b>a for a,b in steps),sum(b==a for a,b in steps),str(ratios[0]),str(ratios[-1])])
    return dict(ascending_ratio_trend=trend,evidence_class='CERTIFIED_FINITE',required_collar_grid=len(required),widths_closed=len(on),widths_total=len(f1['first_zeros']),collar_grid_missing=f1['uncertified_grid_cases'],
        collar_structural_one_sided_columns_checked=sum(r['smooth_donors'] for r in grids if r['collar']=='BUF+'),
        fixed_budget_total=len(budgets),full_standard_one_tick=check(std),full_selected_one_tick=check(selected),
        full_proposed_one_tick=check(proposed),standard_total=len(std),selected_total=len(selected),additional_optimized_total=len(proposed),
        extra_repriced_upper_only=alt,standard_widths=std,selected_widths=selected,additional_optimized_widths=proposed,
        single_tick_global_saddles=saddles,track_A_verdicts=dict(counts),prime_floors=floors,
        wick_cube=sum(a for a,b in sizes),s_three_halves=sum(b for a,b in sizes),
        W3_at_max=[[r['W'],[s['z']for s in r['shapes']]] for r in case],
        pure_131072=[[r['W'],r['first']] for r in f6['ascending_grid']if r['N']==131072],
        equal_width_controls={k:dict(Counter(r['tracks'][k]['verdict'] for r in f3['rows']if k in r['tracks']))for k in ('b1','p3')},
        packing_cells=len(f8['rows']),CRT_checks=f8['direct_CRT_comparisons'])
