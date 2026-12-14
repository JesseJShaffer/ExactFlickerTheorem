"""Fail-closed v11 EFT-tail receipt and exact arithmetic contracts."""
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
from pathlib import Path
from predictors import source_bank,log_ratio,LN2,SCALE
from rational_lp import laminar_rational,critical

HERE=Path(__file__).resolve().parent
PART='partial_bank_constrained_lp'
NAMES={'native/unit','native/bits','lambda37_66/unit','lambda37_66/bits'}

def demand(test,message):
    if not test:raise ValueError(message)

def lp_oracle():
    groups={(0,0):{-3:1,2:1},(0,1):{-2:1},(1,0):{5:1}}
    bounds={():[Q(3,2),Q(5,2)],(0,):[Q(1),Q(2)],(1,):[Q(1,2),Q(1)],(0,0):[Q(1,2),Q(3,2)],(0,1):[Q(0),Q(1)],(1,0):[Q(1,2),Q(1)]}
    keys=[(0,0),(0,0),(0,1),(1,0)];cost=[-3,2,-2,5];legal=[]
    for values in product((Q(0),Q(1,2),Q(1)),repeat=4):
        if all(lo<=sum((v for v,k in zip(values,keys) if k[:len(key)]==key),Q(0))<=hi for key,(lo,hi) in bounds.items()):
            legal.append(sum((v*c for v,c in zip(values,cost)),Q(0)))
    demand(min(legal)==laminar_rational(groups,bounds),'Fractional allocation minimum')
    demand(max(legal)==laminar_rational(groups,bounds,True),'Fractional allocation maximum')
    demand(Q(critical(lambda d:Q(3,7)-5*d)['delta_crit'])==Q(3,35),'Parametric exact crossing')
    demand(Q(critical(lambda d:max(Q(0),Q(3,7)-5*d))['delta_crit'])==Q(3,35),'First zero before plateau')
    lo,hi=log_ratio(2);demand(Q(lo,SCALE)<Q(693147180559945310,10**18) and Q(hi,SCALE)>Q(693147180559945309,10**18),'Directed logarithm anchor')
    demand(log_ratio(1)==(0,0),'Exact logarithm identity')

def check_receipt(r):
    demand(r['evidence_class']==PART,'Tail evidence class')
    demand(r['configurations']==[[1000000,2310],[6000000,30030],[20000000,30030]],'Missing requested scales')
    demand(r['offsets']==[0,1,455,2160],'Changed transitions')
    demand(len(r['carriers'])==12 and len(r['cases'])==30,'Carrier/case completeness')
    demand(all(r['truth_execution'].values()),'Strict post-LP truth isolation')
    demand(len(r['prospective_commitment'])==64,'Missing prospective commitment')
    for c in r['carriers']:
        n,w=c['n'],c['W']
        demand(c['measurement_axis']=='physical_m','Wrong measurement axis')
        demand(c['carrier_count']>0 and isqrt(c['max_target'])<=c['prime_bank_max'],'Bank/horizon')
        p=c['prospective_prime_bank_max']
        demand(p==c['prime_bank_max'] and all(p%q for q in range(2,isqrt(p)+1)),'Actual source-bank maximum')
        demand(c['prospective_head_jmax']<(w+1)**2,'Physical head decomposition horizon')
        demand(n*n>w**3 and c['horizon_squared']==n*n and c['moving_threshold_cube']==w**3,'Moving tail threshold')
        owner=c['owner_split'];demand(len(owner)==3 and min(owner)>=0 and sum(owner)==c['carrier_count'],'Three-way owner split')
        demand(len(c['pronic_chiral_species'])==9,'Missing pronic/chiral cells')
        demand(owner==[sum(row[j] for row in c['pronic_chiral_species']) for j in (2,3,4)],'Owner reconstruction')
        signed={tuple(row[:3]):row[3:] for row in c['signed_cells']}
        demand(set(signed)==set(product(range(3),range(3),range(5))),'Signed partition completeness')
        for a,b in product(range(3),repeat=2):
            demand([x-y for x,y in zip(signed[a,b,3],signed[a,b,2])]==signed[a,b,4],'Physical kept-prime ledger')
        for period,start,end,q,phase,sliver,phi,inside in c['tiles']:
            demand(period in (w,2*w) and start==n*n+1 and phase==start%period,'Phase anchor')
            demand(q==2*n//period and end==start+q*period,'Exact full-period count')
            demand(sliver==2*n%period and inside==q*(period//w)*phi,'Single sliver/raw cancellation')
    expected={(base,base+off,C) for base in (1000000,6000000,20000000) for off in (1,455,2160) for C in ((199,307,397,521) if base==20000000 else (199,307,397))}
    demand({(c['source'],c['target'],c['C']) for c in r['cases']}==expected,'Missing cutoff transition')
    for c in r['cases']:
        P=source_bank(c['C'])[1]
        demand(c['P']==P and c['unresolved_floor']==P*P,'Next-prime square onset')
        demand(c['isolated_chebyshev']['case_h']==c['max_cofactor'] and c['isolated_chebyshev']['prime_ceiling']==isqrt(c['max_cofactor']),'Cross-case horizon leak')
        if c['source']==6000000:demand(c['unresolved_slots']==0,'Sweet-spot bank closure')
        if c['source']==20000000:demand(c['unresolved_slots']>0,'High-scale bank is resolved unexpectedly')
        demand(set(c['series'])=={'A','B'},'Missing predictor')
        for pred in ('A','B'):
            obs=c['oracle']['predictor_observations'][pred]
            if pred=='B':demand(Q(obs['maximum_band_residue_absolute_error'])==0,'Forced-pair aggregate mismatch')
            demand(set(c['series'][pred])=={'0','1'},'Missing rounding ablation')
            forecasts={tuple(x['key']):(x['slots'],Q(x['center'])) for x in c['forecasts'][pred]}
            for k,(n,mean) in forecasts.items():
                demand(0<=mean<=n,'Forecast capacity')
                if len(k)<4:
                    children=[v for key,v in forecasts.items() if len(key)==len(k)+1 and key[:-1]==k]
                    demand(sum(x[0] for x in children)==n and sum((x[1] for x in children),Q(0))==mean,'Laminar forecast conservation')
            for r0 in ('0','1'):
                demand(set(c['series'][pred][r0])==NAMES,'Missing projection')
                for name,s in c['series'][pred][r0].items():
                    demand(s['evidence_class']==PART and set(s['layers'])=={'L0','L1','L2','L3'},'Four-layer ablation')
                    previous=None;actual=list(map(Q,c['oracle']['actual_displacements'][name]['outward']))
                    for label in ('L0','L1','L2','L3'):
                        row=s['layers'][label];lo,hi=map(Q,row['at_center']);a,b=map(Q,row['source_valid_enclosure'])
                        demand(a<=lo<=hi<=b and a<=actual[0]<=actual[1]<=b,'LP source/conditional enclosure')
                        if previous:demand(previous[0]<=lo<=hi<=previous[1],'Non-nested layers')
                        previous=(lo,hi)
                    t=s['critical_tolerance'];demand(t['r0']==int(r0) and t['delta_obs']==obs['rounding'][r0]['delta_obs'],'Rounding model or observed displacement')
                    if t['status']=='exact_crossing':
                        root=Q(t['delta_crit']);a,av=map(Q,t['left_witness']);b,bv=map(Q,t['right_witness'])
                        demand(0<=a<root<=b<=1 and av>0 and bv<=0,'Exact crossing witnesses')
                        u,v,z,zero=map(Q,t['linear_witness'])
                        demand(z==root and zero==0 and a==(u+z)/2 and av==v/2,'Convex first-zero linear certificate')
                    elif t['status']=='nonpositive_at_center':demand(Q(t['D0'])<=0 and t['delta_crit']=='0','Zero tolerance')
                    elif t['status']=='positive_under_all_box_perturbations':demand(Q(t['D1'])>0 and t['delta_crit'] is None,'Unbounded tolerance')
                    else:raise ValueError('Unknown critical tolerance status')
                    if t['observed_box_certifies_positive']:demand(actual[0]>0,'False positive certification')
            demand(Q(obs['rounding']['1']['delta_obs'])<=Q(obs['rounding']['0']['delta_obs']),'Rounding slack increases needed perturbation')
    lp_oracle()
    return dict(carriers=12,cutoff_transitions=30,four_layer_series=480)

def validate():return check_receipt(json.loads((HERE/'receipt.json').read_text()))

if __name__=='__main__':print(validate())
