"""Structural, arithmetic and independent small-polytope checks for Tail 9."""
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
from pathlib import Path
from rational_lp import laminar_rational,critical
from model import tree_test

HERE=Path(__file__).resolve().parent
PART='partial_bank_constrained_lp'

def demand(value,message):
    if not value:raise ValueError(message)

def lp_oracle():
    groups={(0,0):{-3:1,2:1},(0,1):{-2:1},(1,0):{5:1}}
    bounds={():[Q(3,2),Q(5,2)],(0,):[Q(1),Q(2)],(1,):[Q(1,2),Q(1)],(0,0):[Q(1,2),Q(3,2)],(0,1):[Q(0),Q(1)],(1,0):[Q(1,2),Q(1)]}
    keys=[(0,0),(0,0),(0,1),(1,0)];cost=[-3,2,-2,5];legal=[]
    for values in product((Q(0),Q(1,2),Q(1)),repeat=4):
        if all(lo<=sum((v for v,k in zip(values,keys) if k[:len(key)]==key),Q(0))<=hi for key,(lo,hi) in bounds.items()):
            legal.append(sum((v*c for v,c in zip(values,cost)),Q(0)))
    demand(min(legal)==laminar_rational(groups,bounds),'Fractional minimum differs from exhaustive vertex grid')
    demand(max(legal)==laminar_rational(groups,bounds,True),'Fractional maximum differs from exhaustive vertex grid')
    test=critical(lambda d:Q(3,7)-5*d)
    demand(Q(test['delta_crit'])==Q(3,35),'Parametric crossing failed')
    tree_test()

def check_receipt(r):
    demand(r['evidence_class']==PART,'Tail evidence class')
    demand(r['configurations']==[[1000000,2310],[6000000,30030]],'Missing requested scale')
    demand(r['offsets']==[0,1,455,2160] and r['cutoffs']==[199,307,397],'Changed cutoff or transition grid')
    demand(len(r['carriers'])==8 and len(r['cases'])==18,'Missing carrier or LP case')
    for c in r['carriers']:
        n,w=c['n'],c['W']
        demand(c['measurement_axis']=='physical_m','Reciprocal-axis handoff')
        demand(c['carrier_count']>0 and isqrt(c['max_target'])<=c['prime_bank_max'],'Insufficient bank or empty carrier')
        demand(n*n>w*w*w and c['horizon_squared']==n*n and c['moving_threshold_cube']==w**3,'Moving horizon')
        owner=c['owner_split'];demand(len(owner)==3 and min(owner)>=0 and sum(owner)==c['carrier_count'],'Three-way first-owner partition')
        demand(len(c['pronic_chiral_species'])==9,'Lost chiral/pronic stratum')
        demand(owner==[sum(row[j] for row in c['pronic_chiral_species']) for j in (2,3,4)],'Owner stratum reconstruction')
        signed={tuple(row[:3]):row[3:] for row in c['signed_cells']}
        demand(set(signed)==set(product(range(3),range(3),range(5))),'Missing signed stratum')
        for a,b in product(range(3),repeat=2):
            demand([x-y for x,y in zip(signed[a,b,3],signed[a,b,2])]==signed[a,b,4],'Physical kept-prime ledger')
        for period,start,end,tiles,left,right,phi,inside in c['tiles']:
            demand(period in (w,2*w) and start%period==end%period==0,'Physical alignment')
            demand(tiles==(end-start)//period and left+tiles*period+right==2*n,'Physical tile/sliver partition')
            demand(inside==tiles*(period//w)*phi,'Raw physical unit interior cancellation')
    expected={(base,base+off,C) for base in (1000000,6000000) for off in (1,455,2160) for C in (199,307,397)}
    demand({(c['source'],c['target'],c['C'])for c in r['cases']}==expected,'Incomplete experiment matrix')
    for c in r['cases']:
        demand(c['evidence_class']==PART,'Case class')
        if c['source']==6000000:
            demand(c['max_cofactor']<200**2 and c['unresolved_slots']==0,'Square-horizon bank closure')
        for name,s in c['series'].items():
            demand(s['evidence_class']==PART and set(s['layers'])=={'L0','L1','L2','L3'},'Four-layer ablation')
            previous=None
            actual=list(map(Q,c['oracle']['actual_displacements'][name]['outward']))
            for label in ('L0','L1','L2','L3'):
                layer=s['layers'][label];demand(layer['evidence_class']==PART,'Layer class')
                lo,hi=map(Q,layer['at_center']);a,b=map(Q,layer['certified_without_phase_prediction'])
                demand(a<=lo<=hi<=b,'Conditional box exceeds source-valid envelope')
                demand(a<=actual[0]<=actual[1]<=b,'Census outside source-valid envelope')
                if previous:demand(previous[0]<=lo<=hi<=previous[1],'Non-nested ablation')
                previous=(lo,hi)
            t=s['critical_tolerance'];demand(t['evidence_class']==PART,'Crossing class')
            if t['status']=='exact_crossing':
                root=Q(t['delta_crit']);l,lv=map(Q,t['left_witness']);u,uv=map(Q,t['right_witness'])
                demand(0<=l<root<=u<=1 and lv>0 and uv<=0,'Exact rational crossing witnesses')
            elif t['status']=='nonpositive_at_center':demand(Q(t['D0'])<=0 and t['delta_crit']=='0','Invalid zero tolerance')
            elif t['status']=='positive_under_all_box_perturbations':demand(Q(t['D1'])>0 and t['delta_crit'] is None,'Invalid unbounded tolerance')
            else:raise ValueError('Unrecognized tolerance outcome')
    lp_oracle()
    return {'carriers':8,'cases':18,'four_layer_series':72}

if __name__=='__main__':
    print(check_receipt(json.loads((HERE/'receipt.json').read_text())))
