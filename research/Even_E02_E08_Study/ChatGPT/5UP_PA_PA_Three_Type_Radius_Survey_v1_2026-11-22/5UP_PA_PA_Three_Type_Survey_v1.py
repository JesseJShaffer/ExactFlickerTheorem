#!/usr/bin/env python3
"""Exact P-A/P-A three-certificate survey for the six even families mod 12.

Research-only survey. No Lean theorem is claimed.

For each even E=2M, take the exact global prime bitmap P(x), and compare
P(p) & P(E-p), 3 <= p <= M. P-A means actual prime, not a sieve survivor.
The script also counts source-defined certificate clips, independently of the
physical midpoint vs Extremis first-prime-source rank. It never mixes P-2.

Dependencies: Python 3.10+, numpy. One-process, O(max_E) memory for bitmap.
Example:
    python3 5UP_PA_PA_Three_Type_Survey_v1.py --max-even 1000000 \\
        --samples-per-family-regime 240 --out-dir pa_pa_three_type_v1
"""
from __future__ import annotations
import argparse
import csv
import hashlib
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

FAMILIES={0:'E12',2:'E02',4:'E04',6:'E06',8:'E08',10:'E10'}
GROUP={'E02':'Midpoint','E10':'Midpoint','E06':'Extremis','E12':'Extremis','E04':'Interior','E08':'Interior'}
PAIR_RAILS={
  'E02':{'R1+R1','R7+R7'},'E04':{'R5+R11'},
  'E06':{'R1+R5','R7+R11'},'E08':{'R1+R7'},
  'E10':{'R5+R5','R11+R11'},'E12':{'R1+R11','R5+R7'},
}
# Four factorial anchor regimes for even E up to 10^6; general fallback is computed.
CHECKPOINTS=[568,572,574,576,2410,2402,4802,4810,10262,14132,
             14398,14400,24004,24008,30030,60060,60100,60104,
             362534,742856,969742,1000000]


def sieve_bool(n:int)->np.ndarray:
    f=np.ones(n+1,dtype=np.bool_)
    f[:2]=False
    for p in range(2,math.isqrt(n)+1):
        if f[p]:f[p*p::p]=False
    return f

def trial_prime(n:int)->bool:
    if n<2:return False
    for d in range(2,math.isqrt(n)+1):
        if n%d==0:return False
    return True

def anchor(E:int)->tuple[int,int,int]:
    y=math.isqrt(E)
    fact=24
    n=4
    while fact<=y:
        n+=1;fact*=n
    return n,fact,y

def shield_prime_not_dividing(E:int,primes:list[int])->int:
    for q in primes:
        if q>=3 and E%q!=0:return int(q)
    raise AssertionError('Prime list too short for guard')

def chord_count_ge7(E:int)->int:
    if E<14:return 0
    k,r=divmod(E,12)
    if r==0:return max(0,2*(k-1))
    if r==2:return k
    if r==4:return max(0,k-1)
    if r==6:return max(0,2*k-1)
    if r==8 or r==10:return k
    raise AssertionError('Expected even E')

def source_bucket(p:int)->str:
    if p in (2,3,5):return 'P_Lower'
    return 'R'+str(p%12)

def source_pair_rail(p:int,q:int)->str:
    a,b=p%12,q%12
    return '+'.join('R'+str(x) for x in sorted([a,b]))

def stratified_targets(max_even:int,n_each:int,seed:int)->list[tuple[int,str]]:
    # Sample each of the six mod-12 families equally inside each separate
    # inverse-factorial anchor regime. Exhaustively include the 4! regime.
    # Note boundaries are mathematical: E=(4!)^2,(5!)^2,(6!)^2.
    intervals=[(96,575,'4!'),(576,14399,'5!'),(14400,518399,'6!'),
               (518400,max_even,'7!+')]  # Last label can contain further anchors.
    rng=np.random.default_rng(seed)
    targets={}
    for lo,hi,name in intervals:
        hi=min(hi,max_even)
        if hi<lo:continue
        for rem,family in FAMILIES.items():
            first=lo+((rem-lo)%12)
            vals=list(range(first,hi+1,12))
            if name=='4!' or len(vals)<=n_each:
                chosen=vals
            else:
                indices=rng.choice(len(vals),size=n_each,replace=False)
                chosen=[vals[int(k)] for k in indices]
            for E in chosen:targets[E]=name
    for E in CHECKPOINTS:
        if 96<=E<=max_even:targets[E]=targets.get(E,'checkpoint')
    return sorted(targets.items())

def run_one(E:int,regime:str,flags:np.ndarray,all_primes:np.ndarray,emit_radii:bool=False):
    M=E//2
    sub=all_primes[(all_primes>=3)&(all_primes<=M)]
    hit=flags[E-sub]
    good=sub[hit]
    # smallest prime source to largest, so largest radius to smallest radius
    radii=(M-good).astype(np.int64)
    if len(good)==0:
        raise AssertionError(f'No Goldbach P-A/P-A pair at {E} in surveyed range')
    fn=FAMILIES[E%12]
    typ=GROUP[fn]
    n,A,y=anchor(E)
    H=2*A
    Kmax=M-3
    mid_hit=(radii<=H)
    ext_hit=(good<=3+H)  # equal physical width to midpoint H (inclusive)
    midpoint=good[mid_hit]
    # Proposed G1 preference: this intentionally filters some P-A/P-A pairs.
    if fn=='E02':
        pref=(midpoint%12==7)
    elif fn=='E10':
        pref=(midpoint%6==5)
    else:
        pref=np.ones(len(midpoint),dtype=np.bool_)
    preferred=midpoint[pref]
    q_guard=shield_prime_not_dividing(E,all_primes)
    shield_upper=min(M,q_guard*q_guard)  # Source G2 stage 2A uses half-open [q_guard,min(M,q_guard^2))
    g2a=good[(good>=q_guard)&(good<shield_upper)]
    child=120*((E-5)//480) if E>=5 else 0
    g2b=good[(good>=5)&(good<child)]
    g2union=good[((good>=q_guard)&(good<shield_upper))|((good>=5)&(good<child))]
    X=120*(E//1200)
    c=E-10*X
    interior_valid=X>0 and 2*c<X
    # G3: lower [X,2X), upper [8X,9X), both exact P-A.
    g3=good[(good>=X)&(good<2*X)&(E-good>=8*X)&(E-good<9*X)] if X>0 else good[:0]
    # E-X coefficient of same two rasters is a separate control and is NOT a
    # representation of E. Report it only to audit coefficient extraction.
    g3spill=np.empty(0,dtype=np.int64)
    if interior_valid:
        lo=max(X, E-X-(9*X-1), 3)
        hi=min(2*X-1,E-X-8*X,M)
        if lo<=hi:
            candidate=all_primes[(all_primes>=lo)&(all_primes<=hi)]
            g3spill=candidate[flags[(E-X)-candidate]]
    # First successful prime-source ranks, not ordinal positions among integers.
    first_good_pos=int(np.flatnonzero(hit)[0]); last_good_pos=int(np.flatnonzero(hit)[-1]);n_sub=len(sub)
    rank_ext=first_good_pos+1
    rank_mid=n_sub-last_good_pos
    fastest='Midpoint' if rank_mid<rank_ext else 'Extremis' if rank_ext<rank_mid else 'Tie'
    # Radial zones: Z0=0..M/4; Z1=M/4..M/2; Z2=M/2..3M/4; Z3>3M/4
    zs=[int(np.count_nonzero(4*radii<=M)),
        int(np.count_nonzero((4*radii>M)&(2*radii<=M))),
        int(np.count_nonzero((2*radii>M)&(4*radii<=3*M))),
        int(np.count_nonzero(4*radii>3*M))]
    rails=Counter();bad=[]
    for p in good:
        p=int(p);q=E-p
        if p>=7:
            rr=source_pair_rail(p,q)
            if rr not in PAIR_RAILS[fn]:bad.append((p,q,rr))
            rails[rr]+=1
    assert not bad,(E,bad[:3])
    # If E has a diagonal prime M, 0 lies in the actual radius population.
    rmin=int(radii[-1]);rmax=int(radii[0]);
    high_count=int(np.count_nonzero(good>=7));
    candidate=chord_count_ge7(E)
    assert high_count<=candidate,(E,high_count,candidate)
    assert int(sum(zs))==len(good)
    # The endpoint 3 is a separate P_Lower boundary in the six-rail mapping.
    assert int(np.count_nonzero(good==3))<=1
    def chi4_split(arr):
        return int(np.count_nonzero(arr%4==1)),int(np.count_nonzero(arr%4==3))
    i_pos,i_neg=chi4_split(g3)
    gp_pos,gp_neg=chi4_split(preferred)
    d={
      'E':E,'M':M,'family':fn,'group':typ,'sampling_regime':regime,
      'anchor_factorial_n':n,'A':A,'H_2A':H,'Y_sqrt_floor':y,
      'all_PA_PA':len(good),'high_PA_PA_ge7':high_count,
      'admissible_chords_ge7':candidate,
      'PA_PA_per_chord':round(high_count/candidate,8) if candidate else None,
      'r_min':rmin,'r_max':rmax,'r_median':float(np.median(radii)),
      'norm_r_min':round(rmin/M,8),'norm_r_max':round(rmax/M,8),
      'diagonal':int(rmin==0),'small3':int(3 in good),'small5':int(5 in good),
      'Z0':zs[0],'Z1':zs[1],'Z2':zs[2],'Z3':zs[3],
      'prime_source_candidates':n_sub,
      'rank_mid':rank_mid,'rank_ext':rank_ext,'rank_fastest':fastest,
      'mid_2A_PA_PA':len(midpoint),'mid_pref_PA_PA':len(preferred),
      'mid_pref_sign_plus':gp_pos,'mid_pref_sign_minus':gp_neg,
      'mid_pref_r_min':int(M-preferred.max()) if len(preferred) else None,
      'ext_2A_PA_PA':int(np.count_nonzero(ext_hit)),
      'guard_prime_q':q_guard,'g2_shield_PA_PA':len(g2a),'g2_outer_PA_PA':len(g2b),
      'g2_union_PA_PA':len(g2union),'g2_union_lowest_prime':int(g2union.min()) if len(g2union) else None,
      'g2_outer_R1minus':int(np.count_nonzero((E-g2b)%6==1)),
      'g2_outer_R5plus':int(np.count_nonzero((E-g2b)%6==5)),
      'child_A':child,'int_X':X,'int_c':c,'interior_valid':int(interior_valid),
      'g3_PA_PA':len(g3),'g3_sign_plus':i_pos,'g3_sign_minus':i_neg,
      'g3_EminusX_control':len(g3spill),
      'R1_R1':rails['R1+R1'],'R1_R5':rails['R1+R5'],'R1_R7':rails['R1+R7'],
      'R1_R11':rails['R1+R11'],'R5_R5':rails['R5+R5'],'R5_R7':rails['R5+R7'],
      'R5_R11':rails['R5+R11'],'R7_R7':rails['R7+R7'],
      'R7_R11':rails['R7+R11'],'R11_R11':rails['R11+R11'],
    }
    if emit_radii:d['radii']=list(map(int,radii[::-1]))
    return d


def summary(rows:list[dict], group_key:str)->list[dict]:
    cohorts=defaultdict(list)
    for r in rows:cohorts[r[group_key]].append(r)
    out=[]
    for key,v in sorted(cohorts.items()):
        N=len(v);f=Counter(x['rank_fastest'] for x in v)
        tot=sum(x['all_PA_PA'] for x in v)
        mid=sum(x['mid_2A_PA_PA']>0 for x in v)
        ext=sum(x['ext_2A_PA_PA']>0 for x in v)
        valid=[x for x in v if x['interior_valid']]
        g3hit=sum(x['g3_PA_PA']>0 for x in valid)
        s={
          group_key:key,'n_targets':N,
          'mid_faster':f['Midpoint'],'ext_faster':f['Extremis'],'ties':f['Tie'],
          'mid_faster_pct':round(100*f['Midpoint']/N,2),
          'ext_faster_pct':round(100*f['Extremis']/N,2),
          'mean_mid_first_prime_rank':round(sum(x['rank_mid'] for x in v)/N,4),
          'mean_ext_first_prime_rank':round(sum(x['rank_ext'] for x in v)/N,4),
          'mean_PA_PA_count':round(tot/N,3),
          'mean_PA_PA_per_chord':round(sum(x['PA_PA_per_chord'] for x in v)/N,6),
          'mid_2A_hit_pct':round(100*mid/N,2),
          'ext_2A_hit_pct':round(100*ext/N,2),
          'interior_clip_applicable':len(valid),
          'interior_clip_hit_pct_if_applicable':round(100*g3hit/len(valid),2) if valid else None,
          'group_assigned_clip_hit_pct':None,
          'radial_Z0_pct':round(100*sum(x['Z0'] for x in v)/tot,2),
          'radial_Z1_pct':round(100*sum(x['Z1'] for x in v)/tot,2),
          'radial_Z2_pct':round(100*sum(x['Z2'] for x in v)/tot,2),
          'radial_Z3_pct':round(100*sum(x['Z3'] for x in v)/tot,2),
        }
        selected=key if group_key=='group' else GROUP[key] if group_key=='family' else None
        if selected=='Midpoint':
            s['group_assigned_clip_hit_pct']=round(100*sum(x['mid_pref_PA_PA']>0 for x in v)/N,2)
        if selected=='Extremis':
            s['group_assigned_clip_hit_pct']=round(100*sum(x['g2_union_PA_PA']>0 for x in v)/N,2)
        if selected=='Interior':
            s['group_assigned_clip_hit_pct']=round(100*g3hit/len(valid),2) if valid else None
        out.append(s)
    return out


def write_csv(path:Path,rows:list[dict]):
    if not rows:return
    fields=list(rows[0].keys())
    with path.open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fieldnames=fields)
        w.writeheader();w.writerows(rows)

def sha256(path:Path)->str:
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--max-even',type=int,default=1_000_000)
    a.add_argument('--samples-per-family-regime',type=int,default=240)
    a.add_argument('--seed',type=int,default=20261122)
    a.add_argument('--out-dir',type=Path,default=Path('pa_pa_survey_v1'))
    a.add_argument('--emit-radius-catalog',action='store_true',help='Larger file: exact sorted radii for each target')
    args=a.parse_args()
    assert args.max_even>=96 and args.max_even%2==0
    assert args.samples_per_family_regime>0
    out=args.out_dir;out.mkdir(parents=True,exist_ok=True)
    target_list=stratified_targets(args.max_even,args.samples_per_family_regime,args.seed)
    flags=sieve_bool(args.max_even)
    primes=np.flatnonzero(flags)
    # Independent primality checks on a reproducible mix including endpoints.
    test_nums=list(range(0,600))+[args.max_even-1,args.max_even,9973,10007]
    rng=np.random.default_rng(args.seed+1)
    test_nums.extend(int(x) for x in rng.integers(2,args.max_even+1,size=800))
    for v in test_nums:
        if 0<=v<=args.max_even:
            assert bool(flags[v])==trial_prime(v),(v,'primality crosscheck failed')
    rows=[];radrows=[]
    for E,label in target_list:
        row=run_one(E,label,flags,primes,args.emit_radius_catalog)
        if args.emit_radius_catalog:
            radrows.append({'E':E,'radii_ascending':';'.join(map(str,row.pop('radii')))})
        rows.append(row)
    # Independently exercise chord closed forms by direct coprime counting.
    for E in range(14,min(args.max_even,2500)+1,2):
        direct=sum(math.gcd(p,6)==1 and math.gcd(E-p,6)==1 for p in range(7,E//2+1))
        assert direct==chord_count_ge7(E),(E,direct,chord_count_ge7(E))
    tests={
        2410:('mid_pref_PA_PA',11),4810:('mid_pref_PA_PA',5),
        2402:('mid_pref_PA_PA',2),4802:('mid_pref_PA_PA',1),
        30030:('g2_shield_PA_PA',23),60060:('g2_shield_PA_PA',20),
        30030:('g2_outer_PA_PA',476),60060:('g2_outer_PA_PA',837),
        24004:('g3_PA_PA',38),24008:('g3_PA_PA',31),
        60100:('g3_PA_PA',106),60104:('g3_PA_PA',87),
        10262:('mid_2A_PA_PA',0),14132:('mid_2A_PA_PA',0),
    }
    # Check all source fixtures, including duplicate tests for G2 stages.
    testslist=[(2410,'mid_pref_PA_PA',11),(4810,'mid_pref_PA_PA',5),
      (2402,'mid_pref_PA_PA',2),(4802,'mid_pref_PA_PA',1),
      (30030,'g2_shield_PA_PA',23),(30030,'g2_outer_PA_PA',476),
      (60060,'g2_shield_PA_PA',20),(60060,'g2_outer_PA_PA',837),
      (24004,'g3_PA_PA',38),(24008,'g3_PA_PA',31),
      (60100,'g3_PA_PA',106),(60104,'g3_PA_PA',87),
      (10262,'mid_2A_PA_PA',0),(14132,'mid_2A_PA_PA',0)]
    maprows={r['E']:r for r in rows}
    fixture=[{'E':E,'field':k,'expected':val,'observed':maprows[E][k], 'pass':maprows[E][k]==val}
             for E,k,val in testslist if E<=args.max_even]
    assert all(f['pass'] for f in fixture),[f for f in fixture if not f['pass']]
    family_s=summary(rows,'family');group_s=summary(rows,'group')
    path_rows=out/'PA_PA_target_survey.csv';write_csv(path_rows,rows)
    path_family=out/'PA_PA_family_summary.csv';write_csv(path_family,family_s)
    path_group=out/'PA_PA_three_type_summary.csv';write_csv(path_group,group_s)
    path_fix=out/'PA_PA_source_fixture_checks.csv';write_csv(path_fix,fixture)
    if args.emit_radius_catalog:write_csv(out/'PA_PA_full_radius_lists.csv',radrows)
    report={
      'schema_version':'1.0','method':'exact P-A/P-A bitwise reflection, direct independent prime sieve',
      'source_reference_names':['OMC-PA-PA-Corrected.pdf','two-step-law-version1.pdf',
        'Raster-Clipping-MURWindow.pdf','COSET-Generator.pdf','TwoP-Rule.pdf',
        'Flicker Multistrike.pdf'],
      'bounds':{'min_even':96,'max_even':args.max_even,'seed':args.seed,
                'samples_per_family_regime':args.samples_per_family_regime,
                'n_targets':len(rows),'sampling':'entire 4! regime + equal-per-family per higher factorial regime + specified checkpoints'},
      'limits':['Survey is exact for sampled targets, not a universal proof.',
                'Group assignment is a structural hypothesis: orientation is independently measured.',
                'Rank metric excludes the cost of constructing the PA bitmap or adaptive clip.',
                'G2 shield and outer clips may overlap; their counts must not be added.',
                'G1 E02 R7-only preference excludes legitimate R1 PA/PA pairs.',
                'G3 E-X coefficient is auxiliary and not a Goldbach pair at E.',
                'No computation of full PA wave-transform efficiency is claimed.'],
      'fixtures':fixture,'by_family':family_s,'by_group':group_s,
      'interesting_checkpoints':[maprows[E] for E in CHECKPOINTS if E in maprows]
    }
    path_json=out/'PA_PA_survey_manifest.json'
    path_json.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
    for path in [path_rows,path_family,path_group,path_fix,path_json]:
        print(f'{path.name}\t{path.stat().st_size}\tSHA256={sha256(path)}')
    print('N_TARGETS',len(rows),'FIXTURES',len(fixture))
    print(json.dumps(group_s,indent=2))
    print(json.dumps(family_s,indent=2))
if __name__=='__main__':main()
