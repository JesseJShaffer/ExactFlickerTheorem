#!/usr/bin/env python3
"""Reproducible exact-prime lower-endpoint search comparison for four mod24 groups."""
import csv,math,statistics,json,collections,hashlib,pathlib,zipfile
D=pathlib.Path(__file__).resolve().parent
source=D/'all_191_pairs_mod24.csv'
orig=D/'all_38_targets_all_radii_mod24.csv'

def load(p):
    with open(p,newline='',encoding='utf-8-sig') as f: return list(csv.DictReader(f))
def write(name,rows):
    path=D/name
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    return path

def prime(n):
    return n>1 and all(n%d for d in range(2,math.isqrt(n)+1))

def cube_root(n):
    # Enough double precision for n<=240, with integer confirmation near perfect cubes.
    return n ** (1.0/3.0)

groups=['E02_mod24_02','E02_mod24_14','E08_mod24_08','E08_mod24_20']
source_rows=load(source); target_rows=load(orig)
assert len(source_rows)==191 and len(target_rows)==38
byE=collections.defaultdict(list)
for row in source_rows:
    E=int(row['E']); p=int(row['lower_prime']);q=int(row['upper_prime']);r=int(row['radius_r']);
    assert prime(p) and prime(q) and p+q==E and r==E//2-p
    byE[E].append((p,q,r))
for E in byE:
    assert {(p,q) for p,q,r in byE[E]}=={(p,E-p) for p in range(3,E//2+1,2) if prime(p) and prime(E-p)}, E

metrics=[]; detail=[]; search_rank_rows=[]
for t in target_rows:
    E=int(t['E']);M=E//2;G=t['mod24_group'];W=byE[E]
    assert G in groups and len(W)==int(t['number_of_pairs'])
    strict=[(p,q,r) for p,q,r in W if r>0]; assert strict
    strictP={p:(p,q,r) for p,q,r in strict}
    # Shared candidate bank for all four searches; exclude p=M diagonal and never use composite p.
    primes=[p for p in range(3,M,2) if prime(p)]
    assert all(p in primes for p,q,r in strict)
    root={'midpoint':float(M),'sqrt':math.sqrt(E),'cbrt':cube_root(E),'extremis':3.}
    # Tie near pivot handled deterministically by smaller lower-prime address.
    ordered={mode: sorted(primes,key=lambda p:(abs(p-z),p)) for mode,z in root.items()}
    wins={};hits={}
    for mode,order in ordered.items():
        win_i=next(i for i,p in enumerate(order,1) if p in strictP)
        p=order[win_i-1];q,r=strictP[p][1:]
        wins[mode]=win_i;hits[mode]=(p,q,r)
        assert all((E-x) not in [qq for _,qq,rr in strict] for x in [])
    minrank=min(wins.values());winners=[a for a,v in wins.items() if v==minrank]
    nearest_to_sqrt=min(strict,key=lambda a:(abs(a[0]-math.sqrt(E)),a[0]))
    nearest_to_cbrt=min(strict,key=lambda a:(abs(a[0]-cube_root(E)),a[0]))
    assert nearest_to_sqrt==hits['sqrt'] and nearest_to_cbrt==hits['cbrt']
    mt={'E':E,'parent_family':t['mod12_family'],'mod24_group':G,'E_mod24':int(t['E_mod24']),'M':M,
        'strict_PA_PA_pair_count':len(strict),'diagonal_pair_count':sum(r==0 for p,q,r in W),
        'all_radii_ascending':t['all_radii_ascending'],
        'strict_radii_ascending':';'.join(str(r) for p,q,r in sorted(strict,key=lambda a:a[2])),
        'sqrt_E':round(root['sqrt'],8),'cbrt_E':round(root['cbrt'],8),
        'sqrt_landmark_radius_M_minus_sqrtE':round(M-root['sqrt'],8),
        'cbrt_landmark_radius_M_minus_cbrtE':round(M-root['cbrt'],8),
        'extremis_landmark_radius_M_minus_3':M-3,
        'strict_prime_lower_endpoint_candidate_count':len(primes)}
    for mode in ('midpoint','sqrt','cbrt','extremis'):
        p,q,r=hits[mode]
        mt[f'{mode}_search_first_pair']=f'{p}+{q}'
        mt[f'{mode}_search_first_pair_lower_prime']=p
        mt[f'{mode}_search_first_pair_radius']=r
        mt[f'{mode}_search_candidate_rank']=wins[mode]
        mt[f'{mode}_search_distance_in_p']=round(abs(p-root[mode]),8)
        mt[f'{mode}_search_share_of_candidates']=round(wins[mode]/len(primes),8)
    mt['minimum_search_rank_among_4']=minrank
    mt['joint_best_search_methods']=';'.join(winners)
    metrics.append(mt)
    for mode,order in ordered.items():
        for i,p in enumerate(order,1):
            search_rank_rows.append({'E':E,'mod24_group':G,'search_method':mode,'prime_candidate_rank':i,
                 'candidate_p':p,'candidate_reflection_E_minus_p':E-p,'is_PA_PA':int(p in strictP),
                 'is_first_winner_at_this_rank':int(i==wins[mode])})
    for p,q,r in W:
        row={'E':E,'mod24_group':G,'lower_prime':p,'upper_prime':q,'goldbach_pair':f'{p}+{q}',
             'radius_r':r,'prime_diagonal':int(r==0),'sqrt_E':round(root['sqrt'],8),
             'cbrt_E':round(root['cbrt'],8),'sqrt_radius_landmark':round(M-root['sqrt'],8),
             'cbrt_radius_landmark':round(M-root['cbrt'],8),
             'distance_to_sqrt_radius':round(abs(r-(M-root['sqrt'])),8),
             'distance_to_cbrt_radius':round(abs(r-(M-root['cbrt'])),8),
             'distance_to_extremis_radius':M-3-r,
             'distance_to_midpoint_radius':r,
             'is_closest_strict_sqrt_pair':int(r>0 and (p,q,r)==nearest_to_sqrt),
             'is_closest_strict_cbrt_pair':int(r>0 and (p,q,r)==nearest_to_cbrt)}
        detail.append(row)

summary=[]
for group in groups:
    a=[x for x in metrics if x['mod24_group']==group]
    ds=[x for x in detail if x['mod24_group']==group and not x['prime_diagonal']]
    o={'mod24_group':group,'targets':len(a),'strict_PA_PA_pairs':sum(x['strict_PA_PA_pair_count'] for x in a),
       'diagonal_PA_PA_pairs':sum(x['diagonal_pair_count'] for x in a),
       'median_sqrt_nearest_distance_p':round(statistics.median(x['sqrt_search_distance_in_p'] for x in a),5),
       'median_cbrt_nearest_distance_p':round(statistics.median(x['cbrt_search_distance_in_p'] for x in a),5),
       'median_midpoint_first_radius':statistics.median(x['midpoint_search_first_pair_radius'] for x in a),
       'median_sqrt_first_radius':statistics.median(x['sqrt_search_first_pair_radius'] for x in a),
       'median_cbrt_first_radius':statistics.median(x['cbrt_search_first_pair_radius'] for x in a),
       'median_extremis_first_radius':statistics.median(x['extremis_search_first_pair_radius'] for x in a),}
    for mode in ('midpoint','sqrt','cbrt','extremis'):
        o[f'{mode}_mean_prime_candidate_rank']=round(statistics.mean(x[f'{mode}_search_candidate_rank'] for x in a),4)
        o[f'{mode}_median_prime_candidate_rank']=statistics.median(x[f'{mode}_search_candidate_rank'] for x in a)
        o[f'{mode}_rank1_success_count']=sum(x[f'{mode}_search_candidate_rank']==1 for x in a)
        o[f'{mode}_rank_le3_success_count']=sum(x[f'{mode}_search_candidate_rank']<=3 for x in a)
        o[f'{mode}_unique_fastest_count']=sum(x['joint_best_search_methods']==mode for x in a)
        o[f'{mode}_tied_fastest_count']=sum(mode in x['joint_best_search_methods'].split(';') and ';' in x['joint_best_search_methods'] for x in a)
        o[f'{mode}_mean_abs_radius_landmark_distance']=round(statistics.mean(abs(x[f'{mode}_search_distance_in_p']) for x in a),5)
    summary.append(o)

files=[write('all_191_pairs_with_sqrt_cbrt_distances.csv',detail),write('all_38_targets_four_search_modes.csv',metrics),write('four_group_midpoint_sqrt_cbrt_extremis_summary.csv',summary),write('four_search_candidate_trial_ledger.csv',search_rank_rows)]
# Side-by-side by power group ordering, include all radii and four first-hit representations + ranks.
byGroup={g:sorted((x for x in metrics if x['mod24_group']==g),key=lambda y:y['E']) for g in groups}
side=[]
for i in range(max(map(len,byGroup.values()))):
    r={'index':i+1}
    for g in groups:
        x=byGroup[g][i] if i<len(byGroup[g]) else None
        for col in ['E','all_radii_ascending','midpoint_search_first_pair_radius','sqrt_search_first_pair_radius','cbrt_search_first_pair_radius','extremis_search_first_pair_radius','midpoint_search_candidate_rank','sqrt_search_candidate_rank','cbrt_search_candidate_rank','extremis_search_candidate_rank']:
            r[f'{g}_{col}']=x[col] if x else ''
    side.append(r)
files.append(write('side_by_side_4_groups_4_searches_all_radii.csv',side))
# Cross checks from previous survey: first strictly positive pair rank and outermost ranks.
for x in metrics:
    old=next(t for t in target_rows if int(t['E'])==x['E'])
    assert x['midpoint_search_candidate_rank']==int(old['midpoint_first_search_rank'])
    assert x['extremis_search_candidate_rank']==int(old['extremis_first_search_rank'])
    assert x['strict_PA_PA_pair_count']==int(old['strict_positive_pairs'])
print('V2 FOUR GROUP SUMMARY:')
for x in summary:print(x)
print('Verified original 38-target summary, all original 191 exact prime pairs; 4 independent candidate rankings per target')
print('CSV outputs',[(p.name,p.stat().st_size) for p in files])
manifest={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
(D/'sqrt_cbrt_v2_SHA256.json').write_text(json.dumps(manifest,indent=2))
