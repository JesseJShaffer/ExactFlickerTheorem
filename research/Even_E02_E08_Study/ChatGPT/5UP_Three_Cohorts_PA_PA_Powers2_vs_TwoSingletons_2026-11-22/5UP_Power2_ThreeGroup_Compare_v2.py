#!/usr/bin/env python3
"""Source-preserving 5UP true PA-PA 3-group comparison.
Groups: M=2^(2j), M=2^(2j+1), E=2p (p odd prime), matched to M=2^k.
Third group sampled as the six nearest smaller and six nearest larger primes
in each residue p%6=1 and p%6=5, independently for each k=10,...,21.
All Goldbach radii are exact primality-tested positions via a finite sieve;
main gap measures exclude diagonal, prime endpoints 3 and 5.
"""
import numpy as np, math, csv, json, hashlib, statistics, bisect, collections
from pathlib import Path
OUT=Path('/mnt/data/5UP_Power2_ThreeGroup_Compare_v2');OUT.mkdir(exist_ok=True)
K=list(range(10,22));Mmax=2**21
LIMIT=2*Mmax+10000
isprime=np.ones(LIMIT+1,dtype=bool);isprime[:2]=False
for a in range(2,math.isqrt(LIMIT)+1):
    if isprime[a]:isprime[a*a::a]=False
plist=np.flatnonzero(isprime)

# Select 6 above / 6 below in each of the two source prime residue classes.
per_side=6
cohorts={}; selected={}
for k in K:
    anchor=2**k
    per_rail=[]
    for res in (1,5):
        lo_candidates=plist[(plist<anchor) & (plist%6==res)]
        hi_candidates=plist[(plist>anchor) & (plist%6==res)]
        assert len(lo_candidates)>=per_side and len(hi_candidates)>=per_side
        chosen=[(int(p),'below') for p in lo_candidates[-per_side:]]+[(int(p),'above') for p in hi_candidates[:per_side]]
        per_rail.extend([(p,side,res) for p,side in chosen])
    assert len(per_rail)==24 and len(set(x[0] for x in per_rail))==24
    cohorts[k]=per_rail
    for p,side,res in per_rail:
        assert isprime[p] and p%6==res
        selected[p]=(k,side,res)
assert sum(map(len,cohorts.values()))==288
assert len(selected)==288

# Generic exact target evaluator; vectors of small odd endpoints.
def calc(M):
    E=2*M
    low=np.arange(3,M+1,2,dtype=np.int32)
    pc=isprime[low]
    x=low[pc & isprime[E-low]]
    if len(x)<2: raise ValueError(('too few pairs',M))
    rs=(M-x)[::-1]
    # Source conventions: p>=7 and strict r>0, matching the prior work
    xh=x[(x>=7)&(x<M)]
    rh=(M-xh)[::-1]
    gaps=np.diff(rh)
    if len(gaps)<1:raise ValueError(('too few strict high pairs',M))
    ch=low[(low>=7)&(low<M)&(low%3!=0)&((E-low)%3!=0)]
    assert len(ch)>0 and len(xh)<=len(ch)
    # small-prime boundaries, diagonal, and first strict source trials
    x_strict=x[x<M]
    lower_prime=low[pc & (low<M)]
    xp0=int(x_strict[0]);xpmax=int(x_strict[-1])
    erank=int(np.searchsorted(lower_prime,xp0)+1)
    midrank=int(np.count_nonzero(lower_prime>xpmax)+1)
    assert int(rs[0])==0 if isprime[M] else int(rs[0])>0
    return {
        'M':int(M),'E':int(E),'E_family':('E12' if E%12==0 else f'E{E%12:02d}'),
        'PA_pairs_all':int(len(x)),'PA_pairs_strict':int(len(x_strict)),'PA_pairs_strict_high_ge7':int(len(rh)),
        'PA_chords_high_ge7':int(len(ch)),'PA_chord_occupancy_strict':len(rh)/len(ch),
        'has_diagonal':int(isprime[M]),'min_positive_radius':int(rh[0]),'max_positive_radius':int(rh[-1]),
        'mean_radius_gap':float(np.mean(gaps)),'median_radius_gap':float(np.median(gaps)),
        'max_radius_gap':int(np.max(gaps)),
        'normalized_gap_logE_sq':float(np.mean(gaps)/math.log(E)**2),
        'midpoint_first_strict_rank':midrank,'extremis_first_strict_rank':erank,
        'strict_winner':('midpoint' if midrank<erank else 'extremis' if midrank>erank else 'tie'),
        'fraction_outer_quarter_strict_high':float(np.mean(rh>3*M/4)),
        'fraction_inner_quarter_strict_high':float(np.mean(rh<=M/4)),
        'PA_ge7_radius_list':';'.join(str(int(r)) for r in rh),
    }

powerrows=[]
original_by_k={}
with open('/mnt/data/5UP_Power2_Exponent_Parity_Split_v1_2026-11-22/power2_exponent_rows.csv') as f:
    for r in csv.DictReader(f):original_by_k[int(r['k'])]=r
for k in K:
    row=calc(2**k); prior=original_by_k[k]
    assert row['PA_pairs_all']==int(prior['PA_pairs_all']), ('count mismatch',k)
    assert abs(row['mean_radius_gap']-float(prior['mean_radius_gap_high']))<1e-10,('gap mismatch',k)
    assert row['midpoint_first_strict_rank']==int(prior['midpoint_first_prime_source_rank']),('mid rank mismatch',k)
    assert row['extremis_first_strict_rank']==int(prior['extremis_first_prime_source_rank']),('ext rank mismatch',k)
    row['k_anchor']=k;row['cohort']='2-power even exponent (square midpoint)' if k%2==0 else '2-power odd exponent (twice-square midpoint)'
    row['prime_factorization_E']=f'2^{k+1}'
    row['exponent_parity']='even' if k%2==0 else 'odd'
    row['sample_side']='exact anchor'
    row['is_square_midpoint']=int(k%2==0)
    row['is_cube_midpoint']=int(k%3==0)
    row['sample_prime_p']=''
    powerrows.append(row)
controlrows=[]
for k in K:
    for p,side,res in cohorts[k]:
        row=calc(p)
        assert row['has_diagonal']==1 and int(row['E'])==2*p
        row['k_anchor']=k;row['cohort']='two singleton factors (E=2p)'
        row['prime_factorization_E']=f'2*{p}'
        row['exponent_parity']='not applicable'
        row['sample_side']=side
        row['is_square_midpoint']=0;row['is_cube_midpoint']=0
        row['sample_prime_p']=p
        controlrows.append(row)

# verify independently using trial factorization for selected rows/targets
# Completes primality recheck with a distinct algorithm for sample subset.
def trialprime(n):
    if n<2:return False
    if n%2==0:return n==2
    d=3
    while d*d<=n:
        if n%d==0:return False
        d+=2
    return True
for k in (10,12,15,18,21):
    m=2**k
    # compare entire first ~600 odd candidates as independent trial divisions (may stop after 50)
    xx=list(range(3,min(m,500)+1,2))
    for x in xx:
        if trialprime(x) and trialprime(2*m-x):assert isprime[x] and isprime[2*m-x]
for p in [x['M'] for x in controlrows[::24]]:
    assert trialprime(p)
    for x in range(3,min(p,500)+1,2):
        assert (trialprime(x) and trialprime(2*p-x))==(bool(isprime[x]) and bool(isprime[2*p-x]))

rows=powerrows+controlrows
# Balanced by anchor: 12 power k, each with 12 E02 and 12 E10 controls.
def median(vals):return float(statistics.median(vals))
paired=[]
for k in K:
    pwr=next(x for x in powerrows if x['k_anchor']==k)
    c=[x for x in controlrows if x['k_anchor']==k]
    assert len(c)==24
    r={'k':k,'anchor_M_power':2**k,'power_E_family':pwr['E_family'],'power_shape':pwr['cohort'],
       'power_norm_gap':pwr['normalized_gap_logE_sq'],'power_raw_gap':pwr['mean_radius_gap'],
       'power_high_chord_occupancy':pwr['PA_chord_occupancy_strict'],
       'power_first_strict_rank_mid':pwr['midpoint_first_strict_rank'],
       'power_first_strict_rank_ext':pwr['extremis_first_strict_rank'],
       'power_inner_quarter_share':pwr['fraction_inner_quarter_strict_high'],
       'power_outer_quarter_share':pwr['fraction_outer_quarter_strict_high']}
    for res,label in ((1,'E02'),(5,'E10')):
        rr=[x for x in c if x['sample_prime_p']%6==res]
        assert len(rr)==12
        r[f'{label}_two_singleton_median_norm_gap']=median([x['normalized_gap_logE_sq'] for x in rr])
        r[f'{label}_two_singleton_median_raw_gap']=median([x['mean_radius_gap'] for x in rr])
        r[f'{label}_two_singleton_median_high_chord_occupancy']=median([x['PA_chord_occupancy_strict'] for x in rr])
        r[f'{label}_two_singleton_median_first_strict_rank_mid']=median([x['midpoint_first_strict_rank'] for x in rr])
        r[f'{label}_two_singleton_median_first_strict_rank_ext']=median([x['extremis_first_strict_rank'] for x in rr])
        r[f'{label}_two_singleton_median_inner_quarter_share']=median([x['fraction_inner_quarter_strict_high'] for x in rr])
        r[f'{label}_two_singleton_median_outer_quarter_share']=median([x['fraction_outer_quarter_strict_high'] for x in rr])
    r['two_singleton_all_median_norm_gap']=median([x['normalized_gap_logE_sq'] for x in c])
    r['two_singleton_all_median_raw_gap']=median([x['mean_radius_gap'] for x in c])
    r['power_over_two_singleton_median_normalized_gap']=r['power_norm_gap']/r['two_singleton_all_median_norm_gap']
    r['two_singleton_all_median_high_chord_occupancy']=median([x['PA_chord_occupancy_strict'] for x in c])
    paired.append(r)

# Summary at two levels: raw controls and paired medians (macro by k).
groups={
    '2^k, even k (E08)': [x for x in powerrows if x['k_anchor']%2==0],
    '2^k, odd k (E04)': [x for x in powerrows if x['k_anchor']%2==1],
    'E=2p, two singletons (E02+E10)':controlrows,
    'E=2p, E02 subrail':[x for x in controlrows if x['E_family']=='E02'],
    'E=2p, E10 subrail':[x for x in controlrows if x['E_family']=='E10'],
}

def summ(name,rr):
    w=collections.Counter(x['strict_winner'] for x in rr)
    return {
        'group':name,'n':len(rr),'n_size_bands':len(set(x['k_anchor'] for x in rr)),
        'median_normalized_gap':median([x['normalized_gap_logE_sq'] for x in rr]),
        'median_raw_mean_gap':median([x['mean_radius_gap'] for x in rr]),
        'median_high_chord_occupancy':median([x['PA_chord_occupancy_strict'] for x in rr]),
        'median_first_positive_radius':median([x['min_positive_radius'] for x in rr]),
        'median_first_positive_radius_over_M':median([x['min_positive_radius']/x['M'] for x in rr]),
        'mean_fraction_inner_quarter':float(np.mean([x['fraction_inner_quarter_strict_high'] for x in rr])),
        'mean_fraction_outer_quarter':float(np.mean([x['fraction_outer_quarter_strict_high'] for x in rr])),
        'midpoint_faster_count':w['midpoint'],'extremis_faster_count':w['extremis'],'tie_count':w['tie'],
        'midpoint_faster_fraction':w['midpoint']/len(rr),
        'median_midpoint_first_strict_rank':median([x['midpoint_first_strict_rank'] for x in rr]),
        'median_extremis_first_strict_rank':median([x['extremis_first_strict_rank'] for x in rr]),
        'diagonal_count':sum(x['has_diagonal'] for x in rr),
    }
summaries=[summ(g,rr) for g,rr in groups.items()]
# Macro-size normalized: for 2p use median within each k, then median across the 12 k's
macro={
    'E02':{'normgap':median([x['E02_two_singleton_median_norm_gap'] for x in paired]),'occupancy':median([x['E02_two_singleton_median_high_chord_occupancy'] for x in paired])},
    'E10':{'normgap':median([x['E10_two_singleton_median_norm_gap'] for x in paired]),'occupancy':median([x['E10_two_singleton_median_high_chord_occupancy'] for x in paired])},
    'both':{'normgap':median([x['two_singleton_all_median_norm_gap'] for x in paired]),'occupancy':median([x['two_singleton_all_median_high_chord_occupancy'] for x in paired])},
    'power_even':{'normgap':summaries[0]['median_normalized_gap'],'occupancy':summaries[0]['median_high_chord_occupancy']},
    'power_odd':{'normgap':summaries[1]['median_normalized_gap'],'occupancy':summaries[1]['median_high_chord_occupancy']},
}

# write files
def emit(fname, data, fields=None):
    assert data
    with (OUT/fname).open('w',newline='') as fp:
        ww=csv.DictWriter(fp,fieldnames=fields or list(data[0].keys()));ww.writeheader();ww.writerows(data)
with_radii=[x.copy() for x in rows]
without_radii=[{k:v for k,v in x.items() if k!='PA_ge7_radius_list'} for x in rows]
emit('comparison_all_targets.csv',without_radii)
emit('radius_lists_strict_high.csv',[{k:v for k,v in x.items() if k in ('E','M','cohort','k_anchor','PA_ge7_radius_list')} for x in with_radii])
emit('paired_by_exponent.csv',paired)
emit('group_summary.csv',summaries)
manifest={'source_baseline':'/mnt/data/5UP_Power2_Exponent_Parity_Split_v1_2026-11-22/power2_exponent_rows.csv',
          'definitions':{'two_singleton':'E=2*p, p an odd prime >=5, squarefree even semiprime','radius':'r=M-lower prime, p+q=2M, p<=q','strict_high_gap':'r>0, lower prime>=7, consecutive ascending r differences','all_PA':'including 3 and 5 endpoint and any prime diagonal'},
          'size_bands':'k=10..21; target midpoint 2^k; six below and six above primes in each p mod 6 = 1 or 5',
          'samples':{'power_even':6,'power_odd':6,'two_singleton':288,'two_singleton_per_k':24,'two_singleton_per_rail_per_k':12},
          'limit':LIMIT,'counts':{'computed_targets':len(rows),'verified_original_2_power_anchors':len(powerrows)},
          'macro':macro,'summary':summaries}
for path in OUT.glob('*.csv'):
    manifest[path.name]={'bytes':path.stat().st_size,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
(OUT/'manifest.json').write_text(json.dumps(manifest,indent=2))
print('SUMMARY')
for s in summaries:print(s)
print('MACRO',macro)
print('PER K')
for r in paired:print(r['k'],r['power_E_family'],'gap',round(r['power_norm_gap'],4),'two_singletons',round(r['two_singleton_all_median_norm_gap'],4),'ratio',round(r['power_over_two_singleton_median_normalized_gap'],3))
