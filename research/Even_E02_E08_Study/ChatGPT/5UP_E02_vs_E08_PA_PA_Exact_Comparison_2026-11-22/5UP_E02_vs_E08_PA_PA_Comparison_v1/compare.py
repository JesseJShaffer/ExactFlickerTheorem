#!/usr/bin/env python3
"""Exact P-A/P-A E02 vs E08 six-rail, matched size study.

No Chen-2 admission. All surviving pairs satisfy both primality flags.
E08: E=2^(k+1), k=10,12,...,22. Each E08 anchor receives four balanced
cohorts of 20 lower/20 upper M values: E02=2p (p prime =1 mod6),
E10=2p (p prime=5 mod6), E04 (M=2 mod6, composite),
E08 non-power same-rail controls (M=4 mod6, composite).
"""
import numpy as np
import math, csv, json, hashlib, statistics, collections, gzip, bisect, random
from pathlib import Path
OUT=Path(__file__).resolve().parent
KS=list(range(10,23,2)); N_SIDE=20
MAX_M=2**max(KS)+1000
LIMIT=2*MAX_M+100
prime=np.ones(LIMIT+1,dtype=np.bool_); prime[:2]=False
for q in range(2,math.isqrt(LIMIT)+1):
    if prime[q]:prime[q*q::q]=False
allprimes=np.flatnonzero(prime).astype(np.int32)
prime_lower=allprimes[allprimes>=3]

def is_prime_div(n):
    if n<2:return False
    if n%2==0:return n==2
    q=3
    while q*q<=n:
        if n%q==0:return False
        q+=2
    return True

def factorial_anchor(E):
    Y=math.isqrt(E)
    a=24; n=4
    while a<=Y:
        n+=1;a*=n
    return a

def target(M, anchor_k, cohort, control_side):
    M=int(M); E=2*M
    end=bisect.bisect_right(prime_lower,M)
    low=prime_lower[:end]
    good=prime[E-low]
    pgood=low[good]
    if not len(pgood):raise ValueError(('no PA-PA',M))
    rh=(M-pgood)[::-1]
    assert len(rh)>0 and np.all(np.diff(rh)>=0)
    strict_prime_pool=low[low<M]
    pstrict=pgood[pgood<M]
    high_p=pstrict[pstrict>=7]
    highr=(M-high_p)[::-1]
    gaps=np.diff(highr)
    assert len(highr)>2,('not enough high pairs',E)
    chord_src=low[(low>=7)&(low<M)] # This is PRIMES, NOT all modular chords.
    # chord count: parity-valid integers >=7, < M and both not divisible by 3
    # count via direct parity progression, computed without prime screen
    cand=np.arange(7,M,2,dtype=np.int32)
    num_chords=int(np.count_nonzero((cand%3!=0)&((E-cand)%3!=0)))
    assert len(highr)<=num_chords
    dist=np.diff(highr); pos=(highr[:-1].astype(float)+highr[1:])/2
    inner=dist[pos<=M/4]; outer=dist[pos>=3*M/4]
    # both sides scan actual lower prime candidates only; diagonal excluded for first STRICT rank
    rank_ext=int(np.searchsorted(strict_prime_pool,pstrict[0])+1)
    rank_mid=int(len(strict_prime_pool)-np.searchsorted(strict_prime_pool,pstrict[-1]))
    assert rank_ext>0 and rank_mid>0
    A=factorial_anchor(E)
    central_hit=(highr<=2*A)
    central4=int(np.count_nonzero(central_hit)); central6=int(np.count_nonzero(highr<=3*A))
    low4=pgood[(pgood>=max(3,M-2*A))&(pgood<=M)]
    restrict=None
    if E%12==2:restrict=int(np.count_nonzero(low4%12==7))
    elif E%12==10:restrict=int(np.count_nonzero(low4%6==5))
    X=120*(E//1200); c=E-10*X
    applies=X>0 and 2*c<X
    G3=None
    if applies:
        G3=int(np.count_nonzero((pgood>=X)&(pgood<2*X)&(E-pgood>=8*X)&(E-pgood<9*X)))
    # record exact first witnesses
    xmid=int(pstrict[-1]); xext=int(pstrict[0])
    rmin_strict=int(M-xmid); rmax_strict=int(M-xext)
    q25=int(np.percentile(dist,25)) if len(dist)>0 else None
    q75=int(np.percentile(dist,75)) if len(dist)>0 else None
    return {'anchor_k':anchor_k,'anchor_M':2**anchor_k,'cohort':cohort,'side':control_side,
      'M':M,'E':E,'even_family':f'E{E%12:02d}' if E%12 else 'E12',
      'M_is_prime':int(prime[M]),'M_is_square':int(math.isqrt(M)**2==M),
      'M_power2':int(M>0 and M&(M-1)==0),'odd_factor_support':('none' if M&(M-1)==0 else 'other'),
      'PAPA_total_including_diagonal':len(rh),'PAPA_strict':len(pstrict),'PAPA_strict_high_p_ge7':len(highr),
      'diagonal':int(prime[M]),'p3_boundary':int(3 in pgood),'p5_boundary':int(5 in pgood),
      'chord_count_p_ge7':num_chords,'high_chord_occupancy':len(highr)/num_chords,
      'min_positive_radius_high':int(highr[0]),'max_positive_radius_high':int(highr[-1]),
      'first_strict_radius':rmin_strict,'last_strict_radius':rmax_strict,
      'mean_high_radius_gap':float(np.mean(dist)),'median_high_radius_gap':float(np.median(dist)),
      'p75_high_radius_gap':float(np.percentile(dist,75)),'p95_high_radius_gap':float(np.percentile(dist,95)),
      'max_high_radius_gap':int(np.max(dist)),
      'mean_gap_over_lnE2':float(np.mean(dist)/math.log(E)**2),
      'max_gap_over_lnE2':float(np.max(dist)/math.log(E)**2),
      'quarter_Z0':int(np.count_nonzero(highr*4<=M)),
      'quarter_Z1':int(np.count_nonzero((highr*4>M)&(highr*4<=2*M))),
      'quarter_Z2':int(np.count_nonzero((highr*4>2*M)&(highr*4<=3*M))),
      'quarter_Z3':int(np.count_nonzero(highr*4>3*M)),
      'share_Z0':float(np.mean(highr*4<=M)),'share_Z3':float(np.mean(highr*4>3*M)),
      'near_mid_mean_gap':float(np.mean(inner)) if len(inner) else None,
      'near_ext_mean_gap':float(np.mean(outer)) if len(outer) else None,
      'mid_source_first_rank':rank_mid,'ext_source_first_rank':rank_ext,
      'faster_side_strict':('midpoint' if rank_mid<rank_ext else 'extremis' if rank_ext<rank_mid else 'tie'),
      'first_mid_pair_p':xmid,'first_ext_pair_p':xext,
      'factorial_A':A,'midpoint_4A_high_hits':central4,'midpoint_6A_high_hits':central6,
      'midpoint_G1_rail_selected_all':restrict,'G3_source_applicable':int(applies),
      'G3_interior_PAPA_count':G3,'gaps_n':len(dist),
      '_radius_array':highr
    }

# Cohort selection. All four cohorts individually balance 20 controls below/above M anchor.
def select_controls(M,kind):
    if kind=='E02':predicate=lambda x:x>=7 and x%6==1 and prime[x]
    elif kind=='E10':predicate=lambda x:x>=7 and x%6==5 and prime[x]
    elif kind=='E04':predicate=lambda x:x>=7 and x%6==2 and not prime[x]
    elif kind=='E08_nonpower':predicate=lambda x:x>=7 and x%6==4 and x!=M and not prime[x]
    lo=[];u=M-1
    while len(lo)<N_SIDE:
        if predicate(u):lo.append(u)
        u-=1
    hi=[];u=M+1
    while len(hi)<N_SIDE:
        if predicate(u):hi.append(u)
        u+=1
        if u>=MAX_M: raise Exception('sieve bound controls')
    return [(v,'below') for v in lo]+[(v,'above') for v in hi]

rows=[]
for k in KS:
    M=2**k
    rows.append(target(M,k,'E08_power2_odd_exponent','exact_anchor'))
    for kind in ('E02','E10','E04','E08_nonpower'):
        for v,side in select_controls(M,kind):
            rows.append(target(v,k,kind,side))
    print(f'completed k={k} E={2*M} controls={4*2*N_SIDE}',flush=True)

# baseline exact cross-validation against previous power2+E=2p survey
with open('/mnt/data/5UP_Power2_ThreeGroup_Compare_v2/comparison_all_targets.csv') as f:
    previous={int(r['E']):r for r in csv.DictReader(f)}
matched=0
for r in rows:
    if r['E'] in previous:
        o=previous[r['E']]
        assert r['PAPA_total_including_diagonal']==int(o['PA_pairs_all']),(r['E'],'pairs')
        assert r['PAPA_strict_high_p_ge7']==int(o['PA_pairs_strict_high_ge7']),(r['E'],'strict')
        assert r['mid_source_first_rank']==int(o['midpoint_first_strict_rank']), (r['E'],'midrank')
        assert r['ext_source_first_rank']==int(o['extremis_first_strict_rank']),(r['E'],'extrank')
        assert abs(r['mean_gap_over_lnE2']-float(o['normalized_gap_logE_sq']))<1e-11,(r['E'],'mean gap')
        matched+=1
assert matched>=6, matched

# independent trial-division checks for all 7 anchors first 300 odd lower primes and 200 sampled locations for each larger target
rng=random.Random(12082026)
for k in KS:
    M=2**k; E=2*M
    low=prime_lower[:bisect.bisect_right(prime_lower,M)]
    sampled=set(int(x) for x in low[:min(300,len(low))])
    if len(low)>500:
        sampled.update(int(low[i]) for i in rng.sample(range(len(low)),200))
    for p in sampled:
        assert is_prime_div(p) and is_prime_div(E-p)==bool(prime[E-p]),(E,p)

# Data export with exact radius list in gz, raw rows in csv, and strict equality checks.
cols=[k for k in rows[0] if not k.startswith('_')]
with open(OUT/'per_target.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=cols);w.writeheader(); w.writerows([{k:r[k] for k in cols} for r in rows])
with gzip.open(OUT/'high_prime_radius_sequences.csv.gz','wt',newline='') as f:
    w=csv.writer(f);w.writerow(['E','M','cohort','anchor_k','radii_ASC_p_ge7_strict'])
    for r in rows:
        w.writerow([r['E'],r['M'],r['cohort'],r['anchor_k'],';'.join(map(str,r['_radius_array'].tolist()))])

# Per-anchor matched group summaries, equal weights to each scale rather than pseudoreplicated samples.
metrics=['mean_gap_over_lnE2','median_high_radius_gap','max_gap_over_lnE2','high_chord_occupancy','share_Z0','share_Z3',
         'min_positive_radius_high','mid_source_first_rank','ext_source_first_rank','p95_high_radius_gap','PAPA_strict_high_p_ge7']
def median(values):return float(statistics.median(values))
anchor_rows=[]
for k in KS:
    group=[r for r in rows if r['anchor_k']==k]
    for typ in ['E08_power2_odd_exponent','E02','E10','E04','E08_nonpower']:
        sub=[r for r in group if r['cohort']==typ]
        assert len(sub)==(1 if typ.startswith('E08_power') else 40)
        a={'anchor_k':k,'E_anchor':2**(k+1),'group':typ,'n':len(sub)}
        for v in metrics:a[v+'_median']=median([r[v] for r in sub])
        wc=collections.Counter(r['faster_side_strict'] for r in sub)
        a.update({f'{s}_count':wc[s] for s in ('midpoint','extremis','tie')})
        a['central_4A_any_frac']=sum(r['midpoint_4A_high_hits']>0 for r in sub)/len(sub)
        a['central_6A_any_frac']=sum(r['midpoint_6A_high_hits']>0 for r in sub)/len(sub)
        a['G3_applicable_frac']=sum(r['G3_source_applicable'] for r in sub)/len(sub)
        a['G3_any_when_applicable_frac']=(sum((r['G3_interior_PAPA_count'] or 0)>0 for r in sub) /
           max(1,sum(r['G3_source_applicable'] for r in sub)))
        anchor_rows.append(a)
with open(OUT/'per_anchor_rail_medians.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(anchor_rows[0]));w.writeheader();w.writerows(anchor_rows)

cohort_order=['E08_power2_odd_exponent','E02','E10','E04','E08_nonpower']
summary=[]
for g in cohort_order:
    ss=[r for r in rows if r['cohort']==g]
    b=[r for r in anchor_rows if r['group']==g]
    wc=collections.Counter(r['faster_side_strict'] for r in ss)
    s={'group':g,'targets':len(ss),'bands':len(b),'macro_median_norm_gap':median([z['mean_gap_over_lnE2_median'] for z in b]),
       'macro_median_occupancy':median([z['high_chord_occupancy_median'] for z in b]),
       'macro_median_first_positive_radius':median([z['min_positive_radius_high_median'] for z in b]),
       'macro_median_max_gap_over_lnE2':median([z['max_gap_over_lnE2_median'] for z in b]),
       'macro_median_Z0_share':median([z['share_Z0_median'] for z in b]),
       'macro_median_Z3_share':median([z['share_Z3_median'] for z in b]),
       'midpoint_wins':wc['midpoint'],'extremis_wins':wc['extremis'],'ties':wc['tie'],
       'midpoint_wins_percent':100*wc['midpoint']/len(ss),
       'extremis_wins_percent':100*wc['extremis']/len(ss),
       'ties_percent':100*wc['tie']/len(ss),
       'with_diagonal':sum(r['diagonal'] for r in ss),
       'central_4A_contains_strict_high_frac':sum(r['midpoint_4A_high_hits']>0 for r in ss)/len(ss),
       'central_6A_contains_strict_high_frac':sum(r['midpoint_6A_high_hits']>0 for r in ss)/len(ss),
       'G3_applicable':sum(r['G3_source_applicable'] for r in ss),
       'G3_nonempty_when_applicable':sum((r['G3_interior_PAPA_count'] or 0)>0 for r in ss),
       }
    summary.append(s)
with open(OUT/'group_summary.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(summary[0]));w.writeheader();w.writerows(summary)

pair_deltas=[]
for k in KS:
    base=next(z for z in anchor_rows if z['group']=='E08_power2_odd_exponent' and z['anchor_k']==k)
    for g in ('E02','E10','E04','E08_nonpower'):
        other=next(z for z in anchor_rows if z['group']==g and z['anchor_k']==k)
        pair_deltas.append({'k':k,'E_anchor':base['E_anchor'],'comparison':f'E08_power / {g}',
         'norm_gap_ratio':base['mean_gap_over_lnE2_median']/other['mean_gap_over_lnE2_median'],
         'occupancy_ratio':base['high_chord_occupancy_median']/other['high_chord_occupancy_median'],
         'first_radius_diff':base['min_positive_radius_high_median']-other['min_positive_radius_high_median'],
         'Z0_share_diff':base['share_Z0_median']-other['share_Z0_median'],
         'Z3_share_diff':base['share_Z3_median']-other['share_Z3_median']})
with open(OUT/'band_paired_comparison.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(pair_deltas[0]));w.writeheader();w.writerows(pair_deltas)

# Construct exact special-power summary, compare prime midpoint special boundary vs p=3/5
powers=[r for r in rows if r['cohort']=='E08_power2_odd_exponent']
with open(OUT/'power_E08_anchors.csv','w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=cols);w.writeheader();w.writerows([{k:r[k] for k in cols} for r in powers])

manifest={'survey':'5UP_E02_vs_E08_PA_PA_Comparison_v1','date':'2026-11-22','anchors_k':KS,
 'E08_power_targets':[r['E'] for r in powers], 'sampling':f'20 nearest below and 20 nearest above per rail per anchor; four control groups',
 'counts':{'all_targets':len(rows),'E08_power':len(powers),'control_per_group':len(rows)//4-2 if False else len([x for x in rows if x['cohort']=='E02']),
           'prior_exact_reproductions':matched},
 'definitions':{'PAPA':'Prime(p) and Prime(E-p), p<=E/2',
  'strict_high':'p >= 7 and p < M; consecutive ASC radius r=M-p',
  'radius_gap':'successive ascending strict-high radii differences',
  'normalized_gap':'mean gap / ln(E)^2',
  'first_rank':'prime-source trials from each end excluding diagonal, not CPU time',
  'family':'E mod 12, E12 denotes residue 0',
  'G1_R7':'E02 lower prime p mod12=7, separate from all PA-PA',
  'G3':'E08/E04 X=120 floor(E/1200), c=E-10X; 2c<X prerequisite'},
 'hashes':{},'summary':summary,'band_paired_ratios':pair_deltas,
 'integrity':{'prime_sieve_checked_by_trial_division_on_anchor_witnesses':True,
    'previous_300_target_ledger_comparisons':matched,'all_prime_pair_source':True}}
for p in list(OUT.glob('*.csv'))+list(OUT.glob('*.csv.gz')):
    manifest['hashes'][p.name]=hashlib.sha256(p.read_bytes()).hexdigest()
with open(OUT/'manifest.json','w') as f:json.dump(manifest,f,indent=2)
print('COMPLETED',json.dumps({'summary':summary,'k22':{key:powers[-1][key] for key in ['E','PAPA_total_including_diagonal','mean_gap_over_lnE2','faster_side_strict','min_positive_radius_high']},'matches':matched},indent=2))
