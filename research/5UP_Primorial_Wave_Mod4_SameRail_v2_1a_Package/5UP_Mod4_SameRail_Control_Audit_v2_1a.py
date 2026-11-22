#!/usr/bin/env python3
"""5UP v2.1a: finite same-width + same-prime-subfamily controls.

Research diagnostic. This is NOT a universal first-incidence theorem and it
compares first versus later positions with different numerical scales.
Uses original 5UP recursive prime-wave generator, not a reimplemented sieve.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, random, statistics
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load_module(path, name):
    spec=importlib.util.spec_from_file_location(name, path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def spaced_sample(vals, n):
    if len(vals)<=n:
        return vals
    if n==1:
        return [vals[(len(vals)-1)//2]]
    return [vals[(len(vals)-1)*j//(n-1)] for j in range(n)]

def bootstrap_ci(xs, seed, B=6000):
    if not xs: return [None,None]
    rng=random.Random(seed)
    n=len(xs)
    boots=sorted(sum(xs[rng.randrange(n)] for _ in range(n))/n for _ in range(B))
    return [round(boots[int(.025*B)],6),round(boots[int(.975*B)],6)]

def run(scan_limit, sample_n, min_matches, out_dir, B):
    v=load_module(HERE/'5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py','fiveup_v21')
    ref=load_module(HERE/'5UP_FirstIncidence_ExactOwner_Research_v1.py','fiveup_v1')
    primes=ref.wave_primes_through(scan_limit)
    events=defaultdict(list)
    for a,b in zip(primes,primes[1:]):
        g=b-a
        if a>=7 and g>=6 and g%2==0:
            events[g].append(a)
    rows=[]
    for W,(q1,q2) in v.STAGES.items():
        for g,starts in sorted(events.items()):
            if len(starts)<min_matches+1 or starts[0]<max(W,q2*q2):
                continue
            f=starts[0]
            rail=v.prime_subfamily(f)
            matching=[p for p in starts[1:] if v.prime_subfamily(p)==rail]
            if len(matching)<min_matches:
                continue
            base=v.phase_spectrum(f,g,W,q1,q2)
            scores=lambda p: v.phase_spectrum(p,g,W,q1,q2)
            first_u=float(base['conditional_favorability'])
            first_s=float(base['chirality_same_parity_phase_percentile'])
            for mode,sample in [
                ('spread_same_subfamily',spaced_sample(matching,sample_n)),
                ('nearest_same_subfamily', matching[:sample_n])
            ]:
                later=[scores(p) for p in sample]
                lu=statistics.mean(float(r['conditional_favorability']) for r in later)
                ls=statistics.mean(float(r['chirality_same_parity_phase_percentile']) for r in later)
                rows.append({'W':W,'gap_g':g,'first_p':f,'prime_subfamily':rail,
                             'g_mod4':g%4,'chi4_first':v.chi4(f),'control_mode':mode,
                             'later_n':len(later),'last_sampled_p':sample[-1],
                             'first_unsigned':first_u,'later_unsigned':lu,'delta_unsigned':first_u-lu,
                             'first_signed':first_s,'later_signed':ls,'delta_signed':first_s-ls,
                             'increment_signed_over_unsigned':(first_s-ls)-(first_u-lu)})
    out_dir.mkdir(parents=True,exist_ok=True)
    if rows:
        with (out_dir/'same_rail_controls_v2_1a.csv').open('w',newline='') as fh:
            w=csv.DictWriter(fh,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    summary={'source':'5UP native P(n+1) generator + v2.1 phase_spectrum',
             'scan_limit':scan_limit,'prime_count':len(primes),
             'control_rows':len(rows), 'by_stage_and_mode':[],
             'warning':'Exploratory finite retrospect. First occurrence is earlier than all later controls; no causal or predictive guarantee.'}
    for W in v.STAGES:
        for mode in ('spread_same_subfamily','nearest_same_subfamily'):
            rs=[r for r in rows if r['W']==W and r['control_mode']==mode]
            if not rs: continue
            u=[r['delta_unsigned'] for r in rs]
            s=[r['delta_signed'] for r in rs]
            d=[r['increment_signed_over_unsigned'] for r in rs]
            summary['by_stage_and_mode'].append({
                'W':W,'control_mode':mode,'widths':len(rs),
                'mean_delta_unsigned':round(statistics.mean(u),6),
                'mean_delta_signed':round(statistics.mean(s),6),
                'mean_increment_signed_over_unsigned':round(statistics.mean(d),6),
                'delta_signed_width_bootstrap_95pct':bootstrap_ci(s,W*3+(mode=='nearest_same_subfamily'),B),
                'increment_width_bootstrap_95pct':bootstrap_ci(d,W*7+(mode=='nearest_same_subfamily'),B)})
    (out_dir/'same_rail_summary_v2_1a.json').write_text(json.dumps(summary,indent=2)+'\n')
    return summary

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--scan-limit',type=int,default=2_000_000)
    ap.add_argument('--controls-per-width',type=int,default=25)
    ap.add_argument('--min-matches',type=int,default=5)
    ap.add_argument('--bootstrap',type=int,default=6000)
    ap.add_argument('--out-dir',type=Path,default=Path('same_rail_control_v2_1a'))
    a=ap.parse_args()
    assert a.scan_limit>=1000 and a.controls_per_width>=1 and a.min_matches>=1 and a.bootstrap>=100
    print(json.dumps(run(a.scan_limit,a.controls_per_width,a.min_matches,a.out_dir,a.bootstrap),indent=2))
