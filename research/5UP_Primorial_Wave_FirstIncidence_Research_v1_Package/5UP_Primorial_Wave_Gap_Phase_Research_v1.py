#!/usr/bin/env python3
"""5UP first-occurrence/primorial phase and local source-clock wavelength study.

Replays the user's 94-width v08 finite dataset; uses exact reduced residues,
first-owner q-wave cycles and conditional phase rankings. No prediction is
promoted to a theorem without an exact certificate.

Requires only Python standard library and the adjacent v1 prime-wave reference.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, math, random
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from statistics import mean

STAGES = (30, 210, 2310, 30030)
FACTORED_P = ((2,3,5),(2,3,5,7),(2,3,5,7,11),(2,3,5,7,11,13))

@lru_cache(maxsize=None)
def wheel(W):
    if W not in STAGES: raise ValueError("Only established primorial stages 30,210,2310,30030")
    flags=bytearray(W)
    for a in range(W):
        flags[a] = int(math.gcd(a,W)==1)
    pref=[0]*(W+1)
    for a in range(W):pref[a+1]=pref[a]+flags[a]
    return (tuple(a for a in range(W) if flags[a]),pref,pref[-1])

def count_units_below(x,W,pref,phi):
    return (x//W)*phi+pref[x%W]

def open_interior(W,a,g):
    _,pref,phi=wheel(W)
    return count_units_below(a+g,W,pref,phi)-count_units_below(a+1,W,pref,phi)

@lru_cache(maxsize=None)
def phase_population(W,g):
    U,_,_=wheel(W)
    admissible=[a for a in U if math.gcd(a+g,W)==1]
    return tuple((a,open_interior(W,a,g)) for a in admissible)

def phase_midrank(values,v,better="small",sorted_values=False):
    if not values:return None
    if sorted_values:
        le,lt=bisect_right(values,v),bisect_left(values,v)
        more=(len(values)-le) if better=="small" else lt
        return (more+0.5*(le-lt))/len(values)
    if better=="small": more=sum(a>v for a in values)
    else: more=sum(a<v for a in values)
    return (more+0.5*sum(a==v for a in values))/len(values)

@lru_cache(maxsize=None)
def phase_stats(W,g):
    pop=phase_population(W,g)
    return ({a:n for a,n in pop}, sorted(n for a,n in pop), sorted(min(a,W-a) for a,n in pop))

def signed_nearest(a,W):
    return a if 2*a <= W else a-W

def phase_record(p,g,W):
    if p<=max(FACTORED_P[STAGES.index(W)]): return None
    a,k=p%W,p//W
    population,ns,ds=phase_stats(W,g)
    if not population or a not in population:
        return None
    n=open_interior(W,a,g)
    d=min(a,W-a)
    mid=(p+g//2)%W
    md=min(mid,W-mid)
    return {
        'gap_g':g,'p_start':str(p),'W':W,
        'wave_k':str(k),'left_residue_a':a,'right_residue_b':(p+g)%W,
        'start_signed_from_anchor':signed_nearest(a,W),
        'start_anchor_distance':d,'middle_anchor_distance':md,
        'start_anchor_normalized':round(d/W,8),'middle_anchor_normalized':round(md/W,8),
        'complete_wheel_crossings':(a+g)//W,
        'gap_to_W':round(g/W,8),'open_W_interior':n,
        'admissible_pair_phases':len(population),
        'open_W_mean_null':round(mean(ns),7),
        'open_W_phase_favorability':round(phase_midrank(ns,n,'small',True),8),
        'near_anchor_favorability':round(phase_midrank(ds,d,'small',True),8),
    }

def smallest_primes_after_stage(W):
    ps=FACTORED_P[STAGES.index(W)]
    primes=[2,3,5,7,11,13,17,19,23]
    i=primes.index(ps[-1])+1
    return primes[i],primes[i+1]

def next_wave_audit(p,g,W):
    q1,q2=smallest_primes_after_stage(W)
    if p <= q2*q2:return None
    a=p%W;k=p//W
    if math.gcd(a,W)!=1 or math.gcd(a+g,W)!=1:return None
    old=[off for off in range(1,g) if math.gcd(a+off,W)==1]
    Q=q1*q2
    def score(t):
        if any(((W*t+a)%q==0 or (W*t+a+g)%q==0) for q in (q1,q2)):
            return None
        return sum(any((W*t+a+off)%q==0 for q in (q1,q2)) for off in old)
    scores=[score(t) for t in range(Q)]
    allowed=[x for x in scores if x is not None]
    actual=score(k%Q)
    assert actual is not None
    def min_positive_clock(q,off):
        inv=pow(W,-1,q)
        phase=(-((a+off)*inv))%q
        return (phase-k)%q
    return {
        'p_start':str(p),'gap_g':g,'W':W,'q1':q1,'q2':q2,
        'wave_period_q1':q1,'physical_wavelength_q1':W*q1,
        'gap_over_q1_wavelength':round(g/(W*q1),8),
        'wave_period_q2':q2,'physical_wavelength_q2':W*q2,
        'gap_over_q2_wavelength':round(g/(W*q2),8),
        'phase_k_mod_q1q2':k%Q,
        'W_open_interior':len(old),'new_q_placements':actual,
        'remaining_after_two_q':len(old)-actual,
        'admissible_joint_phases':len(allowed),
        'joint_closure_mean_null':round(mean(allowed),7),
        'joint_closure_favorability':round(phase_midrank(allowed,actual,'large'),8),
        'next_q1_hit_wave_distance_for_first_open_offset':min_positive_clock(q1,old[0]) if old else None,
        'next_q2_hit_wave_distance_for_first_open_offset':min_positive_clock(q2,old[0]) if old else None,
    }

def numerical_anchor_period(A,q,e):
    return (q**e)//math.gcd(A,q**e)

def anchor_reference():
    W=210
    A_squarorial=W*(2**2)*(3**2)  # numeric-cutoff N=10 native project definition
    return [{'anchor':name,'A':A,'q':q,'e':e,'period_in_anchor_waves':numerical_anchor_period(A,q,e),
             'physical_return_length':A*numerical_anchor_period(A,q,e)}
            for name,A in (('primorial_N10',W),('squarorial_N10',A_squarorial),('squared_primorial',W*W))
            for q in (2,3,5,7,11) for e in (1,2)]

def v1_prime_generator(script_dir):
    path=script_dir/'5UP_FirstIncidence_ExactOwner_Research_v1.py'
    if not path.exists():raise FileNotFoundError(f'Need the proven v1 reference next to this script: {path}')
    spec=importlib.util.spec_from_file_location('fiveup_reference',path)
    mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod.wave_primes_through

def control_study(ps, stages, min_later=20, max_controls=300):
    gaps=defaultdict(list)
    for a,b in zip(ps,ps[1:]):
        if a>=7 and b-a>=6 and (b-a)%2==0:gaps[b-a].append(a)
    result=[]
    for W in stages:
        for g,starts in sorted(gaps.items()):
            if starts[0]<W: continue  # avoid origin effect: an early p<W always lies close to the first W anchor
            if len(starts)>max_controls+1:
                later=starts[1:]
                sample=[later[(len(later)-1)*i//(max_controls-1)] for i in range(max_controls)]
                starts_for_test=[starts[0],*sample]
            else:
                starts_for_test=starts
            rows=[phase_record(p,g,W) for p in starts_for_test]
            rows=[r for r in rows if r is not None]
            if len(rows)-1<min_later:continue
            first,later=rows[0],rows[1:]
            later_close=[r['open_W_phase_favorability'] for r in later]
            later_dist=[r['near_anchor_favorability'] for r in later]
            result.append({
                'W':W,'gap_g':g,'first_p':first['p_start'],'other_events':len(later),
                'first_open_favorability':first['open_W_phase_favorability'],
                'later_open_favorability_mean':round(mean(later_close),7),
                'first_vs_later_open_percentile':round(phase_midrank(later_close,first['open_W_phase_favorability'],'large'),7),
                'first_anchor_favorability':first['near_anchor_favorability'],
                'later_anchor_favorability_mean':round(mean(later_dist),7),
                'first_vs_later_anchor_percentile':round(phase_midrank(later_dist,first['near_anchor_favorability'],'large'),7),
            })
    return result

def wave_control_study(ps, stages=(210,2310), max_controls=25, min_later=20):
    """Compare the first event to later exact-same-width events (descriptive; not causal)."""
    events=defaultdict(list)
    for a,b in zip(ps,ps[1:]):
        if a>=7 and b-a>=6 and (b-a)%2==0: events[b-a].append(a)
    out=[]
    for W in stages:
        for g,starts in sorted(events.items()):
            if starts[0] < W or len(starts)<min_later+1:continue
            first=next_wave_audit(starts[0],g,W)
            if first is None:continue
            later=starts[1:]
            if len(later)>max_controls:
                later=[later[(len(later)-1)*i//(max_controls-1)] for i in range(max_controls)]
            others=[next_wave_audit(p,g,W) for p in later]
            others=[x for x in others if x]
            if len(others)<5:continue
            fav=first['joint_closure_favorability']
            vals=[x['joint_closure_favorability'] for x in others]
            out.append({'W':W,'gap_g':g,'first_start':first['p_start'],
                'first_joint_favorability':fav,'later_mean_joint_favorability':round(mean(vals),7),
                'first_vs_later_joint_percentile':round(phase_midrank(vals,fav,'large'),7),
                'n_later':len(vals)})
    return out

def summarize_phase(rows):
    by=defaultdict(list)
    for r in rows:by[r['W']].append(r)
    return [{'W':W,'n_first_widths':len(rs),
            'n_with_p_at_least_W':sum(int(x['p_start'])>=W for x in rs),
            'phase_favorability_p_at_least_W':round(mean(x['open_W_phase_favorability'] for x in rs if int(x['p_start'])>=W),5),
            'anchor_favorability_p_at_least_W':round(mean(x['near_anchor_favorability'] for x in rs if int(x['p_start'])>=W),5),
            'mean_phase_favorability':round(mean(x['open_W_phase_favorability'] for x in rs),5),
            'mean_anchor_favorability':round(mean(x['near_anchor_favorability'] for x in rs),5),
            'fraction_phase_top_quartile':round(mean(x['open_W_phase_favorability']>=0.75 for x in rs),5),
            'fraction_anchor_top_quartile':round(mean(x['near_anchor_favorability']>=0.75 for x in rs),5)}
            for W,rs in sorted(by.items())]

def summarize_wave(rows):
    by=defaultdict(list)
    for r in rows:by[r['W']].append(r)
    return [{'W':W,'n_first_widths':len(rs),'mean_joint_q_favorability':round(mean(x['joint_closure_favorability'] for x in rs),5),
             'fraction_joint_q_top_quartile':round(mean(x['joint_closure_favorability']>=.75 for x in rs),5),
             'mean_observed_new_placements':round(mean(x['new_q_placements'] for x in rs),5),
             'mean_conditional_null_placements':round(mean(x['joint_closure_mean_null'] for x in rs),5)}
            for W,rs in sorted(by.items())]

def read_dataset(path):
    rows=list(csv.DictReader(path.open(newline='')))
    firsts=[(int(r['gap_g']),int(r['first_incidence_p1'])) for r in rows]
    if len(firsts)!=len(set(g for g,_ in firsts)):raise ValueError('Repeated widths in first-incidence dataset')
    return firsts

def write_csv(path,rows):
    if not rows:return
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument('--dataset',type=Path,default=Path('v08_gate1_w210_all_gaps.csv'))
    pa.add_argument('--high-scale',type=Path,default=Path('v08_gate1_w210_high_scale.csv'))
    pa.add_argument('--control-scan',type=int,default=2_000_000)
    pa.add_argument('--min-later',type=int,default=20)
    pa.add_argument('--max-controls-per-width',type=int,default=300)
    pa.add_argument('--output-dir',type=Path,default=Path('primorial_wave_gap_research'))
    args=pa.parse_args()
    firsts=read_dataset(args.dataset)
    phase_rows=[];wave_rows=[]
    for g,p in firsts:
        for W in STAGES:
            rec=phase_record(p,g,W)
            if rec is not None:phase_rows.append(rec)
            wr=next_wave_audit(p,g,W)
            if wr is not None:wave_rows.append(wr)
    print('Computing independent finite control gap populations with original P(n+1) wave generator...')
    ps=v1_prime_generator(Path(__file__).resolve().parent)(args.control_scan)
    controls=control_study(ps,STAGES,args.min_later,args.max_controls_per_width)
    wave_controls=wave_control_study(ps, (210,2310), min_later=args.min_later)
    anchors=anchor_reference()
    high_phase=[];high_wave=[]
    if args.high_scale.exists():
        high_firsts=read_dataset(args.high_scale)
        for g,p in high_firsts:
            for W in STAGES:
                rec=phase_record(p,g,W)
                if rec is not None: high_phase.append(rec)
                wr=next_wave_audit(p,g,W)
                if wr is not None: high_wave.append(wr)
    report={
      'dataset_first_widths':len(firsts), 'control_scan_limit':args.control_scan,
      'finite_primes':len(ps),
      'phase_summary':summarize_phase(phase_rows),'joint_clock_summary':summarize_wave(wave_rows),
      'control_by_stage':[{'W':W,'n_widths_with_later_controls':len(rr),
        'mean_first_vs_later_open_percentile':round(mean(x['first_vs_later_open_percentile'] for x in rr),5) if rr else None,
        'mean_first_vs_later_anchor_percentile':round(mean(x['first_vs_later_anchor_percentile'] for x in rr),5) if rr else None}
        for W in STAGES for rr in [[r for r in controls if r['W']==W]]],
      'wave_control_by_stage':[{'W':W, 'n_widths':len(rr),
        'mean_first_joint_favorability':round(mean(x['first_joint_favorability'] for x in rr),5) if rr else None,
        'mean_later_joint_favorability':round(mean(x['later_mean_joint_favorability'] for x in rr),5) if rr else None,
        'mean_first_vs_later_joint_percentile':round(mean(x['first_vs_later_joint_percentile'] for x in rr),5) if rr else None}
        for W in (210,2310) for rr in [[r for r in wave_controls if r['W']==W]]],
      'known_gap1854_phase':[r for r in high_phase if r['gap_g']==1854],
      'known_gap1854_wave':[r for r in high_wave if r['gap_g']==1854],
      'high_scale_rows':len(high_phase),
      'phase_rows':len(phase_rows),'wave_rows':len(wave_rows),'control_rows':len(controls),
      'mathematical_status':{'wavelength_period':'exact', 'phase_open_footprint':'exact',
        'conditional_phase_percentile':'descriptive statistical diagnostic',
        'first_incidence_prediction':'not an exclusion certificate'},
    }
    out=args.output_dir;out.mkdir(parents=True,exist_ok=True)
    write_csv(out/'first_incidence_primorial_phases.csv',phase_rows)
    write_csv(out/'first_incidence_local_wave_clocks.csv',wave_rows)
    write_csv(out/'first_vs_later_same_width_controls.csv',controls)
    write_csv(out/'first_vs_later_local_wave_controls.csv',wave_controls)
    write_csv(out/'anchor_period_table.csv',anchors)
    write_csv(out/'high_scale_primorial_phases.csv',high_phase)
    write_csv(out/'high_scale_local_wave_clocks.csv',high_wave)
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('dataset_first_widths','finite_primes','phase_summary','joint_clock_summary','control_by_stage','wave_control_by_stage')},indent=2))
    print('All outputs:',out)

if __name__=='__main__': main()
