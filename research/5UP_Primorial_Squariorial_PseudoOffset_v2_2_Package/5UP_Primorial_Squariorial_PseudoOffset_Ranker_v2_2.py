#!/usr/bin/env python3
"""5UP v2.2: prospective primorial/squariorial/pseudo-prime offset ranking.

Purely finite research, not a universal first-incidence bound. All model scores
are computed from the candidate coordinate before reading any prime-gap label.
Uses the original 5UP native P(n+1) prime generator for the evaluation oracle.

Project conventions from ExactFlickerTheorem:
  - Four mod-12 rails, P_Lower={2,3,5}, chi4.
  - Full squareorial W² is distinct from horizonGradedSquariorial(N).
  - PseudoSpecies9 uses presence of j (including shared sources), not j0.
  - Model A rank = k+B+2*ell; Model B = k+ell+[B+ell>0].

No prime-label-informed score fitting; fixed, explicitly exploratory weights.
"""
from __future__ import annotations
import argparse
import bisect
import csv
import importlib.util
import json
import math
import time
from collections import Counter
from functools import lru_cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
STAGES={30:(7,11),210:(11,13),2310:(13,17),30030:(17,19)}
PCTS=(0.01,0.05,0.10)


def load_native_prime_generator():
    filename=HERE/'5UP_FirstIncidence_ExactOwner_Research_v1.py'
    spec=importlib.util.spec_from_file_location('fiveup_v1_native',filename)
    if spec is None or spec.loader is None: raise RuntimeError(f'missing {filename}')
    mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod.wave_primes_through


def chi4(n):
    return 0 if n%2==0 else 1 if n%4==1 else -1


def prime_subfamily(n):
    if n in (2,3,5):return 'P_Lower'
    return {1:'P_R1',5:'P_R5',7:'P_R7',11:'P_R11'}.get(n%12) if n>=7 else None


def next_prime_after(W,ps):
    for q in ps:
        if W%q: # W contains all prime divisors of its primorial stage
            return q
    raise ValueError('prime list incomplete for selected wheel')


def anchor_set(W,prime_list):
    q_next=next_prime_after(W,prime_list)
    N=q_next-1 # numeric horizon, not the last prime itself
    base=[q for q in prime_list if q<=N]
    assert math.prod(base)==W, (W,N,base)
    graded=W*math.prod(q*q for q in base if q*q<=N)
    cube=graded*math.prod(q**3 for q in base if q**3<=N)
    return {'N':N,'primorial':W,'horizon_squariorial':graded,
            'full_squareorial':W*W,'horizon_cubeorial':cube}


def source_return_period(A,q,e):
    m=q**e
    return m//math.gcd(A,m)


def signed_anchor_distance(n,A):
    r=n%A
    return r if 2*r<=A else r-A


def pseudo9_and_ranks(factors):
    """Exact presenceCoarse9Of on *factored* integers; no label guessing."""
    k=j=j0=ell=s=B=0
    for _,e in factors:
        if e==1:k+=1
        elif e%2==0:
            j+=1;j0+=1;B+=e//2
        else:
            ell+=1
            if e>=5:
                j+=1;s+=1;B+=(e-3)//2
    if k==j==ell==0: name='PS_UNIT'
    elif j==ell==0: name='PS_PA' if k==1 else 'PS_PB'
    elif k==ell==0:name='PS_SQ'
    elif k==j==0:name='PS_C'
    elif ell==0:name='PS_P_SQ'
    elif j==0:name='PS_P_C'
    elif k==0:name='PS_SQ_C'
    else:name='PS_P_SQ_C'
    return {'PseudoSpecies9':name,'k':k,'j':j,'j0':j0,'ell':ell,'shared_s':s,'B':B,
            'PseudoModelA':k+B+2*ell,'PseudoModelB':k+ell+int(B+ell>0)}


def factors_exact(n,ps):
    if n<2:return []
    rem=n;out=[]
    for q in ps:
        if q*q>rem:break
        if rem%q==0:
            e=0
            while rem%q==0:rem//=q;e+=1
            out.append((q,e))
    if rem>1:out.append((rem,1))
    return out


def pseudo_power_tracks(max_n,primes):
    """Known physical pseudo-prime power tracks; no candidate endpoint tests."""
    # all odd squares are chain-2 pseudo-square carriers under Model B
    maxroot=math.isqrt(max_n)
    odd_squares=[t*t for t in range(3,maxroot+1,2)]
    prime_squares=[];prime_cubes=[];prime_fifths=[]
    for q in primes:
        if q<3:continue
        if q*q>max_n:break
        prime_squares.append(q*q)
        if q**3<=max_n:prime_cubes.append(q**3)
        if q**5<=max_n:prime_fifths.append(q**5)
    return {'odd_whole_squares':odd_squares,'prime_squares':prime_squares,
            'prime_cubes':prime_cubes,'prime_fifths':prime_fifths}


def nearest_offset(values,center):
    if not values:return None
    j=bisect.bisect_left(values,center)
    cand=([values[j]] if j<len(values) else [])+([values[j-1]] if j>0 else [])
    n=min(cand,key=lambda x:(abs(x-center),x))
    return n-center


def interior_hits(values,p,g):
    return bisect.bisect_left(values,p+g)-bisect.bisect_right(values,p)


@lru_cache(maxsize=20000)
def open_offsets(W,a,g):
    if math.gcd(a,W)!=1 or math.gcd(a+g,W)!=1:return ()
    return tuple(d for d in range(1,g) if math.gcd(a+d,W)==1)


def candidate_features(p,g,W,q1,q2,anchors,tracks):
    """Scores depend ONLY on position and arithmetic; never primality labels."""
    a=p%W
    offs=open_offsets(W,a,g)
    if not offs or math.gcd(p,q1*q2)>1 or math.gcd(p+g,q1*q2)>1:
        return None
    struck=[p+d for d in offs if (p+d)%q1==0 or (p+d)%q2==0]
    deficit=len(offs)-len(struck)
    signed=sum(chi4(n) for n in struck)
    # Physical, decaying Catalan weights; p² rescales without changing sign.
    catalan_scaled_p2=p*p*sum(chi4(n)/(n*n) for n in struck)
    # Independent square-depth source clocks (nested inside ordinary q-occupancy).
    depth2=sum(1 for n in struck if n%(q1*q1)==0 or n%(q2*q2)==0)
    depth3=sum(1 for n in struck if n%(q1**3)==0 or n%(q2**3)==0)
    S=anchors['horizon_squariorial']; Sfull=anchors['full_squareorial']
    mid=p+g//2
    squarorial_delta=signed_anchor_distance(mid,S)
    full_sq_delta=signed_anchor_distance(mid,Sfull)
    pse_off={key:nearest_offset(vals,mid) for key,vals in tracks.items()}
    pse_n={key:interior_hits(vals,p,g) for key,vals in tracks.items()}
    # Each additional score is a prespecified exploratory ablation, not trained.
    cat_bonus=0.25*(catalan_scaled_p2/max(1,len(offs))) + 0.05*chi4(p)
    sq_bonus=0.25*(1-2*abs(squarorial_delta)/S) + 0.125*(1-2*abs(full_sq_delta)/Sfull)
    power_event_n=pse_n['odd_whole_squares']+pse_n['prime_cubes']+pse_n['prime_fifths']
    near_power=pse_off['odd_whole_squares']
    pseudo_bonus=0.25*min(power_event_n,2)+0.125*(g/(g+abs(near_power)) if near_power is not None else 0)
    pseudo_bonus+=0.04*min(depth2,4)+0.02*min(depth3,4)
    base=-deficit
    scores={'U_OMC':base,'U_Catalan':base+cat_bonus,
            'U_Squariorial':base+sq_bonus,'U_PseudoprimeOffsets':base+pseudo_bonus,
            'U_All':base+cat_bonus+sq_bonus+pseudo_bonus}
    return {'p':p,'gap_g':g,'W':W,'N':anchors['N'],'start_rail':prime_subfamily(p),
            'start_chi4':chi4(p),'end_chi4':chi4(p+g),
            'k_parity':(p//W)%2,'p_mod_W':a,
            'open_W':len(offs),'two_clock_hits':len(struck),'D_after_q1q2':deficit,
            'chi4_struck':signed,'catalan_removed_scaled_p2':round(catalan_scaled_p2,9),'depth2_raw_nested':depth2,'depth3_raw_nested':depth3,
            'graded_S':S,'full_S':Sfull,'cubeorial':anchors['horizon_cubeorial'],
            'midpoint_sq_offset':squarorial_delta,'midpoint_full_sq_offset':full_sq_delta,
            **{f'nearest_{k}_offset':v for k,v in pse_off.items()},
            **{f'interior_{k}_events':v for k,v in pse_n.items()},
            **{f'score_{k}':round(v,8) for k,v in scores.items()}}


def fractional_recall_at_k(scores,true_score,k):
    above=sum(s>true_score for s in scores)
    tied=sum(s==true_score for s in scores)
    return max(0.0,min(1.0,(k-above)/tied)) if tied else 0.0


def gap_oracle(primes,hi):
    """Prime labels obtained separately from scores, after finite P(n+1) scan."""
    first={};starts=Counter();endpoints={}
    for a,b in zip(primes,primes[1:]):
        g=b-a
        if a>=7 and g>=6 and g%2==0:
            starts[g]+=1
            if g not in first:first[g]=a
            endpoints[(a,g)]=b
    return first,starts,endpoints


def audit_pseudo_species(p,g,primes,limit=20000):
    """Retrospective selected-corridor audit only: never used for scoring."""
    ints=range(p+2,p+g,2)
    cnt=Counter();a_cnt=Counter();b_cnt=Counter();rows=[]
    for n in ints:
        fs=factors_exact(n,primes)
        tax=pseudo9_and_ranks(fs)
        cnt[tax['PseudoSpecies9']]+=1
        a_cnt[tax['PseudoModelA']]+=1
        b_cnt[tax['PseudoModelB']]+=1
        if len(rows)<limit:rows.append({'offset':n-p,'n':n,'factors':fs,**tax})
    return {'p':p,'g':g,'PseudoSpecies9_counts':dict(cnt),
            'PseudoModelA_hist':dict(a_cnt),'PseudoModelB_hist':dict(b_cnt),'rows':rows}


def run(scan_limit,gaps,stages,top_count,outdir,prime_override=None):
    t0=time.monotonic()
    prime_fn=load_native_prime_generator()
    primes=prime_override if prime_override is not None else prime_fn(scan_limit+max(gaps)+100)
    first,occ,endpoint=gap_oracle(primes,scan_limit)
    tracks=pseudo_power_tracks(scan_limit+max(gaps)+100,primes)
    stage_rows=[];first_details=[];pseudo_audits=[]
    for W in stages:
        q1,q2=STAGES[W]
        anchors=anchor_set(W,primes)
        p_lo=max(W,q2*q2,7)
        for g in gaps:
            # Generate candidate positions without first-occurrence labels.
            features=[]
            for p in range(p_lo|1,scan_limit-g+1,2):
                if math.gcd(p,W)!=1 or math.gcd(p+g,W)!=1:continue
                f=candidate_features(p,g,W,q1,q2,anchors,tracks)
                if f is not None:features.append(f)
            first_p=first.get(g)
            true=next((f for f in features if f['p']==first_p),None)
            scores=[name[6:] for name in features[0] if name.startswith('score_')] if features else []
            for model in scores:
                seq=[f['score_'+model] for f in features]
                true_score=true['score_'+model] if true else None
                results={f'recall_expected_top_{int(frac*100)}pct':
                         round(fractional_recall_at_k(seq,true_score,max(1,math.ceil(frac*len(seq)))),6)
                         if true else None for frac in PCTS}
                stage_rows.append({'W':W,'N':anchors['N'],'q1':q1,'q2':q2,'gap_g':g,
                    'candidate_count':len(features),'first_start':first_p,
                    'first_in_candidate_domain':true is not None,'model':model,
                    **results})
            if true:
                first_details.append(true)
                pseudo_audits.append(audit_pseudo_species(first_p,g,primes))
            # Save only a bounded shortlist, without privileging earlier p in ties.
            for model in scores:
                best=sorted(features,key=lambda f:(-f['score_'+model],(f['p']*2654435761)%4294967296))[:top_count]
                if best:
                    outdir.mkdir(parents=True,exist_ok=True)
                    file=outdir/f'top_{model}_W{W}_g{g}.csv'
                    with file.open('w',newline='') as fh:
                        wr=csv.DictWriter(fh,fieldnames=list(best[0]));wr.writeheader();wr.writerows(best)
    outdir.mkdir(parents=True,exist_ok=True)
    with (outdir/'first_incidence_rank_recall.csv').open('w',newline='') as fh:
        wr=csv.DictWriter(fh,fieldnames=list(stage_rows[0]));wr.writeheader();wr.writerows(stage_rows)
    with (outdir/'true_first_incidence_features.csv').open('w',newline='') as fh:
        if first_details:
            wr=csv.DictWriter(fh,fieldnames=list(first_details[0]));wr.writeheader();wr.writerows(first_details)
    (outdir/'first_incidence_pseudo9_audit.json').write_text(json.dumps(pseudo_audits,indent=2)+'\n')
    anchor_table=[{'W':W,**anchor_set(W,primes),
                   'q1':STAGES[W][0],'q2':STAGES[W][1],
                   **{f'{name}_{q}_e{e}_period':source_return_period(anchor_set(W,primes)[name],q,e)
                      for name in ('primorial','horizon_squariorial','full_squareorial','horizon_cubeorial')
                      for q in STAGES[W] for e in (1,2,3)}} for W in stages]
    with (outdir/'squariorial_source_periods.csv').open('w',newline='') as fh:
        wr=csv.DictWriter(fh,fieldnames=list(dict.fromkeys(key for rec in anchor_table for key in rec)));wr.writeheader();wr.writerows(anchor_table)
    summary={'scan_limit':scan_limit,'gaps':gaps,'stages':stages,
      'prime_count':len([q for q in primes if q<=scan_limit]),
      'score_design':'prespecified zero-label ablations; score does not use primality labels',
      'note':'First-occurrence recall is retrospective finite benchmark, not prospective proof',
      'features':'graded and full squariorial offsets; odd whole squares, prime squares/cubes/fifths; q^2/q^3 nested hits; chi4; Prime Subfamilies',
      'first_occurrences_in_scope':len(first_details),
      'rows':stage_rows,'elapsed_seconds':round(time.monotonic()-t0,2)}
    (outdir/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    return summary


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--scan-limit',type=int,default=500000)
    ap.add_argument('--gaps',nargs='+',type=int,default=[34,72,112])
    ap.add_argument('--stages',nargs='+',type=int,default=[30,210,2310,30030])
    ap.add_argument('--top-count',type=int,default=20)
    ap.add_argument('--out-dir',type=Path,default=Path('5up_v2_2_prospective_rank'))
    a=ap.parse_args()
    if a.scan_limit<10000 or a.top_count<1 or any(g<6 or g%2 for g in a.gaps) or any(W not in STAGES for W in a.stages):
        ap.error('need scan-limit>=10000, even gaps>=6, top-count>=1, supported W stages')
    rep=run(a.scan_limit,a.gaps,a.stages,a.top_count,a.out_dir)
    print(f'5UP v2.2: primes={rep["prime_count"]:,}, first-incidence cases={rep["first_occurrences_in_scope"]}, stage/model rows={len(rep["rows"])}')
    for W in a.stages:
        for g in a.gaps:
            r=[t for t in rep['rows'] if t['W']==W and t['gap_g']==g]
            if r and r[0]['first_in_candidate_domain']:
                print(f'  W={W:5d} g={g:3d} start={r[0]["first_start"]} N={r[0]["candidate_count"]:,}: '+
                      ', '.join(f'{x["model"]} top5={x["recall_expected_top_5pct"]}' for x in r))
    print('Outputs:',a.out_dir)

if __name__=='__main__':main()
