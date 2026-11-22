#!/usr/bin/env python3
"""5UP v2.3 — stage-relative shallow voids and exact ordered shadow-closure sequences.

Unlike a weighted ranker this program computes finite, exact stage transitions. A
'void' is always relative to a named proper-prime source horizon. A shallow void
is a composite that survives the chosen baseline wheel and closes within the
next h *prime stages*; it is NOT a separate arithmetic Exact Species.

The full closure classification is asserted only if the owner list reaches
sqrt(max interior coordinate). Otherwise surviving points are unresolved, not
certified primes. Uses the project's native P(n+1) generator as a dependency.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, math
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent
WHEELS = {30: 5, 210: 7, 2310: 11, 30030: 13}
DEFAULT_CASES = [(1327, 34), (31397, 72), (370261, 112), (101412319996363309069, 1854)]


def native_primes(limit):
    f = HERE / '5UP_FirstIncidence_ExactOwner_Research_v1.py'
    if not f.exists():
        raise FileNotFoundError(f'This package requires the original 5UP generator: {f}')
    spec = importlib.util.spec_from_file_location('fiveup_void_pn1', f)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.wave_primes_through(limit)


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def rail(p):
    return ('P_Lower' if p in (2,3,5) else
            {1:'P_R1', 5:'P_R5', 7:'P_R7', 11:'P_R11'}.get(p%12, 'NOT_PRIME_RAIL'))


def signed_distance(n, anchor):
    r = n % anchor
    return r if r*2 <= anchor else r-anchor


def longest_closed_run(all_odd, live):
    """Longest run of consecutive odd *interior positions* with known composite witnesses."""
    best = cur = 0
    for n in all_odd:
        if n not in live:
            cur += 1
            best = max(best,cur)
        else:
            cur = 0
    return best


def complete_factors(n, ps):
    f = []; r=n
    for q in ps:
        if q*q>r: break
        if r%q==0:
            e=0
            while r%q==0:
                e+=1; r//=q
            f.append((q,e))
    if r>1: f.append((r,1))
    return f


def species9(factors):
    """Presence-style PseudoSpecies9; shared SQ/C source retained."""
    k=j=ell=0
    for _,e in factors:
        if e==1: k+=1
        elif e%2==0: j+=1
        else:
            ell+=1
            if e>=5: j+=1
    if not (k or j or ell):return 'PS_UNIT'
    if not j and not ell:return 'PS_PA' if k==1 else 'PS_PB'
    if not k and not ell:return 'PS_SQ'
    if not k and not j:return 'PS_C'
    if not ell:return 'PS_P_SQ'
    if not j:return 'PS_P_C'
    if not k:return 'PS_SQ_C'
    return 'PS_P_SQ_C'


def cat_moment(ns):
    with localcontext() as ctx:
        ctx.prec = 50
        return str(sum((Decimal(chi4(n))/Decimal(n*n) for n in ns),Decimal(0)))


def analyze_gap(p, g, W, shallow_stages, max_owner, ps):
    if p < 7 or p%2 != 1 or g < 4 or g%2 or W not in WHEELS or shallow_stages < 1:
        raise ValueError('p odd >= 7; even gap >= 4; valid primorial W; shallow_stages >= 1')
    q0=WHEELS[W]
    if max_owner < q0:
        raise ValueError('max_owner must be >= the primorial stage prime')
    if W != math.prod(q for q in ps if q<=q0):
        raise ValueError('W does not match prime prefix of native source')
    all_odd=list(range(p+2,p+g,2))
    all_set=set(all_odd)
    by_q={n:None for n in all_odd}
    # Baseline known proper shadows; prime self is protected by q<n.
    for n in all_odd:
        for q in ps:
            if q>q0:break
            if q<n and n%q==0:
                by_q[n]=q
                break
    live={n for n in all_odd if by_q[n] is None}
    baseline=set(live)
    stages=[q for q in ps if q0<q<=max_owner]
    q_next=next(q for q in ps if q>q0)
    N=q_next-1
    grad=W*math.prod(q*q for q in ps if q<=N and q*q<=N)
    full=W*W
    mid=p+g//2
    transitions=[]
    current=[*baseline]
    transitions.append(dict(stage_index=0,q=q0,primorial=W,void_before=len(all_set),
        newly_closed=len(all_set)-len(live),void_after=len(live),
        chi4_void_after=sum(chi4(n) for n in live),
        longest_shadow_run=longest_closed_run(all_odd,live),
        newly_closed_offsets='baseline',
        chi4_newly_closed=sum(chi4(n) for n in all_set-live),
        catalan_void_after=cat_moment(live)))
    closure_order=[]
    for i,q in enumerate(stages,1):
        before=len(live)
        newly=sorted(n for n in live if q<n and n%q==0)
        for n in newly:
            live.remove(n)
            by_q[n]=q
            closure_order.append((i,q,n-p,n))
        assert before == len(live)+len(newly)
        transitions.append(dict(stage_index=i,q=q,primorial=W,void_before=before,
           newly_closed=len(newly),void_after=len(live),
           chi4_void_after=sum(chi4(n) for n in live),
           longest_shadow_run=longest_closed_run(all_odd,live),
           newly_closed_offsets=';'.join(str(n-p) for n in newly),
           chi4_newly_closed=sum(chi4(n) for n in newly),
           catalan_void_after=cat_moment(live)))
    complete=max_owner >= math.isqrt(p+g-2) if all_odd else True
    # Verify unique owner identity against a fully completed factorization, if available.
    if complete:
        for n in all_odd:
            f=complete_factors(n,ps)
            is_prime=len(f)==1 and f[0][0]==n and f[0][1]==1
            assert (n in live)==is_prime, ('false prime-void classification',n)
            if n not in live: assert by_q[n]==f[0][0]
    bounded_offsets=[]
    for n in all_odd:
        q=by_q[n]
        if n not in baseline: status='PRIOR_SHADOW'
        elif q is None: status='TRUE_PRIME_VOID' if complete else 'UNRESOLVED_PERSISTENT_VOID'
        elif stages.index(q)<shallow_stages:status='SHALLOW_VOID'
        else:status='DEEP_COMPOSITE_VOID'
        fullf=complete_factors(n,ps) if complete else None
        bounded_offsets.append(dict(p=str(p),g=g,W=W,offset=n-p,n=str(n),baseline_void=n in baseline,
          closure_prime=q,closure_stage=(stages.index(q)+1 if q in stages else (0 if q else None)),
          depth_from_baseline=(stages.index(q)+1 if q in stages else None),status=status,
          chi4=chi4(n),closure_source_subfamily=rail(q) if q else None,
          square_flag=(math.isqrt(n)**2==n),
          exact_factors=str(fullf) if fullf is not None else '',
          exact_gpf=fullf[-1][0] if fullf else None,
          exact_pseudo9=species9(fullf) if fullf else None))
    categories=Counter(x['status'] for x in bounded_offsets if x['baseline_void'])
    assert len(baseline)==len(closure_order)+len(live)
    assert all(tr['void_after']<=tr['void_before'] for tr in transitions)
    out=dict(p=str(p),g=g,W=W,stage_last_prime=q0,shallow_horizon_stages=shallow_stages,
       stage_last_checked=stages[-1] if stages else q0,full_divisor_horizon=complete,
       initial_void_count=len(baseline),num_initial_odd_interior=len(all_odd),
       shallow_voids=categories['SHALLOW_VOID'],deep_composite_voids=categories['DEEP_COMPOSITE_VOID'],
       residual_persistent_voids=categories['TRUE_PRIME_VOID']+categories['UNRESOLVED_PERSISTENT_VOID'],
       certified_prime_interior=categories['TRUE_PRIME_VOID'] if complete else None,
       final_void_count=len(live),void_extinction_stage=next((tr['q'] for tr in transitions if tr['void_after']==0),None),
       closure_order_offsets=[{'stage':i,'q':q,'offset':d} for i,q,d,_ in closure_order],
       graded_squariorial=str(grad),full_squareorial=str(full),
       midpoint_graded_sq_offset=str(signed_distance(mid,grad)),
       midpoint_full_sq_offset=str(signed_distance(mid,full)),
       initial_void_chi4=sum(chi4(n) for n in baseline),
       final_void_chi4=sum(chi4(n) for n in live))
    return out,transitions,bounded_offsets


def write_csv(path,rows):
    if not rows:return
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)


def run(cases,stages,shallow_stages,owner_cap,out_dir):
    # Avoid impossible sqrt(P) operations for astronomical test cases.
    max_sqrt_small=max((math.isqrt(p+g-2) for p,g in cases if p+g<=10**12),default=2)
    maxprime=max(owner_cap,max_sqrt_small, max(WHEELS.values())+100)
    ps=native_primes(maxprime+100)
    summaries=[]; all_transitions=[];all_offsets=[]
    for p,g in cases:
        for W in stages:
            data,trans,offs=analyze_gap(p,g,W,shallow_stages,owner_cap,ps)
            summaries.append(data)
            for tr in trans:all_transitions.append({'p':str(p),'g':g,'W':W,**tr})
            all_offsets+=offs
    out_dir.mkdir(parents=True,exist_ok=True)
    write_csv(out_dir/'void_stage_transitions.csv',all_transitions)
    write_csv(out_dir/'void_coordinate_histories.csv',all_offsets)
    (out_dir/'void_sequence_summary.json').write_text(json.dumps(summaries,indent=2)+'\n')
    return summaries


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',type=str,nargs='*',help='p:g starting-prime:gap pairs; defaults to four known gaps')
    parser.add_argument('--stages',type=int,nargs='+',default=[30,210,2310,30030])
    parser.add_argument('--shallow-stages',type=int,default=2)
    parser.add_argument('--owner-cap',type=int,default=1000)
    parser.add_argument('--out-dir',type=Path,default=Path('5up_void_sequence_v2_3'))
    a=parser.parse_args()
    try:
        cases=([tuple(int(v) for v in x.split(':')) for x in a.case] if a.case else DEFAULT_CASES)
        if any(len(t)!=2 for t in cases):raise ValueError('Expected p:g')
        summaries=run(cases,a.stages,a.shallow_stages,a.owner_cap,a.out_dir)
    except (ValueError,AssertionError,FileNotFoundError) as e:
        parser.error(str(e))
    for x in summaries:
        print(f"p={x['p']} g={x['g']} W={x['W']}: initial={x['initial_void_count']} shallow={x['shallow_voids']} late={x['deep_composite_voids']} remaining={x['final_void_count']} full={x['full_divisor_horizon']} extinction={x['void_extinction_stage']}")
    print('Outputs:',a.out_dir)

if __name__=='__main__':main()
