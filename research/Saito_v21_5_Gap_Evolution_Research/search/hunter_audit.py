"""Reprice primorial/shear phases, exact merit feasibility and the g=1586 witness."""
import argparse
import csv
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import count, product
import json
from math import gcd, isqrt, prod
from pathlib import Path
from zipfile import ZipFile


def primes_to(n):
    return [a for a in range(2,n+1) if all(a%d for d in range(2,isqrt(a)+1))]


def first_endpoint_shift(g, W):
    # Break equal-distance ties toward the smaller left radius.
    return min((l for l in range(1,g,2) if gcd(l,W)==gcd(g-l,W)==1),
               key=lambda l:(abs(2*l-g),l))


def price_plan(W, phases, lo, hi):
    """Return unstruck physical odd offsets, with no primality queries."""
    live=[u for u in range(lo,hi+1) if gcd(u,W)==1 and
          all((u-t)%q for q,t in phases)]
    return live


def best_local_floor(W, qs, L, R, anywhere=False):
    """Exhaustively maximize central free span within target with both target walls safe."""
    offsets=[u for u in range(-L,R+1) if gcd(u,W)==1]
    assert offsets[0]==-L and offsets[-1]==R
    neg=sorted((u for u in offsets if u<0),reverse=True)
    pos=[u for u in offsets if u>0]
    phases={q:{(u%q) for u in offsets} - {(-L)%q,R%q} for q in qs}
    def cover(interior):
        if not interior:return []
        if not qs:return None
        bits=(1<<len(interior))-1
        all_hits={}
        for q in qs:
            hits={}
            for i,u in enumerate(interior):
                t=u%q
                if t in phases[q]:hits[t]=hits.get(t,0)|(1<<i)
            all_hits[q]=hits
        @lru_cache(None)
        def rec(qmask,remaining):
            if not remaining:return ()
            available=[q for k,q in enumerate(qs) if qmask>>k&1]
            if sum(max(((h&remaining).bit_count() for h in all_hits[q].values()),default=0)
                   for q in available)<remaining.bit_count():return None
            best=None
            for i,u in enumerate(interior):
                if not (remaining>>i)&1:continue
                choices=tuple((k,q,u%q) for k,q in enumerate(qs) if qmask>>k&1 and u%q in all_hits[q])
                if best is None or len(choices)<len(best):best=choices
            for k,q,t in sorted(best,key=lambda a:-(all_hits[a[1]][a[2]]&remaining).bit_count()):
                res=rec(qmask^(1<<k),remaining&~all_hits[q][t])
                if res is not None:return ((q,t),)+res
            return None
        return rec((1<<len(qs))-1,bits)
    largest=0
    opt=None
    checked=0
    # For any-position mode walk both endpoints monotonically: any subset of
    # a coverable interior is coverable with the same phases.
    if anywhere:
        j=0
        for i,a in enumerate(offsets[:-1]):
            j=max(j,i+1)
            while j<len(offsets):
                cs=cover(offsets[i+1:j])
                checked+=1
                if cs is None:break
                b=offsets[j]
                if b-a>largest:
                    largest=b-a;opt=(a,b,cs)
                j+=1
            # Retry the last successful right boundary at the next left.
            # It cannot beat the old maximum but avoids an empty initial witness.
            j=max(i+2,j-1)
    for i,a in enumerate(neg if not anywhere else []):
        for j,b in enumerate(pos):
            required=neg[:i]+pos[:j]
            cs=cover(required);checked+=1
            if cs is None:break
            if b-a>largest:
                largest=b-a;opt=(a,b,cs)
        if j==0 and cs is None:break
    if opt is None:raise ValueError('No feasible pair')
    a,b,cs=opt
    selected=dict(cs)
    for q in qs:
        if q not in selected:selected[q]=min(phases[q])
    live=price_plan(W,selected.items(),-L,R)
    if anywhere:
        assert max(y-x for x,y in zip(live,live[1:]))==largest
        x,y=a,b
        assert a in live and b in live and not any(a<t<b for t in live)
    else:
        x=max(u for u in live if u<0)
        y=min(u for u in live if u>0)
    assert (x,y)==(a,b) and (live[0],live[-1])==(-L,R)
    # Physical phase convention: X is zero modulo W and X = -t modulo each lock q.
    residue=0
    stride=W
    for q,t in sorted(selected.items()):
        residue+=stride*((-t-residue)*pow(stride,-1,q)%q)
        stride*=q
    assert 0<=residue<stride and residue%W==0 and all((residue+t)%q==0 for q,t in selected.items())
    return dict(target_endpoint_offsets=[-L,R],maximum_free_span=largest,nearest_unstruck_offsets=[x,y],
                center_residue=residue,center_stride=stride,
                offset_residues_killed_mod_q=sorted([q,t] for q,t in selected.items()),
                evaluated_window_probes=checked,unstruck_odd_interior_count=len(live)-2)


def log_bounds(n):
    def series(y):
        t=Fraction(y-1,y+1); power=t; low=Fraction()
        for i in range(26):
            low+=2*power/(2*i+1);power*=t*t
        return low,low+2*power/(53*(1-t*t))
    k=n.bit_length()-1
    l1,u1=series(2);l2,u2=series(Fraction(n,1<<k))
    return k*l1+l2,k*u1+u2


def exp_floor(x):
    """Positive rational x. Monotone Taylor prefix with a geometric tail."""
    term=Fraction(1); lower=term
    for k in count(1):
        term*=x/k
        lower+=term
        if k+2<=x:continue
        rem=term*x/(k+1)/(1-x/(k+2))
        if lower//1==(lower+rem)//1:return int(lower)


def exhaustive_small_checks():
    rows=[]
    for W,qs,L,R in [(6,(5,7),13,17),(30,(7,11),17,19),(30,(7,11,13),37,41)]:
        allowed=[[t for t in range(q) if t not in {(-L)%q,R%q}] for q in qs]
        best_center=best_desert=states=0
        for tt in product(*allowed):
            live=price_plan(W,list(zip(qs,tt)),-L,R)
            centered=min(v for v in live if v>0)-max(v for v in live if v<0)
            best_center=max(best_center,centered)
            best_desert=max(best_desert,max(y-x for x,y in zip(live,live[1:])))
            states+=1
        assert best_center==best_local_floor(W,qs,L,R)['maximum_free_span']
        assert best_desert==best_local_floor(W,qs,L,R,True)['maximum_free_span']
        rows.append(dict(W=W,qs=qs,L=L,R=R,legal_phase_vectors=states,central=best_center,anywhere=best_desert))
    return rows


def read_csv(z,n):
    return list(csv.DictReader(z.read(n).decode().splitlines()))


def phase_and_ray_audit(z):
    b=json.loads(z.read('first_incidence_norm_lab/burau_first_incidence_wiring_report.json'))
    c=json.loads(z.read('rsc_two_pattern_lab/rsc_two_pattern_summary.json'))
    cases=[]

    targets=[
        ('10',v['horizon']['target_g'],v['recommended_burau_configs'])
        for v in b['bridge_B_burau_target_plans']
    ]+[('11',v['target_g'],v['top_5_lowest_rho_shield']) for v in c['pattern1_burau_shield_plans']]
    for who,g,configs in targets:
        for ix,config in enumerate(configs):
            if g!=1586:continue
            p,D=config['primorial_p'],config['odd_divisor']
            active=[q for q in primes_to(p) if D%q]
            W=prod(active);qs=config['lock_primes'];ph=config['phase_pairing']
            assert W%2==0 and g%2==0
            l=first_endpoint_shift(g,W)
            m=(g//2)+120
            archived=[u for u in range(-m+1,m,2) if all(u%q for q in active if q!=2)]
            source_live=[u for u in archived if all((u-t)%q for q,t in ph)]
            floor_source=min(t for t in source_live if t>0)-max(t for t in source_live if t<0)
            assert floor_source==config['guaranteed_floor_gap']
            source_slots=len([t for t in archived if -g//2<=t<=g//2 and any((t-t0)%q==0 for q,t0 in ph)])
            assert source_slots==config['bipartite_union_hits']
            physical=price_plan(W,ph,-m,m)
            aa=max(u for u in physical if u<0);bb=min(u for u in physical if u>0)
            cert=best_local_floor(W,tuple(qs),l,g-l)
            anycert=best_local_floor(W,tuple(qs),l,g-l,anywhere=True)
            cases.append(dict(source=who,g=g,rank=ix+1,primorial_p=p,odd_divisor=D,anchor_W=W,
                              retained_primes=active,published_floor=floor_source,published_union_hits=source_slots,
                              physical_floor_with_published_phases=bb-aa,
                              physical_nearest_unstruck_offsets=[aa,bb],
                              physical_interior_union_hits=sum(1 for u in range(-g//2+1,g//2)
                                 if gcd(u,W)==1 and any((u-t)%q==0 for q,t in ph)),
                              symmetric_endpoint_anchor_gcd=gcd(g//2,W),corrected=cert,corrected_anywhere=anycert))
    rays=[]
    for path in sorted(n for n in z.namelist() if '/logs/phase_plan_' in n):
        tag=Path(path).stem.removeprefix('phase_plan_')
        plan=json.loads(z.read(path)); meta=json.loads(z.read('prime_gaps_merit20/precompute/carrier_'+tag+'.json'))
        csvrows=read_csv(z,'prime_gaps_merit20/logs/certified_gaps_'+tag+'.csv')
        checkpoints=[json.loads(r) for r in z.read('prime_gaps_merit20/checkpoints/ray_ckpt_'+tag+'.jsonl').decode().splitlines()]
        r0,M=int(plan['r0_str']),int(plan['M_crt_str']); L,R=meta['L'],meta['R'];g=L+R
        locks=dict.fromkeys(meta['locked_zero_primes'],0)
        locks.update({l['prime']:l['residue_x_mod_p'] for l in plan['lock_records']})
        assert prod(locks)==M and 0<=r0<M and all(r0%q==a for q,a in locks.items())
        assert price_plan(prod(meta['locked_zero_primes']),[(q,-a) for q,a in locks.items()],-L+1,R-1)==plan['unsealed_interior_offsets']
        assert gcd(r0-L,M)==gcd(r0+R,M)==1
        for row in csvrows:
            x=r0+int(row['k'])*M;start=int(row['p_start_str']); gap=int(row['realized_delta'])
            assert x-L<=start<start+gap<=x+R
        assert all(c1['k_end']==c2['k_start'] for c1,c2 in zip(sorted(checkpoints,key=lambda a:a['k_start']),sorted(checkpoints,key=lambda a:a['k_start'])[1:]))
        lower,upper=log_bounds(r0-L);ma=Fraction(g)/upper;mb=Fraction(g)/lower
        cutoff=exp_floor(Fraction(g,20))
        rays.append(dict(tag=tag,delta=g,guaranteed_crt_resolved_odd_interior=(g//2-1)-plan['unsealed_count'],
                         total_odd_interior=g//2-1,remaining=plan['unsealed_count'],k0_smallest_left_as_decimal=str(r0-L),
                         stride_digits=len(str(M)),max_merit_any_k_ge0_outward_1e4=[int(ma*10000),int(-(-mb*10000//1))],
                         merit20_maximum_left_start=str(cutoff),maximum_admissible_k_for_merit20=str((cutoff+L-r0)//M),
                         checkpoint_k_halfopen=[min(a['k_start'] for a in checkpoints),max(a['k_end'] for a in checkpoints)],
                         logged_candidate_count=len(csvrows),logged_full_corridor_hits=sum(a['clean_full_corridor']=='True' for a in csvrows),
                         source_endpoint_test='strong probable prime; these logs carry no endpoint primality proof'))
    return dict(target_1586_phase_audit=cases,four_archived_plans=rays,independent_bruteforce_tests=exhaustive_small_checks())


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    with ZipFile(args.archive) as z:result=phase_and_ray_audit(z)
    args.output.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
