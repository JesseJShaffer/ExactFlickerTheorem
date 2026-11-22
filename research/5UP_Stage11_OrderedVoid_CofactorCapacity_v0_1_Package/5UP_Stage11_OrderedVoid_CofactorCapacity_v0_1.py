#!/usr/bin/env python3
"""Stage 11 Legendre G6 research: noncircular cofactor-wheel caps and ordered Void release.

Actual source: LegendreClosure/LegendreSingleSquareShellCapstone.lean (#128).
Theorem used: cube-root BP1 rough survivors in a single square shell partition
into primes and DISTINCT q*r semiprimes, z<q<=S<r (q,r both prime).

For each owner q, overcount possible prime cofactors r by ALL r>S, qr in
(S²,(S+1)²), gcd(r,Wc)=1. Wc uses only primes <= z, hence genuine prime
cofactors necessarily pass this filter. This gives a genuine upper bound Uq,
without asking whether r is prime. The subsequent release is monotone:
   L_next-L_now = Uq - newly_closed_by_q >= 0.

No claim of an all-S result. No fitting, floating-point, black-box primality, or
extra axioms. The native P(n+1) prime generator supplies only owner sources.
"""
from __future__ import annotations
import argparse
import csv
import importlib.util
import json
from functools import lru_cache
from pathlib import Path
from math import gcd

ROOT = Path(__file__).resolve().parent
NATIVE = ROOT / '5UP_FirstIncidence_ExactOwner_Research_v1.py'
WHEELS = {2:2, 6:3, 30:5, 210:7, 2310:11, 30030:13}
STAGE10_ANCHORS = {'primorial':210, 'graded_squariorial':7560,
                   'full_squareorial':44100, 'graded_cubeorial':60480}


def wave_primes_through(n:int)->list[int]:
    if not NATIVE.exists():
        raise FileNotFoundError(f'Required original 5UP P(n+1) generator: {NATIVE}')
    spec=importlib.util.spec_from_file_location('fiveup_stage11_native',NATIVE)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.wave_primes_through(n)


def icbrt(n:int)->int:
    if n<0: raise ValueError('n must be nonnegative')
    lo,hi=0,1
    while hi**3<=n:hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<=n:lo=mid
        else:hi=mid
    return lo


def chi4(n:int)->int:
    return 0 if n%2==0 else (1 if n%4==1 else -1)


def rail(q:int)->str:
    if q in (2,3,5):return 'P_Lower'
    return {1:'P_R1',5:'P_R5',7:'P_R7',11:'P_R11'}.get(q%12,'INVALID_PRIME_RAIL')


class WheelPrefix:
    def __init__(self,W:int):
        if W not in WHEELS: raise ValueError(f'unsupported cofactor wheel {W}')
        self.W=W
        self.prefix=[0]*(W+1)
        for i in range(W):
            self.prefix[i+1]=self.prefix[i]+int(gcd(i,W)==1)
        self.phi=self.prefix[W]

    def through(self,n:int)->int:
        if n<0:return 0
        blocks,tail=divmod(n+1,self.W)
        return blocks*self.phi+self.prefix[tail]

    def count(self,lo:int,hi:int)->int:
        return max(0,self.through(hi)-self.through(lo-1)) if lo<=hi else 0


@lru_cache(maxsize=8)
def wheel_prefix(W:int)->WheelPrefix:
    return WheelPrefix(W)

def cofactor_interval(S:int,q:int)->tuple[int,int]:
    A=S*S+1;B=(S+1)*(S+1)-1
    return max(S+1,(A+q-1)//q),B//q


def cofactor_cap(S:int,q:int,wheel:WheelPrefix)->int:
    lo,hi=cofactor_interval(S,q)
    return wheel.count(lo,hi)


def proper_ray_kill(mask:bytearray,A:int,B:int,q:int)->tuple[int,int,list[int]]:
    """Remove q's still-open multiples; returns #closed, chi4 sum, physical positions."""
    closed=[]
    first=max(q*q,((A+q-1)//q)*q)
    for n in range(first,B+1,q):
        idx=n-A
        if mask[idx]:
            mask[idx]=0
            closed.append(n)
    return len(closed),sum(chi4(n) for n in closed),closed


def square_shell(S:int)->tuple[int,int]:
    if S<2:raise ValueError('S >= 2 required; current research starts at 33')
    return S*S+1,(S+1)*(S+1)-1


def _validate_wheels(z:int,wheels:tuple[int,...])->tuple[int,...]:
    return tuple(W for W in wheels if WHEELS[W]<=z)


def analyze_shell(S:int,ps:list[int],wheels:tuple[int,...]=(2,6,30,210,2310,30030),
                  ledger:bool=False,audit:bool=False)->tuple[dict,list[dict]]:
    if S<33:raise ValueError('Use kernel finite prefix for S<=32; this tool requires S>=33')
    A,B=square_shell(S)
    z=icbrt(B)
    if not (S*S<A<=B<(S+1)*(S+1) and B<(z+1)**3 and z<S):
        raise AssertionError('bad exact shell/cuberoot setting')
    if not ps or ps[-1]<S or ps[0]!=2:raise ValueError('prime-owner list must include all primes <= S')
    wheels=_validate_wheels(z,tuple(wheels))
    prefix={W:wheel_prefix(W) for W in wheels}
    owners=[q for q in ps if z<q<=S]
    cap={q:{W:cofactor_cap(S,q,prefix[W]) for W in wheels} for q in owners}
    U={W:sum(cap[q][W] for q in owners) for W in wheels}
    masks=bytearray(b'\x01')*(B-A+1)
    for q in ps:
        if q>z:break
        proper_ray_kill(masks,A,B,q)
    initial=sum(masks)
    initial_margins={W:initial-U[W] for W in wheels}
    margins=initial_margins.copy()
    first_positive={W:(z if margins[W]>0 else None) for W in wheels}
    first_positive_owner_steps={W:(0 if margins[W]>0 else None) for W in wheels}
    remaining=initial
    total_closed=0
    release={W:0 for W in wheels}
    staged=[]
    for j,q in enumerate(owners,1):
        newly,signed,physical=proper_ray_kill(masks,A,B,q)
        remaining-=newly
        total_closed+=newly
        # Distinct q*r in this shell; r > S and q<r, no squares or P-3.
        if any(not (q<n and n%q==0 and n//q>S) for n in physical):
            raise AssertionError('post-cube-root LPF/cofactor placement violated')
        for W in wheels:
            diff=cap[q][W]-newly
            if diff<0:raise AssertionError(f'noncircular wheel bound failure S={S},q={q},W={W}')
            prev=margins[W]
            margins[W]+=diff
            release[W]+=diff
            if margins[W]<prev:raise AssertionError('margin must be monotone')
            if first_positive[W] is None and margins[W]>0:
                first_positive[W]=q
                first_positive_owner_steps[W]=j
        if ledger:
            staged.append({
                'S':S,'A':A,'B':B,'z':z,'q':q,'stage':j,
                'prime_rail':rail(q),'chi4_q':chi4(q),
                'new_closures':newly,'signed_chi4_closures':signed,
                'remaining_voids':remaining,
                'cofactor_candidates_30':cap[q].get(30),
                'cap_slack_30':(cap[q][30]-newly) if 30 in cap[q] else None,
                **{f'margin_{W}':margins[W] for W in wheels},
                **{f'capacity_released_{W}':release[W] for W in wheels}
            })
    certified_count=sum(masks)
    assert initial==total_closed+certified_count
    for W in wheels:
        assert margins[W]==certified_count  # no future BP2 owners, U_future = 0
    if certified_count<1:
        raise AssertionError(f'Legendre shell S={S} has no surviving primes (test oracle)')
    if audit:
        # Independent bounded prime oracle, kept out of the prospective certificate.
        def oracle_prime(n):
            if n<2:return False
            for p in ps:
                if p*p>n:break
                if n%p==0:return n==p
            return True
        expected=sum(oracle_prime(n) for n in range(A,B+1))
        assert certified_count==expected, (S,certified_count,expected)
    summary={
        'S':S,'square_shell_A':A,'square_shell_B':B,
        'cube_root_z':z,'source_count':len(owners),
        'initial_rough_voids':initial,
        'actual_higher_owner_composites':total_closed,
        'certified_prime_survivors':certified_count,
        'all_remaining_composite_species':'P-B (distinct-prime semiprimes)',
        'anchors_stage10':{a:(A%v) for a,v in STAGE10_ANCHORS.items()},
        'wheels':{
            str(W):{
                'cofactor_wheel':W,
                'initial_nonprime_capacity_bound':U[W],
                'initial_prime_lower_margin':initial_margins[W],
                'released_overcount_by_full_horizon':release[W],
                'first_positive_at_owner_cutoff':first_positive[W],
                'owners_needed_to_positive':first_positive_owner_steps[W],
                'is_initially_certified':initial_margins[W]>0,
            } for W in wheels
        },
    }
    return summary,staged


def rows_to_csv(path:Path,rows:list[dict]):
    if not rows:return
    path.parent.mkdir(parents=True,exist_ok=True)
    keys=list(dict.fromkeys(k for row in rows for k in row))
    with path.open('w',newline='',encoding='utf-8') as out:
        w=csv.DictWriter(out,fieldnames=keys)
        w.writeheader();w.writerows(rows)


def main():
    ap=argparse.ArgumentParser(description='5UP Stage 11: ordered Void cofactor-wheel sufficient margin')
    ap.add_argument('--range-start',type=int,default=33)
    ap.add_argument('--range-end',type=int,default=1000)
    ap.add_argument('--focus-shells',nargs='*',type=int,default=[33,36,177,316,608,1000,2000,3000,5000,10000])
    ap.add_argument('--wheels',nargs='*',type=int,default=[2,6,30,210,2310,30030])
    ap.add_argument('--audit-oracle',action='store_true',help='Independently check all actual shell prime counts')
    ap.add_argument('--output-dir',type=Path,default=Path('5up_stage11_cofactor_capacity_v0_1'))
    args=ap.parse_args()
    if args.range_start<33 or args.range_end<args.range_start:ap.error('Need 33 <= range-start <= range-end')
    if any(W not in WHEELS for W in args.wheels):ap.error('unsupported wheel')
    end=max([args.range_end]+args.focus_shells)
    ps=wave_primes_through(end+40)
    results=[];stage_rows=[]
    sample_set=set(args.focus_shells)
    for S in sorted(set(range(args.range_start,args.range_end+1))|sample_set):
        one,stages=analyze_shell(S,ps,tuple(args.wheels),ledger=S in sample_set,audit=args.audit_oracle)
        results.append(one)
        stage_rows.extend(stages)
    range_rows=[r for r in results if args.range_start<=r['S']<=args.range_end]
    diagnostic=[]
    for W in args.wheels:
        eligible=[r for r in range_rows if str(W) in r['wheels']]
        if not eligible:continue
        margins=[r['wheels'][str(W)]['initial_prime_lower_margin'] for r in eligible]
        diagnostic.append({
            'wheel':W,'shells':len(eligible),'initially_certified':sum(m>0 for m in margins),
            'initially_inconclusive':sum(m<=0 for m in margins),
            'mean_initial_margin':round(sum(margins)/len(margins),3),
            'minimum_initial_margin':min(margins),
            'first_positive_later':sum(m<=0 and r['wheels'][str(W)]['first_positive_at_owner_cutoff'] is not None
                for m,r in zip(margins,eligible))
        })
    args.output_dir.mkdir(parents=True,exist_ok=True)
    (args.output_dir/'shell_results.json').write_text(json.dumps(results,indent=2),encoding='utf-8')
    (args.output_dir/'experiment_summary.json').write_text(json.dumps({
        'version':'0.1','source':'ExactFlickerTheorem Stage11 #128 + original P(n+1) generator',
        'range':[args.range_start,args.range_end],
        'shells_tested':len(results),'stage_rows':len(stage_rows),
        'wheels':diagnostic,
        'mathematical_status':'finite sufficient cofactor-wheel upper bound; no universal G6 proof',
        'no_candidate_r_primality_test_in_upper_bound':True
    },indent=2),encoding='utf-8')
    csv_rows=[]
    for r in results:
        for w,obj in r['wheels'].items():
            csv_rows.append({k:r[k] for k in ('S','cube_root_z','initial_rough_voids','certified_prime_survivors')}
              |{'W':w}|obj)
    rows_to_csv(args.output_dir/'shell_capacity_by_wheel.csv',csv_rows)
    rows_to_csv(args.output_dir/'ordered_void_capacity_release.csv',stage_rows)
    print(f'5UP Stage 11 cofactor-wheel research: shells={len(results)}, range=[{args.range_start},{args.range_end}], records={len(stage_rows)}')
    for x in diagnostic:
        print(f" W={x['wheel']:>5}: initial strict margin on {x['initially_certified']}/{x['shells']} shells; "
              f"min margin={x['minimum_initial_margin']}; later positives={x['first_positive_later']}")
    for S in args.focus_shells:
        r=next(x for x in results if x['S']==S)
        print(f" S={S} z={r['cube_root_z']} Rz={r['initial_rough_voids']} primes={r['certified_prime_survivors']} ",
              ' '.join(f"W{W}:{r['wheels'][str(W)]['initial_prime_lower_margin']}"
                for W in args.wheels if str(W) in r['wheels']))
    print('Results:',args.output_dir)

if __name__=='__main__':main()
