#!/usr/bin/env python3
"""5UP Stage 11 v0.3a: full FTDM four-rail source/cofactor capacity.

On a Stage 11 cube-root rough cell J, every surviving composite is q*r
with z < q <= S < r, q and r prime, and a UNIQUE high LPF owner q.
For a fixed wheel W with max prime factor <= S, define
  R_a = #{n in rough(J): n mod 12 = a}
  C_a = #{n in rough(J): n mod 12 = a, n has a higher owner}
  U_a = sum_{z<q<=S prime} #{r>S: q*r in J, gcd(r,W)=1,
                            q*r mod12=a}.
Then 0 <= C_a <= U_a and pi_a(J) = R_a-C_a >= R_a-U_a.

This is source/cofactor congruence accounting, not a primality-label score.
The 4x4 prospective tensor is indexed by q mod12 and r mod12, and its
pushforward along multiplication modulo 12 gives U_a. The completed FTDM
owner channel provides exact pi_a for validation and stagewise convergence.
No claim of all-S positive rail is made. There are NO primality checks for
candidate shell coordinates or cofactors in U_a or in the FTDM mask.
"""
from __future__ import annotations
import argparse, csv, importlib.util, json, math, sys
from collections import Counter, defaultdict
from array import array
from functools import lru_cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
FTDM=HERE/'5UP_Stage11_FullFTDM_VoidCardinality_v0_3.py'
RAILS=(1,5,7,11)


def load_ftdm():
    if not FTDM.is_file():
        raise FileNotFoundError(f'Missing original v0.3 FTDM engine: {FTDM}')
    spec=importlib.util.spec_from_file_location('fiveup_ftdm_v03_rail_parent',FTDM)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=mod
    spec.loader.exec_module(mod)
    return mod


def rail(n:int)->int:
    x=n%12
    if x not in RAILS: raise ValueError(f'Expected source/cofactor mod12 unit, got {x}')
    return x


@lru_cache(maxsize=8)
def period_prefix_by_rail(W:int):
    """Exact CRT-style wheel × Mod12 cofactor phase prefix, no prime labels.

    A wheel with 6|W and W ≡ 6 (mod 12) has joint period lcm(W,12)=2W.
    phi_rail(t) = floor(t/P)*phi_rail(P) + phi_rail(t%P).
    """
    if W%6!=0:raise ValueError('wheel must contain the 2 and 3 phases')
    P=math.lcm(W,12)
    table={a:array('I',[0])*(P+1) for a in RAILS}
    for n in range(1,P+1):
        for a in RAILS:table[a][n]=table[a][n-1]
        if math.gcd(n,W)==1:table[n%12][n]+=1
    return P,table


def rail_coprime_prefix(W:int,ar:int,t:int)->int:
    """# {1<=r<=t : gcd(r,W)=1 and r mod 12 = ar}, exact floors."""
    if ar not in RAILS:raise ValueError('invalid mod12 prime rail')
    if t<=0:return 0
    P,table=period_prefix_by_rail(W)
    full,tail=divmod(t,P)
    return full*table[ar][P]+table[ar][tail]


def rail_cofactor_floor_cap(S:int,L:int,H:int,q:int,W:int,output_rail:int)->int:
    """Exact per-source/cofactor output-rail capacity on inclusive [L,H].

    Every q in Stage11 BP2 is mod12-unit; q^-1 = q in (Z/12Z)^×.
    Therefore the necessary cofactor rail is (output_rail*q)%12.
    """
    if L>H:return 0
    if rail(q)!=q%12:raise AssertionError('nonunit q')
    b=output_rail*rail(q)%12
    upper=H//q
    lower=max(S,(L-1)//q)
    if upper<=lower:return 0
    return rail_coprime_prefix(W,b,upper)-rail_coprime_prefix(W,b,lower)


def partition(L:int,K:int)->list[tuple[str,int,int]]:
    if not (1<=K<=L): raise ValueError('require 1 <= number of cells <= shell length')
    return [('whole',0,L)]+[(f'cell_{i+1}_{K}',i*L//K,(i+1)*L//K) for i in range(K)]


def produce(shells:list[int],wheels:list[int],cells:int,out_dir:Path,audit:bool=False):
    base=load_ftdm().load_base()
    ft=load_ftdm()
    if min(shells)<33: raise ValueError('Stage11 research domain S >= 33')
    if any(W not in base.WHEELS or W%6!=0 for W in wheels):
        raise ValueError('Four-rail source/cofactor tensor requires a project wheel divisible by 6')
    if any(base.WHEELS[W] > min(shells) for W in wheels):
        raise ValueError('Each wheel prime factor must be <= every S')
    ps=base.prime_sources(max(shells)+100)
    if audit and ps != ft.independent_primes_through(max(shells)+100):
        raise AssertionError('Native prime-source list did not match independent sieve')
    rows=[];tensors=[];stages=[];summary=[]
    for S in shells:
        sh=ft.build_ftdm_shell(base,S,ps,wheels[0]);field=sh.field;L=field.size
        intervals=partition(L,cells)
        cellid=[None]*L
        for name,a,b in intervals[1:]:
            for i in range(a,b):cellid[i]=name
        rough=Counter();hits=Counter();hits_by_q=Counter();t_hits=Counter()
        for i in range(L):
            if field.rough[i]:
                a=rail(field.A+i)
                for c in ('whole',cellid[i]):rough[(c,a)]+=1
            q=sh.owner[i]
            if q:
                n=field.A+i;r=n//q
                aa=rail(n);qr=rail(q);rr=rail(r)
                assert qr*rr%12==aa
                for c in ('whole',cellid[i]):
                    hits[(c,aa)]+=1
                    hits_by_q[(c,q,aa)]+=1
                t_hits[(qr,rr)]+=1
        prospective=Counter();stage_cap=Counter();t_capacity=Counter()
        for q in sh.owner_sources:
            qrail=rail(q)
            rlo,rhi=base.q_cofactor_interval(S,field.A,field.B,q)
            for r in range(rlo,rhi+1):
                rrail=rail(r) if math.gcd(r,6)==1 else None
                n=q*r;pos=n-field.A;arail=rail(n) if rrail else None
                c=cellid[pos]
                for W in wheels:
                    if math.gcd(r,W)==1:
                        if rrail is None:raise AssertionError('W must contain factors 2 and 3')
                        assert qrail*rrail%12==arail
                        for cell in ('whole',c):
                            prospective[(W,cell,arail)]+=1
                            stage_cap[(W,cell,q,arail)]+=1
                        t_capacity[(W,qrail,rrail)]+=1
        if audit:
            oracle=ft.independent_shell_prime_mask(field.A,field.B,ps)
            if oracle!=sh.prime_mask:raise AssertionError(f'S={S} independent sieve disagree')
        for name,a,b in intervals:
            for W in wheels:
                for ar in RAILS:
                    r=rough[(name,ar)]; h=hits[(name,ar)]; u=prospective[(W,name,ar)]
                    exact=r-h; margin=r-u
                    if h>u or exact<0 or margin>exact:
                        raise AssertionError(f'capacity containment failed: {S,W,name,ar,r,h,u}')
                    assert exact==sum(sh.prime_mask[i] for i in range(a,b) if (field.A+i)%12==ar)
                    # Independent CRT-prefix capacity, no enumeration of individual r.
                    floor_cap=sum(rail_cofactor_floor_cap(S,field.A+a,field.A+b-1,q,W,ar)
                                  for q in sh.owner_sources)
                    if floor_cap!=u:raise AssertionError(f'periodic floor-cap mismatch {S,W,name,ar}: {floor_cap} != {u}')
                    rows.append({'S':S,'W':W,'cell':name,'rail':f'P_R{ar}',
                                 'rough_voids':r,'exact_ftdm_owner_hits':h,
                                 'prospective_cofactor_capacity':u,
                                 'initial_prime_lower_margin':margin,
                                 'exact_prime_cardinality':exact,
                                 'unused_capacity':u-h,
                                 'is_early_certificate':int(margin>0)})
                    if name=='whole':
                        current=margin;remaining_r=r
                        if current>0:first_positive=(0,field.z)
                        else:first_positive=None
                        for stage,q in enumerate(sh.owner_sources,1):
                            cap=stage_cap[(W,name,q,ar)];closed=hits_by_q[(name,q,ar)]
                            if closed>cap:raise AssertionError('actual hits exceed prospective source-cap')
                            current+=cap-closed;remaining_r-=closed
                            if first_positive is None and current>0:first_positive=(stage,q)
                            if current>exact or remaining_r<exact:raise AssertionError('invalid stage bounds')
                            if cap or closed:
                                stages.append({'S':S,'W':W,'rail':f'P_R{ar}',
                                               'stage':stage,'source_q':q,'cofactor_cap':cap,
                                               'closed_voids':closed,'released_capacity':cap-closed,
                                               'prime_lower_margin':current,
                                               'prime_upper_bound':remaining_r,
                                               'full_FTDM_exact_prime_cardinality':exact})
                        assert current==exact and remaining_r==exact
                        summary.append({'S':S,'W':W,'rail':f'P_R{ar}',
                                        'initial_margin':margin,
                                        'first_positive_stage':first_positive[0] if first_positive else None,
                                        'first_positive_source':first_positive[1] if first_positive else None,
                                        'exact_prime_count':exact})
                for xr in RAILS:
                    for yr in RAILS:
                        h=t_hits[(xr,yr)] if name=='whole' else None
                        # Tensor is whole shell only, not duplicated per physical cell.
                        if name=='whole':
                            tensors.append({'S':S,'W':W,'source_rail':f'P_R{xr}',
                                            'cofactor_rail':f'P_R{yr}',
                                            'output_rail':f'P_R{xr*yr%12}',
                                            'prospective_cofactor_slots':t_capacity[(W,xr,yr)],
                                            'exact_ftdm_owner_hits':h,
                                            'unused_capacity':t_capacity[(W,xr,yr)]-h})
                if name=='whole':
                    rr=[e for e in rows if e['S']==S and e['W']==W and e['cell']=='whole']
                    assert sum(e['exact_prime_cardinality'] for e in rr)==sh.exact_pi
                    assert sum(e['prospective_cofactor_capacity'] for e in rr)==sum(t_capacity[(W,x,y)] for x in RAILS for y in RAILS)
                    print(f'S={S:>7} W={W:<6} full_margin={sum(e["initial_prime_lower_margin"] for e in rr):>7} '
                          f'rail_margins={{{", ".join(e["rail"]+":"+str(e["initial_prime_lower_margin"]) for e in rr)}}} '
                          f'early_positive_rails={sum(e["is_early_certificate"] for e in rr)}')
        # Physical-cell conservation (also for phase-limited capacity)
        for W in wheels:
            for ar in RAILS:
                rr=next(x for x in rows if x['S']==S and x['W']==W and x['cell']=='whole' and x['rail']==f'P_R{ar}')
                part=[x for x in rows if x['S']==S and x['W']==W and x['cell']!='whole' and x['rail']==f'P_R{ar}']
                for fld in ['rough_voids','exact_ftdm_owner_hits','prospective_cofactor_capacity','initial_prime_lower_margin','exact_prime_cardinality']:
                    if rr[fld]!=sum(x[fld] for x in part):raise AssertionError(f'cell additivity failed {S,W,ar,fld}')
    out_dir.mkdir(parents=True,exist_ok=True)
    def save_csv(name,content):
        with (out_dir/name).open('w',newline='') as f:
            wr=csv.DictWriter(f,fieldnames=list(content[0]));wr.writeheader();wr.writerows(content)
    save_csv('ftdm_rail_cell_capacity.csv',rows)
    save_csv('ftdm_rail_source_cofactor_tensor.csv',tensors)
    save_csv('ftdm_rail_owner_release.csv',stages)
    save_csv('ftdm_rail_first_positive.csv',summary)
    result={'version':'0.3a','source':'ExactFlickerTheorem Stage11 #125/#128 and FTDM v0.3',
            'shells':shells,'wheels':wheels,'cells':cells,'checks':{'mod12_source_cofactor_tensor':True,
            'per_rail_cofactor_cap_upper_bound':True,'exact_periodic_floor_cap':True,'cell_additivity':True,
            'stagewise_monotone_margins':True,'complete_ftdm_agreement':True},
            'early_certified_rail_case_count':sum(x['initial_margin']>0 for x in summary),
            'total_rail_cases':len(summary),
            'research_note':'Sufficient per-rail lower bound; no universal Legendre positivity claim.'}
    (out_dir/'ftdm_rail_summary.json').write_text(json.dumps(result,indent=2)+'\n')
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--shells',type=int,nargs='+',default=[36,177,316,6715,9489,10000,50000])
    p.add_argument('--wheels',type=int,nargs='+',default=[210,30030,510510])
    p.add_argument('--cells',type=int,default=8)
    p.add_argument('--out-dir',type=Path,default=Path('ftdm_rail_tensor_v0_3a_results'))
    p.add_argument('--audit',action='store_true',help='Independently check source list and final prime classification')
    a=p.parse_args()
    result=produce(a.shells,a.wheels,a.cells,a.out_dir,a.audit)
    print(f'FTDM rail v0.3a: {len(result["shells"])} shells x {len(result["wheels"])} wheels x 4 rails = '
          f'{result["total_rail_cases"]} cases, early-positive={result["early_certified_rail_case_count"]}')
    print('Outputs:',a.out_dir)

if __name__=='__main__':main()
