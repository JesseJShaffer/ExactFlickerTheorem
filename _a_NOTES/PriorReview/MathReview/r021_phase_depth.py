#!/usr/bin/env python3
"""R021: exact prime/rough-semiprime common screen, finite odd/even Bonferroni
bounds, product multiplicity depth, multi-conductor phase projection and spectral
energy diagnostic. No claimed all-even Goldbach closure.
"""
from __future__ import annotations
import sys,json,csv,math,hashlib,argparse
from pathlib import Path
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
sys.path.insert(0,'/mnt/data/r020_work')
from r020_exact_ap_exchange import spf_table, cube_root, screen_data

W=Path('/mnt/data/r021_work');W.mkdir(exist_ok=True,parents=True)

def pools(E, spf,bits,primes):
    M=E//2;z=cube_root(E)
    aa=[x for x in primes if z<x<=M]
    bb=[]
    for u in range(M,E-2):
        if not (u&1):continue
        p=spf[u]
        if p<=z or p==u:continue
        q=u//p
        if q>=p and bits[q]:bb.append(u)
    return z,aa,bb

def product_cap(bound, active):
    prod=1;ct=0
    for r in active:
        if prod*r>bound:break
        prod*=r;ct+=1
    return ct

def bonf(m,k):
    # S_0 - S_1 + ... S_k, the sitewise truncated inclusion-exclusion
    return sum((-1)**j*math.comb(m,j) for j in range(min(k,m)+1))

def screen_counts(E,z,aa,bb,primes):
    active=[r for r in primes if 3<=r<=z and E%r]
    asites=[];bsites=[]
    for a in aa:asites.append(sum((E-a)%r==0 for r in active))
    for b in bb:bsites.append(sum((E-b)%r==0 for r in active))
    Sa=sum(not m for m in asites);Ub=sum(not m for m in bsites)
    s_edge=sum(3<=p<=z and math.gcd(E-p,math.prod(active))==1 for p in primes)
    # R020 source self correction screens with entire W. Prime p<=z and p|E
    # can only cause gcd(E-p,W)>1; use full W for consistency.
    Wfull=math.prod(r for r in primes if 3<=r<=z)
    s_edge=sum(3<=p<=z and math.gcd(E-p,Wfull)==1 for p in primes)
    u_edge=sum(3<=E-b<=z and bool(bits_global[E-b]) for b in bb)
    return active,asites,bsites,Sa,Ub,s_edge,u_edge

bits_global=[]

def target(E,spf,bits,primes):
    global bits_global
    bits_global=bits
    z,aa,bb=pools(E,spf,bits,primes)
    Wfull,Wstar,alpha,_=screen_data(z,E,primes)
    active,am,bm,S0,U0,s,u=screen_counts(E,z,aa,bb,primes)
    P,T=len(aa),len(bb)
    gap=P-T
    eps=Fraction(S0-U0)-alpha*gap
    main=alpha*gap
    signed_gap=S0-U0+s-u
    assert main+eps+s-u==signed_gap
    capA=product_cap(E-z-1,active)
    capB=product_cap(E//2,active)
    assert max(am,default=0)<=capA and max(bm,default=0)<=capB
    # Valid signed sitewise lower/upper certificate for each odd/even order.
    bounds=[]
    for k in range(0,11,2):
        ka=k+1 # odd source lower
        kb=k # even cofactor upper
        Slo=sum(bonf(m,ka) for m in am)
        Uhi=sum(bonf(m,kb) for m in bm)
        assert Slo<=S0 and Uhi>=U0, (E,ka,kb,Slo,S0,Uhi,U0)
        low=Slo-Uhi-(bisect_right(primes,z)-1)
        assert low<=signed_gap
        full_exact_self_floor=Slo-Uhi+s-u
        assert full_exact_self_floor<=signed_gap
        bounds.append({'source_odd_order':ka,'upper_even_order':kb,'floor':low,'exact_self_floor':full_exact_self_floor,'gap':signed_gap,'positive':low>0,'exact_self_positive':full_exact_self_floor>0,'exact_core':Slo==S0 and Uhi==U0})
    # Certified exact depth from two resource ceilings, choosing minimal odd/even.
    ka_exact=capA if capA%2 else capA+1
    kb_exact=capB if capB%2==0 else capB+1
    assert sum(bonf(m,ka_exact) for m in am)==S0
    assert sum(bonf(m,kb_exact) for m in bm)==U0
    # Explicit projection onto primes <=R. Conditional expectation of f on
    # unit low-wheel classes equals alpha_big*f_low.
    projections=[]
    for k in (0,1,2,3,4,6,8,12,len(active)):
        if k>len(active):continue
        subset=active[:k]
        alpha_lo=math.prod((r-2)/(r-1) for r in subset)
        # avoid floating arithmetic in proof identities; projection audit tests within tolerance
        alpha_hi=float(alpha)/alpha_lo
        alow=sum(all((E-a)%r for r in subset) for a in aa)
        blow=sum(all((E-b)%r for r in subset) for b in bb)
        eps_low=alpha_hi*((alow-blow)-alpha_lo*gap)
        projections.append(dict(local_prime_count=k,local_largest_prime=subset[-1] if subset else 1,
                                low_count_A=alow,low_count_B=blow,expected_high_local=alpha_hi,
                                phase_projection=eps_low,high_component=float(eps)-eps_low))
    # Prime and semiprime values lie in disjoint intervals; W>E =>
    # signed unit-residue occupancy lies in {-1,0,1} and character energy exact.
    phi=1
    for r in primes:
        if r>z:break
        if r>2:phi*=r-1
    large=Wfull>E
    nonprincipal_energy=phi*(P+T)-gap*gap if large else None
    cs=math.sqrt(float(alpha*(1-alpha))*nonprincipal_energy) if large and nonprincipal_energy is not None else None
    result=dict(E=E,z=z,P=P,T=T,alpha=float(alpha),S_core=S0,U_core=U0,s=s,u=u,
      main=float(main),epsilon=float(eps),margin=signed_gap,nonresonant_prime_count=len(active),
      max_source_multiplicity=max(am,default=0),max_cofactor_multiplicity=max(bm,default=0),
      source_product_cap=capA,cofactor_product_cap=capB,exact_source_odd_order=ka_exact,
      exact_cofactor_even_order=kb_exact,W_gt_E=large,phi_W_digits=len(str(phi)),
      nonprincipal_energy_digits=len(str(nonprincipal_energy)) if large else None,
      spectral_cauchy_bound=cs,cauchy_to_main=cs/float(main) if cs is not None and main else None,
      order_bounds=bounds,projections=projections)
    return result

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--max-e',type=int,default=1200000);parser.add_argument('--output-dir',default=str(W));args=parser.parse_args()
    limit=args.max_e
    spf,bits,primes=spf_table(limit)
    target_list=list(range(6,min(limit,1200)+1,2))
    sample=[1400,2000,3000,5000,10000,30000,50000,100000,250000,500000,1000000,1200000]
    target_list.extend(x for x in sample if x<=limit and x not in target_list)
    records=[]
    for e in target_list:records.append(target(e,spf,bits,primes))
    rows=[]
    for x in records:
        row={k:v for k,v in x.items() if k not in ('order_bounds','projections')}
        for y in x['order_bounds']:
            suffix=str(y['source_odd_order'])+'_'+str(y['upper_even_order'])
            row['floor_k'+suffix]=y['floor']
            row['exact_self_floor_k'+suffix]=y['exact_self_floor']
        rows.append(row)
    out=Path(args.output_dir);out.mkdir(exist_ok=True,parents=True)
    with (out/'R021_Phase_Depth_Certificate_Grid.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    # Diagnose optimistic spectral CS and low-order provider success rates.
    keys=['1_0','3_2','5_4','7_6','9_8','11_10']
    count={k:sum(int(v['floor_k'+k]>0) for v in rows) for k in keys}
    exact_self_count={k:sum(int(v['exact_self_floor_k'+k]>0) for v in rows) for k in keys}
    negatives={k:[v['E'] for v in rows if v['floor_k'+k]<=0][:15] for k in keys}
    summary={'status':'PASS','targets':len(records),'max_E':max(target_list),'positive_margin':sum(x['margin']>0 for x in records),
      'uniform_odd_even_order_positive':count,'exact_self_edge_order_positive':exact_self_count,'failed_sample_targets':negatives,
      'large_modulus_W_gt_E_count':sum(x['W_gt_E'] for x in records),
      'spectral_cauchy_exceeds_positive_main_count':sum(x['W_gt_E'] and x['cauchy_to_main']>1 for x in records),
      'source_product_cap_max':max(x['source_product_cap'] for x in records),
      'cofactor_product_cap_max':max(x['cofactor_product_cap'] for x in records),
      'selected':[x for x in records if x['E'] in (28,58,500,2000,10000,100000,1000000,1200000)]}
    (out/'R021_Primary_Audit.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps({k:v for k,v in summary.items() if k not in ('selected','failed_sample_targets')},indent=2))
if __name__=='__main__':main()
