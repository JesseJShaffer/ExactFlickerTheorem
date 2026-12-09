#!/usr/bin/env python3
"""Matched row comparison, residue-product cache, and source-ray transfer.
No per-destination frame enumeration in producer. Raw birth-only transfer
is separately tagged; it is not the R48A/48B original physical residual.
"""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache
from math import isqrt
from bisect import bisect_right
import argparse,json,hashlib,builtins
D=Path(__file__).resolve().parent
sp=spec_from_file_location('pg5',D/'31b_profile_structural_subwave.py');P=module_from_spec(sp);sp.loader.exec_module(P);R=P.R

def matched(paths):
    rec=[];total=Counter()
    for fn in paths:
        f=json.loads(fn.read_text())
        for c in f['cases']:
            A,d=c['A'],c['delta']
            for b in c['accepted']:
                # Same source rows, same offset projection as the Round 4 receipt.
                if 'offsets_projected' not in b:continue
                S=b['offsets_projected'];l,u=b['l'],b['u'];build=Counter()
                HH,rows,_,_,_=R.make_rows(A,d,l,u,build,'strict',offsets=S)
                x=Counter();k,ws=R.subset_deficiency(HH,rows,x,limit=2500,max_slots=min(16,len(S)),max_witnesses=1)
                y=Counter();z=P.clock_proof(A,d,l,u,HH,rows,y)
                rec.append(dict(A=A,delta=d,l=l,u=u,S=S,row_types=sum(map(len,rows.values())),r4_rank=k,r4_witnesses=ws,structural_rank=int(z is not None),structural_proof=z,source_build=dict(build),old_ops=dict(x),new_ops=dict(y)))
                total['old_pair_tests']+=x['pair_type_tests'];total['old_positive_singletons']+=x['pair_compatibility_singleton_counts'];total['new_ray_projections']+=y['ray_projection_calls'];total['new_singleton_ray_projections']+=y['singleton_ray_projections'];total['new_singleton_meet_intervals']+=y['singleton_meet_intervals'];total['new_interval_visits']+=y['interval_union_visits']+y['interval_meet_visits'];total['old_successes']+=int(k>0);total['new_successes']+=int(z is not None)
    return dict(schema='PG5_MATCHED_ROW_COMPRESSION',cases=rec,totals=dict(total),source_bank_work=dict(P.WORK),destination_label_queries=0)

# Cached exact finite residue-type products; no full physical address materialization.
CACHE=Counter()
@lru_cache(None)
def factor_powers(m,a0,length,e):
    CACHE['root_mask_cache_misses']+=1
    out=set()
    for r in P.local_units(m):
        CACHE['root_residue_visits']+=1
        if (r-a0)%m<length:out.add(pow(r,e,m))
    return tuple(sorted(out))
@lru_cache(None)
def product_masks(m,X,Y):
    CACHE['product_cache_misses']+=1
    U=set()
    for x in X:
        for y in Y:CACHE['local_product_ops']+=1;U.add(x*y%m)
    return tuple(sorted(U))
def cached_profile(A,h,z,lo,hi,es,floors,gmin,gmax,eligible,stats):
    k=len(es)-1;mid=P.bisect_left(eligible,gmax)
    if mid<k:stats['profile_support_choice_empty']+=1;return False
    stats['profile_support_choice_cap_sum']+=P.comb(mid,k)
    low=list(floors);low[-1]=gmin;high=[]
    for i,e in enumerate(es):
        prod=z
        for j,f in enumerate(es):
            if j!=i:prod*=low[j]**f
        high.append(R.root(hi//prod,e))
    high[-1]=min(high[-1],gmax)
    if any(a>b for a,b in zip(low,high)):stats['profile_role_interval_empty']+=1;return False
    for p in P.head(A):
        m=p
        while A%(m*p)==0:m*=p
        if m>128:stats['profile_large_modulus_retained']+=1;continue
        target=h*pow(z,-1,m)%m;allowed=(1,)
        for a,b,e in zip(low,high,es):
            CACHE['root_mask_cache_calls']+=1;V=factor_powers(m,a%m,min(m,b-a+1),e)
            CACHE['product_cache_calls']+=1;allowed=product_masks(m,allowed,V)
            if not allowed:break
        if target not in allowed:stats['profile_joint_local_product_empty']+=1;return False
    return True

def birth_rows(A,d,l,u,S,stats):
    # Disjoint LPF-depth branches, relaxed earlier owner and higher-root checks.
    # For every composite its true LPF ray is retained. Exact birth p^e and
    # p^e*s where s is next eligible prime (or safe unknown odd lower floor).
    H=P.head(A);B=(u+1)*A+d-1;bank=P.bank(isqrt(B));ext=[q for q in bank if q not in H];rows={a:[] for a in S}
    stats['source_bank_labels_in_band']+=len(bank)
    for i,p in enumerate(ext):
        s=ext[i+1] if i+1<len(ext) else p+2 if p%2 else p+1
        pe=p;e=1
        while pe<=B:
            stats['source_power_roles']+=1;inv=pow(A,-1,pe);stats['source_power_inversions']+=1
            for a in S:
                h=d+a;U=A*u+h;L=A*l+h;stats['source_offset_depth_visits']+=1
                if pe>U:continue
                beta=(-h*inv)%pe
                if e>=2 and L<=pe<=U and (pe-h)%A==0:
                    j=(pe-h)//A;rows[a].append((p,e,j,j,pe,beta,'pure'));stats['pure_power_births']+=1
                ml=max(l,R.ceildiv(max(p*p,pe*s)-h,A))
                if R.count(ml,u,pe,beta):rows[a].append((p,e,ml,u,pe,beta,'mixed'));stats['positive_mixed_rows']+=1
            pe*=p;e+=1
    return rows

def transfer(N,kind,width,band_width=128,offsets=24):
    if kind=='pronic':
        T=N*(N+1);hw=2*isqrt(N);lo=T-hw;hi=T+hw
    else:lo=N*N+1;hi=N*(N+1)
    A=width;j0,d=divmod(lo,A);l=max(1,j0-band_width//2);u=l+band_width-1
    assert l<=j0<=u
    S=[a for a in range(min(A,hi-lo+1)) if all((d+a)%p for p in P.head(A))]
    # For even A, head roughness includes odd rail; actual offset subset is in the
    # original physical target. Fixed geometry, not target-labelled selection.
    stats=Counter();proof=None
    for k in sorted(set(min(len(S),v) for v in (12,24,48,offsets))):
        for h in (S[:k],[S[i*len(S)//k] for i in range(k)]):
            rows=birth_rows(A,d,l,u,h,stats);proof=P.clock_proof(A,d,l,u,h,rows,stats)
            if proof:break
        if proof:break
    return dict(N=N,kind=kind,A=A,delta=d,j0=j0,l=l,u=u,physical_target=[lo,hi],head=list(P.head(A)),witness_subsets=[proof['witness']] if proof else [],proof=proof,rank_floor=int(proof is not None),ops=dict(stats),evidence='BIRTH_ONLY_SOURCE_RAY_CONTROL')

def coarsened_control(A,d,l,u,S):
    stats=Counter();HH,rows,_,_,_=R.make_rows(A,d,l,u,stats,'strict',offsets=S)
    orig=P.hull
    def hull(A,d,a,row,l,u,m,r,stats,exactdepth=True):
        before=stats['singleton_ray_projections'];h=orig(A,d,a,row,l,u,m,r,stats,exactdepth)
        if h is not None and stats['singleton_ray_projections']>before:
            stats['singleton_hulls_coarsened']+=1
            return R.ceildiv(l-r,m),(u-r)//m
        return h
    P.hull=hull
    try:proof=P.clock_proof(A,d,l,u,HH,rows,stats)
    finally:P.hull=orig
    return dict(A=A,delta=d,l=l,u=u,offsets=S,proof=proof,ops=dict(stats),singleton_location_used=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--matched',nargs='*',type=Path);p.add_argument('--cache',action='store_true');p.add_argument('--transfer',nargs='*');p.add_argument('--coarsen',action='store_true');a=p.parse_args()
    if a.matched is not None:o=matched(a.matched);print(o['totals'])
    elif a.cache:
        P.profile_possible=cached_profile
        o=dict(schema='PG5_CACHED_PROFILE_CONTROL',cases=[P.run_case(1680,0,1024,2047,944,128,True,False)],profile_cache_work=dict(CACHE),source_bank_work=dict(P.WORK),destination_label_queries=0);print(o['cases'][0]['K'],dict(CACHE))
    elif a.transfer is not None:
        o=dict(schema='PG5_TRANSFER_CONTROL',cases=[],destination_label_queries=0)
        for s in a.transfer:
            kind,N,A,w=s.split(':');c=transfer(int(N),kind,int(A),int(w));o['cases'].append(c);print(kind,N,c['rank_floor'],c['proof']['clock'] if c['proof'] else None,len(c['witness_subsets'][0]) if c['proof'] else 0,flush=True)
        o['source_bank_work']=dict(P.WORK)
    elif a.coarsen:
        S=[a for a in range(1680) if all(a%q for q in P.head(1680))][:48]
        o=dict(schema='PG5_SINGLETON_COARSENED_CONTROL',cases=[coarsened_control(1680,0,1024,1151,S)],destination_label_queries=0);print('coarsened proof',bool(o['cases'][0]['proof']))
    else:raise ValueError('choose a workstream')
    R.dump(a.out,o)
if __name__=='__main__':main()
