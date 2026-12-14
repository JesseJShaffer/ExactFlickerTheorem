#!/usr/bin/env python3
"""Sparse source-type projection; no full offset graph required. Fixed macro schedule.
Every positive certificate is an empty transversal-clique proof on selected offsets.
No destination label queries. Positive singleton pair supports are retained as compatible.
"""
from pathlib import Path
from collections import Counter
from math import isqrt
from importlib.util import spec_from_file_location,module_from_spec
import argparse,hashlib,json
D=Path(__file__).resolve().parent
sp=spec_from_file_location('r4',D/'25_species_coupled_macro.py');M=module_from_spec(sp);sp.loader.exec_module(M)

def selected(H,n,kind):
    n=min(n,len(H))
    if n==len(H):return H
    if kind==0:return [H[i*len(H)//n] for i in range(n)]
    if kind==1:return H[:n//2]+H[-(n-n//2):]
    return H[:n]

def run_case(A,d,target,mode,max_offsets,graph_budget,max_band=128):
    stats=Counter();accepted=[];failed=[];K=0
    H=[a for a in range(A) if all((d+a)%p for p in M.head_primes(A))]
    def certificate(l,u):
        stats['macro_band_tests']+=1
        for n in sorted(set(min(len(H),max_offsets,x) for x in [12,24,48,max_offsets])):
            for kind in [0,1] if n<len(H) else [0]:
                S=selected(H,n,kind);stats['offset_subset_attempts']+=1
                stats['offset_types_projected']+=len(S)
                HH,rows,g,z,prof=M.make_rows(A,d,l,u,stats,mode,offsets=S)
                rank,w=M.subset_deficiency(HH,rows,stats,graph_budget,max_slots=min(16,len(S)))
                if rank:return dict(l=l,u=u,head_slots=len(H),rank_floor=rank,graph_rank=rank,witness_subsets=w,offsets_projected=S,retained_row_types=sum(map(len,rows.values())),profile_support_types=dict(prof),subset_schedule_kind=kind)
        return dict(l=l,u=u,head_slots=len(H),rank_floor=0,witness_subsets=[])
    def cover(l,u):
        nonlocal K
        if u-l+1<4:return False
        c=certificate(l,u)
        if c['rank_floor']:
            assert l==K+1;K=u;accepted.append(c);return True
        if u-l+1<8:failed.append(c);return False
        mid=(l+u)//2
        return cover(l,mid) and cover(mid+1,u)
    l,u=1,7
    while l<=target:
        u=min(u,target,l+max_band-1)
        if not cover(l,u):break
        l,u=u+1,2*(u+1)-1
    return dict(A=A,delta=d,mode=mode,target_last_index=target,K=K,lower_J=K+1,L_gt_A=K>=A,Nmax=isqrt(max(0,A*K+d-1)),min_survivors=min((x['rank_floor'] for x in accepted),default=0),accepted=accepted,first_failed=failed,ops=dict(stats))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--cases',nargs='+',required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--mode',default='strict',choices=['strict','signed']);p.add_argument('--max-offsets',type=int,default=48);p.add_argument('--graph-budget',type=int,default=2500);p.add_argument('--max-band',type=int,default=128);a=p.parse_args();rows=[]
    for c in a.cases:
        A,d,T=map(int,c.split(':'));r=run_case(A,d,T,a.mode,a.max_offsets,a.graph_budget,a.max_band);rows.append(r);print('sparse',A,d,r['K'],r['Nmax'],len(r['accepted']),flush=True)
    f=dict(schema='ROUND4_SPARSE_SUBSET_GRAPH',mode=a.mode,settings=dict(cases=a.cases,max_offsets=a.max_offsets,graph_budget=a.graph_budget,max_band=a.max_band),destination_label_queries_in_producer=0,frame_index_enumeration_in_producer=0,cofactor_value_enumeration_in_producer=0,singleton_conditioned_macro_cells=0,minimum_macro_band_width=4,cases=rows)
    fc=a.out.with_name(a.out.stem+'_FORECAST.json');M.dump(fc,f);f['forecast_sha256']=hashlib.sha256(fc.read_bytes()).hexdigest();f['post_open']=M.audit(rows);M.dump(a.out,f);print(f['post_open'],flush=True)
if __name__=='__main__':main()
