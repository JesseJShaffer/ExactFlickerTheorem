#!/usr/bin/env python3
"""Exact clipped proper-source row intersection, with explicit singleton debt.
No frame-index loop/bitmap or cofactor traversal in the producer. CRT states
can collapse to singleton support, and the exploratory lane may expand them.
These operations are counted, NOT presented as a non-singleton complexity win.
A strict switch stops instead of expanding any singleton-supported state.
"""
import argparse,hashlib,json
from collections import Counter
from pathlib import Path
from math import isqrt
from importlib.util import spec_from_file_location,module_from_spec
D=Path(__file__).resolve().parent
spec=spec_from_file_location('macro22',D/'22_symbolic_macro_wave.py');M=module_from_spec(spec);spec.loader.exec_module(M)

def rows(A,d,l,u,stats):
    B=(u+1)*A+d-1;P=M.primes(isqrt(B));head=[p for p in M.primes(A) if A%p==0]
    H=[a for a in range(A) if all((d+a)%p for p in head)];R={}
    for a in H:
        h=d+a; rr=[]
        for q in P:
            if A%q==0:continue
            beta=M.phase(A,h,q);lo=max(l,M.ceildiv(q*q-h,A));n=M.count(lo,u,q,beta)
            stats['proper_source_row_queries']+=1
            if n:rr.append((q,beta,lo,n))
        R[a]=rr
    return H,R

def clip(m,r,l,u):
    if l>u:return None
    a=l+(r-l)%m;b=u-(u-r)%m
    if a>b:return None
    # Canonicalization of a singleton-supported cell is explicit and counted
    # by the caller; it avoids duplicate phase descriptions of the same point.
    if a==b:return (1,0,a,b)
    return (m,r,a,b)

def intersect_subset(H,R,l,u,stats,budget,strict=False):
    order=sorted(H,key=lambda a:(sum(x[3] for x in R[a]),len(R[a]),a))
    cells={(1,0,l,u)};used=[];peak=1
    for a in order:
        if stats['crt_join_attempts']>=budget:return None,used,peak,'join_budget'
        new=set()
        for m,r,lo,hi in sorted(cells):
            if lo==hi:
                if strict:return None,used,peak,'singleton_support_guard'
                stats['singleton_states_expanded']+=1
            for q,beta,lower,n in R[a]:
                if stats['crt_join_attempts']>=budget:return None,used,peak,'join_budget'
                stats['crt_join_attempts']+=1
                if lo==hi:stats['singleton_supported_join_attempts']+=1
                z=M.join(m,r,q,beta)
                if z is None:continue
                c=clip(*z,max(lo,lower),hi)
                if c is None:continue
                if c[2]==c[3]:stats['singleton_supported_children']+=1
                new.add(c)
        used.append(a);cells=new;peak=max(peak,len(cells));stats['positive_cell_states']+=len(cells)
        if not cells:return True,used,peak,'empty_intersection'
    return False,used,peak,'nonempty_intersection'

def band(A,d,l,u,limit,strict,stats):
    H,R=rows(A,d,l,u,stats);local=Counter();k=0;subs=[];reasons=[];remaining=list(H);peak=0
    # Disjoint subset certificates can be added to give a per-Wave rank floor.
    while remaining:
        ok,S,p,why=intersect_subset(remaining,R,l,u,local,limit,strict);peak=max(peak,p);reasons.append(why)
        if ok is not True:break
        k+=1;subs.append(S);s=set(S);remaining=[a for a in remaining if a not in s]
        if local['crt_join_attempts']>=limit:break
    stats.update(local);return {'l':l,'u':u,'head_slots':len(H),'rank_floor':k,'disjoint_witness_subsets':subs,'reasons':reasons,'peak_states':peak,'work':dict(local)}

def run_case(A,d,t,budget,strict):
    stats=Counter();accepted=[];failed=[];good=0
    def cover(l,u):
        nonlocal good
        if u-l+1<4:return False
        r=band(A,d,l,u,budget,strict,stats);stats['macro_band_tests']+=1
        if r['rank_floor']>0:
            assert l==good+1;good=u;accepted.append(r);return True
        if u-l+1<8:failed.append(r);return False
        m=(l+u)//2
        return cover(l,m) and cover(m+1,u)
    l,u=1,7
    while l<=t:
        u=min(u,t)
        if u-l+1<4 or not cover(l,u):break
        l=u+1;u=2*l-1
    return {'A':A,'delta':d,'target_last_index':t,'K':good,'lower_J':good+1,'Nmax':isqrt(max(0,A*good+d-1)),'min_survivors':min((x['rank_floor'] for x in accepted),default=0),'accepted':accepted,'first_failed':failed,'ops':dict(stats)}

def audit(rows):
    B=max((x['K']+1)*x['A']+x['delta'] for x in rows);C=bytearray(B);C[:2]=b'\1\1'
    for d in range(2,isqrt(B-1)+1):C[d*d:B:d]=b'\1'*((B-1-d*d)//d+1)
    checks=0;subset_checks=0
    for x in rows:
        A,d=x['A'],x['delta'];minimum=None
        for band in x['accepted']:
            k=band['rank_floor'];S=band['disjoint_witness_subsets'];assert sum(map(len,S))==len(set().union(*map(set,S)))
            for j in range(band['l'],band['u']+1):
                start=j*A+d;n=A-sum(C[start:start+A]);assert n>=k;checks+=1;minimum=n if minimum is None else min(minimum,n)
                for s in S:assert any(not C[start+a] for a in s);subset_checks+=1
        x['post_open_min_survivors']=minimum
    return {'frame_rank_checks':checks,'disjoint_subset_checks':subset_checks,'reference_limit_exclusive':B,'all_pass':True}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--cases',nargs='*',default=['6:0:32','12:0:128','24:0:256','30:0:512','60:0:512','120:0:512','210:0:512','420:0:512']);p.add_argument('--join-budget',type=int,default=150000);p.add_argument('--strict',action='store_true');p.add_argument('--out',type=Path,default=D/'SUBSET_CRT_ROUND3_RECEIPT.json');a=p.parse_args();R=[]
    for x in a.cases:
        A,d,t=map(int,x.split(':'));r=run_case(A,d,t,a.join_budget,a.strict);R.append(r);print(A,d,'K',r['K'],'Nmax',r['Nmax'],'rank',r['min_survivors'],'singleton expansions',r['ops'].get('singleton_states_expanded',0),flush=True)
    f={'schema':'SUBSET_CRT_ROUND3_V1','evidence_class':'FINITE_EXACT_CRT_SET_INTERSECTION_WITH_SINGLETON_DEBT' if not a.strict else 'FINITE_CRT_NO_SINGLETON_EXPANSION','strict':a.strict,'destination_label_queries_in_producer':0,'frame_index_loops_in_producer':0,'cofactor_enumeration_in_producer':0,'minimum_macro_band_width':4,'join_budget_per_band':a.join_budget,'cases':R};fp=a.out.with_name(a.out.stem+'_FORECAST.json');M.write(fp,f);f['forecast_sha256']=hashlib.sha256(fp.read_bytes()).hexdigest();f['post_open']=audit(R);M.write(a.out,f);print(f['post_open'],flush=True)
if __name__=='__main__':main()
