#!/usr/bin/env python3
"""Combine two disjoint witness families by actual subset intersection.
A matched pair of witness marks may share a prime; maximum matching
bounds all such shared witness claims. No target labels in producer.
"""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from collections import Counter,defaultdict
import argparse,json
D=Path(__file__).resolve().parent
sp=spec_from_file_location('pg5',D/'31b_profile_structural_subwave.py');P=module_from_spec(sp);sp.loader.exec_module(P);R=P.R

def mark_rank(L,V,stats):
    assert sum(map(len,L))==len(set().union(*map(set,L))) if L else True
    assert sum(map(len,V))==len(set().union(*map(set,V))) if V else True
    # Every physical offset belongs to at most one set per side. Construct
    # mark-to-mark incidence via a direct offset map, not |L|*|V| pair tests.
    left={a:i for i,S in enumerate(L) for a in S};right={a:j for j,S in enumerate(V) for a in S};G=defaultdict(set)
    for a,i in left.items():
        stats['mark_offset_visits']+=1
        if a in right:G[i].add(right[a])
    match={}
    def aug(i,seen):
        for j in sorted(G[i]):
            stats['mark_matching_visits']+=1
            if j in seen:continue
            seen.add(j)
            if j not in match or aug(match[j],seen):match[j]=i;return True
        return False
    for i in range(len(L)):aug(i,set())
    # Explicit min-vertex-cover certificate for upper matching size.
    matchL={i:j for j,i in match.items()};ZL=set(range(len(L)))-set(matchL);ZR=set();todo=list(ZL)
    while todo:
        i=todo.pop()
        for j in G[i]:
            if matchL.get(i)==j or j in ZR:continue
            ZR.add(j)
            if j in match and match[j] not in ZL:ZL.add(match[j]);todo.append(match[j])
    coverL=set(range(len(L)))-ZL;coverR=ZR
    assert len(coverL)+len(coverR)==len(match)
    assert all(i in coverL or j in coverR for i,js in G.items() for j in js)
    return dict(left_marks=len(L),right_marks=len(V),marked_intersections=sum(map(len,G.values())),max_overlap_matching=len(match),matching_upper_certificate=dict(left=sorted(coverL),right=sorted(coverR)),rank_floor=len(L)+len(V)-len(match))

def produce():
    A=1680;d=0;l,u=1024,1151;H=list(P.units(A));stats=Counter();sides=[]
    # Predeclared spatial separation. No witness overlap is double-credited.
    for m,lo,hi in [(8,0,A//2),(15,A//2,A)]:
        F=defaultdict(list)
        for a in H:
            if lo<=a<hi:F[(d+a)%m].append(a)
        W=[];local={}
        for r,S in sorted(F.items()):
            left=list(S);ws=[]
            for _ in range(2):
                if not left:break
                proof=None
                for k in sorted(set(min(len(left),v) for v in (12,24,48))):
                    HH,rows,_,_,_=R.make_rows(A,d,l,u,stats,'strict',offsets=left[:k]);proof=P.clock_proof(A,d,l,u,HH,rows,stats)
                    if proof:break
                if not proof:break
                ws.append(proof['witness']);W.append(proof['witness']);left=[a for a in left if a not in set(proof['witness'])]
            local[r]=ws
        sides.append(dict(mod=m,region=[lo,hi],witness_subsets=W,fibers=local))
    z=mark_rank(sides[0]['witness_subsets'],sides[1]['witness_subsets'],stats)
    orig=json.loads((D/'FIBER_CUT_FORECAST.json').read_text())['cases'][0];left=[w['witness'] for ws in orig['left_witnesses'].values() for w in ws];right=[w['witness'] for ws in orig['right_witnesses'].values() for w in ws];control=mark_rank(left,right,stats)
    return dict(schema='PG5_MARKED_FIBER_RANK',A=A,delta=d,l=l,u=u,head_slots=len(H),sides=sides,rank=z,baseline_unrestricted_mark_overlap=control,ops=dict(stats),source_bank_work=dict(P.WORK),destination_label_queries=0)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);a=p.parse_args();r=produce();R.dump(a.out,r);print(r['rank'],r['baseline_unrestricted_mark_overlap'])
