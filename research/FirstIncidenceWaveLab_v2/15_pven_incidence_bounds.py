#!/usr/bin/env python3
"""Pven first-incidence bounds, exact arithmetic; source-local enumeration only.
The lower producer projects quotient fibers, not destination prime labels.
The post-open verifier is separate. No fixed source bank or runtime gcd.
"""
from collections import defaultdict
from bisect import bisect_left
from math import isqrt, prod
from fractions import Fraction
from pathlib import Path
import json


def ceildiv(a,b): return -((-a)//b)

def source_bank(B):
    P=[]
    for n in range(2,B+1):
        if all(n%q for q in P if q*q<=n): P.append(n)
    return P

def cap(groups,mask): return max(((g&mask).bit_count() for g in groups),default=0)

def matching(edges,mask):
    """At most one tail owner per slot and vice versa (augmenting paths)."""
    occupied={}
    def augment(q,seen):
        for a in edges[q]:
            if not (mask>>a)&1 or a in seen: continue
            seen.add(a)
            if a not in occupied or augment(occupied[a],seen):
                occupied[a]=q;return True
        return False
    return sum(augment(q,set()) for q in edges)

def antitone_chain(tail,mask):
    """Maximum strictly decreasing cofactor chain across increasing owners.
    Equal-owner rows sorted in increasing z, so LIS on -z cannot reuse owner.
    Ignores cross-slot and common-frame constraints: a safe upper relaxation.
    """
    T=[]
    for q,rows in tail.items():
        for z in sorted({z for z,a in rows if (mask>>a)&1}):
            i=bisect_left(T,-z)
            if i==len(T):T.append(-z)
            else:T[i]=-z
    return len(T)

def pven_cap(A,d,J,j0=1,depth=4):
    assert A>=2 and 0<=d<A and 1<=j0<=J
    L=j0*A+d; B=(J+1)*A+d-1
    P=source_bank(isqrt(B)); head=[q for q in source_bank(A) if A%q==0]
    T=ceildiv(A,2); results=[]
    for parity in ([0,1] if A%2 else [0]):
        if A%2 and j0==J and j0%2!=parity:continue
        U=[a for a in range(A) if (parity*A+d+a)%2 and all((d+a)%q for q in head if q>2)]
        full=sum(1<<a for a in U);small={};tail={};cofactor_checks=0;postcube=0
        for q in P:
            if q==2 or A%q==0:continue
            earlier=[p for p in P if 2<p<q]
            groups=defaultdict(int);pairs=[]
            lo=max(q,ceildiv(L,q));hi=B//q
            if B<q**3:postcube+=1
            # Source-local quotient fiber, with q-roughness enforcing first ownership.
            for z in range(lo+(lo%2==0),hi+1,2):
                cofactor_checks+=1
                if any(z%p==0 for p in earlier):continue
                h=(q*(z%(2*A))-d)%(2*A);a=h%A
                if not (full>>a)&1:continue
                if A%2 and h//A!=parity:continue
                if q<T:
                    phase=(-(d+a)*pow(A%q,q-2,q))%q
                    groups[phase]|=1<<a
                else:pairs.append((z,a))
            if q<T:small[q]=list(groups.values())
            elif pairs:tail[q]=pairs
        edges={q:sorted({a for z,a in rows}) for q,rows in tail.items()}
        # Every actual small-source phase is contained in one projected group.
        order=sorted(small,key=lambda q:(-cap(small[q],full),q))
        chosen=[q for q in order if cap(small[q],full)>1][:depth]
        states={0};used=[]
        for q in chosen:
            # explicit resource fallback, no claim of obstruction when truncated
            if len(states)*(len(small[q])+1)>20000:break
            states={s|g for s in states for g in small[q]+[0]};used.append(q)
        rem=[q for q in small if q not in used]
        s_cap=sum(cap(g,full) for g in small.values())
        independent=s_cap+len(tail)
        mat=matching(edges,full);chain=antitone_chain(tail,full)
        best=min(len(U),s_cap+min(mat,chain));correlated=0
        if best<len(U):correlated=best
        else:
            for s in states:
                u=full^s
                rc=sum(cap(small[q],u) for q in rem)
                preliminary=s.bit_count()+rc+min(len(tail),u.bit_count())
                if preliminary<=correlated:continue
                bound=s.bit_count()+min(u.bit_count(),rc+min(matching(edges,u),antitone_chain(tail,u)))
                correlated=max(correlated,bound)
                if correlated==len(U):break
        results.append(dict(index_parity=parity,head_slots=len(U),head= head,tail_threshold=T,
            independent_pven_cap=independent,tail_sources=len(tail),tail_matching_cap=mat,
            tail_antitone_cap=chain,correlated_cap=correlated,excluded=correlated<len(U),
            selected_small_sources=used,phase_states=len(states),cofactor_checks=cofactor_checks,
            postcube_sources=postcube))
    return dict(A=A,delta=d,first_index=j0,last_index=J,B=B,classes=results,
        excluded_all_dead_in_band=all(r['excluded'] for r in results))

def search(A,d):
    J=1;good=0;last=None;tests=0
    while True:
        r=pven_cap(A,d,J);tests+=1
        if not r['excluded_all_dead_in_band']:break
        good=J;last=r;J*=2
        if J>2**14:break
    # A successful certificate proves the entire prefix; a failed one is inconclusive.
    while J-good>1:
        m=(J+good)//2;r=pven_cap(A,d,m);tests+=1
        if r['excluded_all_dead_in_band']:good=m;last=r
        else:J=m
    return dict(A=A,delta=d,lower_index=good+1,certificate=last,first_unresolved_test=J,tested_prefixes=tests)

def least_source(n,P):
    for q in P:
        if q*q>n:break
        if n%q==0:return q
    return n

def constructive_upper(A,d,j0=1):
    """Replay a base frame's odd source labels, excluding even slots.
    This constructs a dead frame without searching destination indices.
    Base-frame labels (including prime self-birth) are permitted explicitly.
    """
    L=j0*A+d;P=source_bank(isqrt(L+A-1)); rows=[];sources=set();onset=j0+1
    for a in range(A):
        x=L+a
        if x%2==0:continue
        q=least_source(x,P);assert q>=3 and x%q==0
        if A%q:sources.add(q)
        onset=max(onset,ceildiv(q*q-d-a,A))
        rows.append((a,q))
    step=prod(sources)*(2 if A%2 else 1)
    j=j0+step*max(1,ceildiv(onset-j0,step))
    for a,q in rows:
        x=j*A+d+a;assert x%q==0 and x>=q*q
    return dict(A=A,delta=d,base_index=j0,period=step,required_onset_index=onset,
                upper_index=j,distinct_external_sources=sorted(sources),base_odd_source_labels=rows)

def verify_reference(A,d,J):
    B=(J+1)*A+d-1;C=bytearray(B+1);C[:2]=b'\1\1'
    for q in range(2,isqrt(B)+1):C[q*q:B+1:q]=b'\1'*((B-q*q)//q+1)
    return next((j for j in range(1,J+1) if all(C[j*A+d:(j+1)*A+d])),None)

def run():
    prior=json.loads(Path(__file__).with_name('WAVE_INCIDENCE_BRACKET_RECEIPT.json').read_text())
    base={(r['A'],r['delta']):r['correlated_lower']['lower_first_index'] for r in prior['lower_cases']}
    cases=list(base)+[(420,0)]
    rows=[]
    for A,d in cases:
        r=search(A,d);r['previous_relaxation_lower']=base.get((A,d))
        r['constructive_upper']=constructive_upper(A,d)
        # choose among 8 predeclared base frames, not destination tests
        r['best_constructive_upper_1_to_8']=min((constructive_upper(A,d,j) for j in range(1,9)),key=lambda t:t['upper_index'])
        assert r['lower_index']<=r['best_constructive_upper_1_to_8']['upper_index']
        if r['lower_index']>1: assert verify_reference(A,d,r['lower_index']-1) is None
        r['independent_post_open_prefix_pass']=True
        print(A,d,'prior',base.get((A,d)),'pven',r['lower_index'],'upper',r['best_constructive_upper_1_to_8']['upper_index'],flush=True)
        rows.append(r)
    # Known first-incidence values used only in final comparison.
    old=json.loads(Path(__file__).with_name('V1_REFERENCE_RECEIPT.json').read_text())
    known={(x['A'],x['delta']):x['first_index'] for x in old['results']}
    for r in rows:
        f=known.get((r['A'],r['delta']));r['previous_exact_incidence']=f
        if f is not None:
            assert max(r['lower_index'],r['previous_relaxation_lower'] or 1)<=f<=r['best_constructive_upper_1_to_8']['upper_index']
    return dict(schema='PVEN_WAVE_INCIDENCE_V2',cases=rows,source_generation='dynamic inductive source bank',
        destination_prime_label_queries_in_lower=0,base_frame_labels_in_constructive_upper=True,
        finite_cofactor_enumeration=True,uniform_sharp_first_incidence_bound_proved=False)

if __name__=='__main__':
    Path(__file__).with_name('PVEN_WAVE_INCIDENCE_RECEIPT.json').write_text(json.dumps(run(),indent=2)+'\n')
