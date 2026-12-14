"""Standalone independent physical set reconstruction. No producer imports.
Complete source bank through the requested square horizon; no hard-coded primes.
"""
from collections import Counter
from bisect import bisect_right
from independent48 import independent_bank, ref_shell, controls
from math import isqrt


def audit_band(row,b,P):
    A=row['A'];d=row['delta'];j0=b['j0'];j1=b['j1'];B=(j1+1)*A+d-1
    Q=[q for q in P[:bisect_right(P,isqrt(B))] if A%q]
    # Independent: arithmetic progressions in explicit frame-index sets.
    # Use congruence of first physical hit via a separately generated inverse.
    # Builtin modular inversion is exact, no runtime gcd on a physical carrier.
    # Avoid it entirely: Fermat multiplication below is used for prime modulus.
    pre=[]
    for q in Q:
        v=1;a=A%q;k=q-2
        while k:
            if k&1:v=v*a%q
            a=a*a%q;k>>=1
        pre.append((q,v))
    remain=set(range(j0,j1+1));nerr=0
    for t in b['trace']:
        a=t['slot'];cover=set();owner_counts=0
        for q,inv in pre:
            lower=max(j0,(q*q-d-a+A-1)//A)
            first=lower+((-(d+a)*inv-lower)%q)
            hits=set(range(first,j1+1,q));new=hits-cover
            owner_counts+=len(new);cover.update(new)
        remain.intersection_update(cover)
        if len(cover)!=owner_counts or owner_counts!=t['owned_frame_count'] or len(remain)!=t['joint_remaining_frames']:nerr+=1
    first=min(remain) if remain else None
    if first!=b['first_dead'] or len(remain)!=b['joint_candidate_count'] or (not remain)!=b['excluded']:nerr+=1
    return nerr


def audit_firstwave(row,P):
    A=row['A'];d=row['delta'];H=row['head_slots'];U={a for a in range(A) if all((d+a)%p for p in P[:bisect_right(P,A)] if A%p==0)}
    errors=[];s=0;qstar=None
    for q in P:
        if A%q==0:continue
        s+=max(Counter((d+a)%q for a in U).values())
        if s>=H:qstar=q;break
    La=max(1,(qstar*qstar+1-d+A-1)//A-1)
    if len(U)!=H or qstar!=row['Qstar'] or La!=row['L_add']:errors.append('additive')
    last=La-1;found=None
    for b in row['bands']:
        if b['j0']!=last+1 or any(t['slot'] not in U for t in b['trace']):errors.append('band continuity')
        if audit_band(row,b,P):errors.append('band set mismatch')
        if b['first_dead'] is not None:
            found=b['first_dead'];last=found-1
            if {t['slot'] for t in b['trace']}!=U:errors.append('incomplete witness')
            break
        last=b['j1']
    if last+1!=row['L_coupled'] or found!=row['first_dead_in_horizon']:errors.append('lower/witness')
    if found is None and last!=row['prefix_horizon']:errors.append('horizon')
    upper=row['upper_cover'];j=upper['index'];slots=[];qs=set(P[:bisect_right(P,max(m["q"] for m in upper["marks"]))])
    for mark in upper['marks']:
        q=mark['q']
        if q not in qs or A%q==0:errors.append('source')
        for a in mark['slots']:
            slots.append(a);x=j*A+d+a
            if x%q or x<q*q or j%q!=mark['phase']:errors.append('upper strike')
    if set(slots)!=U or len(slots)!=len(U) or not La<=row['L_coupled']<=row['U_numeric']<=j:errors.append('bracket')
    return {'A':A,'delta':d,'bands':len(row['bands']),'selected_slot_certificates':sum(len(b['trace']) for b in row['bands']),'lower':row['L_coupled'],'exact_first':found,'errors':errors}


def audit_shell(row,old,P):
    # Reconstruct exact composite physical support via old independent set code.
    ref=ref_shell(old,P);R=set(row['head_support']);pairs={tuple(x) for x in row['source_pairs']};comp={q*u for q,u in pairs};g=row['graph_bound'];errors=list(ref['errors'])
    if pairs!={tuple(x) for x in old['source_pairs']} or R!=set(old['head_support']):errors.append('transport')
    margins={int(m):dict(c) for m,c in g['margins'].items()};mods=g['mods']
    for m in mods:
        expected=Counter((q*u)%m for q,u in pairs)
        if margins[m]!=dict(expected):errors.append('margin')
        true=Counter(x%m for x in comp)
        if any(n>margins[m].get(a,0) for a,n in true.items()):errors.append('owner cap')
    S={x for x in R if all(margins[m].get(x%m,0)>0 for m in mods)}
    if S!=set(g['admissible_addresses']) or not comp<=S:errors.append('zero fiber')
    def check_cut(c,S):
        p,q=c['p'],c['q'];L=set(c['cut_L']);U=set(c['cut_R']);lc=Counter(x%p for x in S);rc=Counter(x%q for x in S)
        bound=sum(min(n,margins[p].get(a,0)) for a,n in lc.items() if a not in L)
        bound+=sum(1 for x in S if x%p in L and x%q not in U)
        bound+=sum(min(n,margins[q].get(a,0)) for a,n in rc.items() if a in U)
        return bound==c['cap'] and len(comp)<=bound
    fixed={x for x in R if all(margins[m].get(x%m,0)>0 for m in mods[:2])}
    if not check_cut(g['fixed_cut'],fixed) or not check_cut(g['adaptive_cut'],S) or not all(check_cut(c,S) for c in g['all_adaptive_cuts']):errors.append('cut')
    if g['adaptive_cut']['cap']!=min(c['cap'] for c in g['all_adaptive_cuts']):errors.append('min cut choice')
    if g['cap']!=min(len(R),len(pairs),len(S),g['fixed_cut']['cap'],g['adaptive_cut']['cap']) or not len(comp)<=g['cap'] or row['floor']!=len(R)-g['cap']:errors.append('floor')
    return {'N':row['N'],'window':row['window'],'R':len(R),'actual_composite':len(comp),'actual_PA':len(R)-len(comp),'certified_floor':row['floor'],'errors':errors}
