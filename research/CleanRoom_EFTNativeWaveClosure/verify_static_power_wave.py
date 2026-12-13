#!/usr/bin/env python3
"""Anchor depths, clipped source products, and switched prime marks on the same address."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import profile,pulse,exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SHELLS
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts,shift_axes
from verify_tiered_interval import clipped
from verify_triprime_transfer import BANDS
from verify_vaughan_factor_axes import cutoff,finite_gates,largest_axis
from verify_vaughan_first_owner_sign import signed_divisors
from verify_vaughan_type_two_carry import placed_axes

HERE=Path(__file__).resolve().parent


def depth(x,p):
    assert x>0
    n,d=0,p
    while pulse(d,x):
        n+=1
        d*=p
    assert x%d and x%(d//p)==0
    return n


def prism():
    counts=Counter()
    cases={}
    for n in (3,5,7,11,13):
        bank=source_bank(n)
        W=prod(bank)
        F=prod(range(1,n+1))
        assert F==W*prod(prod([p]*(depth(F,p)-1)) for p in bank)
        for typ,A in (('W',W),('four_W',4*W),('square',W*W),('cube',W*W*W),('factorial',F)):
            for p in bank:
                a=depth(A,p)
                for r in set(range(1,min(A,241)))|{p,p*p,p*p*p,A,2*A,A+p*p}:
                    e=depth(r,p)
                    for t in (0,1,p-1,p,2*p+1,(1<<901)+17):
                        x=t*A+r
                        j=depth(x,p)
                        assert min(e,a)==min(j,a)
                        if e<a:
                            assert j==e
                            counts['locked_'+typ]+=1
                            if e==1:
                                counts['locked_once_'+typ]+=1
                            if e>=2:
                                counts['locked_repeat_'+typ]+=1
                        if e>a:
                            if t and not pulse(p,t):
                                assert j==a
                            counts['deep_projection_'+typ]+=int(j<e)
                        if e==a:
                            counts['boundary_lifts_'+typ]+=int(j>e)
                            counts['boundary_same_'+typ]+=int(j==e)
                        if n==5 and p==2 and r in (2,4,8) and t==1:
                            cases[typ+'_'+str(r)]=[A,r,e,x,j]
                        counts['anchor_checks']+=1
    return counts,cases


def static(N,rows):
    W,H,_,(k,F,r),_=anchor_for_shell(N)
    anchors={'W':W,'four_W':4*W,'factorial':F,'square':W*W,'cube':W*W*W}
    # Independent depth histogram from every physical strike, including unweighted rows.
    histogram=Counter()
    for x,ps in rows.items():
        for p in ps:
            if p>17:
                break
            histogram[p,depth(x,p)]+=1
    stats=Counter()
    samples={}
    for name,M in anchors.items():
        for p in source_bank(17):
            if not pulse(p,M):
                continue
            a=depth(M,p)
            for j in range(1,a+1):
                d=prod([p]*j)
                L=N*N
                U=N*(N+2)
                hits=U//d-L//d
                assert hits==sum(v for (q,k),v in histogram.items() if q==p and k>=j)
                strict=hits-(U//(p*d)-L//(p*d))
                assert strict==histogram[p,j]
                stats[name+'_locked_nonunit']+=strict if j<a else 0
                stats[name+'_locked_repeat']+=strict if 2<=j<a else 0
                stats[name+'_contains_square']+=hits if j==2 else 0
                stats[name+'_first_unresolved']+=hits if j==a else 0
                for z in (L//d+1,U//d):
                    x=d*z
                    if not L<x<=U:
                        continue
                    t,b,u,rem=grid(x,M,d)
                    assert u==z and rem==0
                    if b and depth(b,p)<a:
                        assert depth(b,p)==depth(x,p)
                    if name not in samples and j>=2:
                        samples[name]=[N,x,M,p,j,[t,b,u,rem]]
    return anchors,stats,samples


def check_lemniscate(x,m,N):
    u=x//m
    assert m*u==x and m>N>=u
    d=u*u+m*m
    # inv3D at scale 1. Check both the defining equation and the explicit rational chart.
    a,b=Q(u,d),Q(m,d)
    s=a*a+b*b
    assert s*s==a*b/x and a<b
    v=u*u*u*u+x*x
    assert a==Q(u*u*u,v) and b==Q(x*u,v)


def tier_shape(S,A,B):
    # At the first tier, A < p*q for labels above B.
    L=[p for p in S if p<=B]
    return clipped(L,A)-sum(clipped(L,A//p) for p in S if B<p<=A)


def next_core(x,N,S,counters):
    c=S[-1]
    if c>N:
        return
    core=[p for p in S[:-1] if p*c>N]
    small=[p for p in S[:-1] if p*c<=N]
    K=prod(core)
    old=clipped(S,N)
    side=clipped(small,N//c)
    new=(clipped(small,N//K)-int(not small and bool(core)))*(1-2*(len(core)%2))-side
    assert old==new,(x,S,c,core,small,K,old,new)
    counters['full_core_read']+=1
    if prod(S)==x:
        assert old==(-2*side if len(S)%2 else 0)
        counters['squarefree_core_read']+=1
        if old>0:
            assert len(small)>=2 and prod(small)>N//c
            counters['positive_needs_two_small']+=1
    if K>N:
        z=x//(K*c)
        assert x==K*c*z and c*z<=N and all(z<p for p in core)
        assert (z==1)==(not small)
        assert old==(-2 if not small and len(core)%2==0 else 0)
        counters['long_core']+=1
        counters['cancelled_long_core']+=int(z>1)
        counters['repeated_cancelled']+=int(z>1 and prod(S)!=x)


def shell(N,bank):
    W,H,_,ruler,_=anchor_for_shell(N)
    axes=shift_axes(N,H,ruler[0])
    pref=[0]
    for a in convolve_shifts(axes):
        pref.append(a+pref[-1])
    def cut(n):
        return cutoff(N,Q(n,1000))
    edges=[(cut(l),cut(h),cut(a),cut(c)) for l,h,a,c in BANDS]
    q0,q1,U,L,cap,lev,D=[cut(n) for n in (80,200,995,1002,3952,3988,2)]
    ga,lower,accept=finite_gates(N)
    checks=Counter()
    rows=proper_flicker_rows(N,bank)
    samples={}
    for x,raw in rows.items():
        if len(raw)<2:
            continue
        i=x-N*N
        w=pref[min(i,len(pref)-1)]-pref[max(0,min(i-H,len(pref)-1))]
        if not w:
            continue
        labels=None
        if len(raw)>=3 and prod(raw)==x:
            next_core(x,N,raw,checks)
        elif len(raw)>=3 and x%prod(raw)==0:
            labels=profile_from_flicker(x,raw)
            if labels[-1][0]<=N:
                next_core(x,N,raw,checks)
        for size in (2,4):
            for subset in combinations(raw,size):
                q,r=subset[:2]
                K=prod(subset)
                if size==2:
                    if K<=N or K*r>N*N or K*K*K*q>cap:
                        continue
                    row=next((e for e in edges if e[0]<q<=e[1]),None)
                    if not row:
                        continue
                    A,C=row[2:]
                else:
                    B=K//q
                    if not q0<q<=q1 or B>U or K<=L:
                        continue
                    A,C=cut(40),cut(50)
                if labels is None:
                    labels=profile_from_flicker(x,raw)
                u=x//K
                assert u>subset[-1] and K>N>=u and q*u>N and K*u==x
                ztags=[(p,e-int(p in subset)) for p,e in labels if e>int(p in subset)]
                if checks['banks']%199==0:
                    check_lemniscate(x,K,N)
                    assert profile(x,bank)==labels and profile(u,bank)==ztags
                    checks['independent_inversions']+=1
                checks['banks']+=1
                shared=[p for p,e in labels if p<=A]
                LA=clipped(shared,A)
                LD=clipped(shared,D)
                assert A<q and A<=C and D<=A
                for c,e in ztags:
                    if c<=C or e!=1 or pulse(c*c,x):
                        continue
                    if size==2:
                        hit=lambda a:r*r*r*prod([q*c*a]*4)<=lev
                    else:
                        fixed=largest_axis(subset+(c,),ga[0],lower)[0]
                        def hit(a):
                            return bool(placed_axes(N,B,q,a,c,ga,0)) or accept(fixed,K*c*a,owner_safe=True)
                    d=A if hit(A) else D if hit(D) else 0
                    z=u//c
                    T=[p for p,f in ztags if p!=c]
                    assert shared==[p for p in T if p<=A]
                    ds=signed_divisors(T)
                    a=sum(mu for v,mu in ds if d<v<=A)
                    b=sum(mu for v,mu in ds if v<=d or v>A)
                    assert a==(0 if d==A else LA-(LD if d else 0)) and b==int(z==1)-a
                    assert grid(x,W,K*c)[2:]==[z,0]
                    assert (x%(K*c))==(x%K)+K*((x//K)%c)
                    if d:
                        assert z>1
                    if q*c>N:
                        assert z<q
                        checks['strict_overhang']+=1
                        if not pulse(c,K):
                            assert prod([p for p,f in labels])<=(N+1)*(N+1)-1
                            if z>1:
                                assert clipped([p for p,f in labels],N)==0
                                checks['overhang_cancelled']+=1
                                checks['overhang_below_second']+=int(c<r)
                    tag='rank_'+str(size)
                    checks[tag+'_marks']+=1
                    if z==1:
                        checks[tag+'_terminal']+=1
                    if tag not in samples and z>1:
                        samples[tag]=dict(x=x,N=N,W=W,K=K,profile=labels,species=exact_species(labels),
                                          A=A,D=D,c=c,z=z,grid=grid(x,W,K*c),d=d,low=a,high=b)
    anchors,s,controls=static(N,rows)
    return dict(N=N,W=W,H=H,ruler=ruler,anchors=anchors,checks=checks,static=s,controls=controls,samples=samples)


def independent_layers():
    tests=Counter()
    examples={}
    bank=source_bank(1000)
    for x in range(2,30001):
        tags=profile(x,bank)
        S=[p for p,_ in tags]
        N=isqrt(x)
        if len(S)>=2 and N*N<x:
            next_core(x,N,S,tests)
        for A in (6,10,16,30):
            r=x%prod(p for p in bank if p<=A)
            # residue zero means every label strikes
            P=[p for p in bank if p<=A and (r==0 or pulse(p,r))]
            assert P==[p for p in S if p<=A]
            v=clipped(S,A)
            assert v==clipped(P,A)==tier_shape(S,A,isqrt(A))
            tests['subwave_read']+=1
            if P and prod(P)<=A:
                assert not v
                if prod(S)>A:
                    tests['strict_radical_extension']+=1
                    if A not in examples:
                        examples[A]=[x,tags,P]
    return tests,examples


def main():
    trials,example=prism()
    tiers,fixed=independent_layers()
    bank=source_bank(max(SHELLS))
    tiered=json.loads((HERE/'tiered_interval_receipt.json').read_text())
    for f in tiered['constructed']:
        A,D,C=f['A_D_C']
        S=sorted(p for p,_ in f['proth'])
        q,r,c=[p for p,_ in f['proth'][:3]]
        assert f['x']==prod(S) and f['x']==q*r*c*f['z'] and A<min(q,r,c)
        assert grid(f['x'],f['W'],q*r*c)==f['grid']
        assert tier_shape(S,A,isqrt(A))-tier_shape(S,D,isqrt(D))==f['prefix']
        assert clipped(S,D)-clipped(S,A)==f['residual']
        check_lemniscate(f['x'],q*r*c,f['N'])
        trials['constructed_shared_read']+=1
    old=json.loads((HERE/'joint_wave_budget_receipt.json').read_text())
    frames=[]
    for n,known in zip(SHELLS,old['frames'],strict=True):
        row=shell(n,bank)
        c=row['checks']
        assert c['rank_2_terminal']==known['checks']['three'] and c['rank_4_terminal']==known['checks']['five']
        print(n,c,flush=True)
        frames.append(row)
    counts=sum((f['checks'] for f in frames),tiers+trials)
    receipt=dict(all_checks_ok=True,native_operator_receipts=counts,prism=example,
                 radical_examples=fixed,frames=frames)
    (HERE/'static_power_wave_receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    print(counts)


if __name__=='__main__':
    main()
