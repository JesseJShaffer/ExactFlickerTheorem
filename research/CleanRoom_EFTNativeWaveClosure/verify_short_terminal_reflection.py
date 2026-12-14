#!/usr/bin/env python3
"""Exact short terminal projection and common reciprocal debits on physical Flicker rows."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
import json
from verify_prime_shadow_balance import (
    HERE, SHELLS, SCALE, anchor_for_shell, clipped, convolve_shifts, cutoff,
    exact_species, grid, logs, measure, paired_faces, profile, profile_from_flicker,
    proper_flicker_rows, pulse, read, shift_axes, signed_divisors, source_bank, ticks)
from verify_vaughan_factor_axes import finite_gates


def stencil(S, C):
    # Independent coefficient recurrence on the active labels.
    dct={1:1}
    for p in S:
        old=list(dct.items())
        for d,c in old:
            if p*d<=C:
                assert p*d not in dct
                dct[p*d]=-c
    return dct


def pivot(N, S, p):
    return sum(stencil([t for t in S if t!=p], N//p).values())


def debit(N,S,stats):
    D=pivot(N,S,S[-1])
    F=clipped(S,N)
    assert F==(-2*D if len(S)%2 else 0)
    r=S[-1]
    C=N//r
    small=[p for p in S[:-1] if p<=C]
    m=len(small)
    if len(S)==5:
        short=[(p,q) for p,q in combinations(S[:-1],2) if p*q<=C]
        assert len(short)<=1 and bool(short)==(S[2]*S[3]>N)
        if short:
            assert m==2 and F==0
            stats['quintet_low_pair']+=1
        else:
            assert F==2*(m-1)
        assert (F>0)==(S[2]*S[3]<=N and r*S[1]<=N)
        assert F==sum(t[-1] for t in paired_faces(N,S))
        stats['quintet_score_'+str(F)]+=1
    if len(S)>3 and S[-2]*S[-3]>N:
        assert F==0
    if m==0:
        assert D==1
    # On every odd support each pivot gives the very same signed answer.
    # Taking only the negative part of the best label needs no parity gate.
    veto=min(0,D)
    if veto<0:
        pivots=[pivot(N,S,p) for p in S]
        assert len(S)%2==0 or all(t==D for t in pivots)
        veto=min(0,max(pivots))
        if len(S)%2==0:
            stats['even_negative_gpf']+=1
            stats['even_all_negative']+=int(veto<0)
            stats['even_equal_negative']+=int(len(set(pivots))==1)
    assert veto<=min(0,-F//2)
    return F,m,veto


def price_vector(T,short):
    # One coordinate per physical prime label. Valid for EVERY additive price.
    z={p:0 for p in T}
    for d,c in short.items():
        for p in T:
            z[p]+=c*(1-2*pulse(p,d))
    B=isqrt(prod(T))
    for p in T:
        assert z[p]==2*clipped([a for a in T if a!=p],B)-clipped(T,B)
        assert z[p]*sum(short.values())==int(len(T)==1)
        if len(T)%2:
            assert z[p]==int(len(T)==1)
    return z


def synthetic():
    c=Counter()
    P=(2,3,5,7,11,13,17,19,23,29,31,37)
    for k in range(1,1+len(P)):
        for S in combinations(P,k):
            x=prod(S)
            N=isqrt(x)
            short=stencil(S,N)
            z=price_vector(S,short)
            c['center_rank_'+str(k)]+=1
            if k>=3 and S[-1]<=N:
                debit(N,S,c)
            if k%2==0 and any(z.values()):
                c['even_leak']+=1
    return c


def frame(N,bank,idx):
    W,H,_,ruler,_=anchor_for_shell(N)
    pref=[0]
    for v in convolve_shifts(shift_axes(N,H,ruler[0])):
        pref.append(pref[-1]+v)
    den=H*pref[-1]
    stats=Counter()
    example={}
    amounts=defaultdict(Counter)
    th=ticks(N)
    cuts={e:cutoff(N,Q(e,1000)) for e in (54,80,200,380,480,560,995,1002,3952)}
    _,_,accept=finite_gates(N)
    chosen=set()
    for x,S in proper_flicker_rows(N,bank).items():
        if len(S)<3 or prod(S)!=x:
            continue
        h=x-N*N
        wt=pref[min(h,len(pref)-1)]-pref[min(max(0,h-H),len(pref)-1)]
        if wt==0:
            continue
        stats['rows']+=1
        if stats['rows']%193==1:
            assert profile_from_flicker(x,S)==profile(x,bank)==[(p,1) for p in S]
            stats['independent']+=1
        F,m,veto=debit(N,S,stats)
        D=-F//2
        if S[0]>cuts[54] and not (F>0 and (S[0]>cuts[380] or S[1]>cuts[480])):
            A=prod(p for p in S if p>cuts[80])
            lam=Q(49,50) if S[0]<=cuts[80] else Q(359,360)
            floor=lam*D if m==0 else D
            cash=lam if m==0 and len(S) in (3,5) else 0
            assert cash+veto<=floor<=D
            # Log price is additive, preserving identical atom keys across both formulas.
            if D or veto:
                for p in S:
                    if p<=cuts[80]:
                        continue
                    amounts['retained'][p]+=wt*F
                    amounts['floor'][p]+=Q(wt*floor,2)
                    amounts['pivot_floor'][p]+=Q(wt*(cash+veto),2)
                    amounts['debit' if D<0 else 'credit'][p]+=Q(wt*floor,2)
                    if D<0 and len(S)==5:
                        amounts['quintet_m'+str(m)][p]+=Q(wt*D,2)
        for size in (2,4):
            for sub in combinations(S,size):
                q,r=sub[:2]
                K=prod(sub)
                if size==2:
                    if not (cuts[54]<q<=cuts[560] and N<K and K*r<=N*N and K*K*K*q<=cuts[3952]):
                        continue
                elif not (cuts[80]<q<=cuts[200] and K//q<=cuts[995] and K>cuts[1002]):
                    continue
                T=[p for p in S if p not in sub]
                u=x//K
                B=isqrt(u)
                assert grid(x,W,K)==[x//W,x%W,u,0] and sub[-1]<u<=N
                i=1000+bisect_right(th,K)-1
                assert 1000<=i<1280
                mult=Q(wt*1000,2000-i)*(Q(24,25) if q<=cuts[80] else 1)
                lab=str(size+1)
                stats['K'+lab+'_rank'+str(len(T))]+=1
                short=stencil(T,B)
                z=price_vector(T,short)
                assert all(-F*z[p]==2*int(len(T)==1) for p in T)
                if len(T)==1:
                    assert x not in chosen and S[-1]==u and m==0 and D==1
                    chosen.add(x)
                    assert S[0]>cuts[54]
                    marked=prod(a for a in S if a>cuts[80])
                    rate=Q(49,50) if S[0]<=cuts[80] else Q(359,360)
                    assert 2*mult*logs(u)[0]>=wt*rate*logs(marked)[1]
                    amounts[lab+'_terminal'][u]+=mult
                if len(T)%2==0:
                    assert F==0
                    for p in T:
                        amounts['even_unprojected'][p]+=mult*z[p]
                    continue
                # Only terms on the short side of the terminal are generated.
                heavy=[(a,s) for a,s in signed_divisors(sub) if a*a>K]
                assert len(heavy)*2==(1<<size)
                assert all(a==K or a<=N for a,s in heavy)
                dual=0
                for d,c in short.items():
                    M=K*d
                    addr=grid(x,W,M)
                    assert addr==[x//W,x%W,u//d,0] and u//d>B and M*M<=K*x
                    assert pulse(M,x)
                    for a,s in heavy:
                        if a*d<=N:
                            dual-=s*c
                            assert pulse(a*d,x)
                    ok=accept(K//q,M,True)
                    tag='axis_in' if ok else 'axis_out'
                    stats[tag]+=1
                    for p in T:
                        term=mult*c*(1-2*pulse(p,d))
                        amounts['projected_'+lab][p]+=term
                        amounts[tag][p]+=term
                    if d>1 or len(T)==1:
                        example.setdefault(lab+'_'+tag+'_rank'+str(len(T)),dict(
                            x=x,W=W,K=K,sub=sub,T=T,d=d,M=M,grid=addr,sign=c,prices=z,
                            species=exact_species(profile_from_flicker(x,S)),F=F))
                assert dual==D
                if size==2:
                    assert D==clipped(T,N//r)
    for lab in ('3','5'):
        diff=amounts['projected_'+lab].copy()
        diff.subtract(amounts[lab+'_terminal'])
        assert all(t==0 for t in diff.values())
    values={k:measure(v,den) for k,v in amounts.items()}
    old=read('prime_shadow_balance')['frames'][idx]
    jold=read('joint_wave_budget')['frames'][idx]
    assert N==jold['N']==old['N']
    for lab in ('3','5'):
        assert values[lab+'_terminal']==old['amounts'][lab+'_terminal']
    a,b=values['retained']
    l,h=jold['direct_ticks']['retained']
    assert max(a,l)<=min(b,h)
    return dict(N=N,W=W,H=H,ruler=ruler,examples=example,stats=stats,ticks=values)


def main():
    stats=synthetic()
    bank=source_bank(max(SHELLS))
    frames=[]
    for idx,N in enumerate(SHELLS):
        f=frame(N,bank,idx)
        print(N,f['stats'],f['ticks'],flush=True)
        frames.append(f)
        stats.update(f['stats'])
    ops={key:stats[key] for key in ('rows','independent','axis_in','axis_out',
                                      'quintet_low_pair','even_negative_gpf')}
    result=dict(all_checks_ok=True,native_operator_receipts=ops,totals=stats,frames=frames,scale=SCALE)
    (HERE/'short_terminal_reflection_receipt.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
