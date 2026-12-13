#!/usr/bin/env python3
"""Read the nonzero quadratic weight on one previously uncharged early strike."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse,profile,exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SHELLS
from verify_reciprocal_least_pair_balance import paired_faces
from verify_reserved_label import SCALE,allowed,ceiling,log_ratio,prices,slope_loss,subsets
from verify_simplex_reuse import price
from verify_stationary_shift_frontier import convolve_shifts,shift_axes
from verify_tiered_interval import clipped
from verify_vaughan_factor_axes import cutoff,logarithms

HERE=Path(__file__).resolve().parent
MINIMA=(80,100,120,140,160,180,200,210)


def phi(s):
    return prod(p-1 for p in s)


@lru_cache(maxsize=None)
def mask(cfg):
    b,h,t,y,cap=cfg
    head=frozenset(source_bank(cap))
    family={s for s in subsets(head) if allowed(s,*cfg) is not None}
    G=sum(Q(1,phi(s)) for s in family)
    w={s:(1-2*(len(s)%2))*Q(prod(s),phi(s))*
       sum(Q(1,phi(r-s)) for r in family if s<=r)/G for s in family}
    assert w[frozenset()]==1
    return head,family,G,w


def singleton(cfg,p):
    head,family,G,w=mask(cfg)
    assert p in head
    linked={s for s in family if p not in s and s|{p} in family}
    trapped={s for s in family if p not in s and s|{p} not in family}
    assert len(trapped)+2*len(linked)==len(family)
    assert all(prod(s)*p<=cfg[0]*cfg[1]*cfg[1] for s in linked)
    A=1+w.get(frozenset([p]),0)
    W=sum(Q(1,phi(s)) for s in trapped)
    assert 0<=A<=1 and A==W/G
    if p>max(cfg[0],cfg[1]*cfg[1]):
        assert A==1
    return A*A


def controls():
    out=Counter()
    for cfg in ((2,1,1,1,5),(7,3,2,2,11),(13,4,2,2,13),(19,4,2,2,17),(27,5,2,2,19)):
        P,F,G,w=mask(cfg)
        for S in subsets(P):
            # Every strike pattern has a physical representative on the primorial.
            u=prod(S)
            A=sum(z for s,z in w.items() if pulse(prod(s),u))
            other=sum(Q(1-2*(len(s&S)%2),phi(s-S)) for s in F)/G
            assert other==A
            out['patterns']+=1
            if not S:
                assert A==1
            if len(S)==1:
                p=next(iter(S))
                assert singleton(cfg,p)==A*A
                out['early_hits']+=1
                out['zero']+=int(A==0)
                out['fractional']+=int(0<A<1)
                out['unit']+=int(A==1)
    assert min(out[k] for k in ('zero','fractional','unit'))>0
    return out


def lower_panels():
    minima=[Q(1)]*len(MINIMA)
    indices=[None]*len(MINIMA)
    for k in range(-2000,3001):
        lo=Q(40000+k,50000)
        hi=lo+Q(2,50000)
        v,h=ceiling-hi,(lo-slope_loss)/4
        g=prices(lo,hi)[2]
        assert v>=2*h and g>0
        for i,j in enumerate(MINIMA):
            r=Q(j,1000)
            a=Q(1) if r>v else max(0,1-(v+2*h-r)/g)
            if a*a<minima[i]:
                minima[i]=a*a
                indices[i]=k
    assert all(x>0 for x in minima)
    return [[p,k,int(z*SCALE)] for p,k,z in zip(MINIMA,indices,minima,strict=True)]


def frame(N,bank,table,previous):
    W,H,_,ruler,_=anchor_for_shell(N)
    axes=shift_axes(N,H,ruler[0])
    pref=[0]
    for w in convolve_shifts(axes):
        pref.append(pref[-1]+w)
    den=H*pref[-1]
    _,ex=logarithms(N)
    _,ex1=logarithms(N+1)
    cuts={a:cutoff(N,Q(a,1000)) for a in (*MINIMA,215,380,480,860)}
    def axis(a):
        lo,hi=ex(a)
        assert (50000*lo)//1==(50000*hi)//1
        return (50000*lo)//1
    def floor_at(t):
        i=1
        while ex(i+1)[1]<=t:
            i+=1
        assert ex(i)[1]<=t<ex(i+1)[0]
        return i
    def pair_price(a,b):
        y,z=[[50*t-20 for t in ex1(p)] for p in (a,b)]
        for h in (y,z):
            assert ((h[0]+1)*10)//1==((h[1]+1)*10)//1
        return price(y[1],z[1],5),price(y[0],z[0],5)
    stats=Counter()
    samples={}
    totals=[Q(0)]*4
    for x,S in proper_flicker_rows(N,bank).items():
        if len(S)<5 or len(S)%2==0 or prod(S)!=x:
            continue
        q,r=S[:2]
        if not (cuts[80]<q<=cuts[215]<r<=cuts[480]):
            continue
        f=clipped(S,N)
        if f<=0:
            continue
        assert f==sum(v[-1] for v in paired_faces(N,S))
        a=x-N*N
        wt=pref[min(a,len(pref)-1)]-pref[max(0,min(a-H,len(pref)-1))]
        if not wt:
            continue
        hits=[Q(0)]*4
        for i,j in combinations(S[1:],2):
            m=i*j
            if i<=cuts[380] or m>cuts[860]:
                continue
            low,high=pair_price(i,j)
            if not high:
                continue
            t=Q(axis(i)+axis(j),50000)
            assert Q(76,100)<=t<=Q(86,100)
            B,H0=floor_at(ceiling-t-Q(2,50000)),floor_at((t-slope_loss)/4)
            cfg=(B,H0,1,1,cuts[215])
            P,F,G,weights=mask(cfg)
            u=x//m
            assert grid(x,W,m)[2:]==[u,0] and {p for p in P if pulse(p,u)}=={q}
            value=singleton(cfg,q)
            A=sum(z for d,z in weights.items() if pulse(prod(d),u))
            assert A*A==value and not any(pulse(p,u) for p in P-{q})
            assert profile(x,bank)==[(p,1) for p in S]
            key,_,lower=max(row for row in table if q>cuts[row[0]])
            limit=Q(lower,SCALE)
            stats['mask_reads']+=1
            stats['nonzero']+=int(bool(value))
            stats['nontrivial']+=int(0<value<1)
            stats['below_limit_comparator']+=int(value<limit)
            for e,tick in enumerate((low,high)):
                hits[e]+=Q(3,5)*tick*value
                hits[e+2]+=Q(3,5)*tick*limit
            tag='fractional' if 0<value<1 else ('zero' if not value else 'unit')
            samples.setdefault(tag,dict(x=x,labels=S,species=exact_species([(p,1) for p in S]),
                m=m,grid=grid(x,W,m),q=q,profile_grid=grid(x,W,m*q),cfg=cfg,G=str(G),
                price=[str(low),str(high)],square=str(value),score=f,alpha=key))
        if not hits[1]:
            continue
        stats['new_rows']+=1
        assert min(hits)>=0 and hits[0]<=hits[1] and hits[2]<=hits[3]
        logx=log_ratio(x,1)
        for k,v in enumerate(hits):
            totals[k]+=wt*min(f,v)*logx[k%2]
    def enclose(k):
        return [totals[k]//den,-(-totals[k+1]//den)]
    extra=enclose(0)
    assert previous['N']==N and previous['H']==H
    adjusted=[previous['joint_ticks'][0]+extra[0]//4,previous['joint_ticks'][1]-(-extra[1]//4)]
    return dict(N=N,W=W,H=H,ruler=ruler,stats=stats,samples=samples,actual=extra,
        limiting_comparator_only=enclose(2),previous=previous['joint_ticks'],adjusted=adjusted)


def main():
    stats=controls()
    table=lower_panels()
    stats['panels']=5001
    old=json.loads((HERE/'joint_wave_budget_receipt.json').read_text())
    frames=[]
    bank=source_bank(max(SHELLS))
    for N,o in zip(SHELLS,old['frames'],strict=True):
        f=frame(N,bank,table,o)
        frames.append(f)
        stats.update(f['stats'])
        print(N,f['stats'],f['actual'],f['adjusted'],flush=True)
    data=dict(all_checks_ok=True,native_operator_receipts=stats,singleton_floors=table,
              frames=frames,units=SCALE)
    (HERE/'mask_boundary_receipt.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
