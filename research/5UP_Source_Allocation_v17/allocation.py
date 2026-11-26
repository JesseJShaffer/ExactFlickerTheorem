#!/usr/bin/env python3
"""Guarded source-event allocation. No upper prime labels, no success masks used to choose groups.
Event sets use compact bit encoding of clipped source clocks; moments are incidence/intersection counts.
Dense prefix charged once per donor, external single-hit sources charged once per source.
Raw sparse tail remains an upper bound unless roughness rules out overlap.
"""
import argparse,csv,math,time
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def cube_root(x):
    k=int(round(x**(1/3)))
    while (k+1)**3<=x:k+=1
    while k**3>x:k-=1
    return k

def clock(r,p,J):
    return (1<<r) if r<J<=r+p else sum(1<<t for t in range(r,J,p))

def moments(events,J):
    """Sum of label incidences and unordered pair incidences. Group identical event sets.
    This counts intersections, not the true number of failed donors in a column.
    """
    c=Counter(x for x in events if x); items=list(c.items());s=sum(v*x.bit_count() for x,v in items)
    # Transposed incidence accumulation is algebraically identical to sum of pair overlaps.
    # No max over lag loads is taken; only the first and second aggregate moments.
    freq=Counter()
    for x,v in items:
        while x:
            bit=x&-x;freq[bit]+=v;x-=bit
    s2=sum(v*(v-1)//2 for v in freq.values())
    T=s+2*s2;V=J*T-s*s;assert V>=0
    center=(s+math.isqrt((J-1)*V))//J
    basic=min(s,(1+math.isqrt(1+8*s2))//2)
    return s,s2,center,basic

def setup(E,J,P):
    h=420;E1=E+h*(J-1);z=math.isqrt(E1//2)+1;b=(E-3)//z
    Q=P[(P>=z)&(P<=b)];lo=E-int(Q[-1]);hi=E1-int(Q[0]);assert hi-lo<2*z and z**3>hi and lo>E1//2 and 2*int(Q[-1])<=E//2
    raw=[[] for _ in Q];locked=np.zeros(len(Q),bool);late=[0]*len(Q);prim=[0]*len(Q)
    for p0 in P[P<z]:
        p=int(p0)
        if h%p==0:locked|=(E-Q)%p==0;continue
        t=((Q-E)*pow(h,-1,p))%p
        for i in np.flatnonzero((t<J)&~locked):raw[i].append((p,clock(int(t[i]),p,J)))
    for i,a0 in enumerate(Q):
        a=int(a0);assert h%a
        if not locked[i]:prim[i]=clock((-E*pow(h,-1,a))%a,a,J)
    pairs=[]
    for p0 in P[(P>=z)&(P<=math.isqrt(hi))]:
        p=int(p0);l=max(p,(lo+p-1)//p);u=hi//p
        for g0 in P[np.searchsorted(P,l):np.searchsorted(P,u,side='right')]:
            g=int(g0);x=p*g;pairs.append((p,g,x));n=x+Q-E;ok=(n>=0)&(n%h==0)&(n//h<J)&~locked
            for i in np.flatnonzero(ok):late[i]|=1<<int(n[i]//h)
    return Q,raw,prim,late,locked,z,hi,len(pairs)

def group(ids,events,late,child,J,cuts,span):
    # Classify single-hit sources by exact simultaneous phase overlap.
    allsrc={};shared=set()
    for i in ids:
        for p,m in events[i]:
            old=allsrc.get(p,0)
            if old&m:shared.add(p)
            allsrc[p]=old|m
    result=[]
    for cut in cuts:
        dense=[];tail_shared=[];tail_single={};other=[]
        for i in ids:
            prefix=0
            for p,m in events[i]:
                if p<=cut:prefix|=m
                else:
                    m&=~prefix
                    if not m:continue
                    if p in shared:tail_shared.append(m)
                    else:tail_single[p]=tail_single.get(p,0)|m
            if prefix:dense.append(prefix)
            # Primitive clock is redundant: if a|E and E-a>a, the complement is composite.
            # Every such complement is early-struck or in the UNFILTERED rough product catalog.
            extra=late[i]&child&~prefix
            if extra:other.append(extra)
        K=dense+tail_shared+other;H=list(tail_single.values());N=len(ids)
        sk,s2k,kmax,kbasic=moments(K,J);sh,s2h,hmax,hbasic=moments(H,J)
        ss,s2,center,basic=moments(K+H,J)
        r=max(0,N-min(kmax,kbasic))
        first_ok=r>0 and sh<r
        second_ok=r>=2 and s2h<r*(r-1)//2
        distinct_floor=max(0,N-min(kmax,kbasic)-min(hmax,hbasic))
        result.append(dict(n=N,span=span,cut=cut,shared=len(shared),single=len(H),K_labels=len(K),H1=sh,H2=s2h,K1=sk,K2=s2k,r=r,source_moment=int(first_ok or second_ok),separate=distinct_floor,basic=max(0,N-basic),center=max(0,N-center),coupled=max(0,N-min(center,basic)),S1=ss,S2=s2,center_cap=center))
    return result

def run(row,P,blocks,cuts,condition_on=None):
    E=int(row['E0']);J=int(row['lags']);Q,raw,prim,late,locked,z,hi,cat=setup(E,J,P);m=(11 if J>=33 else 1) if condition_on is None else condition_on
    result=[];cutoffs=[cube_root(hi) if c=='cube' else int(c) for c in cuts]
    for r in range(min(m,J)):
        child=clock(r,m,J);j=child.bit_count();ix=[i for i,a in enumerate(Q) if not locked[i] and (m==1 or (E+420*r-int(a))%m!=0)]
        events={i:[(p,k) for p,mask in raw[i] if (k:=mask&child)] for i in ix}
        for b in blocks:
            total=[Counter() for _ in cuts];count=0;maxspan=0
            for start in range(0,len(ix),b):
                ids=ix[start:start+b];span=int(Q[ids[-1]]-Q[ids[0]]);maxspan=max(maxspan,span)
                vs=group(ids,events,late,child,j,cutoffs,span);count+=1
                for totals,v in zip(total,vs):
                    for k in ['separate','basic','center','coupled','source_moment','single','shared','S1','S2','H1','H2','K1','K2']:totals[k]+=v[k]
            for c,cutoff,totals in zip(cuts,cutoffs,total):
                result.append(dict(N=row['N'],subframe=row['subframe'],phase=row['phase'],E0=E,J=J,conductor=m,residue=r,child_lags=j,bank=len(ix),block=b,cut=c,cutoff=cutoff,groups=count,max_span=maxspan,catalog=cat,**totals))
    return result

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10,11,12,13]);ap.add_argument('--phases',nargs='+',type=int,default=[12,146,4,6,8,10]);ap.add_argument('--subframes',nargs='+',type=int,default=[1,2]);ap.add_argument('--blocks',nargs='+',type=int,default=[16,64,100000]);ap.add_argument('--cuts',nargs='+',default=['31','97','cube']);ap.add_argument('--out',type=Path,default=HERE/'allocation.csv');args=ap.parse_args()
    src=list(csv.DictReader((HERE/'v15_cells.csv').open()));out=[]
    for N in args.N:
        P=np.array(wave_horizon_primes(2*math.isqrt(3*math.factorial(N)//2)+100),np.int64)
        for row in src:
            if int(row['N'])!=N or int(row['phase']) not in args.phases or int(row['subframe']) not in args.subframes:continue
            rec=run(row,P,args.blocks,args.cuts);out+=rec;by={}
            for r in rec:by[r['residue']]=max(by.get(r['residue'],0),r['coupled'])
            print(N,row['subframe'],row['phase'],'floor',min(by.values()),flush=True)
            with args.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
if __name__=='__main__':main()
