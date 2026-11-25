#!/usr/bin/env python3
"""Fixed contiguous prime clusters, clipped CRT only; no lag masks or upper prime labels.
Finite sufficient moment certificates, not all-scale closure."""
import argparse,csv,math
from pathlib import Path
from collections import Counter
from itertools import combinations
import numpy as np
from contraction import make,norm,size,intersection,contains
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def bound(C,J):return sum(size(c,J) for c in C)

def cluster(Q,C,ix,b,c,J):
    groups=[]; terminal=nodes=span=0
    for start in range(0,len(ix),b):
        ids=ix[start:start+b];R=(c,);cap=size(c,J);single=False
        span=max(span,int(Q[ids[-1]]-Q[ids[0]]))
        for i in ids:
            R=intersection(R,C[i],J);nodes+=len(R);cap=min(cap,bound(R,J))
            if not R:
                terminal+=single;break
            single|=all(m==0 for r,m in R)
        groups.append((len(ids),R,cap))
    return groups,terminal,nodes,span

def moments(G,J):
    S1=sum(v for _,_,v in G)
    singles=[(set(r for r,m in R),v) for _,R,v in G if R and all(m==0 for r,m in R)]
    other=[(R,v) for _,R,v in G if any(m for r,m in R)]
    freq=Counter(t for S,v in singles for t in S)
    S2=sum(n*(n-1)//2 for n in freq.values())
    for R,v in other:
        for S,w in singles:S2+=min(v,w,sum(any(contains(c,t) for c in R) for t in S))
    for (R,v),(S,w) in combinations(other,2):S2+=min(v,w,bound(intersection(R,S,J),J))
    B=len(G);fail=min(B,S1,(1+math.isqrt(1+8*S2))//2)
    return S1,S2,B-fail,sum(b*v for b,R,v in G)

def moment_k(n,J,b,C):
    if C>=n:return None
    s=1
    while n*J-C>=(n-C)*(1<<s):s+=1
    return b*s if b*s<=n else None

def run(row,P,bs,phase_mod):
    N=int(row['N']);E=int(row['E0']);J=int(row['lags']);h=420
    Q,C,z,pairs,D=make(E,h,J,P);out=[];m=phase_mod if J>=33 else 1
    for r in range(m):
        c=norm(r,m,J)
        if c is None:continue
        j=size(c,J);ok=np.ones(len(Q),bool)
        for p in P[P<z]:
            if (h*m)%int(p)==0:ok&=(E+h*r-Q)%p!=0
        ix=np.flatnonzero(ok);n=len(ix)
        if not n:continue
        for b in bs:
            G,terminal,nodes,span=cluster(Q,C,ix,b,c,J);S1,S2,floor,W=moments(G,J)
            k=moment_k(n,j,max(g[0] for g in G),W)
            out.append(dict(N=N,subframe=row['subframe'],phase=row['phase'],E0=E,J=J,conductor=m,residue=r,child_lags=j,n=n,block_size=b,blocks=len(G),S1=S1,S2=S2,empty_blocks=sum(not R for _,R,_ in G),floor=floor,weighted_failure=W,jensen_k=k or '',terminal_extinctions=terminal,nodes=nodes,max_span=span))
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10,11,12,13]);ap.add_argument('--phases',nargs='+',type=int,default=[12,146,4,6,8,10]);ap.add_argument('--subframes',nargs='+',type=int,default=[1,2]);ap.add_argument('--blocks',nargs='+',type=int,default=[8,16,32,64]);ap.add_argument('--phase-mod',type=int,default=11);ap.add_argument('--out',type=Path,default=HERE/'clusters.csv');args=ap.parse_args()
    src=list(csv.DictReader((HERE/'v15_cells.csv').open()));out=[]
    for N in args.N:
        P=np.array(wave_horizon_primes(2*math.isqrt(3*math.factorial(N)//2)+100),np.int64)
        for row in src:
            if int(row['N'])!=N or int(row['phase']) not in args.phases or int(row['subframe']) not in args.subframes:continue
            rec=run(row,P,args.blocks,args.phase_mod);out+=rec
            by={}
            for r in rec:by[r['residue']]=max(by.get(r['residue'],0),r['floor'])
            print(N,row['subframe'],row['phase'],'floor',min(by.values()),'moments',sum(bool(r['jensen_k']) for r in rec),'rows',len(rec),flush=True)
            with args.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
if __name__=='__main__':main()
