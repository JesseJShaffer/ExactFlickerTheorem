#!/usr/bin/env python3
"""Symbolic branch envelope: condition on active/nonresonant sources.
No upper-prime bitmap or joint lag evaluation. Integer weights and phase buckets.
"""
import argparse, math, csv,time
from pathlib import Path
import numpy as np
from credit import symmetric_cap
from native_v07_reference import wave_horizon_primes

def extrema(F,E0,h,L,m,g,primes,lower):
    """Only reachable phase residues with every listed source nonresonant.
    Count using the monotone square-onset clip at a branch endpoint."""
    end=E0+h*(L-1); X=F[F<=(E0 if lower else end)-g]
    period=m//math.gcd(m,h); R=(E0+h*np.arange(min(L,period),dtype=np.int64))%m
    for p in primes:R=R[R%p!=0]
    if not len(R):return 0
    # sparse histogram. Missing phase => zero lower bound.
    if lower and len(R)>len(X):return 0
    a,c=np.unique(X%m,return_counts=True);j=np.searchsorted(a,R);v=np.zeros(len(R),dtype=np.int64)
    ok=j<len(a);ok[ok]&=a[j[ok]]==R[ok];v[ok]=c[j[ok]]
    return int(v.min() if lower else v.max())

def blackout_floor(E0,h,L,ps,edges,total):
    # Edges have nonnegative scaled credit. A resonant vertex deletes its incident edges.
    # Exact maximum lost guaranteed edge credit over all feasible resonance subsets.
    adj={i:0 for i,j,w in edges}|{j:0 for i,j,w in edges}
    weights=[w for i,j,w in edges]
    for k,(i,j,w) in enumerate(edges):adj[i]|=1<<k;adj[j]|=1<<k
    # Each product is coprime to h in this experiment.
    eligible=[i for i in adj if (-E0*pow(h,-1,ps[i]))%ps[i]<L]
    def mass(bits):
        v=0
        while bits:
            low=bits&-bits;v+=weights[low.bit_length()-1];bits^=low
        return v
    eligible.sort(key=lambda i:mass(adj[i]),reverse=True)
    best=0;nodes=0;bestset=[]
    def dfs(start,prod,mask,loss,chosen):
        nonlocal best,nodes,bestset
        nodes+=1
        if loss>best:best=loss;bestset=list(chosen)
        for k in range(start,len(eligible)):
            i=eligible[k];q=ps[i];new=prod*q
            if new>E0+h*(L-1):continue
            # Physical quotient and common lag retained. Nonempty iff first lag < L.
            t=(-E0*pow(h,-1,new))%new
            if t>=L:continue
            add=adj[i]&~mask
            if add:dfs(k+1,new,mask|adj[i],loss+mass(add),chosen+[q])
    dfs(0,1,0,0,[])
    return total-best,best,nodes,' '.join(map(str,bestset))

def branch(F,E0,h,L,ps,B):
    R=0;prod=1
    for p in ps:
        if prod*p>B:break
        prod*=p;R+=1
    D=math.lcm(*range(1,max(2,R)+1));A=[extrema(F,E0,h,L,p,p*p,[p],False) for p in ps]
    incidents=[0]*len(ps);total=0;edges=0;edge_list=[]
    for j,q in enumerate(ps):
        if not A[j]:continue
        for i,p in enumerate(ps[:j]):
            if not A[i] or p*q>B:continue
            # if the reachable nonresonant phase count is large, extrema is still bounded by a single modulus.
            c=extrema(F,E0,h,L,p*q,q*q,[p,q],True)
            if not c:continue
            w=2*D//symmetric_cap(B,ps,p,q);v=c*w;total+=v;incidents[i]+=v;incidents[j]+=v;edges+=1;edge_list.append((i,j,v))
    # Missing active p costs D*A[p] raw, and can lose at most its incident credit.
    # Double counting lost edges in this correction is safe (upper bound).
    loss=sum(max(0,c-D*a) for c,a in zip(incidents,A));N=D*(len(F)-sum(A))+total-loss
    floor,lost,nodes,blackout=blackout_floor(E0,h,L,ps,edge_list,total)
    return dict(scale=D,Rcap=R,compulsory_credit_scaled=floor,max_blackout_scaled=lost,blackout_nodes=nodes,blackout_sources=blackout,raw_upper=sum(A),conditional_credit_scaled=total,positive_edges=edges,loss_adjustment_scaled=loss,raw_independent_margin=len(F)-sum(A),resonance_margin=-((-N)//D))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[8,9]);ap.add_argument('--phases',nargs='+',type=int,default=[2,4,10,32,54,92,146,206]);ap.add_argument('--mode',choices=['legacy','full'],default='legacy');ap.add_argument('--out',type=Path,default=Path('resonance.csv'));args=ap.parse_args();rows=[];t=time.monotonic()
    for N in args.N:
        H=math.factorial(N);delta=H//N if args.mode=='legacy' else H//2;lo,hi=(delta+1,(H+2)//2) if args.mode=='legacy' else (H//2+1,3*H//4);pp=np.array(wave_horizon_primes(hi),dtype=np.int64);F0=pp[(pp>=lo)&(pp>=5)];B=H+delta-int(F0[0]);ps=[int(p) for p in pp if 7<p<=math.isqrt(B)];assert int(F0.min())>max(ps)
        for E0 in range(H+2,H+422,2):
            if E0%210 not in args.phases:continue
            F=F0.copy()
            for p in (3,5,7):F=F[(E0-F)%p!=0]
            L=(H+delta-E0)//420+1
            v=branch(F,E0,420,L,ps,B);rows.append(dict(N=N,mode=args.mode,phase=E0%420,family=E0%12,lags=L,bank=len(F),**v))
        rr=[x for x in rows if x['N']==N];print(N,args.mode,'min',min(x['resonance_margin'] for x in rr),'raw',min(x['raw_independent_margin'] for x in rr),'certs',sum(x['resonance_margin']>0 for x in rr),'conditional credit min',min(x['conditional_credit_scaled']/x['scale'] for x in rr),'time',round(time.monotonic()-t,2),flush=True)
        with args.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
