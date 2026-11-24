#!/usr/bin/env python3
"""J1 fixed-phase capacity via disjoint P-ven cofactor transport.
No upper prime bitmap in construction; optional independent audit.
"""
import argparse,csv,math,time
from collections import Counter
from pathlib import Path
import numpy as np

def spf(n):
    s=np.arange(n+1,dtype=np.int32)
    for p in range(2,math.isqrt(n)+1):
        if s[p]==p:
            a=s[p*p::p];a[a>p]=p
    return s

def gap_hist(x,step):
    x=[int(v)//step for v in x]
    return Counter(x[j]-x[i] for i in range(len(x)) for j in range(i+1,len(x)))

def refine_gaps(aa,m,p,h,e0,keys,counts,v,limit):
    """Bound number of matching sources from their positive pair separations.
    Skipping large cells is safe: retain their original cardinality cap."""
    if limit<=1:return v
    step=p*h
    codes=(aa%p)*h+aa%h
    order=np.argsort(codes,kind='stable');a_sorted=aa[order]
    starts=np.r_[0,np.cumsum(counts)]
    b=p*m;bc=(e0-b)%h;cache={}
    for i in np.flatnonzero(v>=2):
        if counts[i]>limit:continue
        r=int(keys[i]%h)
        if r not in cache:
            y=b[bc==r];cache[r]=gap_hist(y,step) if len(y)<=limit else None
        by=cache[r]
        if by is None:continue
        ax=gap_hist(a_sorted[starts[i]:starts[i+1]],step)
        d=sum(min(n,by.get(g,0)) for g,n in ax.items())
        v[i]=min(int(v[i]),(1+math.isqrt(1+8*d))//2)
    return v

def capacity(F,e0,e1,h,p,small,tiles,gap_limit=0):
    L=(e1-e0)//h+1; assert math.gcd(p,h)==1
    if not len(F):return 0,0,np.zeros(h,dtype=np.int64)
    u=np.arange(p,dtype=np.int64);t=((u-e0)*pow(h,-1,p))%p
    last=t+p*((L-1-t)//p);end=e0+h*last
    a=F[(t[F%p]<L)&(F<=end[F%p]-p*p)]
    if not len(a):return 0,0,np.zeros(h,dtype=np.int64)
    residues=np.unique(F%h);nr=len(residues)
    raw=np.bincount(a%p,minlength=p);best=int(raw.max());cellbest=None
    for nt in tiles:
        edges=np.array([int(F[0])+(int(F[-1])+1-int(F[0]))*i//nt for i in range(nt+1)],dtype=np.int64);caps=np.zeros(p,dtype=np.int64); cell=np.zeros((p,nr),dtype=np.int64)
        for l,r in zip(edges[:-1],edges[1:]):
            aa=a[(a>=l)&(a<r)]
            if not len(aa):continue
            lo=max(p,(e0-r+1+p-1)//p);hi=(e1-l)//p
            if hi<lo:continue
            assert hi<len(small)
            m=np.arange(lo,hi+1,dtype=np.int64);m=m[small[m]>=p]
            upper=np.bincount((e0-p*m)%h,minlength=h)
            k,c=np.unique((aa%p)*h+aa%h,return_counts=True)
            v=np.minimum(c,upper[k%h]);v=refine_gaps(aa,m,p,h,e0,k,c,v,gap_limit);np.add.at(caps,k//h,v);cell[k//h,np.searchsorted(residues,k%h)]+=v
        assert np.all(caps<=raw)
        best=min(best,int(caps.max()));cm=cell.max(axis=0);cellbest=cm if cellbest is None else np.minimum(cellbest,cm)
    full=np.zeros(h,dtype=np.int64);full[residues]=cellbest
    return int(raw.max()),best,full

def run(N,h,phases,tiles,audit,gap_limit=0):
    H=math.factorial(N);D=H//N;s=spf((H+2)//2)
    B=np.flatnonzero(s==np.arange(len(s)));B=B[(B>D)&(B%2==1)].astype(np.int64)
    Q=math.isqrt(H-1);ps=[int(p) for p in np.flatnonzero(s[:Q+1]==np.arange(Q+1)) if p>2]
    assert h%210==0 and h>0
    rows=[];details=[]
    for e0 in range(H+2,min(H+D+1,H+2+h),2):
        phase=e0%h
        if phases is not None and e0%210 not in phases:continue
        L=(H+D-e0)//h+1;e1=e0+h*(L-1)
        F=B.copy();i=0
        for p in ps:
            if h%p or e0-int(B[-1])<p*p:break
            F=F[(e0-F)%p!=0];i+=1
        caps=[(p,*capacity(F,e0,e1,h,p,s,tiles,gap_limit)) for p in ps[i:]]
        raw=sum(x[1] for x in caps);cap=sum(x[2] for x in caps)
        cellcap=sum((x[3] for x in caps),np.zeros(h,dtype=np.int64));cellreserve=int(np.maximum(np.bincount(F%h,minlength=h)-cellcap,0).sum())
        row=dict(N=N,H=H,stride=h,phase=int(phase),E0=e0,E1=e1,lags=L,bank=len(F),independent_margin=len(F)-raw,cofactor_margin=len(F)-cap,improvement=raw-cap,cell_reserve=cellreserve,best_margin=max(len(F)-cap,cellreserve),actual_min='')
        rows.append(row);details.extend(dict(N=N,stride=h,phase=int(phase),owner=p,raw_capacity=r,cofactor_capacity=c) for p,r,c,_ in caps)
    if audit:
        upper=spf(H);prime=(upper==np.arange(len(upper)));prime[:2]=False
        for row in rows:
            v=min(int(np.count_nonzero(prime[e-B])) for e in range(row['E0'],row['E1']+1,h))
            row['actual_min']=v;assert row['best_margin']<=v
    print(N,h,len(rows),'raw',min(r['independent_margin'] for r in rows),'cofactor',min(r['cofactor_margin'] for r in rows),'cert',sum(r['cofactor_margin']>0 for r in rows),'cellcert',sum(r['cell_reserve']>0 for r in rows),'bestcert',sum(r['best_margin']>0 for r in rows),'lags',sum(r['lags'] for r in rows),flush=True)
    return rows,details

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--factorials',nargs='+',type=int,default=[8,9]);ap.add_argument('--strides',nargs='+',type=int,default=[210]);ap.add_argument('--phases',nargs='+',type=int);ap.add_argument('--tiles',nargs='+',type=int,default=[1,4]);ap.add_argument('--audit',action='store_true');ap.add_argument('--gap-limit',type=int,default=0);ap.add_argument('--out',type=Path,default=Path('worst_case_results'));a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True);rows=[];details=[];t=time.monotonic()
    for N in a.factorials:
        for h in a.strides:
            r,d=run(N,h,a.phases,a.tiles,a.audit,a.gap_limit);rows+=r;details+=d
            for name,data in [('phase_bounds',rows),('owner_bounds',details)]:
                with (a.out/(name+'.csv')).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
    print('seconds',time.monotonic()-t)
if __name__=='__main__':main()
