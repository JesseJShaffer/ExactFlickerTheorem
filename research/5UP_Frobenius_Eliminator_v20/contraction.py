#!/usr/bin/env python3
"""v15: clipped CRT contraction; masks select finite groups, CRT independently proves them.
No upper prime labels used for selection. Source-clock guard as in v14. One CPU.
"""
import argparse, csv, math, time
from pathlib import Path
from functools import lru_cache
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
PHASES=(12,146,4,6,8,10)
# Progressions (r,m), m=0 singleton. Canonical residues are nonnegative.
def norm(r,m,J):
    if m:r%=m
    if r>=J:return None
    return (r,m if m and r+m<J else 0)
def size(c,J):
    r,m=c; return 1+(J-1-r)//m if m else 1
def contains(c,t):
    r,m=c;return t==r if not m else t%m==r
@lru_cache(maxsize=200000)
def meet(c,d,J):
    r,m=c;s,n=d
    if not m:return c if contains(d,r) else None
    if not n:return d if contains(c,s) else None
    g=math.gcd(m,n)
    if (s-r)%g:return None
    b=n//g
    j=0 if b==1 else ((s-r)//g*pow(m//g,-1,b))%b
    return norm(r+m*j,m*b,J)
def reduce_cover(C):
    short=sorted({c for c in C if c[1]},key=lambda c:c[1]); keep=[]
    for r,m in short:
        if not any(m%n==0 and r%n==s for s,n in keep):keep.append((r,m))
    single={r for r,m in C if m==0}
    return tuple(keep)+tuple((r,0) for r in sorted(single) if not any(contains(c,r) for c in keep))
def intersection(C,D,J):
    cs={r for r,m in C if not m};ds={r for r,m in D if not m}
    cp=[c for c in C if c[1]];dp=[c for c in D if c[1]]
    out={(r,0) for r in cs&ds}
    out.update((r,0) for r in cs if any(contains(c,r) for c in dp))
    out.update((r,0) for r in ds if any(contains(c,r) for c in cp))
    for c in cp:
        for d in dp:
            v=meet(c,d,J)
            if v is not None:out.add(v)
    return reduce_cover(out)
def mask(C,J):
    v=0
    for r,m in C:
        if not m:v|=1<<r
        else:
            for t in range(r,J,m):v|=1<<t
    return v

def pack(masks,Q,allowed):
    unused=[i for i in range(len(Q)) if masks[i]&allowed!=allowed]
    groups=[]
    while unused:
        R=allowed;G=[]
        while R and unused:
            k=min(range(len(unused)),key=lambda k:(masks[unused[k]]&R).bit_count())
            i=unused[k];v=R&masks[i]
            if v==R:break
            unused.pop(k);G.append(i);R=v
        if R:break
        groups.append(G)
    return groups

def certify(groups,C,J,initial):
    # Upper bound from progression sum; cap by previous upper count, since intersections nest.
    stats=[];used=set()
    for group in groups:
        assert not used.intersection(group);used.update(group)
        R=(initial,);b=size(initial,J);trace=[b];nodes=1
        for i in group:
            R=intersection(R,C[i],J);nodes+=len(R)
            b=min(b,sum(size(c,J) for c in R));trace.append(b)
        assert not R and b==0
        stats.append((len(group),nodes,trace))
    return stats

def make(E,h,J,P):
    E1=E+h*(J-1);z=math.isqrt(E1//2)+1;b=(E-3)//z
    Q=P[(P>=z)&(P<=b)];lo=E-int(Q[-1]);hi=E1-int(Q[0]);D=hi-lo
    assert D<2*z and z**3>hi and 2*int(Q[-1])<=E//2 and lo>E1//2
    raw=[set() for _ in Q]; early=P[P<z]
    locked=np.zeros(len(Q),bool)
    for p0 in early:
        p=int(p0)
        if h%p==0:locked|=(E-Q)%p==0;continue
        t=((Q-E)*pow(h,-1,p))%p
        for i in np.flatnonzero((t<J)&~locked):
            r=int(t[i]);raw[i].add((r,p if r+p<J else 0))
    for i,a0 in enumerate(Q):
        a=int(a0)
        if locked[i]:raw[i]={(0,1)};continue
        assert h%a
        v=norm((-E*pow(h,-1,a))%a,a,J)
        if v is not None:raw[i].add(v)
    pairs=[]
    for p0 in P[(P>=z)&(P<=math.isqrt(hi))]:
        p=int(p0);l=max(p,(lo+p-1)//p);u=hi//p
        for g0 in P[np.searchsorted(P,l):np.searchsorted(P,u,side='right')]:
            g=int(g0);x=p*g;pairs.append((p,g,x))
            n=x+Q-E;ok=(n>=0)&(n%h==0)&(n//h<J)&~locked
            for i in np.flatnonzero(ok):raw[i].add((int(n[i]//h),0))
    assert len({p for p,g,x in pairs}|{g for p,g,x in pairs})==sum(1+(p!=g) for p,g,x in pairs)
    C=[reduce_cover(c) for c in raw]
    return Q,C,z,pairs,D

def run(N,E,kind,phase,P,audit):
    h=420;J=max(2,math.isqrt(E//2)//h+1);Q,C,z,pairs,D=make(E,h,J,P)
    ms=[mask(c,J) for c in C];full=(1<<J)-1
    root=pack(ms,Q,full);st=certify(root,C,J,norm(0,1,J))
    # Split on 11 only when each child retains >=3 lags. Groups can vary across children.
    m=11 if J>=33 else 1;children=[]; allstats=[];records=[]
    for r in range(m):
        c=norm(r,m,J)
        if c is None:continue
        G=pack(ms,Q,mask((c,),J));ss=certify(G,C,J,c)
        children.append(len(G));allstats+=ss
        for j,(group,(k,n,tr)) in enumerate(zip(G,ss)):
            records.append(dict(N=N,subframe=kind,phase=phase,E0=E,conductor=m,residue=r,group=j,donors=';'.join(str(int(Q[i])) for i in group),upper_trace=';'.join(map(str,tr)),nodes=n))
    floor=max(len(root),min(children))
    actual=-1
    if audit:
        # Independent audit on selected lag endpoints and midpoint, not every lag at 13!.
        for t in sorted({0,J//2,J-1}):
            e=E+h*t;x=e-Q;safe=(e%Q!=0)
            for p in P[P<=math.isqrt(e)]:safe &= (x%p!=0)|(x==p)
            assert np.array_equal(safe,np.array([not ((v>>t)&1) for v in ms]))
        actual=min(sum(not ((v>>t)&1) for v in ms) for t in range(J))
        assert floor<=actual
    row=dict(N=N,subframe=kind,phase=phase,E0=E,lags=J,bank=len(Q),z=z,width=D,catalog=len(pairs),root_groups=len(root),conductor=m,child_min=min(children),child_max=max(children),portfolio=floor,clock_terms=sum(map(len,C)),root_nodes=sum(s[1] for s in st),child_nodes=sum(s[1] for s in allstats),max_group=max([s[0] for s in allstats+st],default=0),exact_mask_min=actual)
    return row,records

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10,11,12,13]);ap.add_argument('--phases',nargs='+',type=int,default=PHASES);ap.add_argument('--subframes',nargs='+',type=int,default=[1,2]);ap.add_argument('--no-audit',action='store_true');ap.add_argument('--out-dir',type=Path,default=HERE);args=ap.parse_args();args.out_dir.mkdir(exist_ok=True,parents=True)
    rows=[];records=[]
    for N in args.N:
        H=math.factorial(N);P=np.array(wave_horizon_primes(2*math.isqrt(3*H//2)+100),np.int64)
        for kind in args.subframes:
            l,u=(H+2,5*H//4) if kind==1 else (5*H//4+2,3*H//2);mid=(l+u)//2
            for phase in args.phases:
                E=mid+(phase-mid)%420;r,c=run(N,E,kind,phase,P,not args.no_audit);rows.append(r);records+=c
                print(N,kind,phase,r['lags'],r['root_groups'],r['child_min'],r['exact_mask_min'],flush=True)
                for name,data in [('cells.csv',rows),('groups.csv',records)]:
                    with (args.out_dir/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
if __name__=='__main__':main()
