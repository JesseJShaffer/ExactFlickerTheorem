#!/usr/bin/env python3
"""Exact source crossing and ordered forest envelopes on the prior J1 test clip.
Native lower prime source; independent sieve only for optional final audit.
No claim of uniform positivity. Integer arrays and clipped square guards.
"""
import argparse, csv, math, runpy, time
from pathlib import Path
from itertools import combinations
import numpy as np
R=(1,5,7,11)
HERE=Path(__file__).parent

def write(path, rows):
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def source_audit():
    rows=[];checks=0
    for p in [5,7,11,13,17,19,23,29,31,37,41,43]:
        for e in range(1,5):
            m=p**e; phases=[(-r*pow(12,-1,m))%m for r in R]
            for c in range(1,145):
                n,r=divmod(c,12);v,w=divmod(m*c,12)
                assert (v,w)==(m*n+m*r//12,m*r%12);checks+=1
            for r,t in zip(R,phases):
                assert (12*t+r)%m==0;checks+=1
            rows.append(dict(p=p,e=e,m=m,rail_order=' '.join(str(m*r%12) for r in R),phase_R1=phases[0],phase_R5=phases[1],phase_R7=phases[2],phase_R11=phases[3]))
    for a in range(1,21):
        u,v=12*a-1,12*a+1
        for c in range(1,145):
            n,r=divmod(c,12)
            if r not in R:continue
            assert v*c//12-u*c//12==2*n+1
            assert v*c%12+u*c%12==12
            assert (v*c)**2-(u*c)**2==48*a*c*c;checks+=3
        # crossing period: u and v are coprime (odd, difference 2)
        for r in R:
            t=(-r*pow(12,-1,u*v))%(u*v)
            assert (12*t+r)%u==0 and (12*t+r)%v==0;checks+=1
    # affine reflection, full four-rail coupling and quotient carry
    for E in range(24,240,2):
        K,t=divmod(E,12)
        for r in R:
            s=(t-r)%12;c=(r+s)//12
            for n in range(K):
                b=E-(12*n+r)
                assert b==12*(K-n-c)+s;checks+=1
    return rows,checks

def sieve(n):
    a=np.ones(n+1,dtype=bool);a[:2]=False
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=False
    return a

def counts(F,E,m,guard,H):
    keys=np.sort((F%m)*H+F);base=(E%m)*H
    return np.searchsorted(keys,base+np.clip(E-guard,-1,H-1),side='right')-np.searchsorted(keys,base,side='left')

def branch(F,E,ps,H,lookback=4):
    # Each raw channel is a moving diagonal t ↦ E(t)-a mod p.
    # For each p select a parent edge to an earlier channel, independently at each lag.
    vals=[counts(F,E,p,p*p,H) for p in ps];zero=np.zeros(len(E),dtype=np.int64)
    U=sum(vals,zero.copy());path=zero.copy();star=zero.copy();ordered=zero.copy();pair_adj=0;pair_savings=[];multi=zero.copy()
    cache={}
    def edge(i,j):
        k=(i,j)
        if k not in cache:
            p,q=ps[i],ps[j];cache[k]=counts(F,E,p*q,max(p*p,q*q),H)
        return cache[k]
    for j in range(1,len(ps)):
        path+=edge(j-1,j);star+=edge(0,j)
        inds=sorted(set([0]+list(range(max(0,j-lookback),j))))
        best=np.maximum.reduce([edge(i,j) for i in inds]);ordered+=best
        # Earlier-anchor union credit: second-order inclusion-exclusion on
        # intersections with S_j. Every selected family is a subset of prior sources.
        anchors=list(range(min(j,2)))
        for a,b in combinations(anchors,2):
            pp,qq,rr=ps[a],ps[b],ps[j]
            triple=counts(F,E,pp*qq*rr,max(pp*pp,qq*qq,rr*rr),H)
            best=np.maximum(best,edge(a,j)+edge(b,j)-triple)
        multi+=best
    for i in range(0,len(ps),2):
        pair_adj+=int((vals[i]+vals[i+1]-edge(i,i+1)).max()) if i+1<len(ps) else int(vals[i].max())
    independent=sum(int(v.max()) for v in vals)
    for i,j in cache:
        saving=int(vals[i].max()+vals[j].max()-(vals[i]+vals[j]-cache[i,j]).max())
        pair_savings.append((saving,i,j))
    used=set();saving=0
    for v,i,j in sorted(pair_savings,reverse=True):
        if v>0 and i not in used and j not in used:
            saving+=v;used.update([i,j])
    old=U-np.maximum(path,star);new=U-ordered;union=U-multi
    assert np.all(union<=new) and np.all(new<=old) and np.all(union>=0)
    return dict(independent=len(F)-independent,adjacent_pair=len(F)-pair_adj,selected_pair=max(len(F)-pair_adj,len(F)-independent+saving),sync=len(F)-int(U.max()),old_forest=len(F)-int(old.max()),ordered_forest=len(F)-int(new.max()),multi_anchor=len(F)-int(union.max()),edge_count=len(cache)),len(F)-union

def run(N, phases, audit, lookback):
    H=math.factorial(N);D=H//N
    src=runpy.run_path(str(HERE/'native_v07_reference.py'))
    primes=np.asarray(src['wave_horizon_primes']((H+2)//2),dtype=np.int64)
    B=primes[(primes>D)&(primes%2==1)];ps=[int(p) for p in primes if 2<p<=math.isqrt(H-1)]
    rows=[];tests=[]
    for e0 in range(H+2,min(H+D+1,H+212),2):
        if phases and e0%210 not in phases:continue
        E=np.arange(e0,H+D+1,210,dtype=np.int64);F=B.copy();z=0
        for p in ps:
            if 210%p or E[0]-B[-1]<p*p:break
            F=F[(E[0]-F)%p!=0];z+=1
        d,lb=branch(F,E,ps[z:],H,lookback)
        row=dict(N=N,phase=e0%210,E0=e0,E1=int(E[-1]),lags=len(E),bank=len(F),**d,actual_min='')
        rows.append(row);tests.append((row,E,lb))
    if audit:
        ref=sieve(H);assert np.array_equal(np.flatnonzero(ref[:(H+2)//2+1]),primes)
        for row,E,lb in tests:
            W=np.array([np.count_nonzero(ref[e-B]) for e in E]);assert np.all(lb<=W);row['actual_min']=int(W.min())
            for k in ('independent','adjacent_pair','selected_pair','sync','old_forest','ordered_forest','multi_anchor'):assert row[k]<=row['actual_min']
    print(N,len(rows),[(k,min(r[k] for r in rows),sum(r[k]>0 for r in rows)) for k in ('independent','adjacent_pair','selected_pair','sync','old_forest','ordered_forest','multi_anchor')],flush=True)
    return rows

def main():
    a=argparse.ArgumentParser();a.add_argument('--factorials',nargs='+',type=int,default=[8,9]);a.add_argument('--phases',nargs='+',type=int);a.add_argument('--lookback',type=int,default=4);a.add_argument('--prospective-only',action='store_true');a.add_argument('--out',type=Path,default=HERE);args=a.parse_args();assert all(8<=n<=10 for n in args.factorials);assert args.lookback>=1;args.out.mkdir(parents=True,exist_ok=True)
    t=time.monotonic();r,c=source_audit();write(args.out/'source_phases.csv',r);print('algebra checks',c,flush=True);rows=[]
    for n in args.factorials:
        rows+=run(n,args.phases,not args.prospective_only,args.lookback);write(args.out/'branch_bounds.csv',rows)
    print('seconds',time.monotonic()-t,flush=True)
if __name__=='__main__':main()
