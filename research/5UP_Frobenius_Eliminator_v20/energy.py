#!/usr/bin/env python3
"""Signed clipped CRT moments; no target-column load accumulation in certificate.
Optional independent audit checks prime complements AFTER certification.
"""
import argparse,csv,math
from collections import Counter
from functools import lru_cache
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def ap(r,m,L,H):
    if H<L:return None
    a=L+(r-L)%m
    if a>H:return None
    n=(H-a)//m+1
    return (a,m if n>1 else 1,a+(n-1)*m)
def count(a):return (a[2]-a[0])//a[1]+1
@lru_cache(maxsize=100000)
def meet(a,b):
    l=max(a[0],b[0]);h=min(a[2],b[2]);m=a[1];n=b[1];g=math.gcd(m,n)
    if l>h or (b[0]-a[0])%g:return None
    k=((b[0]-a[0])//g*pow(m//g,-1,n//g))%(n//g) if n//g>1 else 0
    return ap(a[0]+m*k,m*(n//g),l,h)
def add(out,src,scale=1):
    for a,w in src.items():
        out[a]+=scale*w
        if not out[a]:del out[a]
def union_add(out,a):
    d=Counter({a:1})
    for b,w in out.items():
        if (c:=meet(a,b)) is not None:d[c]-=w
    add(out,d)
def masked(a,screen):
    d=Counter({a:1})
    for b,w in screen.items():
        if (c:=meet(a,b)) is not None:d[c]-=w
    return d

def cross(A,B):
    s=0
    for a,w in A.items():
        for b,v in B.items():
            if (c:=meet(a,b)) is not None:s+=w*v*count(c)
    return s

def moments(A,J):
    S=sum(w*count(a) for a,w in A.items());T=0;ls=list(A.items())
    for i,(a,w) in enumerate(ls):
        T+=w*w*count(a)
        for b,v in ls[:i]:
            if (c:=meet(a,b)) is not None:T+=2*w*v*count(c)
    V=J*T-S*S;assert V>=0
    cap=(S+math.isqrt((J-1)*V))//J
    return S,T,V,cap

def difference(A,J):
    out=Counter()
    for (l,m,u),w in A.items():
        for shift,sgn in ((-1,1),(0,-1)):
            c=ap(l+shift,m,max(0,l+shift),min(J-2,u+shift))
            if c is not None:add(out,{c:sgn*w})
    return out

def discrete_cap(S,T,J,cap):
    if J==1:return S
    cap=min(S,cap)
    while cap*J>=S and cap>=0:
        q,r=divmod(S-cap,J-1)
        if cap*cap+(J-1)*q*q+r*(2*q+1)<=T:break
        cap-=1
    return cap

def cbrt(x):
    c=int(x**(1/3))
    while (c+1)**3<=x:c+=1
    while c**3>x:c-=1
    return c

def split(row,depth):
    E=int(row['E0']);J=int(row['lags'])
    if not depth or J==1:yield dict(row,E0=E,lags=J);return
    k=(J+1)//2
    yield from split(dict(row,E0=E,lags=k),depth-1)
    yield from split(dict(row,E0=E+420*k,lags=J-k),depth-1)

def setup(row,P):
    E=int(row['E0']);J=int(row['lags']);U=E+420*(J-1);z=math.isqrt(U//2)+1;b=(E-3)//z
    Q=P[(P>=z)&(P<=b)];lo=E-int(Q[-1]);hi=U-int(Q[0]);assert lo>U//2 and hi<z**3 and hi-lo<2*z
    products=[]
    for p in P[(P>=z)&(P<=math.isqrt(hi))]:
        p=int(p);l=max(p,(lo+p-1)//p);u=hi//p
        for g in P[np.searchsorted(P,l):np.searchsorted(P,u,side='right')]:products.append(p*int(g))
    return E,J,Q,z,hi,products

def certify(row,P,conductor,block,audit=False,sharp=False):
    E,J,Q,z,hi,products=setup(row,P);cut=cbrt(hi);out=[]
    # G0.4: no two distinct square-activated sources after the dense screen
    # when hi < firstPrime^2 * secondPrime. The final square screen stays intact.
    for k in range(len(P)-1):
        a,b=int(P[k]),int(P[k+1])
        if a*a*b>hi:
            sharp_cut=int(P[k-1]) if k else 1
            break
    else:raise AssertionError('prime horizon incomplete')
    if sharp:cut=sharp_cut

    for r in range(min(conductor,J)):
        e=E+420*r;h=420*conductor;j=(J-1-r)//conductor+1
        F=Q.copy()
        for p in (2,3,5,7,11):
            if h%p==0:F=F[(e-F)%p!=0]
        events=[[] for _ in F];late=[set() for _ in F]
        for p0 in P[P<z]:
            p=int(p0)
            if h%p==0:assert not np.any((e-F)%p==0);continue
            rr=((F-e)*pow(h,-1,p))%p
            for i in np.flatnonzero(rr<j):events[i].append((p,ap(int(rr[i]),p,0,j-1)))
        for x in products:
            delta=x+F-e
            for i in np.flatnonzero((delta>=0)&(delta%h==0)&(delta//h<j)):
                t=int(delta[i]//h);late[i].add((t,1,t))
        totals=Counter();exact_all=Counter()
        for start in range(0,len(F),block):
            raw=Counter();credit=Counter();unabsorbed=Counter();n=min(block,len(F)-start)
            for i in range(start,start+n):
                dense=Counter();tail=[]
                for p,a in events[i]:
                    add(unabsorbed,{a:1})
                    if p<=cut:union_add(dense,a)
                    else:tail.append(a)
                add(raw,dense)
                for a in tail:add(raw,masked(a,dense))
                # For the selected cube-root or G0.4 cutoff the residual
                # square-activated tail is disjoint; keep the pair correction
                # as an audit of that existing theorem.
                for u,a in enumerate(tail):
                    for b in tail[:u]:
                        if (c:=meet(a,b)) is not None:add(credit,masked(c,dense))
                for a in late[i]:
                    add(raw,{a:1});add(unabsorbed,{a:1})
            net=raw.copy();add(net,credit,-1)
            sr,tr,vr,cr=moments(raw,j);sn,tn,vn,cn=moments(net,j)
            sc,tc,vc,cc=moments(credit,j);uc=cross(raw,credit);cov=j*uc-sr*sc
            assert sn==sr-sc and tn==tr-2*uc+tc and vn==vr+vc-2*cov
            dn=discrete_cap(sn,tn,j,cn)
            recovery=unabsorbed.copy();add(recovery,net,-1)
            su,tu,vu,cu=moments(unabsorbed,j);sv,tv,vv,cv=moments(recovery,j)
            cov_full=j*cross(unabsorbed,recovery)-su*sv
            assert vn==vu+vv-2*cov_full and sn==su-sv
            delta=difference(net,j);de=cross(delta,delta)
            coef=(j-1)*j*(2*j-1)//6
            slope_cap=(sn+math.isqrt(coef*de))//j
            totals.update(unabsorbed_S=su,unabsorbed_V=vu,recovery_S=sv,recovery_V=vv,full_covariance=cov_full,delta_energy=de,slope_floor=max(0,n-slope_cap),portfolio_floor=max(0,n-min(dn,slope_cap)))
            totals.update(raw_floor=max(0,n-cr),signed_floor=max(0,n-cn),integer_floor=max(0,n-dn),credit_S=sc,raw_V=vr,credit_V=vc,covariance=cov,net_V=vn,terms=len(net),clusters=1)
            add(exact_all,net)
        rowout=dict(N=row['N'],phase=row['phase'],subframe=row['subframe'],E0=E,lags=J,conductor=conductor,residue=r,child_lags=j,bank=len(F),unconditioned_bank=len(Q),catalog=len(products),cut=cut,sharp_cut=sharp_cut,block=block,**totals)
        if audit:
            vals=[len(F)-sum(w for (l,m,u),w in exact_all.items() if l<=t<=u and (t-l)%m==0) for t in range(j)]
            actual=[]
            for t in range(j):
                x=e+h*t-F;ok=np.ones(len(F),bool)
                for p0 in P[P<=math.isqrt(int(x.max()))]:ok&=x%int(p0)!=0
                actual.append(int(ok.sum()))
            assert vals==actual and min(actual)>=rowout['portfolio_floor']
            if len(F)<=block:
                assert sum((a-b)**2 for a,b in zip(actual,actual[1:]))==rowout['delta_energy'];rowout['audit_min']=min(actual)
        out.append(rowout)
    return out

def main():
    a=argparse.ArgumentParser();a.add_argument('--N',nargs='+',type=int,default=[9,10,11,12,13]);a.add_argument('--depth',type=int,default=1);a.add_argument('--block',type=int,default=64);a.add_argument('--all-families',action='store_true');a.add_argument('--audit',action='store_true');a.add_argument('--sharp',action='store_true');a.add_argument('--out',type=Path,default=HERE/'energy.csv');args=a.parse_args()
    src=list(csv.DictReader((HERE/'v15_cells.csv').open()));out=[]
    for N in args.N:
        P=np.asarray(wave_horizon_primes(2*math.isqrt(3*math.factorial(N)//2)+100),np.int64)
        rows=[r for r in src if int(r['N'])==N]
        if not args.all_families:rows=[min(rows,key=lambda r:int(r['portfolio']))]
        for row in rows:
            for d in range(args.depth+1):
                children=list(split(row,d));assert sum(int(x['lags']) for x in children)==int(row['lags'])
                E0,J0,Q0,z0,hi0,prod0=setup(row,P);end=E0;rr=[]
                for ch in children:
                    E,J,Q,*_=setup(ch,P);assert E==end and np.all(np.isin(Q0,Q));end+=420*J
                    rec=certify(ch,P,11 if int(row['lags'])>=33 else 1,args.block,args.audit,args.sharp)
                    for x in rec:x['depth']=d
                    rr+=rec
                assert end==E0+420*J0
                out+=rr
                print(N,row['phase'],row['subframe'],d,[(k,min(x[k] for x in rr)) for k in ['raw_floor','signed_floor','integer_floor']],flush=True)
                with args.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(out[0]));w.writeheader();w.writerows(out)
if __name__=='__main__':main()
