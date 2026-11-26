#!/usr/bin/env python3
"""Powered owner catalog and offset-clipped caps. Native generator, no upper-prime
bitmap in producer. The direct witness comparison is performed after certification.
"""
import csv, math, argparse, time
from pathlib import Path
from functools import lru_cache
import numpy as np
from native_v07_reference import wave_horizon_primes
from v8_reference import orbit,hist,build_weights,floor_occ
HERE=Path(__file__).parent

def row_species(f):
    R=S=C=1;k=B=l=j=shared=0;D=T=1
    for p,e in f:
        cb=min(e%2,e//2);lin=e%2-cb;sq=e//2-cb
        R*=p**lin; S*=p**sq; C*=p**cb;k+=lin; B+=sq;l+=cb;j+=int(sq>0);shared+=int(sq>0)*cb
        D*=p**(e%2);T*=p**(e//2)
    assert R*S*S*C**3==D*T*T and D==R*C and T==S*C
    a=k+B+2*l;b=k+l+int(B+l>0)
    assert a==sum((e+1)//2 for p,e in f) and b==sum(e%2 for p,e in f)+int(T>1)
    typ=('PS_UNIT' if k==B==l==0 else ('PS_PA' if k==1 else 'PS_PB') if B==l==0 else 'PS_SQ' if k==l==0 else 'PS_C' if k==B==0 else 'PS_P_SQ' if l==0 else 'PS_P_C' if B==0 else 'PS_SQ_C' if k==0 else 'PS_P_SQ_C')
    return R,S,C,D,T,k,B,l,j,shared,a,b,typ

# Unique sorted-factor continuation, includes unit cofactor. Each product<=hi,
# every prime factor from supplied old alphabet. No upper primality query.
def cofactors(P,i,hi):
    yield 1,()
    for j in range(i,len(P)):
        p=P[j]
        if p>hi:break
        v=p;e=1
        while v<=hi:
            for c,f in cofactors(P,j+1,hi//v):yield v*c,((p,e),)+f
            if v>hi//p:break
            v*=p;e+=1

def catalog(P,p,lo,hi):
    i=P.index(p)+1;v=p;e=1
    out=[]
    while v<=hi:
        for c,f in cofactors(P,i,hi//v):
            b=v*c
            if b<lo or b<p*p:continue
            f=((p,e),)+f
            R,S,C,D,T,k,B,l,j,shared,ra,rb,sp=row_species(f)
            out.append((b,e,D,T,ra,rb,sp,c))
        if v>hi//p:break
        v*=p;e+=1
    out.sort();assert len({r[0] for r in out})==len(out)
    return out

def squarefree_kernels(P,i,hi):
    yield 1
    for j in range(i,len(P)):
        p=P[j]
        if p>hi:break
        for d in squarefree_kernels(P,j+1,hi//p):yield p*d

def root_phase_counts(P,lo,hi,q,res):
    # Independent square-absorber projection: each rough powered x=D*T^2
    # has unique squarefree kernel D and root T>=11. Exact arithmetic floor
    # counts on root tracks, no list of physical upper composite coordinates.
    out=np.zeros(q,dtype=np.int64);ph=np.arange(q,dtype=np.int64)
    wheel=[r for r in range(420) if all(r%p for p in (2,3,5,7))]
    for D in squarefree_kernels(P,P.index(7)+1,hi//121):
        tl=max(11,math.isqrt((lo-1)//D)+1);th=math.isqrt(hi//D)
        if tl>th:continue
        for r in wheel:
            if D*r*r%420 not in res:continue
            a=(tl-r+419)//420;b=(th-r)//420
            if a>b:continue
            n=(b-ph)//q-(a-1-ph)//q
            v=D*((420*ph+r)%q)**2%q
            np.add.at(out,v,n)
    return out

def window_cap(x,D):
    if not len(x):return 0
    x=np.asarray(x,dtype=np.int64)
    return int((np.searchsorted(x,x+D,side='right')-np.arange(len(x))).max())

def top_cap(F,W,p,z,k):
    # Largest k nonnegative weights in each residue class, no target-lag scan.
    out=np.zeros((len(z),W.shape[1]),dtype=np.int64)
    for r in np.unique(z):
        a=W[F%p==r]
        if len(a):out[z==r]=np.sort(a,axis=0)[-k:].sum(axis=0) if k else 0
    return out

def transfer(F,W,E,h,L,ps,caps=None):
    total=W.sum(axis=0);end=E+h*(L-1);ps=[p for p in ps if p*p<=end-int(F[0])]
    if not ps:return total
    def cap(v,p,z):
        if caps is None:return v
        return np.minimum(v,top_cap(F,W,p,z%p,caps[p]))
    if len(ps)==1:
        p=ps[0];z,t=orbit(E,h,L,p);return total-cap(hist(F,W,p,z,t-p*p),p,z).max(axis=0)
    p,r=ps[:2];m=p*r;z,t=orbit(E,h,L,m)
    v=cap(hist(F,W,p,z%p,t-p*p),p,z)+cap(hist(F,W,r,z%r,t-r*r)-hist(F,W,m,z,t-r*r),r,z)
    order=np.argsort(z);states=z[order];v=v[order]
    for j in range(2,len(ps)):
        p,r,s=ps[j-2:j+1];m=p*r*s;z,t=orbit(E,h,L,m);guard=t-s*s
        old=z%(p*r);new=z%(r*s);oi=np.searchsorted(states,old);assert np.array_equal(states[oi],old)
        d=hist(F,W,s,z%s,guard)-hist(F,W,p*s,z%(p*s),guard)-hist(F,W,r*s,z%(r*s),guard)+hist(F,W,m,z,guard)
        assert np.all(d>=0)
        d=cap(d,s,z)
        states,inv=np.unique(new,return_inverse=True);nv=np.full((len(states),W.shape[1]),-10**15,dtype=np.int64);np.maximum.at(nv,inv,v[oi]+d);v=nv
    return total-v.max(axis=0)

def run(N,phase,kind,depth):
    H=math.factorial(N);P=wave_horizon_primes(H-1);Pnp=np.asarray(P);q=P[np.searchsorted(Pnp,math.isqrt(H-1),side='right')-1];ps=[p for p in P if 7<p<=q];ef,ee=(H+2,5*H//4) if kind=='old1' else (5*H//4+2,3*H//2)
    E=ef+(phase-ef)%420;L=(ee-E)//420+1
    # Catalog bounds entire subframe; exact offsets clipped anew per leaf.
    C={p:catalog(P,p,H//4,H-1) for p in ps};out=[];aud=[]
    cuts=[(L*i//2**depth,L*(i+1)//2**depth) for i in range(2**depth)]
    for i,j in cuts:
        e=E+420*i;end=E+420*(j-1);F=Pnp[(Pnp>=max(H//4+1,end-H+1,q+1))&(Pnp<=e//2)]
        for p in (3,5,7):F=F[(e-F)%p!=0]
        lo=e-int(F[-1]);hi=end-int(F[0]);D=int(F[-1]-F[0]);res=set(map(int,(e-F)%420));caps={};linear_caps={};pow_events=[];all_pow=[];powered=linear=0;stats=[]
        for p in ps:
            rows=[r for r in C[p] if lo<=r[0]<=hi and r[0]%420 in res]
            x=[r[0] for r in rows];c0=window_cap(x,D)
            # Exact owner exponent partition; powered pseudo clock (T>1) and
            # square-free linear species (T=1). Both independent safe caps.
            cs=window_cap([r[0] for r in rows if r[3]==1],D)
            cp=window_cap([r[0] for r in rows if r[3]>1],D)
            sq=window_cap([r[0] for r in rows if r[2]==1],D)
            mix=window_cap([r[0] for r in rows if r[3]>1 and r[2]>1],D)
            assert c0<=cs+cp and cp<=sq+mix
            caps[p]=c0;linear_caps[p]=cs;powered+=cp;linear+=cs
            all_pow.extend(r for r in rows if r[3]>1)
            if p<q:pow_events.extend(r for r in rows if r[3]>1)
            stats.append((p,c0,cs,cp,sq,mix,len(rows)))
        hq,packet,weights=build_weights(F,q);W=weights[F%q];old=transfer(F,W,e,420,j-i,ps[:-1]);new=transfer(F,W,e,420,j-i,ps[:-1],caps)
        assert np.all(new>=old)
        def result(S,cap=False):
            occ=[floor_occ(int(s),(hq[:,None]*weights)[:,k]) for k,s in enumerate(S)];z,t=orbit(e,420,j-i,q);v=hist(F,W,q,z,t-q*q)
            if cap:v=np.minimum(v,top_cap(F,W,q,z%q,caps[q]))
            wmax=W.max(axis=0);final=max((int(s)+int(w)-1)//int(w) for s,w in zip(S-v.max(axis=0),wmax) if w>0)
            return max(occ[0],occ[1],occ[2],sum(occ[3:])),final
        o,of=result(old);n,nf=result(new,True)
        # Second, disjoint population certificate: squarefree first-owner
        # debit + powered square-absorber support. No upper-prime comparison.
        linear_mass=transfer(F,W,e,420,j-i,ps[:-1],linear_caps)
        root_counts=root_phase_counts(P,lo,hi,q,res)
        assert np.array_equal(root_counts,np.bincount([r[0]%q for r in all_pow],minlength=q))
        power_caps=np.zeros(q,dtype=np.int64)
        pow_by_bin={}
        for r in pow_events:pow_by_bin.setdefault(r[0]%q,[]).append(r[0])
        for u,x in pow_by_bin.items():power_caps[u]=window_cap(sorted(x),D)
        assert np.all(power_caps<=root_counts)
        z,_=orbit(e,420,j-i,q);u=np.arange(q,dtype=np.int64)
        physical=np.minimum(hq[None,:],power_caps[(z[:,None]-u[None,:])%q])
        pow_total_cap=window_cap(sorted(r[0] for r in pow_events),D)
        power_mass=np.minimum(physical@weights,pow_total_cap*W.max(axis=0)).max(axis=0)
        split_mass=linear_mass-power_mass
        s_rank,s_floor=result(split_mass,True)
        n=max(n,s_rank);nf=max(nf,s_floor)
        row=dict(N=N,carrier=kind,phase=phase,depth=depth,E0=e,E1=end,lags=j-i,q=q,bank=len(F),linear_catalog_cap=linear,powered_catalog_cap=powered,owner_catalog_cap=sum(caps.values()),old_rank=o,old_floor=of,new_rank=n,new_floor=nf,split_rank=s_rank,split_floor=s_floor,powered_phase_support=len(pow_by_bin),pure_square_phase_support=len({r[0]%q for r in pow_events if r[2]==1}),powered_global_cap=pow_total_cap,root_projected_mass=int(root_counts.sum()),root_projected_support=int(np.count_nonzero(root_counts)))
        # Audit after prospective result: exact owner catalogs disjoint and
        # each owner loss capped; native P-A only for final truth.
        truth=set(P);mn=10**9;mr=10**9;mx=0
        owner={r[0]:p for p in ps for r in C[p]};assert len(owner)==sum(map(len,C.values()))
        for Et in range(e,end+1,420):
            b=Et-F;vals=np.array([owner.get(int(x),0) for x in b]);keep=(vals==0)|(vals==q);assert all(int(x) in truth for x in b[vals==0]);assert all(int(x) not in truth for x in b[vals!=0]);
            for p,c in zip(*np.unique(vals[vals>0],return_counts=True)):assert c<=caps[p]
            mn=min(mn,int((vals==0).sum()));mr=min(mr,len(np.unique(F[keep]%q)))
        assert nf<=mn and n<=mr and s_floor<=mn and s_rank<=mr
        row.update(actual_floor=mn,actual_rank=mr);out.append(row);aud.extend(dict(N=N,carrier=kind,phase=phase,E0=e,p=p,cap=c,linear=lin,powered=powr,pure_square=sq,mixed_power=mix,catalog_rows=ct) for p,c,lin,powr,sq,mix,ct in stats)
    print(N,kind,phase,'depth',depth,'old/new rank',min(r['old_rank'] for r in out),min(r['new_rank'] for r in out),'old/new floor',min(r['old_floor'] for r in out),min(r['new_floor'] for r in out),flush=True)
    return out,aud

def write(path,rows):
    with open(path,'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--N',nargs='+',type=int,default=[8,9]);a.add_argument('--phases',nargs='+',type=int,default=[10,146]);a.add_argument('--depth',type=int,default=0);a.add_argument('--carriers',nargs='+',default=['old1','old2']);args=a.parse_args();rows=[];aud=[]
    for n in args.N:
        for k in args.carriers:
            for p in args.phases:
                r,s=run(n,p,k,args.depth);rows+=r;aud+=s;write(HERE/'bounds.csv',rows);write(HERE/'source_caps.csv',aud)
