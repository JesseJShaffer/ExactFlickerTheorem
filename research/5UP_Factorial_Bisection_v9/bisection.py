#!/usr/bin/env python3
"""V9: exact factorial target bisection, clipped joint-source allocation bounds.
Prospective calculation uses only native lower prime bank, exact congruence/guard
and finite-set upper bounds. Independent owner/primality audit after certificates.
"""
import argparse,csv,math,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
from v8_reference import transfer,floor_occ,build_weights,orbit,hist
HERE=Path(__file__).parent

def write(name,rows):
    with (HERE/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def allocate(edges,caps):
    """Maximum capacitated bipartite matching, donor -> source. Each donor unit.
    Source copies are abstract capacities, not physical prime hits."""
    offsets=np.r_[0,np.cumsum(caps)]
    adj=[[k for j in js for k in range(int(offsets[j]),int(offsets[j+1]))] for js in edges]
    match={}
    def augment(i,seen):
        for k in adj[i]:
            if k in seen:continue
            seen.add(k)
            if k not in match or augment(match[k],seen):match[k]=i;return True
        return False
    return sum(augment(i,set()) for i in sorted(range(len(adj)),key=lambda i:len(adj[i])))

def source_allocation(F,E,h,L,ps,q):
    """For each future bin, exact source max hit and reachability on clipped lag.
    Matching permits incompatible lags, hence upper bounds simultaneous loss."""
    P=np.asarray(ps,dtype=np.int64)
    inv=np.asarray([pow(h,-1,int(p)) for p in P],dtype=np.int64)
    if not len(P):return len(np.unique(F%q)),len(F),0,0,0
    phases=((F[:,None]-E)*inv[None,:])%P[None,:]
    last=phases+((L-1-phases)//P[None,:])*P[None,:]
    eligible=(last>=0)&(E+h*last-F[:,None]>=P[None,:]**2)
    protected=mass=singleton=hall_extra=raw_only=0
    for u in np.unique(F%q):
        inds=np.flatnonzero(F%q==u); mask=eligible[inds]; n=len(inds)
        free=int((~mask.any(axis=1)).sum());raw_only+=int(free>0)
        if n==1:
            protected+=int(free>0);mass+=free;singleton+=1;continue
        # Any full allocation uses these exact source-bin max capacities.
        active=np.flatnonzero(mask.any(axis=0)); caps=[]
        for j in active:
            ph=phases[inds[mask[:,j]],j]
            cap=int(np.unique(ph,return_counts=True)[1].max());caps.append(cap)
            if 2*int(P[j])*q>int(F[inds[-1]]-F[inds[0]]):assert cap<=1
        edges=[np.flatnonzero(row[active]).tolist() for row in mask]
        loss=allocate(edges,caps);res=n-loss
        assert res>=free
        mass+=res;protected+=int(res>0);hall_extra+=int(res>0 and free==0)
    return protected,mass,raw_only,hall_extra,singleton

def make_bank(P,H,E,end,q):
    lo=max(H//4+1,end-H+1,q+1);hi=min(H-1,E//2)
    F=P[(P>=lo)&(P<=hi)]
    for p in (3,5,7):F=F[(E-F)%p!=0]
    assert len(F) and F[0]>q and F[-1]<=E//2 and end-F[0]<H
    return F,lo,hi

def certificate(F,E,L,ps,q):
    hq,pack,weights=build_weights(F,q);W=weights[F%q];S=transfer(F,W,E,420,L,ps)
    caps=hq[:,None]*weights
    occ=[floor_occ(int(s),caps[:,i]) for i,s in enumerate(S)]
    rank=max(occ[0],occ[1],occ[2],sum(occ[3:]))
    z,t=orbit(E,420,L,q);final_caps=hist(F,W,q,z,t-q*q).max(axis=0)
    maxw=W.max(axis=0);final_lb=max((int(v)+int(w)-1)//int(w) for v,w in zip(S-final_caps,maxw) if w>0)
    return rank,final_lb,int(S[0])

def test(N,kind,phase,depth,alloc):
    H=math.factorial(N);ef,ee=(H+2,5*H//4) if kind=='old1' else (5*H//4+2,3*H//2)
    E=ef+(phase-ef)%420;L=(ee-E)//420+1;end=E+420*(L-1)
    P=np.asarray(wave_horizon_primes(H-1),dtype=np.int64); q=int(P[np.searchsorted(P,math.isqrt(H-1),side='right')-1]);ps=[int(p) for p in P if 7<p<q]
    # Old fixed v7 bank for apples-to-apples comparison.
    a,b=(H//4+1,H//2) if kind=='old1' else (H//2+1,5*H//8)
    old=P[(P>=a)&(P<=b)]
    for p in (3,5,7):old=old[(E-old)%p!=0]
    old_rank,old_floor,_=certificate(old,E,L,ps,q)
    nodes=[];parents=[(0,L,old)]
    for d in range(depth+1):
        children=[]
        for i,j,parent in parents:
            loE=E+420*i; hiE=E+420*(j-1);F,lo,hi=make_bank(P,H,loE,hiE,q)
            assert np.all(np.isin(parent,F))
            rank,floor,prior=certificate(F,loE,j-i,ps,q)
            # Matching only in last bisection level or selected root; no exact upper bitmap.
            ar,am,raw,extra,single=source_allocation(F,loE,420,j-i,ps,q) if alloc and d==depth else (-1,-1,-1,-1,-1)
            nodes.append(dict(N=N,carrier=kind,phase=phase,depth=d,start=i,stop=j,E0=loE,E1=hiE,q=q,donors=len(F),added=len(F)-len(parent),old_rank=old_rank,old_floor=old_floor,rank=rank,floor=floor,prior_floor=prior,allocation_rank=ar,allocation_mass=am,individually_protected_bins=raw,hall_extra_bins=extra,singleton_bins=single,lo=lo,hi=hi))
            if j-i>1:
                mid=(i+j)//2;children.extend([(i,mid,F),(mid,j,F)])
        parents=children
    # Audit separately using native prime truth; compare against guarded owner marking.
    truth=np.zeros(H,dtype=bool);truth[P]=True
    owner=np.zeros(H,dtype=np.int32)
    for p in P:
        p=int(p)
        if p*p>=H:break
        z=owner[p*p::p];z[z==0]=p
    assert np.array_equal(owner[2:]==0,truth[2:])
    for row in nodes:
        F,_,_=make_bank(P,H,row['E0'],row['E1'],q);mn=10**9;mr=10**9;mm=10**9
        for Et in range(row['E0'],row['E1']+1,420):
            b=Et-F;keep=(owner[b]==0)|(owner[b]>=q);mr=min(mr,len(np.unique(F[keep]%q)));mm=min(mm,int(keep.sum()));mn=min(mn,int(truth[b].sum()))
        assert row['rank']<=mr and row['floor']<=mn and row['prior_floor']<=mm
        assert row['allocation_rank']<=mr and row['allocation_mass']<=mm
        row.update(actual_rank=mr,actual_floor=mn,actual_prior=mm)
    for d in range(depth+1):
        a=[r for r in nodes if r['depth']==d]; print(N,kind,phase,'depth',d,'nodes',len(a),'rank',min(r['rank'] for r in a),'floor',min(r['floor'] for r in a),'minbank',min(r['donors'] for r in a),'alloc',min(r['allocation_rank'] for r in a),flush=True)
    return nodes

def audit_matching():
    from itertools import product
    tests=0
    for mask in range(1<<9):
        edges=[[j for j in range(3) if mask>>(3*i+j)&1] for i in range(3)]
        for caps in ([1,1,1],[1,2,1],[2,2,2]):
            m=allocate(edges,caps);r=0
            for choice in product(*[[-1]+x for x in edges]):
                if all(choice.count(j)<=caps[j] for j in range(3)):r=max(r,3-choice.count(-1))
            assert m==r;tests+=1
    print('matching audits',tests,flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--depth',type=int,default=2);a.add_argument('--N',nargs='+',type=int,default=[8,9]);a.add_argument('--phases',nargs='+',type=int,default=[10,146]);a.add_argument('--allocate',action='store_true');args=a.parse_args();audit_matching();rows=[]
    for n in args.N:
        for k in ('old1','old2'):
            for p in args.phases:
                rows+=test(n,k,p,args.depth,args.allocate);write('bisection.csv',rows)
