#!/usr/bin/env python3
"""v11: GPF core spawning, exact shared-source credit, clipped tile transfer.
Uses only native old alphabet for prospective capacities. No witness labels used
by producer. Finite audits follow the certificate. Python 3 + numpy.
"""
import argparse,bisect,csv,math,time
from pathlib import Path
from collections import defaultdict,Counter
import numpy as np
from native_v07_reference import wave_horizon_primes
from v8_reference import orbit,hist,build_weights,floor_occ
from bomb import cofactors,row_species,write
HERE=Path(__file__).parent

def dual_catalog(P,lo,hi):
    start=bisect.bisect_right(P,7);cat=defaultdict(list);core_count=0;checks=0
    for d,f in cofactors(P,start,hi//11):
        if d==1:continue
        p=f[0][0];g0=f[-1][0]
        low=max(g0,(lo+d-1)//d);high=hi//d
        i,j=bisect.bisect_left(P,low),bisect.bisect_right(P,high)
        if i>=j:continue
        core_count+=1
        for g in P[i:j]:
            x=d*g;fs=f[:-1]+((g,f[-1][1]+1),) if g==g0 else f+((g,1),)
            R,S,C,D,T,k,B,l,jj,shared,ra,rb,sp=row_species(fs)
            m=len(f)+int(g<=d and g!=g0)
            assert m==sum(v*v<=x for v,e in fs) and p*p<=x
            assert x==D*T*T==R*S*S*C**3
            if g>d:
                r=row_species(f);assert D==g*r[3] and T==r[4] and ra==r[10]+1 and rb==r[11]+1
            cat[p].append((x,d,g,fs,D,T,ra,rb,sp,m));checks+=1
    for p,r in cat.items():r.sort()
    assert len({x[0] for r in cat.values() for x in r})==checks
    return cat,core_count,checks

def core_bank(P,hi):
    out=defaultdict(list)
    for d,f in cofactors(P,bisect.bisect_right(P,7),hi//11):
        if d>1 and d*f[-1][0]<=hi:out[f[0][0]].append((d,f[-1][0]))
    return out

class QuotientPrefix:
    """Count GPF descendants in a physical interval without generating them."""
    def __init__(self,P,cores,res):
        self.P=np.asarray(P,dtype=np.int64);self.cores=cores;self.res=set(res);self.cache={};self.calls=0;self.terms=0
    def __call__(self,p,rail,lower,upper):
        lower=np.asarray(lower,dtype=np.int64);upper=np.asarray(upper,dtype=np.int64)
        out=np.zeros(len(lower),dtype=np.int64);self.calls+=1
        for d,g0 in self.cores.get(p,[]):
            if d*g0>int(upper.max()):continue
            key=(d%420,rail)
            if key not in self.cache:
                residues=[r for r in range(420) if (d*r)%420 in self.res and (d*r)%12==rail]
                self.cache[key]=self.P[np.isin(self.P%420,residues)]
            g=self.cache[key];lo=np.maximum(g0,(lower+d-1)//d);hi=upper//d
            out+=np.maximum(0,np.searchsorted(g,hi,side='right')-np.searchsorted(g,lo,side='left'));self.terms+=len(lower)
        return out

def phase_first_last(E,h,L,m):
    T=m//math.gcd(h,m);i=np.arange(min(L,T),dtype=np.int64)
    return (E+h*i)%m,E+h*i,E+h*(i+T*((L-1-i)//T))

def top_weight_cap(F,W,p,z,k):
    out=np.zeros((len(z),W.shape[1]),dtype=np.int64)
    for r in np.unique(z):
        ix=np.flatnonzero(z==r);a=W[F%p==r];n=len(a)
        if n:
            pref=np.vstack((np.zeros((1,W.shape[1]),dtype=np.int64),np.cumsum(np.sort(a,axis=0)[::-1],axis=0)))
            out[ix]=pref[np.clip(k[ix],0,n)]
    return out

def tiles(F,W,nt):
    # Disjoint physical equal-width tiles, then exact mod12 rails. No donor duplicated.
    lo,hi=int(F[0]),int(F[-1]);ix=(F-lo)*nt//(hi-lo+1)
    for t in range(nt):
        for r in (1,5,7,11):
            m=(ix==t)&(F%12==r)
            if np.any(m):yield F[m],W[m],r

def tile_transfer(F,W,E,h,L,ps,cat,nt):
    total=W.sum(axis=0);end=E+h*(L-1);ts=list(tiles(F,W,nt));ps=[p for p in ps if p*p<=end-int(F[0])];
    if not ps:return total
    def local(p,previous,z,first,last):
        dsum=np.zeros((len(z),W.shape[1]),dtype=np.int64)
        for f,w,r in ts:
            g=last-p*p
            v=hist(f,w,p,z%p,g)
            if previous:
                for b in previous:v-=hist(f,w,p*b,z%(p*b),g)
                if len(previous)==2:
                    m=p*math.prod(previous);v+=hist(f,w,m,z%m,g)
            assert np.all(v>=0)
            x=None if callable(cat) else cat.get((p,(E-r)%12),np.empty(0,dtype=np.int64))
            # Local phase interval is [first,last]. Count only GPF-spawned
            # owner events in its expanded reflected tile. At most all of them,
            # and at most the tile's actual donor residue capacity.
            k=cat(p,(E-r)%12,first-int(f[-1]),last-int(f[0])) if callable(cat) else np.searchsorted(x,last-int(f[0]),side='right')-np.searchsorted(x,first-int(f[-1]),side='left')
            v=np.minimum(v,top_weight_cap(f,w,p,z%p,k));dsum+=v
        return dsum
    if len(ps)==1:
        p=ps[0];z,first,last=phase_first_last(E,h,L,p);return total-local(p,[],z,first,last).max(axis=0)
    p,r=ps[:2];m=p*r;z,first,last=phase_first_last(E,h,L,m)
    v=local(p,[],z,first,last)+local(r,[p],z,first,last)
    order=np.argsort(z);states=z[order];v=v[order]
    for j in range(2,len(ps)):
        p,r,s=ps[j-2:j+1];m=p*r*s;z,first,last=phase_first_last(E,h,L,m)
        old=z%(p*r);new=z%(r*s);oi=np.searchsorted(states,old);assert np.array_equal(states[oi],old)
        d=local(s,[p,r],z,first,last)
        states,inv=np.unique(new,return_inverse=True);nv=np.full((len(states),W.shape[1]),-10**15,dtype=np.int64);np.maximum.at(nv,inv,v[oi]+d);v=nv
    return total-v.max(axis=0)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[8,9]);ap.add_argument('--phases',nargs='+',type=int,default=[10,146]);ap.add_argument('--tiles',type=int,default=2);ap.add_argument('--out',type=Path,default=HERE);ap.add_argument('--quotient',action='store_true');ap.add_argument('--prospective-only',action='store_true');a=ap.parse_args();a.out.mkdir(exist_ok=True,parents=True)
    baseline={} if a.prospective_only else {(int(r['N']),r['carrier'],int(r['phase'])):r for r in csv.DictReader((HERE/'v10_bounds.csv').open())};results=[];credit=[];traces=[];start=time.monotonic()
    for N in a.N:
        H=math.factorial(N);P=wave_horizon_primes(H-1);Pnp=np.array(P,dtype=np.int64);q=P[bisect.bisect_right(P,math.isqrt(H-1))-1];ps=[p for p in P if 7<p<=q]
        cores=core_bank(P,H-1)
        if a.prospective_only:
            cat={};ncore=sum(map(len,cores.values()));ncheck=0;owner=None;truth=None
        else:
            cat,ncore,ncheck=dual_catalog(P,H//4,H-1);owner={r[0]:(p,r) for p,rs in cat.items() for r in rs};truth=set(P)
            assert all((x in owner)==(x not in truth) for x in range(H//4,H) if all(x%p for p in (2,3,5,7)))
        print('N',N,'cores',ncore,'catalog',ncheck,flush=True)
        for kind in ['old1','old2']:
            ef,ee=(H+2,5*H//4) if kind=='old1' else (5*H//4+2,3*H//2)
            for phase in a.phases:
                E=ef+(phase-ef)%420;L=(ee-E)//420+1;end=E+420*(L-1)
                F=Pnp[(Pnp>=max(H//4+1,end-H+1,q+1))&(Pnp<=E//2)]
                for p in (3,5,7):F=F[(E-F)%p!=0]
                hq,pack,weight=build_weights(F,q);W=weight[F%q];res=set(map(int,(E-F)%420));lo=E-int(F[-1]);hi=end-int(F[0]);C=defaultdict(list)
                for p,rs in cat.items():
                    for r in rs:
                        x=r[0]
                        if lo<=x<=hi and x%420 in res:C[p,x%12].append(x)
                C={k:np.array(v,dtype=np.int64) for k,v in C.items()}
                Q=QuotientPrefix(P,cores,res)
                if a.prospective_only:S=tile_transfer(F,W,E,420,L,ps[:-1],Q,a.tiles)
                elif a.quotient:
                    def check_query(p,rail,lower,upper):
                        v=Q(p,rail,lower,upper);x=C.get((p,rail),np.empty(0,dtype=np.int64));ref=np.searchsorted(x,upper,side='right')-np.searchsorted(x,lower,side='left');assert np.array_equal(v,ref);return v
                    S=tile_transfer(F,W,E,420,L,ps[:-1],check_query,a.tiles)
                else:S=tile_transfer(F,W,E,420,L,ps[:-1],C,a.tiles)
                occ=[floor_occ(int(s),(hq[:,None]*weight)[:,k]) for k,s in enumerate(S)];rank=max(occ[0],occ[1],occ[2],sum(occ[3:]))
                z,t=orbit(E,420,L,q);v=hist(F,W,q,z,t-q*q).max(axis=0);wmax=W.max(axis=0);floor=max((int(s)+int(w)-1)//int(w) for s,w in zip(S-v,wmax) if w>0)
                old=baseline.get((N,kind,phase),{});oldfloor=int(old.get('new_floor',-10**9));oldrank=int(old.get('new_rank',0))
                if a.prospective_only:
                    results.append(dict(N=N,carrier=kind,phase=phase,E0=E,E1=end,lags=L,q=q,bank=len(F),tiles=a.tiles,dual_floor=floor,dual_rank=rank,quotient_queries=Q.calls,quotient_terms=Q.terms))
                    write(a.out/'prospective.csv',results);print(N,kind,phase,'prospective floor/rank',floor,rank,flush=True);continue
                # Post-certificate audit. First-owner and raw credit both from GPF core support.
                minw=len(F);minr=q;tot=Counter();minc=10**12;maxc=0;peak=None
                for et in range(E,end+1,420):
                    raw=0;cr=0;w=0;bins=set();cnt=Counter()
                    for donor in F:
                        x=et-int(donor);hit=owner.get(x)
                        if hit is None:
                            assert x in truth;w+=1;bins.add(int(donor)%q);continue
                        p,r=hit;_,d,g,fs,D,T,ra,rb,sp,m=r;raw+=m;cr+=m-1
                        if p==q:bins.add(int(donor)%q)
                        key=('powered' if T>1 else 'squarefree')+('_highGPF' if g>d else '_lowGPF')
                        cnt[key]+=1;cnt[key+'_credit']+=m-1
                        if T==1 and len(fs)==2:assert m==1
                    assert w==len(F)-raw+cr
                    minw=min(w,minw);minr=min(len(bins),minr);tot.update(cnt);minc=min(minc,cr);maxc=max(maxc,cr)
                    if peak is None or cr>peak[0]:peak=(cr,et,raw,w,dict(cnt))
                assert floor<=minw and rank<=minr
                row=dict(N=N,carrier=kind,phase=phase,E0=E,E1=end,lags=L,q=q,bank=len(F),tiles=a.tiles,old_floor=oldfloor,dual_floor=floor,portfolio_floor=max(oldfloor,floor),old_rank=oldrank,dual_rank=rank,portfolio_rank=max(oldrank,rank),actual_floor=minw,actual_rank=minr,min_credit=minc,max_credit=maxc,catalog_cores=ncore,catalog_events=ncheck,quotient_queries=Q.calls,quotient_terms=Q.terms)
                results.append(row);credit.append(dict(N=N,carrier=kind,phase=phase,**{k:tot[k] for k in [s+t for s in ['squarefree_highGPF','squarefree_lowGPF','powered_highGPF','powered_lowGPF'] for t in ['', '_credit']]}));traces.append(dict(N=N,carrier=kind,phase=phase,E=peak[1],raw=peak[2],credit=peak[0],witness=peak[3],**{k:peak[4].get(k,0) for k in [s+t for s in ['squarefree_highGPF','squarefree_lowGPF','powered_highGPF','powered_lowGPF'] for t in ['', '_credit']]}));
                print(N,kind,phase,'floor',oldfloor,floor,'rank',oldrank,rank,'actual',minw,minr,flush=True)
                write(a.out/'bounds.csv',results);write(a.out/'credit_ledger.csv',credit);write(a.out/'peak_credit.csv',traces)
    print('seconds',time.monotonic()-start,flush=True)
if __name__=='__main__':main()
