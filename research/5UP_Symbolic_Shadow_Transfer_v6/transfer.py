#!/usr/bin/env python3
"""Exact integer phase-transfer envelopes, no upper prime labels in producer.
Native Wave-0 bank; v4 trace is a separate audit. Requires NumPy.
"""
import argparse,csv,math,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def orbit(E,h,L,m):
    return (E+h*np.arange(min(L,m//math.gcd(h,m)),dtype=np.int64))%m

def hist(F,m,phases):
    a,c=np.unique(F%m,return_counts=True);j=np.searchsorted(a,phases);out=np.zeros(len(phases),dtype=np.int64);ok=j<len(a);ok[ok]&=a[j[ok]]==phases[ok];out[ok]=c[j[ok]];return out

def last_phase_targets(E,h,L,m):
    T=m//math.gcd(h,m); t=np.arange(min(L,T),dtype=np.int64)
    return E+h*(t+T*((L-1-t)//T))

def clipped_hist(F,m,phases,ceilings):
    # Exact prefix count in a single residue class, with a different physical
    # ceiling for each phase. Encoding is safe for the tested 8!,9! scale.
    H=int(F[-1])+1;keys=np.sort((F%m)*H+F);base=phases*H
    return np.searchsorted(keys,base+np.clip(ceilings,-1,H-1),side='right')-np.searchsorted(keys,base,side='left')

def guarded_path(F,E,h,L,ps):
    if not len(F) or not ps:return len(F)
    end=E+h*(L-1);ps=[p for p in ps if p*p<=end-int(F[0])]
    if not ps:return len(F)
    if len(ps)==1:
        p=ps[0];z=orbit(E,h,L,p);return len(F)-int(clipped_hist(F,p,z,last_phase_targets(E,h,L,p)-p*p).max())
    p,q=ps[:2];m=p*q;z=orbit(E,h,L,m);e=last_phase_targets(E,h,L,m)
    v=clipped_hist(F,p,z%p,e-p*p)+clipped_hist(F,q,z%q,e-q*q)-clipped_hist(F,m,z,e-q*q)
    order=np.argsort(z);states=z[order];v=v[order]
    for j in range(2,len(ps)):
        p,q,r=ps[j-2:j+1];m=p*q*r;z=orbit(E,h,L,m);e=last_phase_targets(E,h,L,m);cap=e-r*r
        old=z%(p*q);new=z%(q*r);oldi=np.searchsorted(states,old);assert np.array_equal(states[oldi],old)
        d=clipped_hist(F,r,z%r,cap)-clipped_hist(F,p*r,z%(p*r),cap)-clipped_hist(F,q*r,z%(q*r),cap)+clipped_hist(F,m,z,cap)
        assert np.all(d>=0)
        states,inv=np.unique(new,return_inverse=True);nv=np.full(len(states),-10**12,dtype=np.int64);np.maximum.at(nv,inv,v[oldi]+d);v=nv
    return len(F)-int(v.max())

def relaxed_tree(F,E,h,L,ps,star=False):
    """No joint lag orbits: independent reachable single phases, exact sparse
    intersections, all combinations allowed. Tree max-sum is safe relaxation."""
    end=E+h*(L-1);bins={p:F[F<=end-p*p] for p in ps};ps=[p for p in ps if len(bins[p])]
    if not ps:return len(F)
    phases={p:orbit(E,h,L,p) for p in ps}
    a={p:np.full(p,-10**12,dtype=np.int64) for p in ps}
    for p in ps:a[p][phases[p]]=hist(bins[p],p,phases[p])
    for j in range(len(ps)-1,0,-1):
        q=ps[j];p=ps[0 if star else j-1]
        keys,c=np.unique(bins[q]%(p*q),return_counts=True);bucket={int(k):int(v) for k,v in zip(keys,c)}
        vals=phases[q][np.argsort(-a[q][phases[q]])];scores=a[q][vals];inv=pow(p,-1,q)
        for r in phases[p]:
            r=int(r);best=-10**12
            for v,score in zip(vals,scores):
                score=int(score)
                if score<=best:break
                v=int(v);k=r+p*((v-r)*inv%q);best=max(best,score-bucket.get(k,0))
            a[p][r]+=best
    return len(F)-int(a[ps[0]].max())

def envelope(F,E,h,L,ps):
    if not len(F) or not ps:return dict(raw=len(F),pairs=len(F),path=len(F),star=len(F),triple_path=len(F),max_pair_orbit=0,max_triple_orbit=0,guarded_triple=len(F))
    end=E+h*(L-1); bins={p:F[F<=end-p*p] for p in ps}; ps=[p for p in ps if len(bins[p])]
    if not ps:return dict(raw=len(F),pairs=len(F),path=len(F),star=len(F),triple_path=len(F),max_pair_orbit=0,max_triple_orbit=0,guarded_triple=len(F))
    phases={p:orbit(E,h,L,p) for p in ps}; a={p:np.full(p,-10**12,dtype=np.int64) for p in ps}
    for p in ps:a[p][phases[p]]=hist(bins[p],p,phases[p])
    raw=sum(int(a[p].max()) for p in ps); cache={};maxpair=0;maxtriple=0
    def pair(p,q):
        nonlocal maxpair
        key=tuple(sorted((p,q)))
        if key not in cache:
            u,v=key; z=orbit(E,h,L,u*v);c=hist(bins[v],u*v,z);cache[key]=(z,c);maxpair=max(maxpair,len(z))
        return cache[key]
    paircap=0
    for i in range(0,len(ps),2):
        p=ps[i]
        if i+1==len(ps):paircap+=int(a[p].max());break
        q=ps[i+1];z,c=pair(p,q);paircap+=int((a[p][z%p]+a[q][z%q]-c).max())
    def tree(parent):
        msgs={p:a[p].copy() for p in ps}
        for j in range(len(ps)-1,0,-1):
            p,q=ps[parent(j)],ps[j];z,c=pair(p,q);m=np.full(p,-10**12,dtype=np.int64)
            np.maximum.at(m,z%p,msgs[q][z%q]-c);msgs[p]+=m
        return int(msgs[ps[0]].max())
    path=tree(lambda j:j-1);star=tree(lambda j:0)
    assert path<=paircap and paircap<=raw
    # Width-two ordered source transfer. For each new source, debit only hits
    # outside the union of the two preceding sources, with exact triple correction.
    # Pair states stored by the residue mod product, not a dense tensor.
    if len(ps)<3:triple=path
    else:
        p,q=ps[:2];z,c=pair(p,q);states=np.sort(z);v=a[p][states%p]+a[q][states%q]-hist(bins[q],p*q,states)
        for j in range(2,len(ps)):
            p,q,r=ps[j-2:j+1];z=orbit(E,h,L,p*q*r);maxtriple=max(maxtriple,len(z));old=z%(p*q);new=z%(q*r)
            oldi=np.searchsorted(states,old);assert np.array_equal(states[oldi],old)
            # Guards all inflated at the same upper endpoint. r largest => nested X_r.
            debit=a[r][z%r]-hist(bins[r],p*r,z%(p*r))-hist(bins[r],q*r,z%(q*r))+hist(bins[r],p*q*r,z)
            assert np.all(debit>=0)
            states,inv=np.unique(new,return_inverse=True);nv=np.full(len(states),-10**12,dtype=np.int64);np.maximum.at(nv,inv,v[oldi]+debit);v=nv
        triple=int(v.max());assert triple<=path
    guarded=guarded_path(F,E,h,L,ps);assert guarded>=len(F)-triple
    return dict(guarded_triple=guarded,raw=len(F)-raw,pairs=len(F)-paircap,path=len(F)-path,star=len(F)-star,triple_path=len(F)-triple,max_pair_orbit=maxpair,max_triple_orbit=maxtriple)

def run(N,mode,phases,traces):
    H=math.factorial(N);D=H//N if mode=='legacy' else H//2;lo,hi=(D+1,(H+2)//2) if mode=='legacy' else (H//2+1,3*H//4)
    pp=np.array(wave_horizon_primes(hi),dtype=np.int64);F0=pp[pp>=lo];ps=[int(p) for p in pp if 7<p<=math.isqrt(H+D-int(F0.min()))];assert int(F0.min())>max(ps)
    data=np.genfromtxt(traces/f'trace_{mode}_{N}.csv',delimiter=',',names=True,dtype=np.int64) if traces else None
    rows=[]
    for E in range(H+2,H+422,2):
        if E%210 not in phases:continue
        L=(H+D-E)//420+1
        if L<=0:continue
        F=F0.copy()
        for p in (3,5,7):assert E-int(F.max())>=p*p;F=F[(E-F)%p!=0]
        row=dict(N=N,mode=mode,phase=E%420,family=E%12,E0=E,lags=L,F=len(F),**envelope(F,E,420,L,ps));row["relaxed_path"]=relaxed_tree(F,E,420,L,ps);row["relaxed_star"]=relaxed_tree(F,E,420,L,ps,True);assert row["relaxed_path"]<=row["path"] and row["relaxed_star"]<=row["star"]
        if data is not None:
            t=data[data['E']%420==E%420];assert len(t)==L and np.all(t['F']==len(F));mn=int(t['W'].min());assert all(row[k]<=mn for k in ('raw','pairs','path','star','triple_path','guarded_triple','relaxed_path','relaxed_star'));row.update(actual_min=mn,W0=int(t['W'][0]),max_loss=int(t['W'][0])-mn,transfer_loss_ceiling=int(t['W'][0])-max(row[k] for k in ('path','star','triple_path','guarded_triple','relaxed_path','relaxed_star')))
        rows.append(row)
    print(N,mode,len(rows),[(k,min(r[k] for r in rows),sum(r[k]>0 for r in rows)) for k in ('raw','pairs','path','star','triple_path','guarded_triple','relaxed_path','relaxed_star')],flush=True)
    return rows

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--traces',type=Path,default=HERE.parent/'5UP_Net_Shadow_Excursion_v4');p.add_argument('--prospective-only',action='store_true');p.add_argument('--out',type=Path,default=HERE/'transfer.csv');p.add_argument('--all-phases',action='store_true');a=p.parse_args();rows=[];start=time.monotonic()
    for N in (8,9):
        for mode in ('legacy','full'):
            rows+=run(N,mode,set(range(0,210,2)) if a.all_phases else {2,4,10,32,54,92,146,206},None if a.prospective_only else a.traces)
            with a.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print('seconds',time.monotonic()-start)
