#!/usr/bin/env python3
"""Weighted joint phase occupancy, exact integer certificates. No upper bitmap in producer."""
import argparse,csv,math,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def orbit(E,h,L,m):
    T=m//math.gcd(h,m);t=np.arange(min(L,T),dtype=np.int64)
    return (E+h*t)%m,E+h*(t+T*((L-1-t)//T))

def hist(F,W,m,z,ceil):
    # F sorted physical addresses, W nonnegative integer weights, one column per certificate.
    H=int(F[-1])+1;key=(F%m)*H+F;order=np.argsort(key);key=key[order]
    pref=np.vstack((np.zeros((1,W.shape[1]),dtype=np.int64),np.cumsum(W[order],axis=0)))
    a=np.searchsorted(key,z*H,side='left');b=np.searchsorted(key,z*H+np.clip(ceil,-1,H-1),side='right')
    return pref[b]-pref[a]

def transfer(F,W,E,h,L,ps):
    total=W.sum(axis=0);end=E+h*(L-1);ps=[p for p in ps if p*p<=end-int(F[0])]
    if not ps:return total
    if len(ps)==1:
        p=ps[0];z,t=orbit(E,h,L,p);return total-hist(F,W,p,z,t-p*p).max(axis=0)
    p,r=ps[:2];m=p*r;z,t=orbit(E,h,L,m)
    v=hist(F,W,p,z%p,t-p*p)+hist(F,W,r,z%r,t-r*r)-hist(F,W,m,z,t-r*r)
    order=np.argsort(z);states=z[order];v=v[order]
    for j in range(2,len(ps)):
        p,r,s=ps[j-2:j+1];m=p*r*s;z,t=orbit(E,h,L,m);cap=t-s*s
        old=z%(p*r);new=z%(r*s);oi=np.searchsorted(states,old);assert np.array_equal(states[oi],old)
        d=hist(F,W,s,z%s,cap)-hist(F,W,p*s,z%(p*s),cap)-hist(F,W,r*s,z%(r*s),cap)+hist(F,W,m,z,cap)
        assert np.all(d>=0)
        states,inv=np.unique(new,return_inverse=True);nv=np.full((len(states),W.shape[1]),-10**15,dtype=np.int64)
        np.maximum.at(nv,inv,v[oi]+d);v=nv
    return total-v.max(axis=0)

def floor_occ(S,cap):
    if S<=0:return 0
    return int(np.searchsorted(np.cumsum(np.sort(cap)[::-1]),S,side='left')+1)

def build_weights(F,q):
    h=np.bincount(F%q,minlength=q);pos=h>0;scale=1024
    w=np.zeros(q,dtype=np.int64);w[pos]=scale//h[pos]
    w2=np.zeros(q,dtype=np.int64);w2[pos]=scale//np.maximum(1,np.array([math.isqrt(int(x)) for x in h[pos]]))
    # Rank-balanced disjoint packets, determined solely by the lower bank.
    rank=np.flatnonzero(pos);rank=rank[np.argsort(-h[rank],kind='stable')]
    packet=np.full(q,-1);packet[rank]=np.arange(len(rank))%3
    weights=np.column_stack([np.ones(q,dtype=np.int64),w,w2]+[(packet==j).astype(np.int64) for j in range(3)])
    return h,packet,weights

def run(N,kind,allphases=False):
    H=math.factorial(N)
    if kind=='old1':ef,ee,lo,hi=H+2,5*H//4,H//4+1,H//2
    else:ef,ee,lo,hi=5*H//4+2,3*H//2,H//2+1,5*H//8
    pp=np.asarray(wave_horizon_primes(hi),dtype=np.int64);F0=pp[pp>=lo];rows=[];audits=[]
    for E in range(ef,min(ee+1,ef+420),2):
        if not allphases and E%210 not in {2,4,10,32,54,92,146,206}:continue
        L=(ee-E)//420+1;end=E+420*(L-1);F=F0.copy()
        for p in (3,5,7):F=F[(E-F)%p!=0]
        B=end-int(F.min());idx=np.searchsorted(pp,math.isqrt(B),side='right')-1;q=int(pp[idx]);qa=int(pp[idx+1]);ps=[int(p) for p in pp[:idx] if p>7];assert B<qa*qa and F.min()>q
        h,packet,weights=build_weights(F,q);W=weights[F%q];S=transfer(F,W,E,420,L,ps);caps=h[:,None]*weights
        occ=[floor_occ(int(s),caps[:,i]) for i,s in enumerate(S)];packet_floor=sum(occ[3:]);base=occ[0];best=max(base,occ[1],occ[2],packet_floor)
        # Combine packet occupancy requirements and global unweighted population.
        needed=[];remaining=[]
        for j in range(3):
            hh=np.sort(h[packet==j])[::-1];needed.extend(hh[:occ[3+j]]);remaining.extend(hh[occ[3+j]:])
        rem=max(0,int(S[0])-sum(needed));combined=packet_floor+floor_occ(rem,np.asarray(remaining,dtype=np.int64));best=max(best,combined)
        assert best<=q
        # Weighted final one-arm receiver: capacity of one reachable future bin.
        z,t=orbit(E,420,L,q);final_caps=hist(F,W,q,z,t-q*q).max(axis=0);weighted_final=S-final_caps
        # weighted witness population -> ordinary count, via largest donor weight.
        maxw=W.max(axis=0);final_lb=max(int((int(v)+int(w)-1)//int(w)) for v,w in zip(weighted_final,maxw) if w>0)
        rows.append(dict(N=N,carrier=kind,phase=E%420,family=E%12,E0=E,E1=end,lags=L,q=q,donors=len(F),v7_occ=base,normalized_occ=occ[1],sqrt_occ=occ[2],packet0=occ[3],packet1=occ[4],packet2=occ[5],packet_occ=packet_floor,combined_occ=combined,v8_occ=best,v7_floor=int(weighted_final[0]),v8_floor=final_lb,prior_floor=int(S[0]),normalized_mass=int(S[1])))
        audits.append((rows[-1],F,W,ps,q,S,occ,final_lb,packet))
    # Independently construct the earlier guarded owner map after prospective computation.
    owner=np.zeros(ee+1,dtype=np.int32)
    for p in pp:
        p=int(p)
        if p*p>ee:break
        v=owner[p*p::p];v[v==0]=p
    truth=np.zeros(ee+1,dtype=bool);truth[wave_horizon_primes(ee)]=True;assert np.array_equal(owner[2:]==0,truth[2:])
    for row,F,W,ps,q,S,occ,final_lb,packet in audits:
        mins=np.full(6,10**15,dtype=np.int64);mo=q;mw=10**15
        for E in range(row['E0'],row['E1']+1,420):
            b=E-F;keep=(owner[b]==0)|(owner[b]>=q);assert np.all(W[keep].sum(axis=0)>=S)
            bins=np.unique(F[keep]%q);mo=min(mo,len(bins));mw=min(mw,int(truth[b].sum()))
            for j in range(3):assert (packet[bins]==j).sum()>=occ[3+j]
        assert row['v8_occ']<=mo and final_lb<=mw;row.update(actual_occ=mo,actual_min=mw)
    print(N,kind,len(rows), {k:(min(r[k] for r in rows),max(r[k] for r in rows)) for k in ['v7_occ','normalized_occ','packet_occ','combined_occ','v8_occ','v7_floor','v8_floor','actual_occ']},'improved',sum(r['v8_occ']>r['v7_occ'] for r in rows),flush=True)
    return rows

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--N',nargs='+',type=int,default=[8,9]);a.add_argument('--carriers',nargs='+',default=['old1','old2']);a.add_argument('--all-phases',action='store_true');args=a.parse_args();rows=[]
    for n in args.N:
        for k in args.carriers:
            rows+=run(n,k,args.all_phases)
            with (HERE/'joint_occupancy.csv').open('w',newline='') as f:
                w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
