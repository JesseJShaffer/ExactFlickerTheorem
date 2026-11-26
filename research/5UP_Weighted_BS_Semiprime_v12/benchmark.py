#!/usr/bin/env python3
"""Finite synchronized weighted BS moment benchmark; not a non-enumerative proof.
Native P(n+1) donor/cofactor alphabet; all square guards retained. Mod420 locks mod35 and mod12.
"""
import math, csv, argparse, time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
PHASES=(12,146,4,6,8,10)
def write(name,rows):
    with (HERE/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def rcap(ps,H):
    prod=1;r=0
    for p in ps:
        if prod*p>H:break
        prod*=p;r+=1
    return max(r,1)
def rays(H,ps,z):
    m=np.zeros(H,np.uint8);d=m.copy();lb=m.copy()
    for j,p in enumerate(ps):
        m[p*p::p]+=1;lb[p*p::p]+=1
        if p<=z:d[p*p::p]+=1
        prev=ps[max(j-2,0):j]
        for a in prev:
            v=a*p;lb[(p*p+v-1)//v*v::v]-=1
        if len(prev)==2:
            v=p*math.prod(prev);lb[(p*p+v-1)//v*v::v]+=1
    return m,d,lb
def B3(m):return m-m*(m-1)//2+m*(m-1)*(m-2)//6
def cd(n,d):return -((-int(n))//int(d))
def branch(N,H,P,ps,q,m,d,lb,z,R,RT,kind,phase,sample,truth):
    lo,hi=(H+2,5*H//4) if kind==1 else (5*H//4+2,3*H//2)
    E=lo+(phase-lo)%420;L=(hi-E)//420+1;end=E+420*(L-1)
    F=P[(P>=max(H//4+1,end-H+1,q+1))&(P<=E//2)]
    for p in (3,5,7):F=F[(E-F)%p!=0]
    assert len(F)>0 and E-int(F[-1])>=3 and end-int(F[0])<H
    h=np.bincount(F%q,minlength=q);wb=np.zeros(q,np.int64);ok=h>0;wb[ok]=1024//h[ok];w=wb[F%q];wbin=int((h*wb).max());wmax=int(w.max());n=len(F);wt=int(w.sum());assert 0<wt<2**53
    X=np.arange(R+1,dtype=np.int64);D=X[:,None];M=X[None,:];S=np.maximum(0,M-D)
    pols={'bs2':(np.broadcast_to(R*M-M*(M-1),(R+1,R+1)).ravel(),R),'bs3':(np.broadcast_to(B3(M),(R+1,R+1)).ravel(),1),'dense_bs2':((RT*B3(D)+(D==0)*(RT*S-S*(S-1))).ravel(),RT),'dense_bs3':((B3(D)+(D==0)*B3(S)).ravel(),1)}
    names=['lookback2',*pols,'portfolio'];mins={k:[10**15,10**15] for k in names};act=[10**15,10**15]
    ii=np.arange(L) if not sample or L<=3*sample else np.unique(np.r_[np.arange(sample),np.arange(L//2-sample//2,L//2-sample//2+sample),np.arange(L-sample,L)])
    for i in ii:
        et=E+420*int(i);b=et-F;mm=m[b];dd=d[b];ll=lb[b];assert int(mm.max())<=R and np.all(dd<=mm)
        code=dd.astype(np.int64)*(R+1)+mm;cs=np.bincount(code,minlength=(R+1)**2);cw=np.bincount(code,weights=w,minlength=(R+1)**2).astype(np.int64) # integer weights exactly representable below 2^53
        final=(b>=q*q)&(b%q==0);qw=int(w[final].sum());qn=int(final.sum());a=n-int(ll.sum());v=wt-int(np.dot(ll.astype(np.int64),w));vals={'lookback2':(max(a-qn,cd(v-qw,wmax)),cd(v,wbin))}
        for k,(pol,den) in pols.items():
            a=cd(den*n-int(cs@pol),den);v=cd(den*wt-int(cw@pol),den);vals[k]=(max(a-qn,cd(v-qw,wmax)),cd(v,wbin))
        vals['portfolio']=tuple(max(v[j] for v in vals.values()) for j in (0,1))
        # independent native prime-label audit after certificate
        aw=int(truth[b].sum());ar=len(np.unique(F[mm==0]%q));act[0]=min(act[0],aw);act[1]=min(act[1],ar);assert np.array_equal((mm==0)&~final,truth[b])
        for k,(f,r) in vals.items():
            assert f<=aw and r<=ar,(N,kind,phase,et,k,f,aw,r,ar)
            mins[k][0]=min(mins[k][0],f);mins[k][1]=min(mins[k][1],r)
    row=dict(N=N,carrier=kind,phase=phase,family=phase%12,E0=E,E1=end,branch_lags=L,tested_lags=len(ii),donors=n,q=q,dense_cut=z,R=R,tail_R=RT,**{k+'_'+s:mins[k][j] for k in names for j,s in enumerate(('reserve','occupancy'))},actual_reserve=act[0],actual_occupancy=act[1])
    # One representative lag: strict p<g semiprimes in the late slice, keeping all source horizons elsewhere.
    et=E+420*(L//2);b=et-F;diam=int(F[-1]-F[0]);cut=int(round((H-1)**(1/3)))
    while (cut+1)**3<H:cut+=1
    while cut**3>=H:cut-=1
    hits=oneD=joint=spacing=sq=ns=0;res=list(set(map(int,F%420)))
    for p in (p for p in ps if p>cut):
        l=max(p+1,(et-int(F[-1])+p-1)//p);u=(et-int(F[0]))//p
        if l>u:continue
        gs=P[np.searchsorted(P,l):np.searchsorted(P,u,side='right')];av=et-p*gs;av=av[np.isin(av%420,res)];oneD+=len(av)
        idx=np.searchsorted(F,av);ok=(idx<len(F))&(F[np.minimum(idx,len(F)-1)]==av);hits+=int(ok.sum())
        ff=F[(b%p==0)&(b>p*p)];gc=np.bincount(av%q*12+av%12,minlength=12*q);fc=np.bincount(ff%q*12+ff%12,minlength=12*q)
        joint+=int(np.minimum(gc,fc).sum());spacing+=int(np.minimum(np.minimum(gc,fc),1+diam//(12*p*q)).sum());ns+=1;sq+=int(p*p in b)
    assert hits<=spacing<=joint<=oneD
    return row,dict(N=N,carrier=kind,phase=phase,E=et,q=q,late_cut=cut,late_sources=ns,oneD_mod420_cap=oneD,joint_bin_rail_cap=joint,spacing_cap=spacing,exact_bilinear_hits=hits,square_hits=sq)
def main():
    a=argparse.ArgumentParser();a.add_argument('--N',nargs='+',type=int,default=[9,10,11]);a.add_argument('--sample10',type=int,default=0);a.add_argument('--sample11',type=int,default=24);a=a.parse_args();rows=[];semi=[]
    for N in a.N:
        t=time.monotonic();H=math.factorial(N);P=np.array(wave_horizon_primes(H-1),dtype=np.int64);truth=np.zeros(H,bool);truth[P]=True;q=int(P[np.searchsorted(P,math.isqrt(H-1),side='right')-1]);ps=list(map(int,P[(P>7)&(P<q)]));z={9:31,10:43,11:79}.get(N,math.isqrt(math.isqrt(H))+5);R=rcap(ps,H-1);RT=rcap([p for p in ps if p>z],H-1);m,d,lb=rays(H,ps,z);print('setup',N,q,R,RT,flush=True)
        for kind in (1,2):
            for phase in PHASES:
                row,s=branch(N,H,P,ps,q,m,d,lb,z,R,RT,kind,phase,a.sample11 if N>=11 else a.sample10 if N==10 else 0,truth);rows.append(row);semi.append(s);write('bounds.csv',rows);write('semiprime.csv',semi);print(N,kind,phase,row['tested_lags'],[row[k+'_reserve'] for k in ('lookback2','bs2','bs3','dense_bs2','dense_bs3','portfolio')],row['actual_reserve'],flush=True)
        del m,d,lb,P,truth;print('done',N,time.monotonic()-t,flush=True)
if __name__=='__main__':main()
