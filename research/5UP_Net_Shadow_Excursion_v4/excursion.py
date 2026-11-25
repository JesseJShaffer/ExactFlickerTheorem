#!/usr/bin/env python3
"""Exact guarded multiplicity scan; native source, independent final audit."""
import csv,math,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
P=Path(__file__).parent
RAILS=(1,5,7,11)
def write(path,rows):
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def audit_prime(n):
    a=np.ones(n+1,dtype=bool);a[:2]=False
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=False
    return a
def sample(N,mode):
    H=math.factorial(N);delta=H//N if mode=='legacy' else H//2
    loA,hiA=(delta+1,(H+2)//2) if mode=='legacy' else (H//2+1,3*H//4)
    primes=np.array(wave_horizon_primes(hiA),dtype=np.int64);B=primes[primes>=max(5,loA)]
    lo=H+2-int(B[-1]);hi=H+delta-int(B[0]);ps=primes[(primes>7)&(primes<=math.isqrt(hi))]
    mult=np.zeros(hi-lo+1,dtype=np.int16)
    for p in ps:
        p=int(p);st=max(p*p,((lo+p-1)//p)*p)
        if st<=hi:mult[st-lo::p]+=1
    E=np.arange(H+2,H+delta+1,2,dtype=np.int64)
    if N==10:E=E[np.isin(E%210,[4,54])]
    data=np.zeros((len(E),4,4),dtype=np.int64)
    ref=audit_prime(max(hi,hiA));assert np.array_equal(np.flatnonzero(ref[:hiA+1]),primes)
    for phase in range(0,420,2):
        idx=np.flatnonzero(E%420==phase)
        if not len(idx):continue
        F=B.copy()
        for p in (3,5,7):
            assert E[idx[0]]-B[-1]>=p*p
            F=F[(E[idx[0]]-F)%p!=0]
        for j,r in enumerate(RAILS):
            f=F[F%12==r];data[idx,j,0]=len(f)
            if not len(f):continue
            for block in np.array_split(idx,max(1,(len(idx)*len(f)+999999)//1000000)):
                x=E[block,None]-f[None,:];m=mult[x-lo];u=m.sum(axis=1,dtype=np.int64);c=np.maximum(m-1,0).sum(axis=1,dtype=np.int64);w=np.count_nonzero(m==0,axis=1)
                assert np.all(w==len(f)-u+c)
                assert np.array_equal(w,ref[x].sum(axis=1))
                data[block,j,1]=u;data[block,j,2]=c;data[block,j,3]=w
    total=data.sum(axis=1);assert np.all(total[:,3]==total[:,0]-total[:,1]+total[:,2]);return H,E,data,total
def summarize(E,v,N,mode,kind,phase,rail=0,portfolio=None):
    F,U,C,W=v.T;net=U-C;imin=int(W.argmin());imax=int(net.argmax());j=int((np.maximum.accumulate(W)-W).argmax());i=int(W[:j+1].argmax())
    r=dict(N=N,mode=mode,sequence=kind,phase=phase,rail=rail,lags=len(E),E0=int(E[0]),E1=int(E[-1]),F0=int(F[0]),U0=int(U[0]),C0=int(C[0]),net0=int(net[0]),W0=int(W[0]),minimum_W=int(W[imin]),E_min=int(E[imin]),F_at_min=int(F[imin]),U_at_min=int(U[imin]),C_at_min=int(C[imin]),net_at_min=int(net[imin]),delta_F=int(F[imin]-F[0]),delta_U=int(U[imin]-U[0]),delta_C=int(C[imin]-C[0]),max_cumulative_loss=int(W[0]-W[imin]),max_net_increase=int(net[imax]-net[0]),E_max_net=int(E[imax]),max_drawdown=int(W[i]-W[j]),drawdown_start=int(E[i]),drawdown_end=int(E[j]),drawdown_start_W=int(W[i]),drawdown_end_W=int(W[j]),portfolio_margin='' if portfolio is None else portfolio,certified_loss_upper='' if portfolio is None else int(W[0])-portfolio)
    assert r['max_cumulative_loss']==r['delta_U']-r['delta_C']-r['delta_F']
    if portfolio is not None:assert portfolio<=r['minimum_W']
    return r
def main():
    rows=[]
    for N,mode in [(8,'legacy'),(9,'legacy'),(8,'full'),(9,'full'),(10,'legacy')]:
        t=time.monotonic();H,E,data,total=sample(N,mode)
        file='legacy10_selected.csv' if N==10 else ('legacy_allfamilies.csv' if mode=='legacy' else 'full_allfamilies.csv')
        prior={(int(r['phase']),int(r['rail'])):r for r in csv.DictReader((P/file).open()) if int(r['N'])==N}
        if N!=10:
            rows.append(summarize(E,total,N,mode,'all_even',-1))
            for fam in range(0,12,2):
                k=E%12==fam;rows.append(summarize(E[k],total[k],N,mode,'even_family',fam))
        for phase in sorted(set(E%420)):
            k=E%420==phase
            for rail in (0,*RAILS):
                v=total[k] if rail==0 else data[k,RAILS.index(rail),:]
                if not v[:,0].any():continue
                old=prior.get((phase,rail));port=int(old['portfolio_margin']) if old else None
                row=summarize(E[k],v,N,mode,'phase420',int(phase),rail,port)
                if old:assert row['minimum_W']==int(old['actual_min']) and row['F0']==int(old['donors'])
                rows.append(row)
        header=['E','family','F','U','C','W']+[f'R{r}_{x}' for r in RAILS for x in ('F','U','C','W')]
        np.savetxt(P/f'trace_{mode}_{N}.csv',np.column_stack([E,E%12,total,data.reshape(len(E),16)]),delimiter=',',fmt='%d',header=','.join(header),comments='')
        print(N,mode,len(E),'seconds',round(time.monotonic()-t,2),flush=True)
        write(P/'excursion_summary.csv',rows)
    print('all tests passed',len(rows),flush=True)
if __name__=='__main__':main()
