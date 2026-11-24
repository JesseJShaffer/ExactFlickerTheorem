#!/usr/bin/env python3
"""J1 phase envelopes, exact guarded residue counts and forest overlap credit.
NumPy. Upper prime labels used only in separate verification after certification.
"""
import argparse,csv,math,time
from pathlib import Path
import numpy as np

def sieve(n):
    a=np.ones(n+1,dtype=bool);a[:2]=False
    for p in range(2,math.isqrt(n)+1):
        if a[p]:a[p*p::p]=False
    return a

def counts(F,E,m,guard,H):
    keys=np.sort((F%m)*H+F);base=(E%m)*H
    return np.searchsorted(keys,base+np.clip(E-guard,-1,H-1),side='right')-np.searchsorted(keys,base,side='left')

def branch(F,E,ps,H):
    vals=[counts(F,E,p,p*p,H) for p in ps];k=len(ps)
    S=sum(vals,np.zeros(len(E),dtype=np.int64));ind=sum(int(x.max()) for x in vals)
    path=np.zeros(len(E),dtype=np.int64);star=path.copy();paired=0
    for i in range(k-1):
        p,q=ps[i:i+2];x=counts(F,E,p*q,max(p*p,q*q),H);path+=x
        if i%2==0:paired+=int((vals[i]+vals[i+1]-x).max())
    for q in ps[1:]:star+=counts(F,E,ps[0]*q,max(ps[0]**2,q*q),H)
    if k%2:paired+=int(vals[-1].max())
    credit=np.maximum(path,star);forest=S-credit;assert np.all(forest>=0)
    return dict(independent_margin=len(F)-ind,paired_margin=len(F)-paired,synchronized_margin=len(F)-int(S.max()),forest_margin=len(F)-int(forest.max()),max_forest_credit=int(credit.max())),len(F)-forest

def run(N,initial,limit,phases=None,audit=True):
    assert 4<=N<=12, 'Research implementation uses bounded int64 and finite arrays; use N=8..10 for the supplied tests.'
    H=math.factorial(N);D=H//N;prime=sieve((H+2)//2)
    B=np.flatnonzero(prime[D+1:(H+2)//2+1])+D+1;B=B[B%2==1].astype(np.int64)
    allE=np.arange(H+2,H+D+1,2,dtype=np.int64);ps=[int(p) for p in np.flatnonzero(prime[:math.isqrt(H-1)+1]) if p>2]
    if phases is not None:allE=allE[np.isin(allE%initial,phases)]
    queue=[];rows=[];leaves=[];child_checks=0
    for phase in np.unique(allE%initial):
        e0=allE[allE%initial==phase][0]
        E=allE[(allE-e0)%initial==0];F=B.copy();z=0
        for p in ps:
            if initial%p or E[0]-B[-1]<p*p:break
            F=F[(E[0]-F)%p!=0];z+=1
        queue.append((initial,E,F,z))
    while queue:
        h,E,F,z=queue.pop();tail=ps[z:];d,lb=branch(F,E,tail,H)
        best=max(d[k] for k in ('independent_margin','paired_margin','synchronized_margin','forest_margin'))
        row=dict(N=N,H=H,stride=h,phase=int(E[0]%h),E0=int(E[0]),E1=int(E[-1]),lags=len(E),frozen_through=ps[z-1] if z else 2,bank=len(F),**d,best_margin=best)
        can=bool(tail) and len(E)>1 and h*tail[0]<=limit and (not len(F) or E[0]-F[-1]>=tail[0]**2)
        if best>0 or not can:
            row['status']='certified' if best>0 else 'unresolved';leaves.append((E,best,lb))
        else:
            q=tail[0];row['status']='split';groups=[]
            for r in range(min(q,len(E))):
                e=E[r::q];f=F[(e[0]-F)%q!=0];groups.append((h*q,e,f,z+1))
                assert len(f)+counts(F,e[:1],q,q*q,H)[0]==len(F);child_checks+=1
            assert sum(len(x[1]) for x in groups)==len(E)
            if len(groups)==q:assert sum(len(x[2]) for x in groups)==(q-1)*len(F)
            queue.extend(groups)
        rows.append(row)
    # Audit is logically and computationally separate. No upper bitmap is
    # constructed unless requested; branch decisions are already final.
    for row in rows:row['actual_min']=''
    summary=dict(N=N,H=H,Delta=D,bank=len(B),lags=len(allE),min_W='',min_E='',max_W='',child_checks=child_checks,branches=len(rows),leaves=len(leaves),unresolved_lags=sum(len(E) for E,b,_ in leaves if b<=0))
    assert np.array_equal(np.sort(np.concatenate([E for E,_,_ in leaves])),allE)
    if audit:
        upper=sieve(H)
        actual=np.array([np.count_nonzero(upper[e-B]) for e in allE],dtype=np.int64)
        for row in rows:
            a=actual[(allE>=row['E0'])&(allE<=row['E1'])&(allE%row['stride']==row['phase'])]
            row['actual_min']=int(a.min())
            for k in ('independent_margin','paired_margin','synchronized_margin','forest_margin','best_margin'):assert row[k]<=row['actual_min']
        for E,b,lb in leaves:assert np.all(lb<=actual[np.searchsorted(allE,E)])
        summary.update(min_W=int(actual.min()),min_E=int(allE[actual.argmin()]),max_W=int(actual.max()))
    for h in sorted(set(r['stride'] for r in rows)):
        rr=[r for r in rows if r['stride']==h];print('N',N,'stride',h,'branches',len(rr),'lags',sum(r['lags'] for r in rr),'certs',*[sum(r[k]>0 for r in rr) for k in ('independent_margin','paired_margin','synchronized_margin','forest_margin')],'split',sum(r['status']=='split' for r in rr),flush=True)
    return rows,summary

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--factorials',type=int,nargs='+',default=[8,9]);ap.add_argument('--initial',type=int,default=210);ap.add_argument('--max-stride',type=int,default=30030);ap.add_argument('--phases',nargs='+',type=int);ap.add_argument('--prospective-only',action='store_true');ap.add_argument('--out',type=Path,default=Path('shadow_clock_results'));a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True);rows=[];summ=[];t=time.monotonic();assert a.initial>=2 and a.initial%2==0
    for N in a.factorials:
        r,s=run(N,a.initial,a.max_stride,a.phases,not a.prospective_only);rows+=r;summ.append(s);print(s,flush=True)
        for name,data in [('phase_branches',rows),('anchor_summary',summ)]:
            with (a.out/(name+'.csv')).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
    print('seconds',time.monotonic()-t,flush=True)
if __name__=='__main__':main()
