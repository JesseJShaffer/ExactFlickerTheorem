#!/usr/bin/env python3
"""Product-conditioned ordered crossing credit, and lag-uniform period envelopes.
Native WaveSegment prime source; no upper primality labels in certificate construction.
NumPy; bounded experimental ranges. Use --audit only for independent final checks.
"""
import argparse,math,csv,time
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes

def cap(B,ps,p,q):
    # q is the later source; at most K earlier active distinct sources including p.
    prod=p*q; k=1
    for r in ps:
        if r>=q:break
        if r==p:continue
        if prod*r>B:break
        prod*=r;k+=1
    return k

def symmetric_cap(B,ps,p,q):
    prod=p*q; k=2
    for r in ps:
        if r==p or r==q:continue
        if prod*r>B:break
        prod*=r;k+=1
    return k

def rays(lo,hi,ps):
    # Use global bound hi. At site b, each later source can credit <=1.
    # Scale all rational edge weights to common positive integer denominator.
    M=1;R=0
    for p in ps:
        if M*p>hi:break
        M*=p;R+=1
    D=math.lcm(*range(1,max(2,R)+1));n=hi-lo+1
    U=np.zeros(n,np.int16);weighted=np.zeros(n,np.int32);uniform=np.zeros(n,np.int32);symmetric=np.zeros(n,np.int32);anchors=np.zeros(n,np.int32);hybrid=np.zeros(n,np.int32)
    pair_rows=[]
    for j,q in enumerate(ps):
        a=max(q*q,((lo+q-1)//q)*q)
        if a>hi:continue
        U[a-lo::q]+=1
        if not j:continue
        # Earlier-pair credit conditioned on p,q, including the square onset of q.
        for p in ps[:j]:
            m=p*q
            if m>hi:break
            start=max((q*q+m-1)//m,(lo+m-1)//m)*m
            if start>hi:continue
            k=cap(hi,ps,p,q);w=D//k
            assert D%k==0
            weighted[start-lo::m]+=w
            uniform[start-lo::m]+=2*D//max(2,R)
            symmetric[start-lo::m]+=2*D//symmetric_cap(hi,ps,p,q)
            pair_rows.append((p,q,m,k,w,start))
        # Two-anchor exact union. For each q, take max with weighted earlier credit.
        # Work only along this q-ray rather than a dense tensor.
        b=np.arange(a,hi+1,q,dtype=np.int64);nq=len(b);cw=np.zeros(nq,np.int32)
        for p in ps[:j]:
            m=p*q
            if m>hi:break
            start=max((q*q+m-1)//m,(lo+m-1)//m)*m
            if start>hi:continue
            cw[(start-a)//q::p]+=D//cap(hi,ps,p,q)
        ca=((b%ps[0]==0) | ((b%ps[1]==0) if j>=2 else False)).astype(np.int32)*D
        assert np.all(cw<=D)
        anchors[a-lo::q]+=ca;hybrid[a-lo::q]+=np.maximum(ca,cw)
    return D,R,U,weighted,uniform,symmetric,anchors,hybrid,pair_rows

def residue_extrema(F,E0,h,L,m,guard,kind):
    # Exact reachable phase set, no full joint target evaluation.
    # Monotone guard: lower endpoint for a compulsory floor, upper for a cap.
    end=E0+h*(L-1); E=E0 if kind=='min' else end
    X=F[F<=E-guard];hist=np.bincount(X%m,minlength=m)
    period=m//math.gcd(m,h)
    r=(E0+h*np.arange(min(L,period),dtype=np.int64))%m
    return int(hist[r].min() if kind=='min' else hist[r].max())

def floor_envelope(F,E0,h,L,ps,hi,D,pairs):
    # Lower bound per individual crossing, and raw upper bound. Sum extrema is
    # deliberately a relaxation; does not construct a joint lag sequence.
    U=sum(residue_extrema(F,E0,h,L,q,q*q,'max') for q in ps)
    C=0
    for p,q,m,k,w,start in pairs:
        # Large modulus with fewer donors than reachable phases has zero minimum.
        if m//math.gcd(m,h)>=len(F)+1 and L>len(F):continue
        # Sparse hist for large m avoids allocating a dense product period.
        X=F[F<=E0-q*q]
        period=m//math.gcd(m,h);n=min(L,period)
        if n>len(X):continue
        # Determine membership in the phase orbit using modular inversion.
        g=math.gcd(m,h);z=X[(X-E0)%g==0];t=((z-E0)//g*pow(h//g,-1,period))%period
        t=t[t<n];v,c=np.unique(t,return_counts=True)
        if len(v)==n:C+=w*int(c.min())
    return U,C

def run(N,phases,step,mode,audit,do_env):
    H=math.factorial(N);Dlt=H//N if mode=='legacy' else H//2
    # Common donor subset in full old-bitmap [3,H): for H+2..H+Delta,
    # a in (Delta, (H+2)/2] ensures all partners in [3,H). At Delta=H/2
    # instead choose [H/2+1,3H/4] (ordered donor orientation, no a<=b claim).
    loA,hiA=(Dlt+1,(H+2)//2) if mode=='legacy' else (H//2+1,3*H//4)
    primes=np.asarray(wave_horizon_primes(hiA),dtype=np.int64);B=primes[(primes>=loA)&(primes>=5)]
    lo=H+2-int(B[-1]);hi=H+Dlt-int(B[0]);ps=[int(p) for p in primes if 7<p<=math.isqrt(hi)]
    scale,R,U,C,C0,Cs,A,J,pairs=rays(lo,hi,ps)
    # Independent reference only when requested, after all prospective ray tables built.
    ref=None
    rows=[];checks=[]
    for E0 in range(H+2,min(H+Dlt+1,H+2+step),2):
        if phases and E0%210 not in phases:continue
        E1=E0+step*((H+Dlt-E0)//step);L=(E1-E0)//step+1
        F=B.copy()
        for p in (3,5,7):
            assert step%p==0 and E0-int(B[-1])>=p*p
            F=F[(E0-F)%p!=0]
        # Each rail is a disjoint donor class; mod 420 locks all six E families.
        for rail in (0,1,5,7,11):
            f=F if rail==0 else F[F%12==rail]
            if not len(f):continue
            vals=[]
            for E in range(E0,E1+1,step):
                ix=E-f-lo;u=int(U[ix].sum());c=int(C[ix].sum());c0=int(C0[ix].sum());a=int(A[ix].sum());j=int(J[ix].sum())
                vals.append((u,c,c0,a,j,int(Cs[ix].sum()),int(np.maximum(J[ix],Cs[ix]).sum())))
            v=np.asarray(vals,dtype=np.int64);base=scale*(len(f)-v[:,0]);ceil=lambda x:-((-int(x))//scale)
            row=dict(N=N,H=H,mode=mode,stride=step,phase=E0%step,E_family=E0%12,rail=rail,E0=E0,E1=E1,lags=L,donors=len(f),Rcap=R,scale=scale,raw_margin=int(len(f)-v[:,0].max()),uniform_pair_margin=ceil((base+v[:,2]).min()),ordered_weighted_margin=ceil((base+v[:,1]).min()),two_anchor_margin=ceil((base+v[:,3]).min()),hybrid_margin=ceil((base+v[:,4]).min()),symmetric_margin=ceil((base+v[:,5]).min()),portfolio_margin=ceil((base+v[:,6]).min()),symmetric_credit_min_scaled=int(v[:,5].min()),portfolio_credit_min_scaled=int(v[:,6].min()),credit_min_scaled=int(v[:,1].min()),hybrid_credit_min_scaled=int(v[:,4].min()),actual_min='')
            if do_env and rail==0:
                u,c=floor_envelope(f,E0,step,L,ps,hi,scale,pairs);row.update(envelope_raw=u,envelope_credit_scaled=c,envelope_margin=ceil(scale*(len(f)-u)+c))
            else:row.update(envelope_raw='',envelope_credit_scaled='',envelope_margin='')
            rows.append(row);checks.append((row,f))
    if audit:
        ref=np.ones(H+1,dtype=bool);ref[:2]=False
        for p in range(2,math.isqrt(H)+1):
            if ref[p]:ref[p*p::p]=False
        assert np.array_equal(np.flatnonzero(ref[:hiA+1]),primes)
        for row,f in checks:
            act=[]
            for E in range(row['E0'],row['E1']+1,step):
                ix=E-f-lo;truth=ref[E-f];excess=np.maximum(U[ix]-1,0)
                assert np.all(J[ix]<=scale*excess) and np.all(C[ix]<=scale*excess) and np.all(Cs[ix]<=scale*excess)
                assert np.all((U[ix]==0)==truth)
                act.append(int(truth.sum()))
            row['actual_min']=min(act)
            for key in ['uniform_pair_margin','ordered_weighted_margin','two_anchor_margin','hybrid_margin','symmetric_margin','portfolio_margin','envelope_margin']:
                if row[key]!='':assert row[key]<=row['actual_min']
    return rows

def main():
    p=argparse.ArgumentParser();p.add_argument('--N',nargs='+',type=int,default=[8,9,10]);p.add_argument('--phases',nargs='+',type=int,default=[2,32,54,92,146,206]);p.add_argument('--step',type=int,default=420);p.add_argument('--mode',choices=['legacy','full'],default='legacy');p.add_argument('--audit',action='store_true');p.add_argument('--envelope',action='store_true');p.add_argument('--out',type=Path,default=Path('results.csv'));a=p.parse_args();assert a.step%420==0 and all(8<=n<=10 for n in a.N);rows=[];t=time.monotonic()
    for N in a.N:
        r=run(N,a.phases,a.step,a.mode,a.audit,a.envelope);rows+=r
        rr=[x for x in r if x['rail']==0];print(N,a.mode,len(rr),[(k,min(x[k] for x in rr),sum(x[k]>0 for x in rr)) for k in ['raw_margin','uniform_pair_margin','ordered_weighted_margin','two_anchor_margin','hybrid_margin','symmetric_margin','portfolio_margin']+(['envelope_margin'] if a.envelope else [])],round(time.monotonic()-t,2),flush=True)
        with a.out.open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
