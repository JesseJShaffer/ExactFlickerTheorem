#!/usr/bin/env python3
"""Exact max-min depth compilation of the J1 extremis clip. No prime test
in the producer: rail masks from guarded native clocks. Finite audit only."""
import math,csv,json,time,gzip
from pathlib import Path
import numpy as np
from compile_flicker import wave_horizon_primes,promotion,ceildiv,rsc_record
R=(1,5,7,11); SELECT={0:(5,7),2:(7,7),4:(5,11),6:(7,11),8:(1,7),10:(5,5)}
LANES=[(e,a,(e-a)%12) for e in range(0,12,2) for a in R if (e-a)%12 in R]
ROOT=Path(__file__).parent

def rail_wave(r,l,h,P):
    assert l>=0 and h>l
    owners=np.zeros(h-l,np.int32); xs=12*np.arange(l,h,dtype=np.int64)+r
    for p in P:
        if p*p>int(xs[-1]):break
        if p<5:continue
        L=max(l,ceildiv(p*p-r,12)); phase=(-r*pow(12,-1,p))%p
        f=L+(phase-L)%p
        if f<h:
            v=owners[f-l:h-l:p];v[v==0]=p
    live=(owners==0)&(xs>=5)
    bits=int.from_bytes(np.packbits(live,bitorder='little').tobytes(),'little')
    return bits,owners,live

def independent(l,h):
    """Separate full-integer segmented sieve; used only after producer."""
    p=np.ones(math.isqrt(h-1)+1,bool);p[:2]=False
    for k in range(2,math.isqrt(len(p)-1)+1):
        if p[k]:p[k*k::k]=False
    b=np.ones(h-l,bool)
    if l<2:b[:max(0,2-l)]=False
    for k in np.flatnonzero(p):
        k=int(k);f=max(k*k,ceildiv(l,k)*k)
        if f<h:b[f-l::k]=False
    return b

def write(name,rows):
    if not rows:return
    op=gzip.open if name.endswith('.gz') else open
    with op(ROOT/name,'wt',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def compile_depth(N,E0,count,P):
    A=math.factorial(N);W=math.factorial(N-1);E1=E0+2*(count-1)
    assert E0%2==0 and W<=E0-2 and E1-3<A*A
    lphys=E0-W;hphys=E1+1
    U={};F={};naddr=0
    for r in R:
        l=max(0,ceildiv(lphys-r,12));h=ceildiv(hphys-r,12)
        bits,o,b=rail_wave(r,l,h,P);U[r]=(l,h,bits,o,b);naddr+=len(b)
        l0=max(0,ceildiv(3-r,12));h0=ceildiv(W-r,12)
        _,_,b0=rail_wave(r,l0,h0,P);F[r]=[12*(l0+int(i))+r for i in np.flatnonzero(b0)]
    depth=np.zeros((count,len(LANES)),np.int32);witness=np.zeros_like(depth)
    n_shifts=0;covered_addresses=0
    for k,(e,ra,rb) in enumerate(LANES):
        Q0=ceildiv(E0-e,12);Q1=(E1-e)//12;J=Q1-Q0+1;first=(12*Q0+e-E0)//2
        assert J>0
        clip=(1<<J)-1;ul,uh,ub,_,_=U[rb];c=(ra+rb-e)//12;covered=0
        for a in sorted(F[ra],key=lambda a:(-min(a,W-1-a),a)):
            d=min(a,W-1-a)//2
            if d<1:continue
            i=(a-ra)//12;offset=Q0-c-i-ul
            assert offset>=0 and offset+J<=uh-ul
            mask=(ub>>offset)&clip;n_shifts+=1
            new=mask&~covered;covered|=mask
            while new:
                bit=new&-new;j=bit.bit_length()-1;ix=first+6*j
                depth[ix,k]=d;witness[ix,k]=a;new^=bit;covered_addresses+=1
            if covered==clip:break
    full=depth.max(axis=1);safe=depth[:,[k for k,l in enumerate(LANES) if l[2]!=1]].max(axis=1)
    sel=depth[:,[k for k,(e,a,b) in enumerate(LANES) if (a,b)==SELECT[e]]].max(axis=1)
    # Prime 3 is a separate header, never a unit-rail lane. Depth only 1.
    header=np.zeros(count,np.int32)
    for t in range(count):
        b=E0+2*t-3;r=b%12
        if r in U:
            l,h,bits,_,live=U[r];q=(b-r)//12
            if live[q-l]:header[t]=1
    # Independent exact max depth, including all source-derived bitstreams.
    check=independent(lphys,hphys);lower=independent(0,W)
    checks=0
    for r,(l,h,bits,o,b) in U.items():
        assert np.array_equal(b,check[12*np.arange(l,h)+r-lphys]);checks+=len(b)
        assert F[r]==[int(a) for a in np.flatnonzero(lower) if a>=5 and a%12==r]
    compare=np.zeros_like(depth)
    for k,(e,ra,rb) in enumerate(LANES):
        ts=np.arange((e-E0)%12//2,count,6);Es=E0+2*ts
        for a in F[ra]:
            d=min(a,W-1-a)//2
            valid=check[Es-a-lphys]
            compare[ts,k]=np.maximum(compare[ts,k],valid*d)
    assert np.array_equal(compare,depth)
    assert np.array_equal(header,check[E0+2*np.arange(count)-3-lphys].astype(np.int32))
    return depth,witness,full,safe,sel,header,dict(physical_owner_addresses=naddr,independent_upper_checks=checks,lane_depth_checks=count*len(LANES)//6,donor_mask_shifts=n_shifts,first_depth_assignments=covered_addresses)

def greedy(D,cap=None):
    """Maximum feasible next frame; a zero is reported, never skipped."""
    out=[];i=0;n=len(D)
    while i<n:
        m=10**9;j=i
        while j<n:
            z=min(m,int(D[j]),cap if cap is not None else 10**9)
            if j-i+1>z:break
            m=z;j+=1
        if j==i:return out,i
        out.append((i,j));i=j
    return out,None

def independent_dp(D):
    n=len(D);dp=np.full(n+1,n+1,np.int32);dp[n]=0
    for i in range(n-1,-1,-1):
        # Longest feasible endpoint via cumulative minimum, independently
        # evaluating every admissible successor in dynamic programming.
        k=min(int(D[i]),n-i)
        if k:
            good=np.minimum.accumulate(D[i:i+k])>=np.arange(1,k+1)
            j=int(good.sum());dp[i]=1+int(dp[i+1:i+j+1].min())
    return int(dp[0])

def fixed_lane_greedy(depth,E0):
    n=len(depth);out=[];i=0
    while i<n:
        m=np.full(len(LANES),10**9,np.int32);seen=set();j=i
        while j<n:
            e=(E0+2*j)%12;ks=[k for k,l in enumerate(LANES) if l[0]==e];z=m.copy();z[ks]=np.minimum(z[ks],depth[j,ks]);f=seen|{e}
            if any(max(z[k] for k,l in enumerate(LANES) if l[0]==ee)<j-i+1 for ee in f):break
            m=z;seen=f;j+=1
        if j==i:return out,i
        chosen={e:max((k for k,l in enumerate(LANES) if l[0]==e),key=lambda k:int(m[k])) for e in seen}
        out.append((i,j,chosen));i=j
    return out,None

def main():
    P=wave_horizon_primes(math.factorial(7)-1);P8=promotion(7,P);summ=[];frames=[];certs=[];audit=[];replay=[]
    old={int(r['E']):r for r in csv.DictReader((ROOT/'v25_failures.csv').open())}
    for label,N,E0,count,pr in [('stress7',7,25281602,60000,P),('stress8',8,25281602,60000,P8),('prefix_handoff8',8,223093292,6000,P8)]:
        start=time.monotonic();D,V,F,S,T,H,A=compile_depth(N,E0,count,pr);W=math.factorial(N-1);Es=E0+2*np.arange(count)
        for e in range(0,12,2):
            ids=np.flatnonzero(Es%12==e)
            for name,arr in [('full',F),('safe',S),('preferred',T),('full_header',np.maximum(F,H))]:
                x=arr[ids];summ.append(dict(case=label,N=N,family=f'E{e:02}',policy=name,targets=len(x),terminal_zeros=int((x==0).sum()),min_width=2*int(x.min()),median_width=2*int(np.median(x)),max_width=2*int(x.max()),zeros_at_120=int((x<60).sum())))
        if label=='stress7':
            for i,E in enumerate(Es):
                r=old.get(int(E));assert (T[i]<60)==(r is not None)
                if r:assert (F[i]<60)==(int(r['full'])==0) and (S[i]<60)==(int(r['safe'])==0)
            A['v25_failure_flag_checks']=count
        schedules=[]
        for policy,arr in [('full',F),('safe',S),('preferred',T),('full_header',np.maximum(F,H))]:
            g,fail=greedy(arr);schedules.append(dict(policy=policy,frames=len(g),first_uncovered=None if fail is None else int(Es[fail]),min_width=min((2*(j-i) for i,j in g),default=0),max_width=max((2*(j-i) for i,j in g),default=0)))
            if fail is None:
                assert independent_dp(arr)==len(g)
            if policy=='full':
                assert fail is None
                for i,j in g:
                    width=2*(j-i);h=int(Es[i])-2;assert W<=h and int(F[i:j].min())>=j-i
                    frames.append(dict(case=label,policy=policy,H=h,Delta=width,E_first=int(Es[i]),E_last=int(Es[j-1]),min_depth_width=2*int(F[i:j].min())))
                    for t in range(i,j):
                        e=int(Es[t]%12);preferred=next(k for k,l in enumerate(LANES) if l==(e,*SELECT[e]));ks=[k for k,l in enumerate(LANES) if l[0]==e and D[t,k]>=j-i]
                        k=min(ks,key=lambda k:(k!=preferred,LANES[k][2]==1,-int(D[t,k]),k));a=int(V[t,k]);E=int(Es[t]);b=E-a;s=t-i;idx=(a-3)//2-s
                        assert idx>=0 and a==3+2*(s+idx) and b==h-1-2*idx and 2*idx+1<=h and width<=a and a+width<W and a<=E//2
                        certs.append(dict(case=label,H=h,Delta=width,E=E,family=f'E{e:02}',lower=LANES[k][1],upper=LANES[k][2],a=a,b=b,s=s,j=idx,depth_width=2*int(D[t,k]),preferred=k==preferred,upper_no_R1=LANES[k][2]!=1))
                # At every reset, the old coordinate j+k is replayed. Check
                # endpoints of exact common physical overlap (not bitmap).
                for (i,j),(u,v) in zip(g,g[1:]):
                    assert j==u
                    H0=int(Es[i])-2;H1=int(Es[u])-2;k=(H1-H0)//2
                    # pinned upper sliver [H-W+3,H-1], odd slots
                    L=max(H0-W+3,H1-W+3);U=H0-1
                    if L<=U:
                        for b in (L,U):
                            oldj=(H0-1-b)//2;newj=(H1-1-b)//2;assert newj==oldj+k
                    replay.append(dict(case=label,H_old=H0,H_new=H1,shift=k,overlap_slots=max(0,(U-L)//2+1)))
        fixed,fail=fixed_lane_greedy(D,E0);assert fail is None
        schedules.append(dict(policy='one_lane_per_family_per_frame',frames=len(fixed),first_uncovered=None,min_width=min(2*(j-i) for i,j,_ in fixed),max_width=max(2*(j-i) for i,j,_ in fixed)))
        for i,j,chosen in fixed:
            for e,k in chosen.items():assert np.min(D[i:j,k][Es[i:j]%12==e])>=j-i
            frames.append(dict(case=label,policy='one_lane_per_family_per_frame',H=int(Es[i])-2,Delta=2*(j-i),E_first=int(Es[i]),E_last=int(Es[j-1]),min_depth_width=2*min(int(np.min(D[i:j,k][Es[i:j]%12==e])) for e,k in chosen.items())))
        A.update(case=label,N=N,targets=count,seconds=round(time.monotonic()-start,3),schedules=schedules);audit.append(A);print(json.dumps(A),flush=True)
    write('species_depth.csv',summ);write('frames.csv',frames);write('witness_receipts.csv.gz',certs);write('replay.csv',replay);(ROOT/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
if __name__=='__main__':main()
