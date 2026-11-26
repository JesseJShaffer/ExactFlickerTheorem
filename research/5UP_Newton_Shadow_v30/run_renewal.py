#!/usr/bin/env python3
"""Exact +6 run-pair renewal on fixed physical A.7 clips. Native pulse masks;
independent sieve audit. No upper label or successful target used to choose clips.
"""
import csv,json,math
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
from fractional import seed,grid,audit_grid
ROOT=Path(__file__).parent

def prime_clip(lo,hi,P):
    assert 0<=lo<=hi
    x=np.arange(lo,hi,dtype=np.int64);live=x>=2
    for p in P:
        if p*p>=hi:break
        live &= ~((x>=p*p)&(x//p-(x-1)//p==1))
    # separate audit by conventional segmented sieve
    test=np.ones(hi-lo,bool);test[:max(0,2-lo)]=False
    for p in P:
        if p*p>=hi:break
        start=max(p*p,((lo+p-1)//p)*p)
        if start<hi:test[start-lo::p]=False
    assert np.array_equal(live,test)
    return set(map(int,x[live&(x%2==1)]))

def runs(S):
    out=[]
    for a in sorted(S):
        if a-6 in S:continue
        n=1
        while a+6*n in S:n+=1
        assert n<= (5 if a==5 else 4)
        out.append((a,n))
    assert {a+6*j for a,n in out for j in range(n)}==S
    assert sum(n for a,n in out)==len(S)
    return out

def overlap(a,m,b,n,E,lo=None,hi=None):
    # optional fractional/half clipping of lower arm, half-open physical [lo,hi)
    d=E-a-b
    if d%6:return 0
    t=d//6;L=max(0,t-n+1);U=min(m-1,t)
    if lo is not None:L=max(L,-((a-lo)//6))
    if hi is not None:U=min(U,(hi-1-a)//6)
    return max(0,U-L+1)

def compile_runs(A,B,E0,E1):
    """Run-pair rectangle -> interval life and exact multiplicity profile.
    Track 6 children separately; grouped start sums by lengths and residues.
    Work limited to finite clips; no assumption on uniform complexity.
    """
    L=runs(A);R=runs(B);hist=Counter();raw=0
    for a,m in L:
        for b,n in R:
            s=a+b;end=s+6*(m+n-2)
            if end<E0 or s>E1:continue
            hist[s,m,n]+=1;raw+=1
    stats=defaultdict(Counter)
    for (s,m,n),v in hist.items():
        for t in range(m+n-1):
            E=s+6*t
            if not E0<=E<=E1:continue
            z=stats[E];z['active']+=v;z['ordered']+=v*max(0,min(m-1,t)-max(0,t-n+1)+1)
            z['born']+=v*(t==0);z['ending']+=v*(t==m+n-2)
            z['age_max']=max(z['age_max'],t)
    return stats,L,R,raw,len(hist)

def audit_case(name,N,H,E0,E1,alo,ahi,blo,bhi,mode,P,delta):
    A=prime_clip(alo,ahi,P);B=prime_clip(blo,bhi,P)
    S,L,R,raw,nh=compile_runs(A,B,E0,E1);rows=[];checks=0
    startsA={a for a,n in L};startsB={b for b,n in R};endsA={a+6*(n-1) for a,n in L};endsB={b+6*(n-1) for b,n in R}
    for E in range(E0,E1+1,2):
        z=S[E];p=[a for a in A if E-a in B];assert z['ordered']==len(p)
        assert z['born']==sum(a in startsA and E-a in startsB for a in p)
        assert z['ending']==sum(a in endsA and E-a in endsB for a in p)
        if E-6>=E0:assert z['active']==S[E-6]['active']+z['born']-S[E-6]['ending']
        diag=int(E//2 in A and E//2 in B)
        if A==B:
            assert (len(p)+diag)%2==0;W=(len(p)+diag)//2
        else:
            assert all(a<=E//2 for a in p);W=len(p)
        # original ratchet coordinates and full fractional window partition of unordered hits
        frac=[0]*6;rail=Counter();replay=0;intrinsic=0
        for a in p:
            b=E-a
            if a>b:continue
            s=(E-H-2)//2 if H is not None else 0
            if H is not None:
                j=(a-3)//2-s
                assert j>=0 and H-1-2*j==b and 2*j+1<=H
            k=(12*a-1)//E;assert 0<=k<6;frac[k]+=1
            rail[a%12,b%12]+=1
            replay+=int(a-6 in A or b-6 in B)
            # intrinsic vs clipped birth: global test handled separately on full run
        assert sum(frac)==W and sum(rail.values())==W
        # six children retained; no inference from aggregate sums.
        rows.append(dict(case=name,N=N,H=H or 0,Delta=delta,E=E,family=f'E{E%12:02}',W=W,ordered=z['ordered'],active=z['active'],births=z['born'],expiring=z['ending'],max_age=z['age_max'],clip_replay=replay,clip_birth=W-replay,**{f'W{k+1}':n for k,n in enumerate(frac)},rail_counts=';'.join(f'{a}:{b}:{n}' for (a,b),n in sorted(rail.items()))))
        checks+=1
    # verify rectangle multiplicity on representative targets and fractional clipped lower range.
    for E in range(E0,E1+1,max(2,2*((E1-E0)//24+1))):
        for k in range(6):
            lo=(k*E)//12+1;hi=min(E//2+1,((k+1)*E)//12+1)
            got=sum(overlap(a,m,b,n,E,lo,hi) for a,m in L for b,n in R)
            expect=sum(lo<=a<hi and E-a in B for a in A)
            assert got==expect
    summ=dict(case=name,N=N,H=H or 0,Delta=delta,mode=mode,targets=len(rows),min_W=min(r['W'] for r in rows),zero=sum(r['W']==0 for r in rows),zero_clip_replay=sum(r['clip_replay']==0 for r in rows),run_pairs=raw,grouped_birth_types=nh,lower_runs=len(L),upper_runs=len(R),lower_primes=len(A),upper_primes=len(B),max_run=max(n for a,n in L+R),max_age=max(r['max_age'] for r in rows),active_min=min(r['active'] for r in rows))
    return rows,summ,L,R

def save(name,r):
    with (ROOT/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(r[0]));w.writeheader();w.writerows(r)

def main():
    P=seed(5039);g=grid(5040,P,10092);audit_grid(g)
    # exact original low v28 range (same 5032 predecessor steps)
    configs=[('full_reference',7,None,12,10080,3,10081,3,10081,'full',0)]
    for H,d,N in [(120,24,5),(720,120,6),(5040,720,7),(5760,720,7),(6480,720,7),(7920,720,7)]:
        # tracker midpoint core [H/4,3H/4], both endpoints strictly below H
        lo=(H+3)//4;hi=3*H//4+1
        configs.append((f'mid_{H}',N,H,H+2,H+d,lo,hi,lo,hi,'midpoint',d))
    # Targeted v25 binding frame and reconstructed child; retain same actual target, not new scale.
    for H,d in [(25316040,120),(25316040,60),(25316040,30),(25316100,120)]:
        configs.append((f'ext_{H}_{d}',7,H,H+2,H+d,d,720-d,H-720+3,H,'extremis',d))
    rows=[];summ=[];allruns=[];rr=[]
    for name,N,H,E0,E1,al,ah,bl,bh,mode,d in configs:
        assert max(ah-1,bh-1)<math.factorial(7)**2
        r,s,L,R=audit_case(name,N,H,E0,E1,al,ah,bl,bh,mode,P,d);rows+=r;summ.append(s)
        for arm,runs0 in [('lower',L),('upper',R)]:
            for a,n in runs0:allruns.append(dict(case=name,arm=arm,start=a,length=n,end=a+6*(n-1),rail=a%12,mod6=a%6))
        print(s,flush=True)
    # Repeating middle reset transport: common physical core and run boundary edits.
    for H,d in [(120,24),(720,120),(5040,720),(5760,720),(6480,720),(7920,720)]:
        L=(H+3)//4;U=3*H//4+1;L1=(H+d+3)//4;U1=3*(H+d)//4+1
        A=prime_clip(L,U,P);B=prime_clip(L1,U1,P);C=A&B
        for x in (A,B):assert x==C|(x-C)
        # pointwise start/end marker changes only in changed addresses or their +/-6 neighbors
        delta=A^B;Sa={a for a,n in runs(A)};Sb={a for a,n in runs(B)};Ta={a+6*(n-1) for a,n in runs(A)};Tb={a+6*(n-1) for a,n in runs(B)}
        assert Sa^Sb <= delta|{a+6 for a in delta};assert Ta^Tb<=delta|{a-6 for a in delta}
        rr.append(dict(H=H,Delta=d,old_primes=len(A),retained=len(C),removed=len(A-C),added=len(B-C),start_edits=len(Sa^Sb),end_edits=len(Ta^Tb),max_start_edits=2*len(delta),max_end_edits=2*len(delta)))
    save('targets.csv',rows);save('cases.csv',summ);save('runs.csv',allruns);save('reset_marker_edits.csv',rr)
    sp=[]
    for name,*_ in configs:
        for e in range(0,12,2):
            z=[r for r in rows if r['case']==name and r['E']%12==e]
            if z:sp.append(dict(case=name,family=f'E{e:02}',targets=len(z),min_W=min(r['W'] for r in z),zeros=sum(r['W']==0 for r in z),min_active=min(r['active'] for r in z),zero_replay=sum(r['clip_replay']==0 for r in z),births=sum(r['births'] for r in z),expirations=sum(r['expiring'] for r in z)))
    save('species.csv',sp)
    print('targets',len(rows),'cases',len(summ),'runs',len(allruns))
if __name__=='__main__':main()
