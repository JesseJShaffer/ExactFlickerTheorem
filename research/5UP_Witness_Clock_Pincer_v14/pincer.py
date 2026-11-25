#!/usr/bin/env python3
"""V14: transpose guarded return clocks to lag coordinate. No upper primality labels
in construction; native primes only through the factor horizon. Finite certificates,
not an all-scale Goldbach proof. Uses uint64 for cells with <=64 lags.
"""
import math,csv,argparse
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
PHASES=(12,146,4,6,8,10)

def masks(E,h,L,Q,P,z,lo,hi):
    allbits=np.uint64((1<<L)-1); early=np.zeros(len(Q),np.uint64)
    # At all targets, upper endpoints exceed the midpoint and all p^2 below it.
    assert E-int(Q[-1])>(E+h*(L-1))//2
    for p0 in P[P<z]:
        p=int(p0)
        if h%p==0:
            early[(E-Q)%p==0]|=allbits; continue
        t=((Q-E)*pow(h,-1,p))%p
        while np.any(t<L):
            ok=t<L;early[ok]|=np.left_shift(np.uint64(1),t[ok].astype(np.uint64));t=t+p
    # primitive donor guard; Q consists of odd primes
    primitive=np.zeros(len(Q),np.uint64)
    for i,a0 in enumerate(Q):
        a=int(a0); assert h%a and a>=z>L
        t=(-E*pow(h,-1,a))%a
        if t<L:primitive[i]=np.uint64(1<<t)
    early|=primitive
    # Canonical rough semiprime catalog with clipped quotient-prefix intervals.
    late=np.zeros(len(Q),np.uint64); pairs=[]
    for p0 in P[(P>=z)&(P<=math.isqrt(hi))]:
        p=int(p0);l=max(p,(lo+p-1)//p);u=hi//p
        for g0 in P[np.searchsorted(P,l):np.searchsorted(P,u,side='right')]:
            g=int(g0);x=p*g;pairs.append((p,g,x))
            num=x+Q-E;ok=(num>=0)&(num%h==0)&(num//h<L)
            late[ok]|=np.left_shift(np.uint64(1),(num[ok]//h).astype(np.uint64))
    assert len(set(p for p,g,x in pairs)|set(g for p,g,x in pairs))==sum(1+(p!=g) for p,g,x in pairs)
    assert all(p<pp and g>gg and p+g>=pp+gg for (p,g,x),(pp,gg,xx) in zip(pairs,pairs[1:]))
    return early,late,pairs

def pack(bad,Q,L):
    """Disjoint cover groups. Each group's common bad lag intersection is empty.
    Greedy choice is only an optimization; mask AND=0 is the exact certificate.
    """
    unused=np.ones(len(Q),bool);groups=[];full=np.uint64((1<<L)-1)
    while unused.any():
        remaining=full; group=[]
        while remaining and unused.any():
            ix=np.flatnonzero(unused);counts=np.bitwise_count(bad[ix]&remaining)
            i=int(ix[np.argmin(counts)])
            if int(counts.min())==int(remaining).bit_count():break
            group.append(i);unused[i]=False;remaining&=bad[i]
        if remaining:break
        groups.append(group)
    for group in groups:
        v=full
        for i in group:v &=bad[i]
        assert not v
    assert len({i for g in groups for i in g})==sum(map(len,groups))
    return groups

def audit(E,h,L,Q,P,z,early,late):
    """Independent per-lag direct divisibility audit (not used to build certificates).
    No full upper bitmap or factorization oracle. All sources through sqrt(E1).
    """
    actual=[];screen=[]
    for t in range(L):
        e=E+h*t;x=e-Q;prim=(e%Q!=0);safe=prim.copy();earlytruth=prim.copy()
        for p in P[P<=math.isqrt(e)]:
            hit=(x%p==0)&(x!=p)
            safe &= ~hit
            if p<z:earlytruth&=~hit
        assert np.array_equal(earlytruth,((early>>np.uint64(t))&1)==0)
        assert np.array_equal(safe,(((early|late)>>np.uint64(t))&1)==0)
        actual.append(int(safe.sum()));screen.append(int(earlytruth.sum()))
    return min(actual),min(screen)

def cell(N,kind,phase,E,P,do_audit=True):
    h=420;L=max(2,math.isqrt(E//2)//h+1);E1=E+h*(L-1)
    z=math.isqrt(E1//2)+1;b=(E-3)//z
    Q=P[(P>=z)&(P<=b)]; assert 0<len(Q) and L<=64
    lo=E-int(Q[-1]);hi=E1-int(Q[0]);D=hi-lo
    assert D<2*z and z**3>hi and 2*int(Q[-1])<=E//2
    early,late,pairs=masks(E,h,L,Q,P,z,lo,hi);bad=early|late
    groups=pack(bad,Q,L);earlygroups=pack(early,Q,L)
    # A weaker but unfolding-free late cap: per residue, only product count is needed.
    C=np.bincount([(E-x)%h for p,g,x in pairs],minlength=h)
    residuegroups=[]
    for r in np.unique(Q%h):
        ix=np.flatnonzero(Q%h==r); gs=pack(early[ix],Q[ix],L)
        residuegroups.append((int(r),len(gs)))
    coarse=max(0,len(earlygroups)-len(pairs));phasefloor=sum(max(0,k-int(C[r])) for r,k in residuegroups)
    # Exact energy of product catalog on closed anchored clip; compare to source gaps only,
    # not an assertion of prime-gap bound. Product spacing and witness center pincer.
    xs=sorted(x for p,g,x in pairs);gaps=np.diff([lo-1]+xs+[hi+1]);energy=int(np.dot(gaps,gaps));maxgap=int(max(gaps))
    # For each adjacent ordered LPF/GPF pair, delta sum lock and exact squared-coordinate law.
    centersteps=[];maxerror=0; pincer_checks=0
    for (p,g,x),(pp,gg,xx) in zip(pairs,pairs[1:]):
        alpha=pp-p;beta=g-gg;assert beta>=alpha
        err=xx-x;assert err==gg*alpha-p*beta
        kappa=beta-alpha
        A=alpha*(g-p-alpha)
        kl=max(0,-(-(A-(hi-x))//pp));ku=(A-(lo-x))//pp
        # Only even nonnegative center drops are possible. Physical order g' >= p'.
        ku=min(ku,g-p-2*alpha)
        assert kl<=kappa<=ku and kappa%2==0
        assert ku-kl<2 and (ku//2-((kl+1)//2)+1)==1
        assert kappa>0 or alpha*alpha<=D
        centersteps.append(kappa);maxerror=max(maxerror,abs(err));pincer_checks+=1
    # Independent lower-prime generation + direct screen audit only after groups frozen.
    actual,screen=audit(E,h,L,Q,P,z,early,late) if do_audit else (-1,-1)
    if do_audit:assert max(len(groups),coarse,phasefloor)<=actual and len(earlygroups)<=screen
    row=dict(N=N,subframe=kind,phase=phase,E0=E,E1=E1,lags=L,z=z,bank=len(Q),catalog=len(pairs),width=D,early_groups=len(earlygroups),early_minus_catalog=coarse,early_phase_groups_minus_catalog=phasefloor,joint_groups=len(groups),max_group_size=max(map(len,groups),default=0),group_donors=sum(map(len,groups)),actual_min=actual,screen_min=screen,max_product_gap=maxgap,product_energy=energy,center_drop=sum(centersteps),max_adjacent_product_displacement=maxerror,pincer_checks=pincer_checks)
    cert=[]
    for j,group in enumerate(groups):
        for i in group:cert.append(dict(N=N,subframe=kind,phase=phase,E0=E,E1=E1,group=j,donor=int(Q[i]),quotient=int(Q[i])//math.factorial(N),residual=int(Q[i])%math.factorial(N),rail=int(Q[i])%12,early_mask=hex(int(early[i])),late_mask=hex(int(late[i])),combined_mask=hex(int(bad[i]))))
    events=[];A=math.factorial(N);base=[int(p) for p in P if p<=N];W=math.prod(base)
    S=W*math.prod(p*p for p in base if p*p<=N);C=S*math.prod(p**3 for p in base if p**3<=N)
    def off(x,m):
        r=x%m;return r if 2*r<=m else r-m
    for p,g,x in pairs:
        sq=p==g; R,S0,C0=(1,p,1) if sq else (x,1,1)
        events.append(dict(N=N,subframe=kind,phase=phase,E0=E,E1=E1,x=x,LPF=p,GPF=g,quotient=x//A,residual=x%A,R=R,S=S0,C=C0,D=R*C0,T=S0*C0,rankA=1 if sq else 2,rankB=1 if sq else 2,pseudo='PS_SQ' if sq else 'PS_PB',active_distinct=1,physical_crossing_credit=0,reflected0=E-x,reflected1=E1-x,graded_squareorial=S,graded_offset=off(x,S),full_squareorial=W*W,full_offset=off(x,W*W),graded_cubeorial=C,cube_offset=off(x,C),LPF_period_e1=p//math.gcd(A,p),LPF_period_e2=p*p//math.gcd(A,p*p),GPF_period_e1=g//math.gcd(A,g)))
    return row,cert,events

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9,10,11,12]);ap.add_argument('--no-audit',action='store_true');ap.add_argument('--out-dir',type=Path,default=HERE);args=ap.parse_args();args.out_dir.mkdir(parents=True,exist_ok=True);rows=[];certs=[];events=[]
    for N in args.N:
        H=math.factorial(N);P=np.array(wave_horizon_primes(2*math.isqrt(3*H//2)+100),dtype=np.int64)
        for kind in (1,2):
            lo,hi=(H+2,5*H//4) if kind==1 else (5*H//4+2,3*H//2);mid=(lo+hi)//2
            for phase in PHASES:
                E=mid+(phase-mid)%420;r,c,v=cell(N,kind,phase,E,P,not args.no_audit);rows.append(r);certs.extend(c);events.extend(v)
                print(N,kind,phase,'lags',r['lags'],'early',r['early_groups'],'joint',r['joint_groups'],'actual',r['actual_min'],flush=True)
        for name,data in [('cells.csv',rows),('groups.csv',certs),('offset_events.csv',events)]:
            with (args.out_dir/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
if __name__=='__main__':main()
