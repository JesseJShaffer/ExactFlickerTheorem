#!/usr/bin/env python3
import csv,gzip,math,json
from pathlib import Path
from compile_flicker import affine_clock,depth,wave_horizon_primes
root=Path(__file__).parent
n=0;prom=0
for N in (7,8,9):
    A=math.factorial(N);B=A*(N+1)
    P=wave_horizon_primes(min(A-1,1000))
    for t in (0,1,N,N+1,A//2,A-1):
        for r in (0,1,A//2,A-1):
            x=A*t+r
            for d in (-720,-120,-2,0,2,120,720):
                y=x+d
                if y<1:continue
                c,r1=divmod(r+d,A);t1=t+c
                assert (t1,r1)==divmod(y,A)
                T,v=divmod(t1,N+1);r2=A*v+r1
                assert (T,r2)==divmod(y,B);prom+=1
                for p in P:
                    for e in (1,2,3):
                        m=p**e;phase=(-t*A)%m;phase1=(-t1*A)%m
                        assert phase1==(phase-c*A)%m
                        clock=affine_clock(r1,A,m)
                        assert (clock is not None and (t1-clock[0])%clock[1]==0)==bool(depth(y,m))==(r1%m==phase1)
                        assert depth(y,m)==int(r2%m==(-T*B)%m)
                        n+=1
# Compare exact/pseudo metadata for physical x occurring on multiple anchors.
seen={};cross=0
with gzip.open(root/'rsc_metadata.csv.gz','rt') as f:
    for r in csv.DictReader(f):
        x=int(r['x']);N=int(r['N']);tup=tuple(r[k] for k in ('R','S','C','k','j','j0','ell','c0','shared','B','rankA','rankB','pseudo','LPF','GPF','support'))
        if x in seen:
            N0,prev=seen[x];assert prev==tup
            if N!=N0:cross+=1
        else:seen[x]=(N,tup)
(root/'clock_transport_audit.json').write_text(json.dumps(dict(clock_equivalence_checks=n,coordinate_promotion_checks=prom,cross_anchor_metadata_checks=cross),indent=2)+'\n');print(n,prom,cross)
