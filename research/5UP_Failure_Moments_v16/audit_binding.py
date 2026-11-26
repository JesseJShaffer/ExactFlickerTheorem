#!/usr/bin/env python3
"""Post-certificate direct-divisibility audit; not imported by failure.py."""
from fractions import Fraction
import math,csv,numpy as np
from native_v07_reference import wave_horizon_primes
E0=7005398408;h=420;J=141;z=math.isqrt((E0+h*(J-1))//2)+1;b=(E0-3)//z
P=np.array(wave_horizon_primes(2*z+100),np.int64);Q=P[(P>=z)&(P<=b)];ok=np.ones(len(Q),bool)
for p in (2,3,5,7,11):ok&=(E0-Q)%p!=0
Q=Q[ok];n=len(Q);B=16;k=80;C=459;j=13;s=5
actual=[];counts=[]
for t in range(0,J,11):
    E=E0+h*t;x=E-Q;safe=E%Q!=0
    for p in P[P<=math.isqrt(E)]:safe&=(x%p!=0)|(x==p)
    actual.append(int(safe.sum()));counts.append(sum(not safe[l:l+B].any() for l in range(0,n,B)))
M=sum(math.comb(n-w,k) for w in actual);den=math.comb(n,k)
S1=sum(counts);S2=sum(math.comb(d,2) for d in counts);U=Fraction(C*(1<<s)+n*j-C,n*(1<<s))
assert Fraction(M,den)<=U<1 and S1<=30 and S2<=36 and min(actual)>=82
with open('binding_audit.csv','w',newline='') as f:
    wr=csv.writer(f);wr.writerow(['t','E','actual_winners','failed_clusters']);wr.writerows((t,E0+h*t,w,d) for t,w,d in zip(range(0,J,11),actual,counts))
with open('binding_moment.txt','w') as f:f.write(f'n={n}\nJchild={j}\nk={k}\nM_k={M}\nchoose_n_k={den}\nratio={Fraction(M,den)}\nupper={U}\nS1={S1}\nS2={S2}\nactual_min={min(actual)}\n')
