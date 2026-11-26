#!/usr/bin/env python3
"""Audit exact bin extinction law along one fixed physical target, not a prospective proof."""
import csv, math
import numpy as np
from pathlib import Path
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
H=math.factorial(9);E0=453610;E1=543910;q=601
P=np.asarray(wave_horizon_primes(E1),dtype=np.int64)
F=P[(P>H//2)&(P<=5*H//8)]
for p in (3,5,7):F=F[(E0-F)%p!=0]
ps=[int(p) for p in P if 7<p<q]
# Pick the minimum actual earlier-source occupancy in this one previously tested branch.
owner=np.zeros(E1+1,dtype=np.int32)
for p in P:
    p=int(p)
    if p*p>E1:break
    v=owner[p*p::p];v[v==0]=p
ranks=[]
for E in range(E0,E1+1,420):
    b=E-F;keep=(owner[b]==0)|(owner[b]>=q);ranks.append((len(np.unique(F[keep]%q)),E))
rank,E=min(ranks);T=F.copy();rows=[];threshold=(int(F[-1])-int(F[0]))//(2*q)
for p in ps:
    h=np.bincount(T%q,minlength=q);hit=((E-T)%p==0)&(E-T>=p*p)
    d=np.bincount(T[hit]%q,minlength=q);gone=(h>0)&(h==d);U=T[~hit];h2=np.bincount(U%q,minlength=q)
    assert np.array_equal(h2,h-d)
    assert np.count_nonzero(h)-np.count_nonzero(h2)==gone.sum()
    if p>threshold:assert not np.any(gone&(h>1))
    rows.append(dict(E=E,q=q,p=p,prior_donors=len(T),after_donors=len(U),prior_occupied=int((h>0).sum()),after_occupied=int((h2>0).sum()),raw_removed=len(T)-len(U),extinct_bins=int(gone.sum()),extinct_singletons=int((gone&(h==1)).sum()),extinct_multis=int((gone&(h>1)).sum()),late_single_hit=int(p>threshold)))
    T=U
assert len(np.unique(T%q))==rank
with (HERE/'extinction_trace.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
print('target',E,'initial',len(F),'rank',rows[0]['prior_occupied'],'final',rank,'threshold',threshold,'late extinct',sum(r['extinct_bins'] for r in rows if r['late_single_hit']),'late multi',sum(r['extinct_multis'] for r in rows if r['late_single_hit']),'early extinct',sum(r['extinct_bins'] for r in rows if not r['late_single_hit']),'early multi',sum(r['extinct_multis'] for r in rows if not r['late_single_hit']))
print('selected',[(r['p'],r['after_occupied'],r['after_donors']) for i,r in enumerate(rows) if i in [0,1,2,4,9,19,39,59,79,len(rows)-1]])
