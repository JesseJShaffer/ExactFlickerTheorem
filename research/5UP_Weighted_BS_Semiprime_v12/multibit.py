"""Representative-lag audit of first-owner multibit conversion, all six even families.
Retrospective ledger, not a survival certificate. No cube cutoff replaces the square horizon.
"""
import math,csv
from pathlib import Path
import numpy as np
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent
rows=[]
for N in (9,10,11):
 H=math.factorial(N);P=np.array(wave_horizon_primes(H-1),dtype=np.int64);q=int(P[np.searchsorted(P,math.isqrt(H-1),side='right')-1]);ps=P[(P>7)&(P<q)]
 owner=np.zeros(H,np.uint16)
 for p0 in ps:
  p=int(p0);v=owner[p*p::p];v[v==0]=p
 for kind in (1,2):
  lo,hi=(H+2,5*H//4) if kind==1 else (5*H//4+2,3*H//2)
  for phase in (12,146,4,6,8,10):
   E0=lo+(phase-lo)%420;L=(hi-E0)//420+1;end=E0+420*(L-1);E=E0+420*(L//2)
   F=P[(P>=max(H//4+1,end-H+1,q+1))&(P<=E0//2)]
   for p in (3,5,7):F=F[(E-F)%p!=0]
   cut=int(F[-1]-F[0])//(2*q);pown=owner[E-F];early=(pown>0)&(pown<=cut);late=pown>cut;alive=~early
   h=np.bincount(F[alive]%q,minlength=q);c=np.bincount(F[pown==0]%q,minlength=q)
   dead=(h>0)&(c==0);multi=(h>=2)&dead;late_loss=np.bincount(F[late]%q,minlength=q)
   assert np.array_equal(h-c,late_loss)
   keys=(F[late]%q)*65536+pown[late].astype(np.int64);assert len(np.unique(keys))==len(keys)
   rows.append(dict(N=N,carrier=kind,phase=phase,E=E,q=q,cut=cut,occupied_at_cut=int((h>0).sum()),multibit_at_cut=int((h>=2).sum()),late_extinct=int(dead.sum()),extinct_initially_multibit=int(multi.sum()),mandatory_conversion_debits=int((h[multi]-1).sum()),late_first_owner_debits=int(late.sum()),final_occupied=int((c>0).sum())))
 del owner,P
 print(N,flush=True)
with (HERE/'multibit.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
