#!/usr/bin/env python3
"""Independent of Goldbach witnesses: selected first semiprime factor cutoff scan."""
import csv,json,math,bisect
from pathlib import Path
W=Path('/mnt/data/r022_work')
rows={int(x['E']):x for x in csv.DictReader((W/'R022_Cofactor_CRT_Capacity_Grid.csv').open())}
def prime_list(N):
 b=bytearray(b'\x01')*(N+1);b[:2]=b'\x00\x00'
 for i in range(2,math.isqrt(N)+1):
  if b[i]:b[i*i:N+1:i]=b'\x00'*(((N-i*i)//i)+1)
 return [i for i in range(2,N+1) if b[i]]
P=prime_list(1200000)
result=[]
for E in (250000,500000,1000000,1200000):
 M=E//2;z=2
 while (z+1)**3<=E:z+=1
 active=[r for r in P if 3<=r<=z and E%r]
 maxp=math.isqrt(E-3)
 cuts=sorted(set([z,z+10,z+25,z+50,z+100,maxp]))
 credit={k:0 for k in cuts}
 for p in P:
  if p<=z:continue
  if p*p>E-3:break
  lower=max(p,(M+p-1)//p);upper=(E-3)//p
  start=bisect.bisect_left(P,lower)
  for j in range(start,len(P)):
   q=P[j]
   if q>upper:break
   x=E-p*q;m=sum(x%r==0 for r in active)
   t=math.comb(m-1,4) if m>=5 else 0
   for k in cuts:
    if p<=k:credit[k]+=t
 prev=0
 for k in cuts:
  assert credit[k]>=prev;prev=credit[k]
 assert credit[maxp]==int(rows[E]['cofactor_fivefold_error_AUDIT_ONLY'])
 for k in cuts:result.append(dict(E=E,z=z,K=k,certified_loss_credit=credit[k],lower_margin=int(rows[E]['C2_base'])+credit[k],actual_loss_ceiling=int(rows[E]['cofactor_fivefold_error_AUDIT_ONLY'])))
(W/'R022_Cutoff_Monotonic_Audit.json').write_text(json.dumps(dict(status='PASS',targets=4,checkpoints=len(result),partial_owner_monotone=True,full_first_factor_catalog_recovers_exact_upper_cofactor_loss=True,rows=result),indent=2)+'\n')
print(json.dumps({E:[(x['K'],x['certified_loss_credit']) for x in result if x['E']==E] for E in (250000,500000,1000000,1200000)},indent=2))
