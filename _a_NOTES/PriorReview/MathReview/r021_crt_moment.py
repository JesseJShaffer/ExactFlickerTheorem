#!/usr/bin/env python3
"""R021 CRT quotient/remainder AP moment census and exact prime/wave projection audit.
The array incidence is computed in independent congruence progressions rather than
from a Goldbach witness predicate. Bound <= 5 remains a conditional certificate.
"""
import sys,json,time,math
from pathlib import Path
from itertools import combinations
from fractions import Fraction
sys.path.insert(0,'/mnt/data/r020_work')
from r020_exact_ap_exchange import spf_table,cube_root,screen_data
W=Path('/mnt/data/r021_work')

def audit(E,spf,bits,pr):
 M=E//2;z=cube_root(E)
 active=[r for r in pr if 3<=r<=z and E%r]
 A=bytearray(E+1);B=bytearray(E+1)
 for x in range(z+1,M+1,2):
  if bits[x]:A[x]=1
 for y in range(M,E-2):
  if y%2==0:continue
  p=spf[y]
  if p<=z or p==y:continue
  q=y//p
  if q>=p and bits[q]:B[y]=1
 ap=[0]*6;bp=[0]*5;dcounts=[0]*6
 for j in range(1,6):
  for q in combinations(active,j):
   d=math.prod(q)
   if d>E-z-1:continue
   dcounts[j]+=1
   residue=E%d
   # AP source primes a in (z,M] with a≡E mod d.
   lo=z+1;start=lo+(residue-lo)%d
   for x in range(start,M+1,d):
    ap[j]+=A[x]
   if j<=4 and d<=M:
    lo=M;start=lo+(residue-lo)%d
    for y in range(start,E-2,d):bp[j]+=B[y]
 am=[];bm=[]
 for x in range(z+1,M+1,2):
  if A[x]:am.append(sum((E-x)%r==0 for r in active))
 for y in range(M+(M%2==0),E-2,2):
  if B[y]:bm.append(sum((E-y)%r==0 for r in active))
 for j in range(1,6):
  assert ap[j]==sum(math.comb(k,j) for k in am if k>=j),(E,j,ap[j])
 for j in range(1,5):
  assert bp[j]==sum(math.comb(k,j) for k in bm if k>=j),(E,j,bp[j])
 P=sum(A);T=sum(B)
 A5=P+sum((-1)**j*ap[j] for j in range(1,6))
 B4=T+sum((-1)**j*bp[j] for j in range(1,5))
 actual_A=sum(k==0 for k in am)
 actual_B=sum(k==0 for k in bm)
 assert A5<=actual_A and B4>=actual_B
 return dict(E=E,z=z,active_primes=len(active),crt_moduli_examined=sum(dcounts),nonempty_prime_event_moduli=dcounts[1:],
  A_pool=P,B_pool=T,moment_A=ap,moment_B=bp,A_odd5=A5,B_even4=B4,
  A_exact=actual_A,B_exact=actual_B,certificate_core=A5-B4,true_core=actual_A-actual_B)

def main():
 maxe=1200000
 spf,bits,pr=spf_table(maxe)
 targets=[32,500,2000,10000,100000,500000,1000000,1200000]
 start=time.monotonic();out=[audit(e,spf,bits,pr) for e in targets]
 report=dict(status='PASS',test_targets=len(targets),method='independently enumerated CRT arithmetic progression moments with prime and rough semiprime marker tables',
  moment_checks=sum(len(z['moment_A'])+len(z['moment_B'])-2 for z in out),
  total_moduli=sum(z['crt_moduli_examined'] for z in out),elapsed_seconds=round(time.monotonic()-start,2),samples=out)
 (W/'R021_CRT_AP_Moment_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k!='samples'},indent=2))
if __name__=='__main__':main()
