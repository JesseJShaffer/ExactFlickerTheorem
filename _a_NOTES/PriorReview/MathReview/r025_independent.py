#!/usr/bin/env python3
"""Independent direct SPF and combination-enumeration audit of R025 conductor bounds."""
import csv,json,math,itertools
from array import array
from collections import defaultdict,Counter
from pathlib import Path
OUT=Path('/mnt/data/r025_work')
def least_primes(N):
 lp=array('I',[0])*(N+1);lp[1]=1
 for v in range(2,N+1,2):lp[v]=2
 for p in range(3,math.isqrt(N)+1,2):
  if lp[p]:continue
  for v in range(p*p,N+1,2*p):
   if not lp[v]:lp[v]=p
 for v in range(3,N+1,2):
  if not lp[v]:lp[v]=v
 return lp

def run_target(E,lp,rows):
 M=E//2;z=1
 while (z+1)**3<=E:z+=1
 small=[p for p in range(3,z+1,2) if lp[p]==p]
 active=[r for r in small if E%r]
 lo=max(3,z+1);lo+=lo%2==0
 S=[x for x in range(lo,M+1,2) if lp[x]==x]
 B=[]
 start=M+(M%2==0)
 for b in range(start,E-2,2):
  p=lp[b]
  if p<=z:continue
  q=b//p
  if q>=p and lp[q]==q:B.append(b)
 src=Counter();cap=Counter()
 def occupancy(tbl,c):
  f=[r for r in active if c%r==0]
  for k in range(len(f)+1):
   for subset in itertools.combinations(f,k):tbl[(math.prod(subset),k%2)]+=1
 for a in S:occupancy(src,E-a)
 for b in B:occupancy(cap,E-b)
 s=sum(bool(lp[x]==x) and all((E-x)%r for r in small) for x in range(3,z+1,2))
 u=sum(bool(lp[E-b]==E-b) and E-b<=z for b in B)
 source_count=sum(all((E-a)%r for r in small) for a in S)+s
 capacity_count=sum(all((E-b)%r for r in small) for b in B)+u
 margin=source_count-capacity_count
 assert sum(((-1)**k)*n for (d,k),n in src.items())-sum(((-1)**k)*n for (d,k),n in cap.items())+s-u==margin
 for row in rows:
  D=int(row['D']);sum_low=0;down=0
  for (d,k),n in src.items():
   if d<=D:sum_low+=(-1)**k*n
   elif k==1:down+=n
  for (d,k),n in cap.items():
   if d<=D:sum_low-=(-1)**k*n
   elif k==0:down+=n
  val=sum_low-down+s-u
  assert val==int(row['certified_lower']),(E,D,val,row['certified_lower'])
  assert val<=margin and margin==int(row['exact_margin_AUDIT_ONLY'])
 return dict(E=E,source_count=source_count,capacity_count=capacity_count,exact_margin=margin,
  tested_cutoffs=len(rows),unique_occupied_conductors=len({x[0] for x in src}|{x[0] for x in cap}))

def run():
 r=defaultdict(list)
 for line in csv.DictReader((OUT/'R025_Conductor_Tail_Certificate_Grid.csv').open()):r[int(line['E'])].append(line)
 chosen=sorted((set(range(6,602,12))|{500,2000,10000,50000,100000,250000,500000,1000000,1200000,2000002,6006002})&set(r))
 lp=least_primes(max(chosen))
 outcomes=[run_target(E,lp,r[E]) for E in chosen]
 rep=dict(status='PASS',independent_targets=len(chosen),cutoffs_checked=sum(t['tested_cutoffs'] for t in outcomes),max_E=max(chosen),
  method='SPF b-position semiprime scan; independent combinations of active prime hits; direct source and cofactor clear screening',
  samples=[o for o in outcomes if o['E'] in (500,100000,1000000,1200000,6006002)])
 (OUT/'R025_Independent_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
 print(json.dumps(rep,indent=2))
if __name__=='__main__':run()
