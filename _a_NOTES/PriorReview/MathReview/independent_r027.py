#!/usr/bin/env python3
"""Independent R027 smallest-prime-factor population and direct divisibility audit.
No R025/R026/R027 certificate implementations imported.
"""
from array import array
from itertools import combinations
from pathlib import Path
from collections import defaultdict
import csv,json,math,time
O=Path('/mnt/data/r027_work')

def spf_table(n):
 v=array('I',[0])*(n+1)
 for x in range(2,n+1):
  if not v[x]:
   v[x]=x
   if x*x<=n:
    for y in range(x*x,n+1,x):
     if not v[y]:v[y]=x
 return v

def factors(n,spf):
 out=[]
 while n>1:
  p=spf[n];out.append(p)
  while n%p==0:n//=p
 return out

def zcube(n):
 z=int(n**(1/3))
 while z**3>n:z-=1
 while (z+1)**3<=n:z+=1
 return z

def contribution(n,E,z,D,spf):
 hits=[p for p in factors(n,spf) if p<=z and E%p]
 terms=[]
 for k in range(len(hits)+1):
  mu=(-1)**k
  for subset in combinations(hits,k):
   terms.append((math.prod(subset),mu))
 low=sum(mu for v,mu in terms if v<=D)
 high=sum(mu for v,mu in terms if v>D)
 if not hits:return low,high,0,0
 pivot=hits[0]
 boundary=[]
 for v,mu in terms:
  if v<=D:continue
  toggled=v//pivot if v%pivot==0 else v*pivot
  if toggled<=D:boundary.append(mu)
 assert high==sum(boundary)
 return low,high,sum(mu<0 for mu in boundary),sum(mu>0 for mu in boundary)

def count(E,D,spf):
 M=E//2;z=zcube(E)
 A=[a for a in range(z+1,M+1) if a%2 and spf[a]==a]
 # Independent q and p physical positions; no generator using prime list.
 B=[]
 for b in range(M+(M%2==0),E-2,2):
  p=spf[b]
  if p>z:
   q=b//p
   if q>=p and spf[q]==q:B.append(b)
 s=sum(spf[a]==a and all((E-a)%r for r in range(3,z+1,2) if spf[r]==r) for a in range(3,z+1,2))
 u=sum(E-b<=z and spf[E-b]==E-b for b in B)
 a_vals=[contribution(E-a,E,z,D,spf) for a in A]
 b_vals=[contribution(E-b,E,z,D,spf) for b in B]
 V=sum(v[0] for v in a_vals)-sum(v[0] for v in b_vals)
 c026=sum(v[2] for v in a_vals)+sum(v[3] for v in b_vals)
 c027=sum(max(0,-v[1]) for v in a_vals)+sum(max(0,v[1]) for v in b_vals)
 exact=sum(sum(v[:2]) for v in a_vals)-sum(sum(v[:2]) for v in b_vals)+s-u
 r027=V-c027+s-u
 groupsA=defaultdict(int);groupsB=defaultdict(int)
 for a,v in zip(A,a_vals):
  hits=[p for p in factors(E-a,spf) if p<=z and E%p]
  if hits:groupsA[min(hits)]+=v[1]
 for b,v in zip(B,b_vals):
  hits=[p for p in factors(E-b,spf) if p<=z and E%p]
  if hits:groupsB[min(hits)]+=v[1]
 cgroup=sum(max(0,-t) for t in groupsA.values())+sum(max(0,t) for t in groupsB.values())
 group=V-cgroup+s-u
 assert r027<=group<=exact and cgroup<=c027<=c026
 return dict(E=E,D=D,z=z,R026_lower=V-c026+s-u,R027_lower=r027,R027_group=group,exact_margin_AUDIT_ONLY=exact,R026_charge=c026,R027_charge=c027,group_charge=cgroup)

rows=list(csv.DictReader(open(O/'R027_Signed_Pivot_Certificate_Grid.csv')))
all_E={int(r['E']) for r in rows}
es=sorted((set(range(6,1202,60))|{128,500,10000,100000,250000,500000,1000000,1200000,1500002,2000002,6006002,10000002}) & all_E)
lookup={(int(r['E']),int(r['D'])):r for r in rows}
group_rows=list(csv.DictReader(open(O/'R027_Pivot_Group_Certificate_Grid.csv')))
group_lookup={(int(r['E']),int(r['D'])):r for r in group_rows}
spf=spf_table(max(es));checked=[];started=time.monotonic()
for E in es:
 for D in sorted({int(r['D']) for r in rows if int(r['E'])==E}):
  v=count(E,D,spf);ref=lookup[(E,D)]
  for k in ['R026_lower','R027_lower','exact_margin_AUDIT_ONLY','R026_charge','R027_charge']:
   assert v[k]==int(ref[k]),(E,D,k,v[k],ref[k])
  assert v['R027_group']==int(group_lookup[(E,D)]['R027_group'])
  checked.append(v)
rep=dict(status='PASS',targets=len(es),cutoffs=len(checked),max_E=max(es),
 oracle='direct SPF, direct odd physical semiprime scan, full squarefree subset enumeration',
 all_primary_quantities_matched=True,all_grouped_values_matched=True,all_bounds_hold=True,
 improved=sum(x['R027_lower']>x['R026_lower'] for x in checked),
 runtime_seconds=round(time.monotonic()-started,3),
 examples=[x for x in checked if x['E'] in (1000000,6006002,10000002) and x['D']==x['z']**2])
(O/'R027_Independent_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
print(json.dumps({k:v for k,v in rep.items() if k!='examples'},indent=2))
