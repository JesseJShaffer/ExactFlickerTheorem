#!/usr/bin/env python3
"""R025 independent one-sided conductor-coupled sieve certificate.
This code counts source primality and upper semiprime factorization separately;
Goldbach pair primality is never queried during certificate generation.
"""
import csv,json,math,bisect
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
OUT=Path('/mnt/data/r025_work')

def z3(n):
 z=math.isqrt(n)
 while z**3>n:z-=1
 while (z+1)**3<=n:z+=1
 return z

def sieve(n):
 flags=bytearray(b'\1')*(n+1);flags[:2]=b'\0\0'
 for p in range(2,math.isqrt(n)+1):
  if flags[p]: flags[p*p:n+1:p]=b'\0'*(((n-p*p)//p)+1)
 return flags,[p for p in range(3,n+1,2) if flags[p]]

def hit_divs(n,act):
 vals=[(1,1)]
 for r in act:
  if n%r==0: vals.extend((d*r,-mu) for d,mu in vals[:])
 return vals

def populations(E,flags,prs):
 M=E//2;z=z3(E);active=[r for r in prs if r<=z and E%r]
 small=[r for r in prs if r<=z]
 P=[a for a in range(z+1+(z%2==1),M+1,2) if flags[a]]
 T=[]
 for p in prs:
  if p<=z:continue
  if p*p>E-3:break
  i=bisect.bisect_left(prs,max(p,(M+p-1)//p));j=bisect.bisect_right(prs,(E-3)//p)
  T.extend((p,q) for q in prs[i:j])
 A=defaultdict(int);B=defaultdict(int);mu={}
 for a in P:
  for d,s in hit_divs(E-a,active):A[d]+=1;mu[d]=s
 for p,q in T:
  for d,s in hit_divs(E-p*q,active):B[d]+=1;mu[d]=s
 assert A[1]==len(P) and B[1]==len(T)
 s=sum(bool(flags[a]) and all((E-a)%r for r in small) for a in range(3,z+1,2))
 u=sum(bool(flags[E-p*q]) and (E-p*q<=z) for p,q in T)
 core=sum(sign*(A[d]-B[d]) for d,sign in mu.items())
 margin=core+s-u
 assert core==sum(all((E-a)%r for r in active) for a in P)-sum(all((E-p*q)%r for r in active) for p,q in T)
 return dict(E=E,M=M,z=z,P=len(P),T=len(T),act=active,A=A,B=B,mu=mu,s=s,u=u,core=core,margin=margin)

def certify(d,D):
 value=0;chargeA=0;chargeB=0
 for x,mu in d['mu'].items():
  if x<=D:value+=mu*(d['A'][x]-d['B'][x])
  elif mu<0: chargeA+=d['A'][x]
  else:chargeB+=d['B'][x]
 result=value-chargeA-chargeB+d['s']-d['u']
 assert result<=d['margin']
 if D>=d['M']: assert all(d['B'][x]==0 for x in d['mu'] if x>D)
 for x in d['mu']:
  if x>d['M']:
   assert d['B'][x]==0 and d['A'][x] in (0,1)
 return dict(E=d['E'],M=d['M'],z=d['z'],D=D,P=d['P'],T=d['T'],s=d['s'],u=d['u'],
   signed_low_conductor=value,odd_source_high_charge=chargeA,even_cofactor_high_charge=chargeB,
   high_conductor_charge=chargeA+chargeB,certified_lower=result,
   exact_margin_AUDIT_ONLY=d['margin'],certificate_positive=result>0)

def first_positive(d):
 cur=-sum(d['A'][x] for x,mu in d['mu'].items() if mu<0)-sum(d['B'][x] for x,mu in d['mu'].items() if mu>0)+d['s']-d['u']
 threshold=None;v=None
 for x in sorted(d['mu']):
  cur+=d['A'][x] if d['mu'][x]>0 else d['B'][x]
  if cur>0 and threshold is None:threshold=x;v=cur
 assert cur==d['margin'] and threshold is not None
 return dict(E=d['E'],z=d['z'],M=d['M'],P=d['P'],T=d['T'],D_first_positive=threshold,
  D_over_z2=round(threshold/d['z']**2,6),D_over_M=round(threshold/d['M'],6),
  exact_margin=d['margin'],first_positive_value=v,distinct_occupied_conductors=len(d['mu']))

def run():
 parent=Path('/mnt/data/r024_work/R024_Interval_Source_Capacity_Grid.csv')
 others={int(r['E']) for r in csv.DictReader(parent.open())}
 Elist=sorted(set(range(6,1202,6))|others|{500,2000,10000,100000,1000000,1200000,1500002,2000002,3000002,5000002,6006002,10000002})
 f,ps=sieve(max(Elist));rows=[];firsts=[]
 for E in Elist:
  d=populations(E,f,ps)
  for D in sorted({1,d['z'],d['z']**2,max(1,d['M']//16),max(1,d['M']//4),d['M'],E-d['z']-1}):rows.append(certify(d,D))
  firsts.append(first_positive(d))
 for name,data in [('R025_Conductor_Tail_Certificate_Grid.csv',rows),('R025_Minimal_Conductor_Cutoff_Grid.csv',firsts)]:
  with (OUT/name).open('w',newline='') as t:
   w=csv.DictWriter(t,fieldnames=list(data[0]));w.writeheader();w.writerows(data)
 rep=dict(status='PASS',targets=len(Elist),configurations=len(rows),positive=sum(x['certificate_positive'] for x in rows),
  positive_z2=sum(x['certificate_positive'] and x['D']==x['z']**2 for x in rows),
  positive_M16=sum(x['certificate_positive'] and x['D']==max(1,x['M']//16) for x in rows),
  max_E=max(Elist),all_inequalities=True,all_thresholds_exact=True,
  examples=[r for r in rows if r['E'] in (1000000,6006002,10000002) and r['D'] in (r['z']**2,max(1,r['M']//16),r['M'])])
 minrep=dict(status='PASS',targets=len(firsts),all_monotone=True,all_first_positive=True,
  Dcert_le_z2=sum(r['D_first_positive']<=r['z']**2 for r in firsts),
  Dcert_le_M16=sum(r['D_first_positive']<=max(1,r['M']//16) for r in firsts),
  examples=[r for r in firsts if r['E'] in (500,10000,100000,1000000,1200000,2000002,6006002,10000002)])
 (OUT/'R025_Primary_Audit.json').write_text(json.dumps(rep,indent=2)+'\n')
 (OUT/'R025_Minimal_Cutoff_Audit.json').write_text(json.dumps(minrep,indent=2)+'\n')
 print(json.dumps({k:v for k,v in rep.items() if k!='examples'},indent=2))
 print(json.dumps({k:v for k,v in minrep.items() if k!='examples'},indent=2))
if __name__=='__main__':run()
