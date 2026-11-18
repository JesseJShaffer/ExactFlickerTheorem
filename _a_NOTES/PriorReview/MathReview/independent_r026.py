#!/usr/bin/env python3
"""Independent R026 divisor-involution oracle using SPF, physical positions and
full tail divisor enumeration. It never imports R025/R026 certificate functions.
"""
from array import array
from itertools import combinations
from pathlib import Path
import math,csv,json,time
OUT=Path('/mnt/data/r026_work')

def ispf(n):
 s=array('I',[0])*(n+1)
 for i in range(2,n+1):
  if not s[i]:
   s[i]=i
   if i*i<=n:
    for k in range(i*i,n+1,i):
     if not s[k]:s[k]=i
 return s

def cubert(n):
 a=int(n**(1/3))
 while (a+1)**3<=n:a+=1
 while a**3>n:a-=1
 return a

def factor(n,spf):
 ans=[]
 while n>1:
  p=spf[n];ans.append(p)
  while n%p==0:n//=p
 return ans

def site(n,E,z,D,spf):
 hits=[p for p in factor(n,spf) if p<=z and E%p]
 terms=[(1,1)]
 for p in hits:terms += [(v*p,-mu) for v,mu in terms[:]]
 high_neg=sum(mu<0 for v,mu in terms if v>D)
 high_pos=sum(mu>0 for v,mu in terms if v>D)
 low=sum(mu for v,mu in terms if v<=D)
 exact=sum(mu for v,mu in terms)
 if not hits:return dict(low=low,old_charge_neg=high_neg,old_charge_pos=high_pos,charge_neg=0,charge_pos=0,tail=0,exact=exact)
 pivot=min(hits)
 # Independent implementation: enumerate high divisors and pair by toggling
 # pivot. Only unpaired high terms that map to low conductors survive.
 boundary=[]
 for d,mu in terms:
  if d<=D:continue
  e=d//pivot if d%pivot==0 else d*pivot
  if e<=D:boundary.append(mu)
 assert sum(boundary)==high_pos-high_neg
 return dict(low=low,old_charge_neg=high_neg,old_charge_pos=high_pos,
             charge_neg=sum(mu<0 for mu in boundary),charge_pos=sum(mu>0 for mu in boundary),
             tail=sum(boundary),exact=exact)

def one(E,cutoffs,spf):
 M=E//2;z=cubert(E);active=[p for p in range(3,z+1,2) if spf[p]==p and E%p]
 P=[a for a in range(z+1+(z%2==1),M+1,2) if spf[a]==a]
 # Upper semiprimes scanned as physical odd values instead of p/q generator.
 B=[]
 for b in range(M+(M%2==0),E-2,2):
  p=spf[b];q=b//p
  if p>z and q>=p and spf[q]==q:B.append(b)
 s=sum(spf[a]==a and all((E-a)%p for p in range(3,z+1,2) if spf[p]==p) for a in range(3,z+1,2))
 u=sum(E-b<=z and spf[E-b]==E-b for b in B)
 rows=[]
 for D in cutoffs:
  valsA=[site(E-a,E,z,D,spf) for a in P]
  valsB=[site(E-b,E,z,D,spf) for b in B]
  V=sum(x['low'] for x in valsA)-sum(x['low'] for x in valsB)
  oldcharge=sum(x['old_charge_neg'] for x in valsA)+sum(x['old_charge_pos'] for x in valsB)
  newcharge=sum(x['charge_neg'] for x in valsA)+sum(x['charge_pos'] for x in valsB)
  exact=sum(x['exact'] for x in valsA)-sum(x['exact'] for x in valsB)+s-u
  low=V-newcharge+s-u
  assert V-oldcharge+s-u<=low<=exact
  assert exact==V+sum(x['tail'] for x in valsA)-sum(x['tail'] for x in valsB)+s-u
  rows.append(dict(E=E,D=D,z=z,P=len(P),T=len(B),R026_lower=low,R025_lower=V-oldcharge+s-u,
                   exact_margin=exact,newcharge=newcharge,oldcharge=oldcharge,
                   source_negative=sum(x['charge_neg'] for x in valsA),
                   cofactor_positive=sum(x['charge_pos'] for x in valsB)))
 return rows

def run():
 anchor=list(csv.DictReader(open('/mnt/data/r026_work/R026_Pivot_Boundary_Certificate_Grid.csv')))
 indices=[6,12,18,30,42,54,66,78,90,102,114,126,138,150,162,174,186,198,210,222,
          500,1000,2000,10000,100000,250000,500000,1000000,1200000,1500002,2000002,6006002]
 allE={int(x['E']) for x in anchor};Elist=sorted(allE & set(indices))
 SPF=ispf(max(Elist));rows=[];t0=time.monotonic()
 lookup={(int(x['E']),int(x['D'])):x for x in anchor}
 for E in Elist:
  keys=sorted({int(v['D']) for v in anchor if int(v['E'])==E})
  for r in one(E,keys,SPF):
   x=lookup[(E,r['D'])]
   for a,b in [('R026_lower','R026_lower'),('R025_lower','R025_lower'),('exact_margin','exact_margin_AUDIT_ONLY'),('newcharge','pivot_boundary_charge'),('oldcharge','old_charge'),('source_negative','A_negative_boundary'),('cofactor_positive','B_positive_boundary')]:
    assert r[a]==int(x[b]),(E,r['D'],a,r[a],x[b])
   rows.append(r)
 report=dict(status='PASS',targets=len(Elist),configurations=len(rows),max_E=max(Elist),
             fully_independent_spf_and_direct_upper_semiprime_scan=True,
             exact_divisor_pairing_involution=True,all_primary_fields_matched=True,
             runtime_seconds=round(time.monotonic()-t0,3),
             examples=[r for r in rows if r['E'] in (1000000,6006002) and r['D']==cubert(r['E'])**2])
 (OUT/'R026_Independent_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k!='examples'},indent=2))
if __name__=='__main__':run()
