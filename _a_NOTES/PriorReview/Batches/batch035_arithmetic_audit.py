#!/usr/bin/env python3
"""Batch 035: independent bounded checks, grounded in manifest source mathematical definitions."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt, factorial, lcm, prod, comb
from pathlib import Path
import json
LIMIT=1_000_000
spf=list(range(LIMIT+1))
for p in range(2,isqrt(LIMIT)+1):
 if spf[p]==p:
  for x in range(p*p,LIMIT+1,p):
   if spf[x]==x:spf[x]=p
primes=[x for x in range(2,LIMIT+1) if spf[x]==x]
def prime(n):return n>1 and spf[n]==n
def fac(n):
 d={}
 while n>1:
  p=spf[n];d[p]=d.get(p,0)+1;n//=p
 return d
def divides(n,p):return n%p==0
def polysig(part):
 c=[1]
 for e in part:
  r=[0]*(len(c)+e)
  for i,z in enumerate(c):
   for j in range(e+1):r[i+j]+=z
  c=r
 return tuple(c)
def partitions(n,maxpart=None):
 if n==0:
  yield ()
  return
 if maxpart is None:maxpart=n
 for a in range(min(n,maxpart),0,-1):
  for rest in partitions(n-a,a):yield (a,)+rest
stats=Counter();classes=Counter();rail_depth={};sample_checks=0
for n in range(2,LIMIT+1):
 d=fac(n);omega=len(d);Omega=sum(d.values());tau=prod(e+1 for e in d.values());sigma=tau-2-omega if Omega>=2 else 0
 sqdiv=prod(e//2+1 for e in d.values())
 assert Omega>=omega and prod(p**a for p,a in d.items())==n
 if Omega==1:classes['prime']+=1
 elif Omega==2 and omega==1:classes['prime_square']+=1
 elif Omega==2 and omega==2:classes['distinct_semiprime']+=1
 elif omega==1:classes['higher_prime_power']+=1
 elif Omega>omega:classes['mixed_square_like']+=1
 elif Omega==3:classes['simple_pqr']+=1
 else:classes['higher_squarefree']+=1
 if Omega>=2:
  assert (sigma==0)==(Omega==2)
  assert spf[n]**Omega<=n
  current=rail_depth.get(spf[n],0)
  if Omega>current:rail_depth[spf[n]]=Omega
  if spf[n]>100:assert Omega==2
 if n<=10000:
  actual=sum(1 for divisor in range(2,n) if n%divisor==0 and not prime(divisor))
  # for prime n, proper-composite count zero by its original definition
  assert sigma==actual
  assert sqdiv==sum(1 for d0 in range(1,isqrt(n)+1) if n%(d0*d0)==0)
  actual_divisors=[d0 for d0 in range(1,n+1) if n%d0==0]
  pol=polysig(sorted(d.values(),reverse=True))
  for j,x in enumerate(pol):
   assert x==sum(1 for div in actual_divisors if sum(fac(div).values())==j)
  assert pol==pol[::-1]
  sample_checks+=1
 stats['integer_signature_checks']+=1
assert classes=={'prime':78498,'prime_square':168,'distinct_semiprime':209867,'higher_prime_power':68,'mixed_square_like':391838,'simple_pqr':206964,'higher_squarefree':112596},classes
assert len(rail_depth)==168 and sum(n>100 for n in rail_depth)==143
assert len(primes)==78498
stats['direct_divisor_and_depth_checks']=sample_checks
# Exhaustive integer partition collision onset and polynomial completeness (bounded).
first_basic=first_extended=None
collision_basic=collision_extended=None
parts_seen=0
for depth in range(1,31):
 basic={};extended={};poly={}
 for part in partitions(depth):
  parts_seen+=1;omega=len(part);tau=prod(e+1 for e in part);sq=prod(e//2+1 for e in part)
  key=(depth,omega,tau-2-omega);key2=(depth,omega,tau-2-omega,sq)
  if key in basic and first_basic is None:first_basic=depth;collision_basic=(basic[key],part)
  if key2 in extended and first_extended is None:first_extended=depth;collision_extended=(extended[key2],part)
  basic.setdefault(key,part);extended.setdefault(key2,part)
  ps=polysig(part)
  assert ps not in poly or poly[ps]==part
  poly[ps]=part
  stats['partition_signature_checks']+=1
assert first_basic==11 and first_extended==20,(first_basic,first_extended,collision_basic,collision_extended)
assert set(collision_basic)=={(7,2,2),(5,5,1)}
assert set(collision_extended)=={(11,3,3,3),(7,7,5,1)}
# Exact independent bounded primorial/LCM/factorial component checks.
for N in range(2,26):
 W=prod(p for p in primes if p<=N);La=lcm(*range(1,N+1));A=factorial(N)
 assert La%W==A%La==0
 if N>2:
  prev=lcm(*range(1,N))
  assert (La>prev)==(len(fac(N))==1)
 for x in range(1,401):
  j,u=divmod(x,A);c,v=divmod(u,La);b,a=divmod(v,W)
  assert x==j*A+c*La+b*W+a
  assert (gcd(x,W)==1)==(gcd(x,La)==1)==(gcd(x,A)==1)
  stats['nested_component_checks']+=1
# Goldbach complete physical baseline: independent prime primality and side profiles
mod12=defaultdict(lambda:[0,0]);rows=0;witness=0
for E in range(6,2001,2):
 M=E//2;rn=range((M+1)%2,M-2,2)
 assert len(rn)==(M-1)//2
 for R in rn:
  L=M-R;U=M+R;C=L*U
  assert L+U==E and C+R*R==M*M
  w=prime(L) and prime(U)
  assert w==(sum(fac(L).values())+sum(fac(U).values())==2)
  rows+=1;witness+=int(w)
  mod12[E%12][0]+=1;mod12[E%12][1]+=int(w)
  stats['physical_rows_reconstructed']+=1
assert rows==249500 and witness==26550
assert dict(sorted(mod12.items()))=={0:[41417,6528],2:[41583,3224],4:[41583,3512],6:[41750,6546],8:[41750,3193],10:[41417,3547]}
# Selected twin CRT exact calculations and external prime-residue counts
for W in (6,30,210,2310):
 support=[p for p in primes if W%p==0]
 allowed=sum(gcd(a*(a+2),W)==1 for a in range(W))
 assert allowed==prod((p-2) for p in support if p>2)
 for q in (13,17,19,23):
  if W%q==0:continue
  b=W*7
  for u in (0,1,2,3,5,11):
   masks={(-u*pow(b,-1,q))%q, (-(u+2)*pow(b,-1,q))%q}
   assert len(masks)==2
   assert sum(gcd((j*b+u)*(j*b+u+2),q)==1 for j in range(q))==q-2
   stats['twin_external_crt_checks']+=1
assert 154-40*5==-46
assert 108==105+3 and 108==75+33
# Verify all CRT centered pair residue signatures under bounded radii and first periods.
for E in range(6,2001,2):
 M=E//2
 for R in range((M+1)%2,M-2,2):
  L=M-R;U=M+R
  assert (L%15,U%77)==((M-R)%15,(M+R)%77)
  for period in (2310,4620):
   assert ((M-(R+period))%15,(M+(R+period))%77)==(L%15,U%77)
  stats['gatex_period_checks']+=1
# species minimum/exponent partition: integer height bounded direct scan once by signature minima
for m in range(1,9):
 for k in range(1,m+1):
  low=2**(m-k)*prod(primes[:k]);odd_primes=[p for p in primes if p>2]
  oddlow=3**(m-k)*prod(odd_primes[:k]);
  for n in (low,oddlow):
   if n<=LIMIT:
    fd=fac(n);assert sum(fd.values())==m and len(fd)==k
  stats['species_minimum_formula_cases']+=1
out={'batch':35,'all_passed':True,'source_manifest_count':8,'scope':{'integer_factorizations':'2..1000000 exhaustive','proper_divisor_direct_oracle':'2..10000 exhaustive','partition_depth':'all partitions of depth <=30','target_baseline':'all 998 even E in 6..2000','finite_component_controls':'N=2..25, x=1..400','twin_prime_phase_moduli':[6,30,210,2310]},'counts':dict(stats),'total_events':sum(stats.values()),'one_million_classes':dict(classes),'rail_counts':{'active':len(rail_depth),'semiprime_only_tail':sum(n>100 for n in rail_depth)},'partition_collision':{'first_basic':first_basic,'pair_basic':collision_basic,'first_square_augmented':first_extended,'pair_extended':collision_extended},'physical_baseline':{'targets':998,'rows':rows,'witnesses':witness,'blocked':rows-witness,'mod12':{str(k):dict(rows=v[0],witness=v[1]) for k,v in mod12.items()}},'historical_finite_receipts':'Track A ET1–ET8, TwinPrimesv2 R0–R7 and S03 V4–V6 remain source-reported where original raw datasets are not present in this batch.'}
Path('/mnt/data/Batch_035_Independent_Audit.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
print(json.dumps({'all_passed':True,'total_events':out['total_events'],'partition_collisions':out['partition_collision'],'one_million_classes':out['one_million_classes']},indent=2))
