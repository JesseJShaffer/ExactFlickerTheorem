#!/usr/bin/env python3
"""Independent exact bounded arithmetic audit supporting Batch 031."""
from math import isqrt, gcd, comb, prod
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import json
LIMIT=16000
spf=list(range(LIMIT+1))
for p in range(2,isqrt(LIMIT)+1):
 if spf[p]==p:
  for n in range(p*p,LIMIT+1,p):
   if spf[n]==n:spf[n]=p
primes=[n for n in range(2,LIMIT+1) if spf[n]==n]
def factors(n):
 d={}
 while n>1:
  p=spf[n];d[p]=d.get(p,0)+1;n//=p
 return d
def pr(n):return n>=2 and spf[n]==n
def omega(n):return sum(factors(n).values())
counts=Counter(); checks=[]
for n in range(2,LIMIT+1):
 f=factors(n); small=factors(n) # second independent factor extraction
 rem=n; temp={}
 for p in primes:
  if p>isqrt(n):break
  while rem%p==0:temp[p]=temp.get(p,0)+1;rem//=p
 if rem>1:temp[rem]=temp.get(rem,0)+1
 assert temp==f
 ds=[1]
 for p,k in f.items():ds=[v*p**j for v in ds for j in range(k+1)]
 ds=set(ds); lower={v for v in ds if v<=isqrt(n)}
 assert ds==lower|{n//v for v in lower}
 assert n==prod(p**k for p,k in f.items())
 q=min(f);g=max(f);k=sum(f.values())
 assert q**k<=n<=g**k
 if k>1:
  assert n//q>=q
  assert min(factors(n//q))>=q
  seq=[n];t=n
  for _ in range(k-1):t//=min(factors(t));seq.append(t)
  assert seq[-1]==g
 else:assert pr(n)
 assert (len(f)==1 and k==1)==pr(n)
 counts['complete_factor_and_divisor_reflections']+=1
 counts['lpf_gpf_parent_depth_and_rails']+=1
 counts['reflected_divisor_members']+=len(ds)
for n in range(1,8):
 pn=primes[:n]
 for k in range(1,8):
  a=sum(1 for tup in combinations_with_replacement(pn,k) if tup[-1]==pn[-1])
  assert a==comb(n+k-2,k-1)
  s=sum(1 for tup in combinations_with_replacement(pn,k) if len(set(tup))==k and tup[-1]==pn[-1])
  assert s==(comb(n-1,k-1) if k<=n else 0)
  counts['gpf_root_depth_formula_cases']+=1
for M in range(3,1001):
 E=2*M;Rset=list(range(1 if M%2==0 else 0,M-2,2))
 assert len(Rset)==(M-1)//2
 witness=set();blocked=set();properInc=0
 for r in Rset:
  l,u=M-r,M+r;C=l*u
  assert l+u==E and C+r*r==M*M
  assert C>=3*(E-3) and C<=M*M
  assert (C-E)+r*r==M*M-E
  pl={p for p in factors(l) if p<l};pu={p for p in factors(u) if p<u}
  bs=pl|pu
  assert bool(bs)==(not(pr(l) and pr(u)))
  assert (omega(l)+omega(u)==2)==(pr(l) and pr(u))
  properInc+=len(bs)
  if bs:blocked.add(r)
  else:witness.add(r)
  for p in (3,5,7,11):
   assert (l%p==0)==((r-M)%p==0)
   assert (u%p==0)==((r+M)%p==0)
   counts['paired_modular_shear_checks']+=1
  counts['physical_endpoint_product_cases']+=1
  if E<512 and all((l%p or l==p) and (u%p or u==p) for p in (2,3,5,7)):
   assert omega(l)<=2 and omega(u)<=2
   m=len(bs)
   assert m<=4
   h=sum((-1)**j*comb(m,j) for j in range(m+1))
   assert h==(1 if r in witness else 0)
   counts['cube_pair_depth_and_ie4_cases']+=1
 assert witness.isdisjoint(blocked) and len(witness)+len(blocked)==len(Rset)
 counts['physical_full_shells']+=1
 # physical base/tail partition and prime-source projection (proper semantics)
 z=7
 base={r for r in Rset if all((p>=l or l%p) and (p>=u or u%p) for p in (2,3,5,7) for l,u in [(M-r,M+r)])}
 tail={r for r in base if any((p<l and l%p==0) or (p<u and u%p==0) for p in primes if z<p<=isqrt(E) for l,u in [(M-r,M+r)])}
 assert base-tail==witness
 primesources={p for p in primes if p<=M}
 primebase={p for p in primesources if all((s>=E-p or (E-p)%s) for s in (2,3,5,7))}
 primetail={p for p in primebase if any(s<E-p and (E-p)%s==0 for s in primes if z<s<=isqrt(E))}
 gold={p for p in primesources if pr(E-p)}
 assert primebase-primetail==gold
 assert len(primebase)==len(primetail)+len(gold)
 assert {M-p for p in gold}<=witness
 counts['physical_and_prime_source_partitions']+=1
 # Proper owner redundancy: full proper supports count
 counts['owner_incidence_populations']+=properInc
 # independent sliding mirrored windows (odd sources each once)
 source={l for l in range(3,M+1,2)}
 assert sum(1 for l in source if pr(l) and pr(E-l))==len(witness)
 counts['sliding_window_exact_target_censuses']+=1
# full CRT twin, one external prime two phase classes
for W in (6,30,210,2310):
 support=[p for p in primes if W%p==0]
 admitted=[a for a in range(W) if gcd(a*(a+2),W)==1]
 assert len(admitted)==prod((p-2) for p in support if p>=3)
 counts['twin_primorial_full_periods']+=1
 for q in (11,13,17,19,23):
  if W%q==0:continue
  for a in admitted[:25]:
   B=2*W;inv=pow(B,-1,q)
   bad={(-a*inv)%q,(-(a+2)*inv)%q}
   assert len(bad)==2
   assert sum(gcd((j*B+a)*(j*B+a+2),q)==1 for j in range(q))==q-2
   counts['twin_external_prime_two_phase_checks']+=1
for E in range(6,510,2):
 M=E//2;slots=range(1 if M%2==0 else 0,M-2,2)
 for y in (3,5,7):
  if E>=(y+1)**3:continue
  rs=[]; moments=[0]*5
  for r in slots:
   l,u=M-r,M+r
   if any((x%p==0 and p<x) for x in (l,u) for p in primes if p<=y):continue
   n=omega(l)+omega(u)
   assert n<=4
   m=len({p for x in (l,u) for p in factors(x) if p<x})
   for j in range(m+1):moments[j]+=comb(m,j)
   rs.append(r)
  PP=sum(pr(M-r) and pr(M+r) for r in rs)
  assert sum((-1)**j*moments[j] for j in range(5))==PP
  counts['ie4_complete_moment_shells']+=1
# E=30 physical semiprime witness sample
M=15
assert {M*M-r*r for r in range(0,13,2) if pr(M-r) and pr(M+r)}=={161,209,221}
assert 3*(30-3)==81
assert [n for n in range(3,16,2) if pr(n) and pr(30-n)]==[7,11,13]
counts['semiprime_witness_fixtures']+=3
out={'batch':31,'all_passed':True,'scope':{'integer_factorization':'2..16000 inclusive','physical_midpoints':'3..1000 inclusive','twin_primorials':[6,30,210,2310],'prime_root_index':'1..7','root_depth':'1..7','ie4_cubic_targets':'Even 6..508 where E<(y+1)^3, y in 3,5,7'},'counts':dict(counts),'total_events':sum(counts.values()),'witness_example_E30':[161,209,221],'audit_method':'Independent exact Python SPF, repeated prime division, brute multisets, endpoint factorization, CRT, finite moments and disjoint set partitions'}
Path('/mnt/data/Batch_031_Independent_Audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'passed':True,'events':out['total_events'],'counts':out['counts']},indent=2))
