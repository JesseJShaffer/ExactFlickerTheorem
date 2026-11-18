from __future__ import annotations
from collections import defaultdict, Counter
from pathlib import Path
from math import isqrt, gcd
import json

BASE=Path('/mnt/data')
maxE=2000
spf=list(range(maxE+1))
for p in range(2,isqrt(maxE)+1):
 if spf[p]==p:
  for x in range(p*p,maxE+1,p):
   if spf[x]==x: spf[x]=p
primes=[p for p in range(2,maxE+1) if spf[p]==p]
pmod={p: i for i,p in enumerate(primes)}
assert len(primes)>100
isprime=lambda x:x>=2 and spf[x]==x

def rows(M):
 return list(range(1 if M%2==0 else 0,M-2,2))

def endpoints(M,R):
 return M-R,M+R

def omega(x):
 v=0
 while x>1:
  x//=spf[x];v+=1
 return v

def support(x):
 res=set()
 while x>1:
  p=spf[x];res.add(p);x//=p
 return res

def proper_primes(x):
 return [p for p in support(x) if p<x]

checks=Counter(); mod12=defaultdict(lambda:dict(targets=0,rows=0,witnesses=0)); mod4=defaultdict(lambda:dict(targets=0,rows=0,witnesses=0))
zvalues=(3,5,7,11,17,31)
positive_by_z={z:0 for z in zvalues}
capacity_diagnostics={}
physical_total=0; witness_total=0
w_by_M={}; r_by_M={}; owner_by_M={}
for M in range(3,1001):
 E=2*M
 Rlist=rows(M)
 assert len(Rlist)==(M-1)//2
 w=set();owners={};tags={}
 A=[]
 P=[p for p in primes if p<=isqrt(E)]
 for R in Rlist:
  L,U=endpoints(M,R)
  assert L>=3 and L%2 and U%2 and U<=E-3 and L+U==E
  assert L*U+R*R==M*M
  assert (L%12+U%12)%12==E%12
  assert (L*U)%12==(L%12)*(U%12)%12
  proper=set(proper_primes(L))|set(proper_primes(U))
  assert (not proper) or any(q<=isqrt(E) for q in proper)
  pp=isprime(L) and isprime(U)
  assert pp==(not bool(proper))
  assert pp==(omega(L)+omega(U)==2)
  owner=min(proper) if proper else None
  owners[R]=owner;tags[R]=(L,U,proper)
  if pp:w.add(R)
  A.append((R,proper))
  checks['physical_rows']+=1
  checks['endpoint_congruences']+=4
  checks['proper_full_horizon']+=1
 for z in zvalues:
  safe=[(R,proper) for R,proper in A if not any(p<=z for p in proper)]
  tail={(R) for R,proper in safe if any(z<p<=isqrt(E) for p in proper)}
  U=sum(sum(z<p<=isqrt(E) for p in proper) for R,proper in safe)
  assert U>=len(tail)
  survivor={R for R,proper in safe if R not in tail}
  assert survivor==w
  margin=len(safe)-U
  assert max(0,margin)<=len(w)
  positive_by_z[z]+=(margin>0)
  if E in (18,100,1000,2000) and z in (3,5,7,11):
   capacity_diagnostics[f'{E}:{z}']={"reserve":len(safe),"tail_capacity":U,"tail_union":len(tail),"actual_witness":len(w),"margin":margin}
  checks['cutoff_capacity_rows']+=1
  checks['cutoff_partition_assertions']+=5
 mm=mod12[E%12];mm['targets']+=1;mm['rows']+=len(Rlist);mm['witnesses']+=len(w)
 mm=mod4[E%4];mm['targets']+=1;mm['rows']+=len(Rlist);mm['witnesses']+=len(w)
 r_by_M[M]=set(Rlist);w_by_M[M]=w;owner_by_M[M]=owners
 physical_total+=len(Rlist);witness_total+=len(w)
 checks['targets']+=1

for s in (2,4,6,12):
 d=s//2
 for M in range(3,1001-d):
  Rold=r_by_M[M];Rnew=r_by_M[M+d]
  im={R+d for R in Rold}
  assert im<=Rnew
  entrance=Rnew-im
  a0=1 if M%2==0 else 0
  b0=1 if (M+d)%2==0 else 0
  ent_exp=set(range(b0,a0+d,2))
  assert entrance==ent_exp
  old_w={R+d for R in w_by_M[M]};new_w=w_by_M[M+d]
  loss=old_w-new_w;gain=new_w-old_w
  assert len(new_w)+len(loss)==len(old_w)+len(gain)
  for R in Rold:
   L,U=endpoints(M,R);L2,U2=endpoints(M+d,R+d)
   assert L2==L and U2==U+s and (L2*U2)-(L*U)==s*L
   if s==6:assert U2%3==U%3
   if s==12:assert U2%12==U%12 and L2%12==L%12
   checks['transport_rows']+=1
  checks[f'transitions_plus_{s}']+=1
  checks['transport_set_balance']+=1

# Source shell projection prime stage inventory, and valid unknown prime-square boundary.
source_targets=[24,26,96,98,100,102,104,106,216,218]
for E0 in source_targets:
 B=E0-3
 odd=list(range(3,B+1,2))
 carrier={x for M in [E0//2] for R in rows(M) for x in endpoints(M,R)}
 assert carrier==set(odd)
 found=[]
 for x in odd:
  if not any(x%p==0 for p in found):found.append(x)
 assert found==[p for p in primes if 3<=p<=B]
 q=next(p for p in primes if p>B)
 x=q*q
 assert x>B and q>B and all(x%p for p in primes if p<=B)
 assert (x+3)%2==0
 for y in range(3,B+1,2):
  factors=[];t=y
  while t>1:
   p=spf[t];factors.append(p);t//=p
  assert all(p<=B for p in factors)
  checks['source_stage_classifications']+=1
 checks['source_shell_and_frontier']+=1

# ET4 smoke scope and v1 scope distinction
six=(6,8,10,16,18,100)
assert sum(len(r_by_M[E//2]) for E in six)==35
assert sum(len(r_by_M[E//2]) for E in range(6,122,2))==870
checks['et4_smoke_scope_fixtures']+=2
# Prime phase coincidence within shell
for M in range(3,1001):
 E=2*M
 for p in (3,5,7,11,13):
  a={r for r in r_by_M[M] if (M-r)%p==0}
  b={r for r in r_by_M[M] if (M+r)%p==0}
  for r in a&b:assert E%p==0
  checks['phase_target_prime_sets']+=1

expected_mod12={0:(166,41417,6528),2:(166,41583,3224),4:(166,41583,3512),6:(167,41750,6546),8:(167,41750,3193),10:(166,41417,3547)}
for cls, vals in expected_mod12.items():assert tuple(mod12[cls].values())==vals,(cls,mod12[cls],vals)
assert tuple(mod4[0].values())==(499,124750,13233)
assert tuple(mod4[2].values())==(499,124750,13317)
assert physical_total==249500 and witness_total==26550
assert positive_by_z=={3:175,5:643,7:998,11:998,17:998,31:998},positive_by_z
for key,ans in {"100:3":(9,4,3,6),"100:5":(7,1,1,6),"1000:3":(84,100,56,28),"1000:7":(49,32,21,28),"2000:5":(134,157,97,37),"2000:11":(79,58,42,37)}.items():
 d=capacity_diagnostics[key];assert tuple(d[k] for k in ('reserve','tail_capacity','tail_union','actual_witness'))==ans,(key,d,ans)

assert sum(v for k,v in checks.items() if k!='targets')>100000
out={"batch":29,"all_passed":True,"provenance":"Independently executed finite Python exact arithmetic; original Gate8 archival and Lean receipts retained as source-reported evidence", "carrier":{"even_targets":"6..2000 inclusive step 2","target_count":998,"physical_rows":physical_total,"witness_rows":witness_total,"blocked_rows":physical_total-witness_total},"mod12_class_counts":dict(sorted(mod12.items())),"mod4_class_counts":dict(sorted(mod4.items())),"baseline_positive_margin_by_cutoff":positive_by_z,"gate6_capacity_example_reproductions":capacity_diagnostics,"et4_smoke_scope":{"actual_sparse_target_shells":list(six),"actual_rows":35,"historical_v1_contiguous_target_comparison":58,"historical_v1_contiguous_row_comparison":870},"source_stage_targets":source_targets,"checks":dict(checks),"total_assertion_and_population_events":sum(checks.values()),"source_reported_separate_validation":{"ET3_extended_source_blind_targets":216,"ET3_extended_physical_rows":"frozen selection.json source receipt","ET4_smoke_verifier":"six-target Fix1 source receipt","Gate8_csv_reconciliation":"frozen Gate8 source receipt","Lean4_build":"source-reported staged checkpoint"}}
(BASE/'Batch_029_Independent_Audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({"all_passed":True,"total":out['total_assertion_and_population_events'],"mod12":out['mod12_class_counts'],"mod4":out['mod4_class_counts'],"positive_margin":positive_by_z,"capacity":{k:capacity_diagnostics[k] for k in ('100:3','100:5','1000:3','1000:7','2000:5','2000:11')}},indent=2))
