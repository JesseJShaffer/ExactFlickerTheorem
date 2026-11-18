#!/usr/bin/env python3
"""Batch 030 independently reproducible finite exact arithmetic audit.
Outputs the bounded finite domain and assertion-count provenance. Uses no research outputs as inputs.
"""
from __future__ import annotations
from math import isqrt, prod, factorial, gcd
from collections import Counter, defaultdict
from pathlib import Path
import json

N=2000
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
 if spf[p]==p:
  for n in range(p*p,N+1,p):
   if spf[n]==n: spf[n]=p
primes=[p for p in range(2,N+1) if spf[p]==p]
prime=lambda n:n>=2 and spf[n]==n
cnt=Counter()
fac={1:()}; dv={1:(1,)}; om={1:0}
for n in range(2,N+1):
 t=n; d={}
 while t>1:
  p=spf[t];d[p]=d.get(p,0)+1;t//=p
 fac[n]=tuple(sorted(d.items()))
 om[n]=sum(d.values())
 assert prod(p**a for p,a in fac[n])==n
 divisors=[1]
 for p,a in fac[n]:
  divisors=[v*p**k for v in divisors for k in range(a+1)]
 divisors=set(divisors)
 assert all(n%v==0 and n//v in divisors for v in divisors)
 lower={v for v in divisors if v<=isqrt(n)}
 assert divisors==lower|{n//v for v in lower}
 # Independently calculate complete factorization by *only* trial primes up to sqrt(n), plus terminal cofactor.
 t=n; fromsmall={}
 for p in primes:
  if p>isqrt(n):break
  while t%p==0:
   fromsmall[p]=fromsmall.get(p,0)+1;t//=p
 if t>1:fromsmall[t]=fromsmall.get(t,0)+1
 assert tuple(sorted(fromsmall.items()))==fac[n]
 assert t==1 or prime(t)
 cnt['integer_factor_and_divisor_reconstructions']+=1
 cnt['reflected_divisor_pair_assertions']+=len(divisors)
 cnt['trial_prime_factor_reconstructions']+=1
 dv[n]=tuple(sorted(divisors))

rows=0; pp=0; blocked=0; raw=0; proper=0; equal=0; distinct=0; first=0; sphere=0
signs=defaultdict(lambda:[0,0]); signature_first={}; first_mixed=None
Mtypes=Counter(); safeC=Counter(); sum_by_class=defaultdict(lambda:[0,0,0]); cutoffs=(3,5,7,11)
posmargin={z:0 for z in cutoffs};sumbound={z:0 for z in cutoffs}
for M in range(3,1001):
 E=2*M; Rset=range(1 if M%2==0 else 0,M-2,2)
 assert len(Rset)==(M-1)//2
 target_gold=0
 for R in Rset:
  L=M-R; U=M+R; C=L*U
  assert L+U==E and C+R*R==M*M
  assert L>=3 and L%2==1 and U%2==1 and U<=E-3
  assert isqrt(M*M-C)==R
  assert (L+U)%4==E%4 and C%4==(L%4)*(U%4)%4
  supportL={p for p,e in fac[L]};supportU={p for p,e in fac[U]}
  lower={p for p in supportL if p<L};upper={p for p in supportU if p<U}
  proper_union=lower|upper
  ispp=prime(L) and prime(U)
  assert ispp==(len(proper_union)==0)
  assert ispp==(om[L]+om[U]==2)
  raw+=len(supportL)+len(supportU)
  proper+=len(lower)+len(upper)
  equal+=(L if prime(L) else 0)>0
  equal+=(U if prime(U) else 0)>0
  distinct+=len(proper_union)
  if proper_union:first+=1
  rows+=1;pp+=ispp;blocked+=not ispp;target_gold+=ispp
  is_sphere=(L%15==0 and U%77==0)
  sphere+=is_sphere
  sig=(L%15,U%77);signs[sig][0 if ispp else 1]+=1
  if is_sphere:assert not ispp
  if E==40 and L==3 and U==37:assert sig==(3,37)
  if E==70 and L==33 and U==37:assert sig==(3,37)
  cnt['physical_radius_membership_and_geometry']+=1
  cnt['full_prime_factor_incidence_reconciliations']+=1
  cnt['gatex_phase_congruence_and_sphere']+=1
  # Factor supply from prime stages through sqrt(E) for both endpoints.
  for x in (L,U):
   residue=x;factors={}
   for p in primes:
    if p>isqrt(E):break
    while residue%p==0:
     factors[p]=factors.get(p,0)+1;residue//=p
   if residue>1:factors[residue]=factors.get(residue,0)+1
   assert tuple(sorted(factors.items()))==fac[x]
   cnt['sqrt_E_endpoint_factor_reconstructions']+=1
  for z in cutoffs:
   # independent proper-prime stages through sqrt(E)
   base_ok=not any(p<=z for p in proper_union)
   if base_ok:
    cap=sum(z<p<=isqrt(E) for p in proper_union)
    safeC[(M,z)]+=1
    Mtypes[(M,z)]+=cap
    cnt['gate6_exact_cutoff_rows']+=1
 for z in cutoffs:
  s=safeC[(M,z)]; u=Mtypes[(M,z)]
  assert s-u<=target_gold
  posmargin[z]+=(s-u>0);sumbound[z]+=max(0,s-u)
  cnt['gate6_cutoff_set_bounds']+=1
 assert target_gold>0
 cls=E%12
 sum_by_class[cls][0]+=1;sum_by_class[cls][1]+=len(Rset);sum_by_class[cls][2]+=target_gold
 cnt['target_complete_shells']+=1
assert (rows,pp,blocked,raw,proper,equal,distinct,first,sphere)==(249500,26550,222950,880679,717187,163492,667833,222950,219),(rows,pp,blocked,raw,proper,equal,distinct,first,sphere)
assert len(signs)==1155
assert sum(a>0 and b>0 for a,b in signs.values())==607
assert sum_by_class=={0:[166,41417,6528],2:[166,41583,3224],4:[166,41583,3512],6:[167,41750,6546],8:[167,41750,3193],10:[166,41417,3547]}
assert posmargin=={3:175,5:643,7:998,11:998}
assert sumbound=={3:716,5:4827,7:14934,11:19625}

# Complete-period structural twin capacity and modulo-four balance for even Gamma.
for w in (6,30,210,2310):
 pp_w=[p for p in primes if w%p==0]
 expect=prod(p-2 for p in pp_w if p>2)
 survivors={u for u in range(w) if gcd(u*(u+2),w)==1}
 assert len(survivors)==expect
 for gamma in (1,2,3,4):
  b=gamma*w;slots=[u for u in range(b) if gcd(u*(u+2),w)==1]
  assert len(slots)==gamma*expect
  for j in range(3):
   cl=Counter((j*b+u+1)%4 for u in slots)
   assert cl[0]+cl[2]==len(slots)
   if gamma%2==0:assert cl[0]==cl[2]==gamma*expect//2
   for u in slots:
    assert ((j+1)*b+u+1)%4 == ((j*b+u+1)+b)%4
    cnt['twin_mod4_fullslot_phase_checks']+=1
 cnt['twin_structural_capacity_controls']+=1
# Species minima exact for all profiles with depth <= 7 and support <= 5.
from itertools import combinations_with_replacement, permutations
for odd in (False,True):
 small=primes[1:] if odd else primes
 for m in range(1,8):
  for k in range(1,min(m,5)+1):
   smallest=small[:k]
   val=(small[0]**(m-k))*prod(small[:k])
   # Enumerate ordered exponents and verify source minimal formula.
   comps=[]
   def compositions(n,d,prefix=()):
    if d==1:yield prefix+(n,)
    else:
     for j in range(1,n-d+2):yield from compositions(n-j,d-1,prefix+(j,))
   brute=min(prod(small[i]**a for i,a in enumerate(perm)) for perm in compositions(m,k))
   assert val==brute,(odd,m,k,val,brute)
   cnt['exact_species_frontier_configurations']+=1

out={'batch':30,'all_passed':True,'domain':'Complete E=6,8,...,2000; all n=2,...,2000 for divisor reconstruction; twin W in 6,30,210,2310; species m<=7','counts':dict(cnt),'finite_totals':{'physical_rows':rows,'prime_pair_rows':pp,'blocked_rows':blocked,'raw_side_factor_hits':raw,'proper_side_hits':proper,'prime_equality_side_hits':equal,'distinct_proper_row_prime_incidence':distinct,'first_owned_blocked_rows':first,'gatex_unit_sphere_rows':sphere,'gatex_unique_signatures':len(signs),'gatex_mixed_label_signatures':sum(a>0 and b>0 for a,b in signs.values())},'baseline_mod12':{str(k):v for k,v in sorted(sum_by_class.items())},'gate6':{'positive_by_cutoff':posmargin,'sum_of_positive_lower_bounds':sumbound},'scope_note':'Every universal identity in the companion report is derived algebraically for its stated domain; these counters record independent bounded arithmetic verification.'}
Path('/mnt/data/Batch_030_Independent_Audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'passed':True,'totals':out['finite_totals'],'count_checks':sum(cnt.values()),'gate6':out['gate6']},indent=2))
