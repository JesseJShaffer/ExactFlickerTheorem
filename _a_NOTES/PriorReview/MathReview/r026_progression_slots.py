#!/usr/bin/env python3
"""Unconditional odd-progressions envelope for pivot boundary.
Prime-source / rough-semiprime filters are omitted ONLY for the envelope.
It illustrates exact conductor-capacity requirements for future R027.
"""
import math,sys,csv,json
from pathlib import Path
sys.path[:0]=['/mnt/data/r025_work','/mnt/data/r026_work']
from r025_conductor_ledger import z3,sieve
from r026_boundary_tail import candidate_populations,boundary_certificate
O=Path('/mnt/data/r026_work')
def odd_multiples(d,lo,hi):
 if lo>hi:return 0
 a=(lo+d-1)//d;b=hi//d
 return max(0,(b+1)//2 - a//2)
def subset_products(primes,limit):
 out=[(1,1)]
 for p in primes:
  out += [(d*p,-mu) for d,mu in out[:] if d*p<=limit]
 return out

def envelope(E,D):
 M=E//2;z=z3(E)
 active=[p for p in range(3,z+1,2) if E%p and all(p%d for d in range(3,math.isqrt(p)+1,2))]
 badA=badB=terms=0
 for i,r in enumerate(active):
  for e,mu in subset_products(active[i+1:],D):
   if not (D//r<e<=D):continue
   m=r*e;terms+=1
   if mu>0:badA+=odd_multiples(m,M,E-z-1)
   else:badB+=odd_multiples(m,3,M)
 return dict(E=E,D=D,z=z,lower_source_odd_slot_upper=badA,upper_cofactor_odd_slot_upper=badB,
             boundary_charge_slot_upper=badA+badB,subset_band_terms=terms)

if __name__=='__main__':
 targets=[10000,1000000,1200000,2000002,6006002,10000002]
 f,ps=sieve(max(targets));rows=[]
 for E in targets:
  for D in [z3(E)**2,max(1,(E//2)//16)]:
   b=envelope(E,D);d=boundary_certificate(E,D,f,ps)
   assert b['boundary_charge_slot_upper']>=d['pivot_boundary_charge'],(E,D,b,d)
   b.update(actual_charge=d['pivot_boundary_charge'],certified_lower=d['R026_lower'],
     raw_slot_margin_lower=d['R026_lower']+d['pivot_boundary_charge']-b['boundary_charge_slot_upper'])
   rows.append(b);print({k:b[k] for k in ['E','D','boundary_charge_slot_upper','actual_charge','subset_band_terms']},flush=True)
 O.joinpath('R026_Progression_Slot_Envelope_Audit.json').write_text(json.dumps(dict(status='PASS',cases=len(rows),all_uppers_verified=True,rows=rows),indent=2)+'\n')
