#!/usr/bin/env python3
"""Independent regression checks for v2.1 signed Catalan/PrimeSubfamily research."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from fractions import Fraction
from decimal import Decimal
import math
import csv
from collections import Counter

ROOT = Path(__file__).resolve().parent
spec = spec_from_file_location('wave21',ROOT/'5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py')
m = module_from_spec(spec)
spec.loader.exec_module(m)

# 1. Character: multiplicative on odd numbers; sign precisely prime mod-12 classes.
for a in range(1,100,2):
 for b in range(1,50,2):
  assert m.chi4(a*b)==m.chi4(a)*m.chi4(b)
assert m.prime_subfamily(2)=='P_Lower' and m.prime_subfamily(3)=='P_Lower'
assert m.prime_subfamily(5)=='P_Lower' and m.prime_rail(5)=='R5'
assert [(q,m.prime_subfamily(q),m.chi4(q)) for q in [7,11,13,17,19]] == [
 (7,'P_R7',-1),(11,'P_R11',-1),(13,'P_R1',1),(17,'P_R5',1),(19,'P_R7',-1)]
print('PASS exact chi4 multiplicativity and five Lean PrimeSubfamily boundaries')

# 2. W-residue mod-4 changes with wave parity, and 12-rail orientations switch.
for W in m.STAGES:
 for a in (1,7,11,13,17,19):
  for k in range(25):
   assert m.chi4((k+1)*W+a)==-m.chi4(k*W+a)
   assert m.chi4((k+2)*W+a)==m.chi4(k*W+a)
assert m.prime_rail(13)=='R1' and m.prime_rail(13+210)=='R7'
assert m.prime_rail(17)=='R5' and m.prime_rail(17+210)=='R11'
print('PASS primorial W=2 mod4 wave parity and R1/R7, R5/R11 rail transitions')

# 3. Independent direct raw-modulo, signed union, and full 2Q periodicity.
for p,g,W,q1,q2 in [
 (1327,34,30,7,11),(1327,34,210,11,13),
 (31397,72,2310,13,17),
 (101412319996363309069,1854,210,11,13),
 (101412319996363309069,1854,30030,17,19)]:
 r=m.phase_spectrum(p,g,W,q1,q2)
 a=p%W; k=p//W; Q=q1*q2
 obs=[k*W+a+t for t in range(1,g) if math.gcd(a+t,W)==1 and
      ((k*W+a+t)%q1==0 or (k*W+a+t)%q2==0)]
 assert r['observed_new_q_strikes']==len(obs)
 assert r['chi4_struck_interior']==sum(m.chi4(n) for n in obs)
 assert r['chi4_struck_positive_positions']-r['chi4_struck_negative_positions']==r['chi4_struck_interior']
 assert r['chi4_struck_positive_positions']+r['chi4_struck_negative_positions']==len(obs)
 assert r['chi4_joint_period_waves']==2*Q
 assert r['wave_k_mod_2q1q2']==k%(2*Q)
 assert r['chi4_full_phase_sum_zero']
 assert r['LPF_q1_owned_proper']+r['LPF_q2_owned_proper']+r['raw_prime_self_or_pre_onset_exceptions']==len(obs)
 print('  v2.1 direct signed-check:',g,W,'raw',len(obs),'chi4',r['chi4_struck_interior'])
print('PASS direct signed two-source union and doubled joint wave-period arithmetic')

# 4. Signed Catalan physical sum independent rational oracle on small example.
p,g,W,q1,q2=1327,34,210,11,13
r=m.phase_spectrum(p,g,W,q1,q2)
removed=[p+t for t in range(1,g) if math.gcd(p+t,W)==1 and ((p+t)%q1==0 or (p+t)%q2==0)]
rat=sum((Fraction(m.chi4(n),n*n) for n in removed),Fraction())
assert abs(Decimal(r['catalan_removed_decimal'])-Decimal(rat.numerator)/Decimal(rat.denominator))<Decimal('1e-26')
assert r['chi4_p']==-1 and r['chi4_p_right']==1
assert r['endpoint_chirality']=='opposite_sign'
assert r['endpoint_chi4_pair_sum']==0
pair=Fraction(m.chi4(p),p*p)+Fraction(m.chi4(p+g),(p+g)*(p+g))
assert r['endpoint_beta2_pair_exact']==m._fraction_as_str(pair)
r_same=m.phase_spectrum(887,20,210,11,13)
assert r_same['endpoint_chirality']=='same_sign'
assert abs(r_same['endpoint_chi4_pair_sum'])==2
assert r['prime_q1_catalan_term_exact']=='-1/121'
assert r['prime_q2_catalan_term_exact']=='1/169'
print('PASS signed physical chi4/n^2 versus independent exact-rational oracle')

# 5. Source/cofactor signs are multiplicative; optional fully resolved LPF/GPF/species.
r=m.phase_spectrum(1327,34,210,11,13,factor_audit_max=5000)
assert r['exact_species_audited_strikes']==r['observed_new_q_strikes']
assert r['unfactored_strikes']==0
assert sum(r['exact_species_counts_on_audited'].values())==r['observed_new_q_strikes']
assert sum(r['GPF_prime_subfamily_on_audited'].values())==r['observed_new_q_strikes']
assert r['raw_prime_self_or_pre_onset_exceptions']==0
print('PASS disjoint first-owner q1/q2 and optional fully resolved GPF/species audit')

# 6. Legacy v2 exact occupancy regression from first 20 rows, plus known high record.
legacy=ROOT/'first_incidence_local_wave_clocks.csv'
if not legacy.exists():
 legacy=ROOT/'primorial_wave_gap_research_v1'/'first_incidence_local_wave_clocks.csv'
if legacy.exists():
 with legacy.open() as f:
  rows=list(csv.DictReader(f))
 for row in [*rows[:20],*rows[-20:]]:
  r=m.phase_spectrum(*(int(row[k]) for k in ['p_start','gap_g','W','q1','q2']))
  assert r['W_open_interior']==int(row['W_open_interior'])
  assert r['observed_new_q_strikes']==int(row['new_q_placements'])
  assert r['observed_remaining']==int(row['remaining_after_two_q'])
  assert abs(r['conditional_favorability']-float(row['joint_closure_favorability']))<1e-6
 print('PASS original v2 conditional phase scores and strike occupancy on 40 archive records')
else:
 print('NOTE archive absent: self-contained direct regression performed above')

# 7. Integer q1/q2 overlap correction and parity all-cycle signed mean.
r=m.phase_spectrum(101412319996363309069,1854,210,11,13)
assert r['W_open_interior']==421 and r['observed_new_q_strikes']==67
assert r['LPF_q1_owned_proper']+r['LPF_q2_owned_proper']==67
assert r['q1_q2_overlap_positions']==3
assert r['chi4_struck_interior']==1
assert m._percentile([1,2,3],2)==0.5
print('PASS 85th maximal gap: unsigned 67, overlap 3, signed chi4 +1')
print('ALL SEVEN MOD4 CATALAN / PRIME SUBFAMILY RESEARCH TEST FAMILIES PASSED')
