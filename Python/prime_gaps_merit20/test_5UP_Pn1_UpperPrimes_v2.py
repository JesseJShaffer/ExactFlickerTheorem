#!/usr/bin/env python3
"""Bounded exact regression for 5UP P(n+1) upper-prime stage implementation."""
from __future__ import annotations
import importlib.util
from pathlib import Path

P = Path(__file__).with_name('5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py')
spec = importlib.util.spec_from_file_location('fiveup_pn1_upper', P)
assert spec and spec.loader
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
spf = m.smallest_prime_factors(62000)

for E in range(8, 2002, 2):
    out = m.pn1_upper_analysis(E, spf)
    assert out['stage_complete_for_upper'] and out['stage_complete_for_lower']
    assert out['exact_upper_prime_count_C'] == out['upper_raw_survivors_after_stage']
    assert out['total_goldbach_offdiagonal_pairs'] == out['paired_raw_survivors_after_stage']
    assert out['total_blocked_upper'] + out['total_goldbach_offdiagonal_pairs'] == out['exact_upper_prime_count_C']
    assert all(E % int(q) for q in out['audit_full_lower_composite_owner_Bq'])

for p in m.primes_through(199, spf):
    out = m.next_prime_by_pn1(p, spf)
    assert out['v3_next_prime_reconstructed'] == out['next_prime']

for W, expected in [(6,30), (30,210), (210,2310), (2310,30030)]:
    out = m.primorial_pn1_transition(W,spf)
    assert out['new_primorial'] == expected
    assert out['weighted_struck_transport_verified']

for E, expected in [(2688,(5,172,84,88,3)),
                    (16968,(5,897,548,349,1)),
                    (30030,(17,1492,587,905,23))]:
    r=m.pn1_upper_analysis(E,spf)
    got=(r['first_missing_prime_qE'],r['exact_upper_prime_count_C'],
         r['total_blocked_upper'],r['total_goldbach_offdiagonal_pairs'],
         r['certified_pair_count_from_qE_frontier'])
    assert got==expected,(E,got,expected)

stage=m.pn1_upper_analysis(2688,spf,stage_cutoff=7)
assert stage['upper_raw_survivors_after_stage'] == 305
assert stage['paired_raw_survivors_after_stage'] == 230
assert stage['physical_upper_primes_with_lower_not_yet_blocked'] == 127
assert stage['stage_blocked_upper_by_processed_Bq'] == 45
assert not stage['stage_complete_for_upper']

maxgap=m.max_gap_to(20000,spf)
assert maxgap['max_gap']==52 and maxgap['all_ties']==[{'from':19609,'to':19661}]
print('PASS: 997 even targets E=8..2000; 46 P(n+1) primes <=199;')
print('      four primorial recurrences; 3 large target budgets; q<=7 partial-stage;')
print('      maximal prime gap through 20,000 = 52.')
