"""Evaluate the new whole-period floor at the four already selected targets.

This consumes frozen physical row counts; it does not rerun their sieve.
Only joint residue patterns with a nonzero complete-period quotient are
enumerated, using their defining coprimality and mod-12 predicates.
"""
from pathlib import Path
from math import gcd, isqrt, lcm
import hashlib
import json

BASE = Path(__file__).resolve().parent
source = BASE / 'PromotionCapacityDiagnostic.json'
original = source.read_bytes()
data = json.loads(original)
limit = max(point['q'] for point in data['points']) + 100
sieve = bytearray(b'\x01') * (limit + 1)
sieve[0:2] = b'\x00\x00'
for p in range(2, isqrt(limit) + 1):
    if sieve[p]:
        sieve[p*p:limit+1:p] = b'\x00' * ((limit-p*p)//p+1)
primes = [p for p in range(2, limit+1) if sieve[p]]
prior = {}
product = 1
for p in primes:
    prior[p] = product
    product *= p
units = {1, 5, 7, 11}
pattern_cache = {}
points = []
for point in data['points']:
    E, H, M = point['E'], point['H'], point['M']
    totals = []
    for cut_index, cutoff in enumerate(point['cutoffs']):
        z = cutoff['z']
        credit_sources = [r for r in primes if r <= z]
        earlier_cap = 0
        nonzero_rows = []
        for row in point['rows']:
            if not row['earlier']:
                continue
            p = row['p']
            best_floor, best_source = 0, None
            if p >= 5:
                D = lcm(prior[p], 12)
                a = p  # lowerCofactor(3,p) = max(p,ceil(3/p)) for p>=5
                for r in credit_sources:
                    if p >= r or r*r > E:
                        continue
                    n = max(0, min(H//p, (E-r*r)//p) + 1 - a)
                    quotient = n // (D*r)
                    if not quotient:
                        continue
                    key = (E % 12, p)
                    if key not in pattern_cache:
                        assert D <= 60060, (p, D)
                        allowed = {k for k in units
                                   if any((s + (p % 12)*k) % 12 == E % 12 for s in units)}
                        pattern_cache[key] = sum(gcd(x, prior[p]) == 1 and x % 12 in allowed
                                                 for x in range(D))
                    value = quotient * pattern_cache[key]
                    if value > best_floor:
                        best_floor, best_source = value, r
            assert best_floor <= row['credit_union'][cut_index]
            assert best_floor <= row['J'] - row['A']
            row_cap = min(row['old_b'], row['J'] - best_floor)
            assert row['A'] <= row_cap <= row['old_b']
            earlier_cap += row_cap
            if best_floor:
                nonzero_rows.append({'p': p, 'r': best_source, 'period': lcm(prior[p],12)*best_source,
                                     'pattern_card': pattern_cache[(E % 12,p)],
                                     'complete_period_credit': best_floor, 'row_cap': row_cap})
        combined = earlier_cap + point['guarded_last_source_capacity']
        totals.append({'z': z, 'earlier_floor_cap': earlier_cap,
                       'guarded_combined_floor_cap': combined,
                       'supply_minus_floor_cap': point['supply'] - combined,
                       'strict_floor_margin': combined < point['supply'],
                       'exact_union_combined_cap': cutoff['guarded_combined_cap'],
                       'max_floor_weaker_than_exact_union_by': combined - cutoff['guarded_combined_cap'],
                       'nonzero_floor_rows': nonzero_rows})
    points.append({'M':M, 'E':E, 'supply':point['supply'], 'cutoffs':totals})
assert source.read_bytes() == original
out = {
    'status':'Finite numerical evaluation of the newly proved complete-period-floor cap; not a Lean finite certificate or uniform tail theorem.',
    'frozen_input': source.name,
    'frozen_input_sha256':hashlib.sha256(original).hexdigest(),
    'method':'Use frozen actual owned/collision/joint/union rows, enumerate the defining joint residue pattern only when the complete-period quotient is nonzero, take maximum single-source floor and preserve each old row cap by min.',
    'new_primality_sieve_horizon':limit,
    'prior_large_sieve_rerun':False,
    'checks':['frozen input unchanged','defining joint pattern enumerated, without totient shortcut',
              'every floor <= actual physical union credit','every new row cap bounds actual aligned loss',
              'every new row cap <= previous collision row cap'],
    'points':points,
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'proof_source_sha256':hashlib.sha256((BASE.parent/'MURClosure/ProperCreditBudget.lean').read_bytes()).hexdigest(),
    'limitation':'These whole-period maxima retain the exact p=3 branch but omit positive partial-period and multi-source union credit; they need not inherit successful margins of the exact-union cap.'
}
(BASE/'ProperFloorEfficacyDiagnostic.json').write_text(json.dumps(out, indent=2)+'\n')
for p in points:
    print(json.dumps({'E':p['E'],'supply':p['supply'], 'cutoffs':[
        {k:c[k] for k in ['z','guarded_combined_floor_cap','supply_minus_floor_cap','strict_floor_margin']}
        for c in p['cutoffs']]}))
