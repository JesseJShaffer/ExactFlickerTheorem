"""Post-opening independent checks and cross-receipts for the HQ amendments."""
import json
from collections import Counter
from math import gcd, isqrt
from post.guard import ROOT, check, save
from post.full_registers import audit as full_registers
from w1_post.native_source import decompose_window_5iber, decompose_mur_5iber, run_self_tests


def receipt(stem):
    return json.loads((ROOT / 'receipts' / (stem + '.json')).read_bytes())


def radical_equivalence():
    pairs = locks = 0
    for w in range(1, 33):
        factors = [p for p in range(2, w + 1)
                   if w % p == 0 and all(p % t for t in range(2, isqrt(p) + 1))]
        for a in range(1, 49):
            missing = [p for p in factors if a % p]
            if missing:
                p = missing[0]
                wave = -pow(a, -1, p) % p
                assert gcd(wave * a + 1, w) > 1
            else:
                locks += 1
            universal = all((gcd(t*a+r, w) == 1) == (gcd(r,w) == 1)
                            for t in range(w) for r in range(w))
            assert universal == (not missing)
            pairs += 1
    return dict(anchor_wheel_pairs=pairs, supported_pairs=locks,
                witness=[120,210,133,13,gcd(133,210),gcd(13,210)])


def main():
    seal = check()
    run_self_tests()
    # Use an independent primality predicate on tiny targets, including the empty arms at 6.
    prime = lambda n: n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))
    for e in range(6, 101, 2):
        observed = decompose_mur_5iber(e)['total_odd_goldbach_pairs_G_E']
        assert observed == sum(prime(x) and prime(e-x) for x in range(3,e//2+1,2))
    mur = decompose_mur_5iber(30030)
    upper = mur['upper_mur_13_species']['P-A']
    owners = sum(mur['aligned_lower_species_given_upper_prime'].values())
    represented = mur['offdiagonal_goldbach_pairs']
    assert (upper,owners,represented)==(1492,587,905)
    shell = decompose_window_5iber(128**2+1,128**2+256)
    species = Counter(r.species_13 for r in shell)
    lanes = [sum(r.species_13=='P-A' and r.n%4==k for r in shell) for k in (1,3)]
    assert species == {'P-A':24,'P-B':79,'P/SQ':21,'P/C':4} and lanes==[12,12]
    pure2 = sum(r.omega==r.big_omega==2 for r in shell)
    even = sum(r.big_omega%2==0 for r in shell)
    assert (pure2,even)==(52,68)
    short, slot = (receipt('mutation_'+str(i)+'_w1_native_guard') for i in (6,7))
    assert all(r['mutant_bounds_emitted']==0 for r in (short,slot))
    assert short['address']==49 and slot['address']==133
    assert decompose_window_5iber(49,49,active_primes=[2,3,5,7])[0].factors==((7,2),)
    flicker = receipt('w3_legendre_flicker')
    by_n = {r['N']:r for r in flicker['rows']}
    assert set(by_n)==set(range(2,257))|{512,1024} and flicker['all_chiral_rational_equalities']
    small, large = by_n[128], by_n[256]
    assert (small['odd_cap'],small['clear'])==(45,43)
    assert (large['strict_six_if_admissible_else_odd'],large['clear'])==(85,79)
    meter = receipt('w3_single_shell_262144')
    uniform = next(r['shapes']['uniform'] for r in meter['forecasts']
                   if r['z_requested']==6546 and r['lane_residue']==0 and r['lane_modulus']==1)
    physical = next(r for r in meter['cells'] if r['cutoff']==6546 and r['lane']==0)
    p2 = sum(physical['actual_head_clear_nonprime_by_band'])
    observed = [uniform['U_pure_geode'],p2,physical['physical_primes']]
    assert observed==[65492,12653,20998]
    save('hq_integration.json', dict(evidence_class='POST_OPENING_VERIFICATION',seal=seal,
         forecast_files_changed=0, native_self_tests='passed', tiny_even_targets=48,
         radical_slot=radical_equivalence(), native_mur=[upper,owners,represented],
         shell128=dict(species=dict(species),prime_lanes=lanes,pure_P2=pure2,even_Omega=even),
         carbonized=receipt('w1_5up_species')['carbonized'],
         flicker_shells=len(by_n), raw_caps=[[45,43],[85,79]],
         single_shell_262144=dict(cutoff=6546,pure_geode_upper=observed[0],
                                  physical_P2=observed[1],physical_primes=observed[2]),
         full_prime_power_registers=full_registers()))
    assert check()==seal


if __name__=='__main__':
    main()
