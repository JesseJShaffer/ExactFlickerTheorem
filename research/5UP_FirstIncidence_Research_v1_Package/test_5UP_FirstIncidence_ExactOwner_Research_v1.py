#!/usr/bin/env python3
"""Regression checks for finite first-incidence owner-capacity research."""
import importlib.util
from pathlib import Path

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('research',(ROOT/'5UP_FirstIncidence_ExactOwner_Research_v1.py'))
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def test_wave_bootstrap():
    ps=m.wave_primes_through(2000)
    truth=[]
    for n in range(2,2001):
        if all(n%d for d in range(2,int(n**.5)+1)):
            truth.append(n)
    assert ps == truth
    print('PASS P(n+1)/U210 prime bootstrap equals independent finite oracle')


def test_odd_modular_rays():
    for q in (3,7,11,71,101):
        lo,hi=1_000_001,1_003_999
        xs=[lo+2*i for i in m.odd_multiples_indices(q,lo,hi)]
        ys=[n for n in range(lo,hi+1,2) if n>=q*q and n%q==0]
        assert xs==ys,(q,xs[:5],ys[:5])
    print('PASS square-onset / odd modular rays')


def test_cubic_owner_identity():
    r=m.analyze_window(1_000_000,1_004_000,74,100,verify=True)
    assert r['next_prime_after_cutoff']==101 and r['subcubic_complete']
    assert r['small_root_survivors']==481 and r['raw_future_strikes']==176
    assert r['independent_oracle']['odd_primes_in_range']==305
    assert r['globally_computed_lower_margin']==305
    assert r['double_tail_hits_on_rough']==0
    assert r['collision_credit_raw_minus_union']==0
    assert r['omc_union_exact_prime_count_if_complete']==305
    assert r['excludes_gap_at_least_g_with_full_interior_in_range']
    assert r['tested_interior_windows']==1965
    print('PASS subcubic exact disjoint owner identity and all 74-gap interiors excluded')


def test_incomplete_budget_and_earlier_cutoff():
    r=m.analyze_window(1_000_000,1_004_000,74,71,verify=True)
    assert not r['subcubic_complete']
    assert r['globally_computed_lower_margin']==301
    assert r['collision_credit_raw_minus_union']==4
    assert r['omc_union_exact_prime_count_if_complete']==305
    assert r['independent_oracle']['odd_primes_in_range']==305
    assert r['excludes_gap_at_least_g_with_full_interior_in_range']
    assert m.analyze_window(1_000_000,1_004_000,74,67,verify=False)['windows_not_certified']>0
    truncated=m.analyze_window(1_000_000,1_004_000,74,71,owner_cap=100,verify=False)
    assert truncated['status']=='INCOMPLETE_OWNER_HORIZON'
    assert not truncated['excludes_gap_at_least_g_with_full_interior_in_range']
    print('PASS earlier positive margin, cutoff stage 71, and incomplete horizon guard')


def test_gap_72_boundary():
    hit=m.analyze_window(1_000_000,1_004_000,72,100,verify=False)
    safe=m.analyze_window(1_000_000,1_004_000,74,100,verify=False)
    assert hit['windows_not_certified']==1
    assert safe['windows_not_certified']==0
    print('PASS g=72 interior exists but g>=74 interiors excluded')


def test_exact_width_distinguished_from_max_tail():
    for g,first in [(10,139),(12,199),(34,1327)]:
        r=m.exact_width_first_incidence_replay(3,first,g)
        assert r['first_exact_gap_start_in_domain']==first, (g,r)
        assert r['finite_width_first_incidence_certified_at_last_start']
    # gap 14 occurs earlier than the first gap of exact width 10.
    gap14=m.exact_width_first_incidence_replay(3,113,14)
    assert gap14['first_exact_gap_start_in_domain']==113
    print('PASS exact-width 10/12/34 first occurrences even with earlier larger gaps')


def test_model_not_rigorous_floor():
    csvp=ROOT/'v08_gate1_w210_all_gaps.csv'
    if csvp.exists():
        result=m.analyze_model(csvp)
        assert result['tested_widths']==94
        assert len(result['w210_tail_not_a_valid_lower_bound'])==10
        assert result['online_width_ordered_empirical_envelopes']['W210_typical']['within_previous_error_envelope']==63
        print('PASS archived 94-width predictor replay + 10 false floor exclusions')
    else:
        print('SKIP model replay (optional archived CSV absent)')

if __name__=='__main__':
    test_wave_bootstrap()
    test_odd_modular_rays()
    test_cubic_owner_identity()
    test_incomplete_budget_and_earlier_cutoff()
    test_gap_72_boundary()
    test_model_not_rigorous_floor()
    test_exact_width_distinguished_from_max_tail()
    print('ALL SEVEN RESEARCH TESTS PASSED')
