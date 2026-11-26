#!/usr/bin/env python3
"""Independent arithmetic/regression tests for 5UP/OMC record-gap locator v1."""
import importlib.util
import math
import random
from pathlib import Path
from tempfile import TemporaryDirectory

name = '5UP_OMC_Squarorial_RecordGap_Locator_v2'
spec = importlib.util.spec_from_file_location('fiveup_locator', Path(__file__).with_name(name+'.py'))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def basic_is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d*d <= n:
        if n % d == 0: return False
        d += 2
    return True


def test_bootstrap():
    for limit in (1, 5, 6, 7, 11, 30, 97, 316, 997, 1551):
        have = mod.native_owners_to(limit)
        expect = [n for n in range(2, limit+1) if basic_is_prime(n)]
        assert have == expect, (limit, have, expect)
    print('PASS: native recursive first-survivor bootstrap')


def test_masks():
    for start,end,cutoff in [
        (0,800,17), (167,1200,97), (10000,12000,97),
        (1000013,1001000,199), (10**12+13,10**12+1400,97),
        (10**20+3,10**20+1400,97)]:
        K0 = start//30
        count = end//30-K0+1
        owners = mod.native_owners_to(cutoff)
        buf = mod.omc_window(K0,count,owners)
        for n in range(start,end+1):
            if n <= 5 or n % 2 == 0 or n % 3 == 0 or n % 5 == 0:
                continue
            bit = 1 << mod.RES_BIT[n%30]
            got_composite = bool(buf[n//30-K0] & bit)
            expected = (n == 1) or any(q*q <= n and n%q == 0 for q in owners if q > 5)
            assert got_composite == expected,(n,got_composite,expected,cutoff)
    print('PASS: MUR mirrored owner rays, template, large-coordinate phases')


def test_record_scan():
    expected = [(2,3,1), (3,5,2),(7,11,4),(23,29,6),(89,97,8),
      (113,127,14),(523,541,18),(887,907,20),(1129,1151,22),
      (1327,1361,34),(9551,9587,36),(15683,15727,44),
      (19609,19661,52),(31397,31469,72),(155921,156007,86)]
    with TemporaryDirectory() as t:
        events=mod.scan_exact_records(200000,1013,Path(t))
    assert [(r['p1'],r['p2'],r['gap']) for r in events] == expected,events
    print('PASS: first 15 strict maximal gaps, independent exact scan')


def test_bounded_lpf_gpf():
    owners = mod.native_owners_to(97)
    assert mod.bounded_lpf_gpf(1331,owners,97)['gpf_exact']==11
    assert mod.bounded_lpf_gpf(143,owners,97)['gpf_band_m']==11
    assert mod.bounded_lpf_gpf(7*1000000007,owners,97)['lpf_known']==7
    assert mod.bounded_lpf_gpf(7*1000000007,owners,97)['gpf_exact'] is None
    assert mod.bounded_lpf_gpf(1009*10007,owners,97)['fully_factored'] is False
    for n in range(2, 9604):
        info = mod.bounded_lpf_gpf(n, owners, 97)
        assert info['fully_factored']
        fs = [p for p in range(2,n+1) if n%p==0 and basic_is_prime(p)]
        assert info['lpf_known']==min(fs) and info['gpf_exact']==max(fs)
    print('PASS: certified bounded LPF and GPF quotient-band labels')


def test_squarorial():
    for W in (6,30,210,2310):
        for n in (0, 1, W-1, W, W*W-1, W*W, W*W+W+17, 10**20+1234567):
            c=mod.squarorial_coords(n,W)
            assert n==c['square_block_Y']*W*W + c['primorial_copy_J']*W + c['residue_a']
        for a,b in [(0,0),(0,1),(10,19),(1307,1361)]:
            assert mod.square_step_delta(a,b) == b*b-a*a
            assert mod.square_step_delta(a,b) == sum(2*k+1 for k in range(a,b))
    print('PASS: squarorial/primorial rebase and additive square-wave identity')


def test_phase_score():
    K0 = 33333
    g = 188
    q = 97
    buf=mod.omc_window(K0,50,mod.native_owners_to(q))
    pref=mod.open_prefix(buf)
    for p in mod.iter_survivors(K0,buf[:20]):
        expect=sum(1 for m in range(p+2,p+g+1,2)
                   if (m%30 in mod.RES_BIT and not (buf[m//30-K0]>>mod.RES_BIT[m%30])&1))
        got=mod.open_leq(p+g,K0,buf,pref)-mod.open_leq(p,K0,buf,pref)
        assert got==expect,(p,got,expect)
    print('PASS: D_q phased score vs direct per-offset inspection')


if __name__ == '__main__':
    test_bootstrap()
    test_masks()
    test_record_scan()
    test_bounded_lpf_gpf()
    test_squarorial()
    test_phase_score()
    print('ALL 6 TEST FAMILIES PASSED')
