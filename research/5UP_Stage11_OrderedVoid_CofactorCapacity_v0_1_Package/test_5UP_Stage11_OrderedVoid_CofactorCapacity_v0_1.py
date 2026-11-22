#!/usr/bin/env python3
"""Finite independent checks for Stage11 cofactor wheel bound and Void release."""
import importlib.util
import math
from pathlib import Path

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('stage11',ROOT/'5UP_Stage11_OrderedVoid_CofactorCapacity_v0_1.py')
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def trial_prime(n:int)->bool:
    if n<2:return False
    if n%2==0:return n==2
    for d in range(3,math.isqrt(n)+1,2):
        if n%d==0:return False
    return True

ps=m.wave_primes_through(10100)
assert ps[:10]==[2,3,5,7,11,13,17,19,23,29]
assert [x for x in ps if x<=401]==[x for x in range(2,402) if trial_prime(x)]
print('PASS P(n+1) native owner sources vs independent finite prime oracle')

for s in range(33,200):
    a,b=m.square_shell(s); z=m.icbrt(b)
    assert a==s*s+1 and b==s*s+2*s
    assert z**3<=b<(z+1)**3 and z<s
print('PASS single-square-shell and integer cube horizon')

for W in m.WHEELS:
    prefix=m.WheelPrefix(W)
    for lo,hi in [(0,0),(3,18),(100,300),(1991,2017),(10000,10400)]:
        assert prefix.count(lo,hi)==sum(math.gcd(i,W)==1 for i in range(lo,hi+1)),(W,lo,hi)
    for s in (100,316,1000):
        if m.WHEELS[W]>m.icbrt(m.square_shell(s)[1]):continue
        for q in [p for p in ps if m.icbrt(m.square_shell(s)[1])<p<=s][:9]:
            lo,hi=m.cofactor_interval(s,q)
            assert m.cofactor_cap(s,q,prefix)==sum(math.gcd(r,W)==1 for r in range(lo,hi+1))
print('PASS exact wheel CRT prefix/remainder and cofactor interval counts')

for s in (36,177,316,608,1000,2000,10000):
    r,st=m.analyze_shell(s,ps,ledger=True,audit=s<=1000)
    assert r['initial_rough_voids']>=r['certified_prime_survivors']>0
    assert r['initial_rough_voids']==r['actual_higher_owner_composites']+r['certified_prime_survivors']
    assert st[-1]['remaining_voids']==r['certified_prime_survivors']
    for W in r['wheels']:
        d=r['wheels'][W]
        assert d['initial_prime_lower_margin']<=r['certified_prime_survivors']
        assert d['initial_prime_lower_margin']+d['released_overcount_by_full_horizon']==r['certified_prime_survivors']
        vals=[d['initial_prime_lower_margin']]+[x[f'margin_{W}'] for x in st]
        assert vals==sorted(vals)
        if d['first_positive_at_owner_cutoff'] is not None:
            assert r['certified_prime_survivors']>0
    assert all(x['new_closures']>=0 for x in st)
print('PASS unique BP2 owner counts, cofactor overcount and monotone margin release')

for s in range(33,1001):
    r,_=m.analyze_shell(s,ps,wheels=(30,),audit=False)
    assert r['wheels']['30']['initial_prime_lower_margin']>0,s
print('PASS noncircular W30 cofactor screen strictly positive on every S=33..1000')

for s,expect in [(36,9),(177,30),(316,51),(608,90),(1000,152)]:
    r,_=m.analyze_shell(s,ps,audit=True)
    assert r['certified_prime_survivors']==expect
    assert r['wheels']['210']['initial_prime_lower_margin']>0
print('PASS known full-shell prime counts and independent finite primality oracle')

r,st=m.analyze_shell(10000,ps,ledger=True)
assert r['wheels']['210']['initial_prime_lower_margin']==-1
assert r['wheels']['210']['first_positive_at_owner_cutoff']==467
assert r['wheels']['210']['owners_needed_to_positive']==1
assert r['wheels']['30030']['initial_prime_lower_margin']==296
assert r['certified_prime_survivors']==1081
print('PASS adaptive rescue: S=10000 W210 first becomes positive at owner 467')

r,_=m.analyze_shell(3000,ps,ledger=False)
assert r['wheels']['30']['initial_prime_lower_margin']<0
assert r['wheels']['210']['initial_prime_lower_margin']>0
r2,_=m.analyze_shell(608,ps,ledger=False)
assert r2['wheels']['6']['initial_prime_lower_margin']<0
assert r2['wheels']['30']['initial_prime_lower_margin']>0
print('PASS fixed-wheel limitations: inconclusive bounds are NOT false conjecture counterexamples')

assert m.chi4(11)==-1 and m.chi4(13)==1
for x in range(1,150,2):
    for y in range(1,150,2):
        assert m.chi4(x*y)==m.chi4(x)*m.chi4(y)
assert m.STAGE10_ANCHORS['graded_squariorial']==7560
assert m.STAGE10_ANCHORS['full_squareorial']==44100
print('PASS Mod4 source/cofactor character and distinct fixed squarorial anchors')

print('ALL NINE STAGE11 COFACTOR CAPACITY RESEARCH TEST FAMILIES PASSED')
