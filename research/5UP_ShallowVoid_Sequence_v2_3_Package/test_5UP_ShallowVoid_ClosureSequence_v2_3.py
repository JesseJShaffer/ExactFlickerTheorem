#!/usr/bin/env python3
"""Seven exact regression families for 5UP stage-relative void closure."""
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util

f=Path(__file__).with_name('5UP_ShallowVoid_ClosureSequence_v2_3.py')
spec=importlib.util.spec_from_file_location('fiveup_void23',f)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
ps=m.native_primes(1100)

# 1. Native prime source staging and primorial prefix
assert ps[:6]==[2,3,5,7,11,13]
assert all(m.WHEELS[w] in ps for w in m.WHEELS)
print('PASS native P(n+1) prime source and all four primorial prefix stages')

# 2. Exact short gap 34 shadow sequence
s,t,r=m.analyze_gap(1327,34,210,2,1000,ps)
assert (s['initial_void_count'],s['shallow_voids'],s['deep_composite_voids'],s['void_extinction_stage'])==(6,2,4,31)
assert s['final_void_count']==0 and s['full_divisor_horizon']
assert [x['q'] for x in t if x['newly_closed']>0 and x['stage_index']>0]==[11,13,17,19,23,31]
print('PASS gap-34 ordered W210 void closures and shallow/deep partition')

# 3. Two arithmetically different species can have different temporal depths
r11=next(x for x in r if int(x['n'])==1331)
r31=next(x for x in r if int(x['n'])==1333)
assert (r11['status'],r11['closure_prime'],r11['exact_pseudo9'])==('SHALLOW_VOID',11,'PS_C')
assert (r31['status'],r31['closure_prime'],r31['exact_pseudo9'])==('DEEP_COMPOSITE_VOID',31,'PS_PB')
print('PASS temporal shallow void 11^3 differs from deeper 31*43 composite')

# 4. Prime-self preservation, complete horizon, and a non-gap interior prime
s4,t4,r4=m.analyze_gap(7,6,30,2,1000,ps)
assert s4['full_divisor_horizon'] and s4['certified_prime_interior']==1
assert next(x for x in r4 if x['n']=='11')['status']=='TRUE_PRIME_VOID'
print('PASS prime birth preserved: a complete true void forbids false gap certification')

# 5. Large record stays explicitly unresolved under bounded horizon
s5,t5,r5=m.analyze_gap(101412319996363309069,1854,210,2,101,ps)
assert s5['initial_void_count']==421 and s5['shallow_voids']==67
assert s5['final_void_count']==215 and not s5['full_divisor_horizon']
assert s5['certified_prime_interior'] is None
print('PASS known 1854 coordinate: 67 shallow closures and guarded unresolved late voids')

# 6. Monotone progression and signed chi4 conservation
for a,b in zip(t,t[1:]):
    assert a['void_after']==b['void_before']
    assert a['void_after']>=b['void_after']
    assert a['chi4_void_after']-b['chi4_newly_closed']==b['chi4_void_after']
print('PASS exact per-stage void-count monotonicity and signed Catalan character ledger')

# 7. Independent finite proper owner oracle, file reproducibility
for rec in r:
    n=int(rec['n']); q=rec['closure_prime']
    proper=next((z for z in ps if z<n and n%z==0),None)
    assert q==proper,(n,q,proper)
with TemporaryDirectory() as d:
    runs=m.run([(1327,34),(7,6)],[30,210],2,1000,Path(d))
    assert len(runs)==4
    assert (Path(d)/'void_stage_transitions.csv').is_file()
    assert (Path(d)/'void_coordinate_histories.csv').is_file()
print('PASS independent proper-owner divisibility oracle and serializable stage ledgers')
# 8. Same initial void cardinality but differing chronological closures
xa,ta,_=m.analyze_gap(1033,34,210,2,13,ps)
xb,tb,_=m.analyze_gap(1039,34,210,2,13,ps)
assert xa['initial_void_count']==xb['initial_void_count']==6
assert ta[1]['newly_closed']==0 and tb[1]['newly_closed']==1
assert not xa['full_divisor_horizon'] and not xb['full_divisor_horizon']
print('PASS equal initial void counts with unequal 11-wave closure sequences')
print('ALL EIGHT VOID SEQUENCE TEST FAMILIES PASSED')
