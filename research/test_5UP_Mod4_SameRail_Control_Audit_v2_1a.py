#!/usr/bin/env python3
"""Regression checks for the v2.1a same-subfamily control audit."""
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory

BASE=Path(__file__).resolve().parent

def mod(filename,name):
    spec=importlib.util.spec_from_file_location(name, BASE/filename)
    x=importlib.util.module_from_spec(spec);spec.loader.exec_module(x);return x

ref=mod('5UP_FirstIncidence_ExactOwner_Research_v1.py','ref_5up')
v=mod('5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py','v21')
a=mod('5UP_Mod4_SameRail_Control_Audit_v2_1a.py','audit_v21a')
assert len(ref.wave_primes_through(1000))==168
print('PASS independent original 5UP P(n+1) native prime generation')
assert v.prime_subfamily(2)==v.prime_subfamily(3)==v.prime_subfamily(5)=='P_Lower'
assert all(v.prime_subfamily(n)==r for n,r in [(13,'P_R1'),(17,'P_R5'),(19,'P_R7'),(23,'P_R11')])
print('PASS five Prime Subfamily boundaries')
assert [v.chi4(n) for n in [1,3,5,7,9]] == [1,-1,1,-1,1]
assert v.chi4(3*5)==v.chi4(3)*v.chi4(5)
print('PASS modulo-4 Dirichlet character and multiplicativity')
s=v.phase_spectrum(139,10,30,7,11)
assert s['observed_remaining']==0 and s['chi4_struck_interior']==-1
print('PASS v2.1 exact phase spectrum retained')
with TemporaryDirectory() as p:
    s=a.run(100_000,5,3,Path(p),200)
    assert s['prime_count']>9000 and s['control_rows']>0
    rows=list(__import__('csv').DictReader(open(Path(p)/'same_rail_controls_v2_1a.csv')))
    assert len(rows)==s['control_rows']
    assert all(r['control_mode'] in ('spread_same_subfamily','nearest_same_subfamily') for r in rows)
    assert len(rows)%2==0
    assert json.loads((Path(p)/'same_rail_summary_v2_1a.json').read_text())['control_rows']==len(rows)
print('PASS finite same-rail control comparison and CSV/JSON roundtrip')
print('ALL FIVE V2.1a CONTROL CHECKS PASSED')
