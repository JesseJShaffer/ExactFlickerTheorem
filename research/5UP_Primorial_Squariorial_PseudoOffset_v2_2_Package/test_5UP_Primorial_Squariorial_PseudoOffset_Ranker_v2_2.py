#!/usr/bin/env python3
"""Regression tests for v2.2 prospective squariorial / pseudoprime ranking."""
import importlib.util
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('v22',HERE/'5UP_Primorial_Squariorial_PseudoOffset_Ranker_v2_2.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)

prime_fn=v.load_native_prime_generator()
ps=prime_fn(100000)
assert ps[:10]==[2,3,5,7,11,13,17,19,23,29]
print('PASS native P(n+1) first-source import and base primes')

A=v.anchor_set(210,ps)
assert A=={'N':10,'primorial':210,'horizon_squariorial':7560,'full_squareorial':44100,'horizon_cubeorial':60480},A
assert v.anchor_set(30,ps)['horizon_squariorial']==120
assert v.source_return_period(210,11,2)==121
assert v.source_return_period(7560,3,2)==1
assert v.source_return_period(210,3,2)==3
assert 7560%4==0 and 210%4==2
print('PASS kernel-exact horizon-graded squariorial, full squareorial, cubeorial and return periods')

for A0 in [30,210,7560,44100,60480]:
    for p in [11,13,17]:
        for e in [1,2,3]:
            t=v.source_return_period(A0,p,e)
            assert (t*A0)%(p**e)==0
            assert all((j*A0)%(p**e) for j in range(1,t))
print('PASS minimal universal q^e wave-period arithmetic')

tracks=v.pseudo_power_tracks(10000,ps)
assert 9 in tracks['odd_whole_squares'] and 25 in tracks['odd_whole_squares']
assert 49 in tracks['prime_squares'] and 121 in tracks['prime_squares']
assert 27 in tracks['prime_cubes'] and 343 in tracks['prime_cubes']
assert 243 in tracks['prime_fifths']
assert v.nearest_offset([9,25,49],30)==-5
assert v.interior_hits([9,25,49],20,30)==2
assert 25-9==16 and 49-25==24 # consecutive odd-square gaps 8k+8
print('PASS odd-square pseudo offsets, prime square/cube/fifth onset tracks')

cases={
   1:('PS_UNIT',0,0), 7:('PS_PA',1,1),15:('PS_PB',2,2),
   9:('PS_SQ',1,1),27:('PS_C',2,2),45:('PS_P_SQ',2,2),
   135:('PS_P_C',3,3),675:('PS_SQ_C',3,2),
   3**5:('PS_SQ_C',3,2), 3**5*7:('PS_P_SQ_C',4,3),
}
for n,expected in cases.items():
    rec=v.pseudo9_and_ranks(v.factors_exact(n,ps))
    assert (rec['PseudoSpecies9'],rec['PseudoModelA'],rec['PseudoModelB'])==expected,(n,rec,expected)
print('PASS PseudoSpecies9 presence flags, shared SQ/C and Model A/B pseudo-rank examples')

f=v.candidate_features(1327,34,210,11,13,A,tracks)
assert f is not None and f['D_after_q1q2']>=0 and f['p']==1327
assert f['midpoint_sq_offset']==v.signed_anchor_distance(1327+17,7560)
assert f['interior_prime_squares_events']>=0
assert f['start_rail']==v.prime_subfamily(1327)
assert v.chi4(1327)*v.chi4(1327+34)==-1
fc=v.candidate_features(1333,34,210,11,13,A,tracks)
# 1333 is not prime, but the feature routine must not call a primality oracle.
assert fc is None or fc['p']==1333
print('PASS unlabeled pre-prime phase scores and modulo-4 rail endpoints')

assert abs(v.fractional_recall_at_k([1,1,1,0],1,1)-1/3)<1e-12
assert v.fractional_recall_at_k([5,4,4,3],4,2)==0.5
assert v.fractional_recall_at_k([5,4,4,3],4,3)==1
print('PASS tie-aware recall, no chronological first-start tie bias')

# Independent direct odd-position comparison on a finite sample.
for p,g,W in [(1327,34,210),(31397,72,210),(370261,112,2310)]:
    q1,q2=v.STAGES[W]
    anchors=v.anchor_set(W,ps)
    x=v.candidate_features(p,g,W,q1,q2,anchors,tracks)
    assert x is not None
    direct=[p+i for i in range(1,g) if (p+i)%2==1 and __import__('math').gcd(p+i,W)==1]
    hits={n for n in direct if n%q1==0 or n%q2==0}
    assert x['open_W']==len(direct) and x['two_clock_hits']==len(hits)
    assert x['chi4_struck']==sum(v.chi4(n) for n in hits)
    assert x['D_after_q1q2']==len(direct)-len(hits)
print('PASS direct OMC union, chi4, source-depth and selected first-gap replay')
print('ALL EIGHT V2.2 SQUARIORIAL/PSEUDOPRIME TEST FAMILIES PASSED')
