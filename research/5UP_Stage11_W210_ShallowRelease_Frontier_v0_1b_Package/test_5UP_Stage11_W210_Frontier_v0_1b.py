#!/usr/bin/env python3
"""Finite exact regression, independent prime-source path."""
import importlib.util
from math import gcd
from pathlib import Path
ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('aud',ROOT/'5UP_Stage11_W210_ShallowRelease_Frontier_v0_1b.py')
aud=importlib.util.module_from_spec(spec)
spec.loader.exec_module(aud)
ps=aud.primes_through(10040)
assert ps[:8]==[2,3,5,7,11,13,17,19]
print('PASS independent Eratosthenes owner source first 8 primes')
assert aud.PHI==48 and aud.wheel_count(2,210)==47
print('PASS W210 phase p=1 leaves 47 open positions inside (1,211)')
for s,expected in [(6715,(-1,359,1,4)),(6900,(-11,383,4,None)),(9489,(-70,541,14,6)),(10000,(-1,467,1,5))]:
    d=aud.analyze(s,ps)
    assert (d['initial_margin'],d['first_positive_cutoff'],d['steps_to_positive'])==expected[:3],(s,d)
    if expected[3] is not None:assert d['certified_margin']==expected[3],(s,d)
    print(f'PASS shallow-release replay at S={s}, first cutoff={d["first_positive_cutoff"]}')
# The admissible cofactor-wheel primes need only lie <= S, not <= cube-root cutoff z.
def cofactor_cap(S,q,W):
    A=S*S+1;B=(S+1)**2-1
    lo=max(S+1,(A+q-1)//q)
    return sum(gcd(r,W)==1 for r in range(lo,B//q+1))
for S,R,z,owners in [(33,15,10,[11,13,17,19,23,29,31]),(6715,1258,355,[q for q in ps if 355<q<=6715])]:
    assert all(S>=p for p in (2,3,5,7,11,13))
    U=sum(cofactor_cap(S,q,30030) for q in owners)
    assert R-U==(10 if S==33 else 216),(S,R,U)
print('PASS valid W30030 enlarged screen even when q-wheel primes exceed cube cutoff')
print('ALL SEVEN STAGE11 FRONTIER CHECKS PASSED')
