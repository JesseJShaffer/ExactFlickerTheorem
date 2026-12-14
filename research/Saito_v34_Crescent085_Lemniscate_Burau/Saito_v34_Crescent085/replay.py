from pathlib import Path
import json
from fractions import Fraction
from invariants import geom,generate,ref_bank,promote,shell_study,bilateral,parallax
from spectral import sweep
from moments import cases as moment_cases
from lemniscate_burau import run as timed_run
from symbolic_overlap import run as overlap_run
from owner_quotient import run as owner_run

def encode(x):
    if isinstance(x,Fraction):return {'num':x.numerator,'den':x.denominator}
    raise TypeError(type(x))

def save(name,value):
    p=Path(__file__).resolve().parent/name
    p.write_text(json.dumps(value,default=encode,sort_keys=True,indent=2)+'\n')
    return p

def main():
    if not __debug__:raise RuntimeError("verification requires enabled checks")
    B,steps=generate(100000)
    assert B==ref_bank(100000)
    save('GENERATOR.json',{'generated_bank':len(B),'steps':steps,'promotions':promote()})
    save('CRESCENT_GEOMETRY.json',geom())
    save('RAY_SHELLS.json',shell_study(B))
    save('BILATERAL.json',bilateral(B))
    save('ANCHOR_PARALLAX.json',parallax(B))
    save('FOLDED_SPECTRAL_MOMENTS.json',moment_cases())
    save('EULER_TAIL_SWEEP.json',sweep(B))
    save('LEMNISCATE_BURAU_COMPLEX_FLICKER.json',timed_run(B))
    save('SYMBOLIC_OVERLAP.json',overlap_run(B))
    save('OWNER_QUOTIENT_CONTRACTION.json',owner_run(B))
    print('All executed finite checks passed; analytic uniform producers remain open.')
if __name__=='__main__':main()
