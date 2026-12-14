"""Replay integer window and pole certificates and finite moment diagnostics."""
import sys
sys.dont_write_bytecode=True
from pathlib import Path
from hashlib import sha256
import json
import generate, windows, weyl, matrices, flicker

MISSION="P5-GRH-V345B-ASYM4-WEYL-FEJER-CAPSTONE"

def reject(s):
    raise ValueError(s)

def read(path):
    return json.loads(path.read_bytes(),parse_float=reject,parse_constant=reject)

def replay():
    generate.validate_tables()
    survey=generate.SURVEY
    files=[survey/'receipt_v3_45A.json',survey/'probe_v3_45A_grh_boxes_weil_survey2.py',
           survey/'check_v3_45A.py',Path('grid_inputs.json')]
    grid=read(files[-1])
    a,b,c=[v for k,v in read(files[0]).items() if k.startswith('track_')]
    boxes=windows.fronts(a['d9_d10_zero_gap_front_covers'])
    tails=windows.tails(a['families_18_asymmetric_compression'])
    probes=weyl.cells(b['grid_147_cells'])
    tests=matrices.check(grid,c)
    bank=flicker.prime_channel(grid)
    assert probes['Weyl_pass']==139 and probes['at_or_above_cubic']==84
    assert tests['drop_prime_fail']==10 and tests['drop_pole_fail']==6
    assert grid['dipoles']['grid']==bank['denominator']
    for rec, dip in zip(c['dipole_H_ladder_210_to_19primorial'][-1]['conductors'][:2],
                        tests['dipoles'],strict=True):
        assert rec['full_dipole_nano']['3/5']==dip['nano']
    return dict(mission=MISSION,all_checks_ok=True,
        native_operator_receipts=dict(extendBankLead=bank['bank'],singleSourceVonMangoldtR=bank['powers'],
            checkGrid=len(tests['matrices']),checkPolyBoxIVT=sum(g['boxes'] for g in boxes),
            TschirnhausJacobi=len(probes['cells']),asym4=len(tails['asym4'])),
        hashes={f.name:sha256(f.read_bytes()).hexdigest() for f in files},
        V_pole=tests,prime_channel=bank,windows=tails,front=boxes,weyl=probes,
        scope='Survey window inputs, separate sign and radius checks. Finite midpoint quadrature, then exact Q24. Fixed grids only.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Checks must be enabled')
    print(json.dumps(replay(),indent=2,sort_keys=True))
