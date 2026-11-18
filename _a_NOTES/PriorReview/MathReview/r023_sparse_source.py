#!/usr/bin/env python3
"""R023 exact singleton conductor classification and source-sixfold zero test."""
import csv,math,json
from pathlib import Path
ROOT=Path('/mnt/data/r023_work')

def allsmall(E,z):
    return [r for r in range(3,z+1,2) if E%r and all(r%d for d in range(3,math.isqrt(r)+1,2))]

rows=list(csv.DictReader((ROOT/'R023_Cubic_Cofactor_CRT_Slot_Grid.csv').open()))
result=[]
for row in rows:
    E=int(row['E']);z=int(row['z']);M=E//2
    active=allsmall(E,z)
    dmin5=math.prod(active[:5]) if len(active)>=5 else None
    dmin6=math.prod(active[:6]) if len(active)>=6 else None
    # q< (z+1)^2 uniformly for p>z. A 2d step cannot hit twice
    # if 2d >= (z+1)^2 (stronger than the actual interval width).
    mandatory_single=(dmin5 is None or 2*dmin5>=(z+1)**2)
    if mandatory_single:assert int(row['multislot_paths'])==0,(E,row)
    sixempty=(dmin6 is None or dmin6>E-z-1)
    if sixempty and row['exact_source_sixfold_AUDIT_ONLY']!='':
        assert int(row['exact_source_sixfold_AUDIT_ONLY'])==0,E
    result.append(dict(E=E,z=z,dmin5=dmin5,dmin6=dmin6,
        structural_singleton_guarantee=mandatory_single,
        actual_multislot_paths=int(row['multislot_paths']),
        structural_source_sixfold_zero=sixempty,
        actual_sixfold=(row['exact_source_sixfold_AUDIT_ONLY'])))
report=dict(status='PASS',targets=len(rows),singleton_theorem_applies=sum(r['structural_singleton_guarantee'] for r in result),
    all_observed_progression_paths_singleton=all(r['actual_multislot_paths']==0 for r in result),
    source_sixfold_zero_by_product=sum(r['structural_source_sixfold_zero'] for r in result),
    uniform_singleton_sufficient_range='E <= 5,177,716 (since z<=172 then (z+1)^2<=2*(3*5*7*11*13)=30,030)',
    uniform_source_sixfold_zero_range='E<=255255',
    top=[r for r in result if r['E'] in (1000000,2000002,6006002,10000002)])
(ROOT/'R023_Sparse_Conductor_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
