#!/usr/bin/env python3
"""PNT/Mertens-derived fixed-fraction source main-term sign; no claimed phase bound."""
import math,json,csv
from pathlib import Path
R=Path('/mnt/data/r024_work')
critical=1-math.log(2)
coef=0.68241756/critical
s={}
for num,den in ((1,10),(1,5),(1,4),(1,3),(2,5),(1,2)):
 t=num/den;gap=1-t-math.log(2)
 s[f'{num}/{den}']=dict(tau=t,unfiltered_leading_gap=gap,
     asymptotic_sign='positive' if gap>0 else ('negative' if gap<0 else 'zero'),
     alpha_leading_floor_coefficient_when_positive=(coef*gap if gap>0 else None))
assert s['1/4']['unfiltered_leading_gap']>0 and s['1/3']['unfiltered_leading_gap']<0
out=dict(status='PASS',critical_tau=critical,source='R020C-0009 PNT/Mertens rough semiprime theorem + PNT prime-interval count',
  unfiltered_formula='P_tau(E)-T(E,z)=(1-tau-log(2)+o(1))*M/log(E), 0<tau<1 fixed',
  common_CRT_factor='alpha(E,z)>0; for positive gap use alpha>= (6*C2*exp(-gamma)+o(1))/log E',
  warning='Positive leading unfiltered term does not control signed coupled placement discrepancy; finite positive margins for tau=1/3 do not change its eventually negative unfiltered leading term.',policies=s)
(R/'R024_Threshold_Analysis.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
