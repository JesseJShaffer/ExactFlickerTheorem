#!/usr/bin/env python3
"""Adversarial cutoff and monotone envelope (without claiming R026 itself monotone)."""
import json,sys
from pathlib import Path
sys.path[:0]=['/mnt/data/r026_work','/mnt/data/r025_work']
from r026_boundary_tail import boundary_certificate,band_site,candidate_populations
from r025_conductor_ledger import sieve,populations
P=Path('/mnt/data/r026_work');f,ps=sieve(502)
E=128;d=populations(E,f,ps);ab=candidate_populations(E,f,ps)
r4=boundary_certificate(E,4,f,ps,d,ab);r5=boundary_certificate(E,5,f,ps,d,ab)
assert r4['R026_lower']==3 and r5['R026_lower']==1 and r4['exact_margin_AUDIT_ONLY']==3
assert r4['R026_lower']>r5['R026_lower']
E2=502;a=157;assert f[a] and E2-a==345
Pactive=[3,5,7]
assert all(E2%p for p in Pactive)
assert [p for p in Pactive if (E2-a)%p==0]==[3,5]
def individual(D):
 divs=[(1,1),(3,-1),(5,-1),(15,1)]
 return sum(mu for d,mu in divs if d<=D)-band_site(E2-a,Pactive,D)['negative']
assert individual(3)==0 and individual(5)==-1
# An explicitly monotone *envelope* of finitely selected valid R026 cutoffs.
cutoffs=[1,3,4,5,7,11,15,20,30,40,64]
runmax=-10**8;rows=[]
for D in cutoffs:
 t=boundary_certificate(128,D,f,ps,d,ab)
 runmax=max(runmax,t['R026_lower'])
 rows.append(dict(D=D,L26=t['R026_lower'],monotone_envelope=runmax))
assert all(rows[i]['monotone_envelope']<=rows[i+1]['monotone_envelope'] for i in range(len(rows)-1))
report=dict(status='PASS',global_counterexample=dict(E=128,from_D=4,from_bound=3,to_D=5,to_bound=1,exact_margin=3),
 physical_prime_source_counterexample=dict(E=502,a=157,E_minus_a=345,z=7,active_strikes=[3,5],D3_component=0,D5_component=-1),
 finite_cutoff_monotone_envelope_verified=True,example_envelope=rows)
(P/'R026_Monotonicity_Counterexample.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report['global_counterexample'],indent=2))
