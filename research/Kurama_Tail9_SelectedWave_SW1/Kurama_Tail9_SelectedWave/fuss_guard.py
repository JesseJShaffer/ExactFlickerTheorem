#!/usr/bin/env python3
"""17-M3 parameter transport: contraction is not a survival certificate."""
import json
from pathlib import Path
from fractions import Fraction

def calc(row,missed=False):
    A=row['A'];r=row['low_survivors'];K=min(r,row['high_gated'])
    actual=row['actual_post_c3'] if missed else row['post_audit']['actual_post_c3']
    num,den=27*r*K,4*A*A
    assert 0<=actual<=K
    return dict(N=row['N'],A=A,l=row['l'],r=r,K=K,rho_upper=[num,den],rho_actual=[27*r*actual,den],parameter_defined=r>0,contraction_certified=r>0 and num<den,actual_prime_count=row['actual_prime_count'] if missed else row['post_audit']['primes'])

if __name__=='__main__':
    main=json.loads(Path('RECEIPT.json').read_text());control=json.loads(Path('CONTROLS.json').read_text())
    rows=[calc(x) for x in main['rows']];failed=[calc(x,True) for x in control['missed_frame_controls']]
    mx=max(Fraction(*x['rho_upper']) for x in rows)
    out=dict(selected_frames=len(rows),selected_contractions=sum(x['contraction_certified'] for x in rows),maximum_upper=[mx.numerator,mx.denominator],missed_frames=failed,nonempty_dead_contraction_counterexamples=sum(x['contraction_certified'] and x['actual_prime_count']==0 for x in failed),empty_base_guard_count=sum(not x['parameter_defined'] for x in failed),rows=rows)
    Path('FUSS_CATALAN_GUARD.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='rows'},sort_keys=True))
