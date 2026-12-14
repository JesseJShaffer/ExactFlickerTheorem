"""Reproduce 42 entire-L raw-carrier rows and low-zero normalization."""
import json
from pathlib import Path
from arch import *
from prime import run
from lowzeros import zero_check
from receiver import receiver

def main(primes=None):
    if primes is None:primes=run()
    const=constants()[0]; all_m={}
    for h in HS:
        a,base=arch_and_origin(h)
        for D in DS:
            d=[add(x,times(add(ln(iv(D)),const),v)) for x,v in zip(a,base)]
            top,n,r=primes[D,h]; w=comb_lag(d,r);all_m[D,h]=(d,r,w,top,n)
    zeros=[zero_check(D,[(h,all_m[D,h][2][0]) for h in HS]) for D in DS]
    out=Path(__file__).resolve().parent
    (out/'low_zeros.json').write_text(json.dumps(zeros,indent=2)+'\n')
    rows=[]
    for D in DS:
        for h in HS:
            d,r,w,top,n=all_m[D,h]
            de,do=(definite(d,[p]) for p in (1,-1))
            we,wo=(definite(w,[p]) for p in (1,-1))
            minus=comb_lag(d,r,-1)
            me,mo=(definite(minus,[p]) for p in (1,-1))
            assert all(x in (True,False) for x in (de,do,we,wo,me,mo))
            rows.append({'D':D,'h':str(h),'full_carrier':True,'prefix_cap_used':False,
                'max_target':top,'prime_bank_max':top,'prime_power_addresses':n,
                'dyadic_lags_D':d,'dyadic_lags_R':r,'W15_PD':we and wo,'W_even_PD':we,'W_odd_PD':wo,
                'D_even_PD':de,'D_odd_PD':do,'D_minus_R_even_PD':me,'D_minus_R_odd_PD':mo,
                'bare_even_radius_over_4096':radius(d,r,[1]),'bare_odd_radius_over_4096':radius(d,r,[-1]),
                'even':receiver(w,h,1) if we else None,'odd':receiver(w,h,-1) if wo else None})
    (out/'spectra.json').write_text(json.dumps({'dyadic_denominator':S,'rows':rows},indent=2)+'\n')
    return rows
if __name__=='__main__':main()
