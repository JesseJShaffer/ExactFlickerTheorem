"""Independent scalar/quota evaluation using a separate cube head on each leg.

It never constructs the whole reflected-composite or prime-cofactor register.
All large-owner terms are individual clipped progressions on the cofactor
axis or on the complementary r*s axis. Only head-filter bit words are used.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from pathlib import Path
import json
from math import isqrt

from catalog_free import (MIDPOINTS, cubert, division_clock, interval_word, prime_basis,
                          rough_word)


def lower_states_on_axis(a,b,E,step,basis,upper_head,lower_head,horizon):
    if a>b:
        return 0,0,0
    # Inputs are cofactor axis k or complementary cofactor axis s. The
    # cofactor-side residual prime r is outside its head.
    cofactor_clear=rough_word(a,b,basis,upper_head)
    low=cofactor_clear
    rough=cofactor_clear
    seeds=0
    for p in basis:
        if p>lower_head:
            break
        hits=division_clock(a,b,E,step,p)
        if p<=3:
            low &= ~hits
        rough &= ~hits
        if p>=5 and (E-p)%step==0:
            idx=(E-p)//step-a
            if 0<=idx<=b-a:
                seeds += (cofactor_clear>>idx)&1
    # Exact effect of x itself being a small prime as opposed to a proper hit.
    lower_small=low.bit_count()-rough.bit_count()-seeds
    lower_large=0
    for p in basis:
        if p>horizon:
            break
        if p<=lower_head:
            continue
        stop=min(b,(E-p*p)//step)
        if stop<a:
            break
        lower_large+=(rough & division_clock(a,stop,E,step,p)).bit_count()
    return lower_small,lower_large,seeds


def evaluate(M,ell,basis):
    E=2*M
    a,b=max(ell,M//ell+1),(E-3)//ell
    u,y=cubert(b),cubert(M-1)
    h=isqrt(M-1)
    assert a>u and 3<=y<=h
    lower_small,lower_large,seeds=lower_states_on_axis(a,b,E,ell,basis,u,y,h)
    small_debit=large_debit=0
    cats=[]
    for r in basis:
        if r>isqrt(b):
            break
        if r<=u:
            continue
        start=max(r,(a+r-1)//r)
        stop=b//r
        xs,xl,seed=lower_states_on_axis(start,stop,E,ell*r,basis,u,y,h)
        small_debit+=xs
        large_debit+=xl
        cats.append([r,xs,xl])
    result=lower_small+lower_large-small_debit-large_debit
    return {'M':M,'ell':ell,'cofactor_cube_head':u,'reflected_cube_head':y,
            'cofactor_head_with_small_reflected_owner':lower_small,
            'cofactor_head_with_unique_large_reflected_owner':lower_large,
            'small_reflected_owner_semiprime_cofactor_debit':small_debit,
            'large_reflected_owner_semiprime_cofactor_debit':large_debit,
            'cofactor_head_with_reflected_prime_seed_removed':seeds,
            'large_cofactor_owner_debits_split_by_lower_head':cats,'quota':result}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('bilateral_receipt.json'))
    args=parser.parse_args()
    ps=prime_basis(isqrt(max(MIDPOINTS))+200)
    rows=[]
    for M in MIDPOINTS:
        i=bisect_right(ps,isqrt(M-1))
        rows.extend(evaluate(M,p,ps) for p in ps[i:i+3])
    sums={k:sum(r[k] for r in rows) for k in (
        'cofactor_head_with_small_reflected_owner','cofactor_head_with_unique_large_reflected_owner',
        'small_reflected_owner_semiprime_cofactor_debit',
        'large_reflected_owner_semiprime_cofactor_debit','quota')}
    args.output.write_text(json.dumps({'rows':rows,'aggregate':sums},indent=2)+'\n')
    print(sums)

if __name__=='__main__':
    main()
