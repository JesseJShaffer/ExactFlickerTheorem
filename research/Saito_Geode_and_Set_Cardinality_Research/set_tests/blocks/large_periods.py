"""Reproduce physical prime and net bounds for banks beyond the v2 full-period ceiling."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json
from math import isqrt
import sys
from crest_fibers import envelope, prefix_table
from schur_lattice import lattice_bank


def prime_prefix(head):
    if head < 2:
        raise ValueError('the largest prime must be at least 2')
    primes=[]
    n=2
    while not primes or primes[-1] <= head:
        if all(n%p for p in primes if p<=isqrt(n)):
            primes.append(n)
        n+=1
    if head not in primes:
        raise ValueError('the requested largest head must be prime')
    return primes[:-1],primes[-1]


def run(f, prefix_bounds, wide=False, requested_head=None, requested_ratios=(), projection_head=30):
    import crest_schur as original
    base=f.core.baseline()
    prior_all=f.load_banks()
    cases=[]
    heads = ([requested_head] if requested_head is not None else [53] if wide else [29,31,37])
    for head in dict.fromkeys([23,*heads]):
        primes, first = prime_prefix(head)
        b=lattice_bank(primes,first,original.bareiss,original.log_prime)
        w=b['period']
        if head==23:
            old=prior_all[w]
            assert (b['coefficient_sha256']==old['coefficient_sha256'] and
                    b['denominator']==old['denominator'] and
                    b['drift_floor_ceil_trillionths']==old['drift_floor_ceil_trillionths'])
            if 23 not in heads:
                continue
        proof=envelope(b,projection_head)
        J=53760
        tables = {w:prefix_table(b,J,proof)}
        bounds=prefix_bounds
        history=[bounds]
        for _ in range(8):
            if len(history)==1:
                grid=f.physical_grid(None,J,base,'bt')
            rows=f.core.bounds_for_cells(grid,*bounds)
            lower,upper=f.extremize({w:b},tables,rows,None,None,w)[:2]
            bounds=[max(bounds[0],lower),min(bounds[1],upper)]
            history.append(bounds)
        out=[]
        ratios = (1003,1004,1005,1006,1009,1010,1011,1012) if wide else (1005,1006,1007,1008,1009,1012,1013,1014,1015,1016,1017)
        for n in (requested_ratios or ratios):
            c=Fraction(n,1000)
            rows=f.core.bounds_for_cells(f.physical_grid(c*c,J,base,'bt'),*bounds)
            lower,upper=f.extremize({w:b},tables,rows,c*c,w,w)[:2]
            net=(lower-f.source_penalty()*upper).__floor__()
            out.append(dict(c=str(c),prime_lower=lower,prime_upper=upper,net_lower=net))
            print(head,n,lower,net,flush=True)
        cases.append(dict(head=head,first_jump=b['first_jump'],coef_sha256=b['coefficient_sha256'],
                          coefficient_count=len(b['numerators']),drift_trillionths=b['drift_floor_ceil_trillionths'],
                          crt=proof,prefix_history=history,blocks=out))
    return cases


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--replay',type=Path,required=True)
    p.add_argument('--prefix',type=Path,required=True)
    p.add_argument('--wide',action='store_true',help='Test the 53# period, greater than 2^64.')
    p.add_argument('--prime-head',type=int,help='Custom largest prime for a fixed bank, e.g. 41')
    p.add_argument('--crt-head',type=int,default=30,help='Small coprime divisor head H')
    p.add_argument('--ratios',help='Index ratios in thousandths, e.g. 1005,1010')
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    sys.path.insert(0,str(args.replay.resolve()))
    import block_frontier as f
    prior=json.loads(args.prefix.read_text())['fine_prefix'][-1]
    ratios=tuple(map(int,args.ratios.split(','))) if args.ratios else ()
    if any(n <= 1000 for n in ratios):
        p.error('each requested block ratio must be greater than 1000 thousandths')
    records=run(f,prior,args.wide,args.prime_head,ratios,args.crt_head)
    out=dict(fine_grid=53760,head_modulus=args.crt_head,prime_mass_tick='1/10000000000',prefix_source=args.prefix.name,cases=records)
    args.output.write_text(json.dumps(out,indent=2)+'\n')
