"""Run a paired original/glued test at a single fixed 53# prefix and identical ratios."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json
import sys
from face_glue import envelope


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--sets',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--ratios', default='1.0041,1.0042,1.0091,1.0092,1.00921',
                   help='Exact decimal or fraction block ratios.')
    args=p.parse_args()
    sys.path[:0]=[str(args.sets.resolve()),str((args.sets/'receiver').resolve())]
    from block_frontier import core,physical_grid,extremize,source_penalty
    from crest_fibers import prefix_table
    from schur_lattice import lattice_bank
    from large_periods import prime_prefix
    from crest_schur import bareiss,log_prime
    primes,first=prime_prefix(53)
    bank=lattice_bank(primes,first,bareiss,log_prime)
    old=json.loads((args.sets/'wide_period_receipt.json').read_text())['cases'][0]
    assert old['coef_sha256']==bank['coefficient_sha256']
    heads=old['prefix_history'][-1]
    h=old['crt']['head']
    w=bank['period']
    J=53760
    proofs=[old['crt']]
    for shape in ['triple','square']:
        proofs.append(envelope(bank,h,7,11,shape))
    modes=['single','triple','square']
    tabs={s:prefix_table(bank,J,r) for s,r in zip(modes,proofs)}
    records=[]
    for c in map(Fraction,args.ratios.split(',')):
        rows=core.bounds_for_cells(physical_grid(c*c,J,core.baseline(),'bt'),*heads)
        for mode in modes:
            low,high=extremize({w:bank},{w:tabs[mode]},rows,c*c,w,w)[:2]
            d=dict(c=str(c),partition=mode,prime_lower=low,prime_upper=high,
                   net_lower=(low-source_penalty()*high).__floor__())
            records.append(d);print(d,flush=True)
    args.output.write_text(json.dumps(dict(heads=heads,prime=53,period=w,tick='1/10000000000',
                                 envelopes=proofs,records=records),indent=2)+'\n')


if __name__=='__main__':
    main()
