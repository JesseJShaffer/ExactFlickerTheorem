"""Reprice two v2 block objectives using only signed CRT-fiber tail enclosures."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path
import sys
from crest_fibers import envelope, prefix_table


def reprice(f, head):
    banks = f.load_banks()
    proofs = {w: envelope(b, head if w % head == 0 else w) for w,b in banks.items()}
    for b in banks.values():
        # Height fields in the old JSON are comparison data only and inaccessible below.
        del b['min_height'], b['max_height']
    level = 13440
    tables = {w:prefix_table(b,level,proofs[w]) for w,b in banks.items()}
    base = f.core.baseline()
    lookup = f.physical_grid(None,level,base,'bt')
    bounds = [f.TICK, 6*f.TICK//5]
    prior = [bounds]
    for _ in range(24):
        rows = f.core.bounds_for_cells(lookup,*bounds)
        sides = [f.extremize(banks,tables,rows,None,None,w)[:2] for w in banks]
        bounds = [max(bounds[0],*(v[0] for v in sides)), min(bounds[1],*(v[1] for v in sides))]
        prior.append(bounds)
    w = 223092870
    level = 53760
    tables = {w:prefix_table(banks[w], level, proofs[w])}
    lookup = f.physical_grid(None, level, base, 'bt')
    fine = [bounds]
    for _ in range(5):
        rows = f.core.bounds_for_cells(lookup,*bounds)
        lower,upper = f.extremize(banks,tables,rows,None,None,w)[:2]
        bounds = [max(lower,bounds[0]),min(upper,bounds[1])]
        fine.append(bounds)
    outcomes = []
    for c in (Fraction(1009,1000),Fraction(1017,1000)):
        ratio = c*c
        cells = f.physical_grid(ratio,level,base,'bt')
        rows = f.core.bounds_for_cells(cells,*bounds)
        lower,upper = f.extremize(banks,tables,rows,ratio,w,w)[:2]
        net = (lower-f.source_penalty()*upper).__floor__()
        outcomes.append(dict(c=str(c),prime_lower=lower,prime_upper=upper,net_lower=net,
                             quotient_cells=len(cells)))
    return dict(prime_mass_tick='1/10000000000',envelopes=list(proofs.values()),
                prior_prefix=prior,fine_prefix=fine,blocks=outcomes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--replay',type=Path,required=True,
                        help='Path to the extracted mission-v2 blocks/replay directory.')
    parser.add_argument('--head',type=int,default=30)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    sys.path.insert(0,str(args.replay.resolve()))
    import block_frontier as f
    receipt = reprice(f,args.head)
    args.output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt['blocks'])


if __name__=='__main__':
    main()
