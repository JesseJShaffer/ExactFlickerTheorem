"""Hold the certified prefix fixed and isolate the effect of the glued tail."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json
import sys


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--sets',type=Path,required=True)
    p.add_argument('--faces',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    sys.path[:0]=[str(args.sets.resolve()),str((args.sets/'receiver').resolve())]
    from block_frontier import core, load_banks, physical_grid, extremize, source_penalty
    from crest_fibers import prefix_table
    from face_glue import components
    W=223092870;J=53760
    bank=load_banks()[W]
    inputs=json.loads((args.sets/'block_set_receipt.json').read_text())
    bounds=inputs['fine_prefix'][-1]
    profiles=json.loads(args.faces.read_text())['profiles']
    resolutions = {(d['partition'], d['separator']):prefix_table(bank,J,d) for d in profiles}
    rows=[]
    for c in (Fraction(1009,1000), Fraction(1017,1000)):
        pair=physical_grid(c*c,J,core.baseline(),'bt')
        carries=core.bounds_for_cells(pair,*bounds)
        for shape,separator in [('single',1),('triple',1),('square',7)]:
            left,right=extremize({W:bank},{W:resolutions[shape,separator]},carries,c*c,W,W)[:2]
            record=dict(c=str(c),partition=shape,separator=separator,prime_lower=left,
                        prime_upper=right,net_lower=(left-source_penalty()*right).__floor__())
            if (shape,separator)==('single',1):
                old=next(x for x in inputs['blocks'] if x['c']==str(c))
                assert all(record[k]==old[k] for k in ['prime_lower','prime_upper','net_lower'])
            rows.append(record);print(record,flush=True)
    # Concrete incompatible minima on the (13,91,143) ternary face at j=0 mod 30.
    src=components(bank,30)
    owner=13;bis=[owner,7*owner,11*owner]
    costs=[];choices=[]
    for b in bis:
        phi, slope=src[b]
        tab=[phi[(-u)%30]-slope*u for u in range(b)]
        costs.append(tab)
        choices.append(sorted({u%owner for u,a in enumerate(tab) if a==min(tab)}))
    minimums=[sum(min(tab[z::owner]) for tab in costs) for z in range(owner)]
    total=min(minimums)
    gain=Fraction(total-sum(min(tab) for tab in costs),W*bank['denominator'])
    witness=dict(head_residue=0,tail_groups=bis,shared_modulus=owner,
                 independent_minimizing_residues=choices,joint_minimizing_residues=[
                     z for z,t in enumerate(minimums) if t==total],minimum_gain=str(gain))
    assert gain>0 and not set.intersection(*(set(z) for z in choices))
    args.output.write_text(json.dumps(dict(prefix=bounds,tick='1/10000000000',records=rows,
                                          incompatible_minima=witness),indent=2)+'\n')


if __name__=='__main__':
    main()
