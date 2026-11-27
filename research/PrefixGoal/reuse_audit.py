"""Find minimal refinements of the published project P36 bands for these particular nodes."""
import argparse
import ast
import itertools
import json
import math
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def test(old, new, nodes):
    d = len(nodes)-1
    # Gains per updated moment and the original signed sum at each physical node.
    losses = []
    for j,(p,q) in enumerate(nodes):
        weights = [(-1)**(d-j)*math.comb(d,k)*math.factorial(k)*
                   (math.factorial(2*d)//math.factorial(2*k))*p**k*q**(d-k)
                   for k in range(d+1)]
        def contributions(bands):
            return [min(v*l,v*h) for v,(l,h) in zip(weights,bands)]
        base = contributions(old+new[13:])
        gain = [v-w for v,w in zip(contributions(new),base)]
        assert all(g>=0 for g in gain) and sum(base)+sum(gain)>0
        if sum(base)<=0:
            losses.append((j,sum(base),gain[:13]))
    for size in range(14):
        for ks in itertools.combinations(range(13),size):
            if all(v+sum(g[k] for k in ks)>0 for _,v,g in losses):
                return dict(original_failed_nodes=[j for j,_,_ in losses],
                            minimum_refinements=size,first_minimal_subset=ks)
    raise ArithmeticError('no certifying subset')


def chi12_degree13_band(old, nodes):
    """Intersect all node cuts in raw M(13) units using the thirteen proved P36 bands."""
    lower, upper = [], []
    d = 13
    for j, (p, q) in enumerate(nodes):
        x = Fraction(p, q)
        weights = [
            -math.comb(d, k) * x**(k-d) *
            Fraction(math.factorial(k)*math.factorial(2*d),
                     math.factorial(2*k)*math.factorial(d)*10**36)
            for k in range(d)
        ]
        extreme = max if j % 2 == 0 else min
        cut = sum(extreme(w*a, w*b) for w, (a, b) in zip(weights, old))
        (lower if j % 2 == 0 else upper).append(cut)
    a, b = max(lower), min(upper)
    left, right = Fraction(1413262, 1000), Fraction(1413265, 1000)
    assert a < left < right < b
    return dict(lower_cut=str(a), upper_cut=str(b), sufficient_closed_band=[str(left), str(right)])


def main():
    if not __debug__:
        raise RuntimeError('The refinement audit requires Python assertions. Run without -O.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    arg = parser.parse_args()
    data=json.loads((ROOT/'finite_prefix_nodes.json').read_text())
    out={}
    for fam,tag in [('xi','Xi'),('chi4','Chi4'),('chi12','Chi12')]:
        path=ROOT.parent.parent/'RiemannHypothesis'/'Research'/(tag+'Row0Deg9To12JensenTheorem.lean')
        owner=re.search(r'private def (\w*moms13) : List .*? := (\[.*?\])',path.read_text(),re.S)
        old=ast.literal_eval(owner[2])
        assert len(old)==13
        new=[]
        for k,(lo,hi) in enumerate(data['boxes'][fam]):
            scale=math.factorial(2*k)*10**36
            denom=math.factorial(k)*data['scale']
            new.append([lo*scale//denom,-((-hi*scale)//denom)])
        assert all(a<=l<=h<=b for (a,b),(l,h) in zip(old,new))
        out[fam]=dict(owner=owner[1],rows={d:test(old,new,z['nodes']) for d,z in data['rows'][fam].items()})
        if fam == 'chi12':
            out[fam]['degree13_raw_band'] = chi12_degree13_band(old, data['rows'][fam]['13']['nodes'])
    dst=ROOT/'reuse_audit.json';s=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if arg.check:
        assert dst.read_text()==s
    else:
        dst.write_text(s)
    print('All 39 earlier bounds contain the new intervals. Fixed-node refinement minima verified.')


if __name__=='__main__':
    main()
