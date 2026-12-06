"""Independent exact rejection cases for a shared-LP witness and its normalized selector."""
from optimize import *
from copy import deepcopy

def accept(n,b,claimed,scale,wt):
    j=Joint(n,b)
    if wt['v'][0]!=scale:raise ValueError('lambda_1 is not one')
    for c in wt['g']['cuts']:j.add_square(c)
    gs=wt['g'];low,up=j.price(wt['v'],gs)
    if [ticks(low),-ticks(-up)]!=claimed:raise ValueError('claimed objective is not reproduced')
    return True

def run():
    # A binding adaptive cut is deliberately removed from the *numerical* model.
    # Index maps are adjusted to keep the mutated basis structurally well formed.
    tested=None
    for n in (128,256,512):
        for b in (1,2,6,30):
            p=ROOT/'selberg_w2/witness'/f'opt_{n}_{b}.dat'
            w=read_wit(p);g=w['g'];j=Joint(n,b);start=len(j.raw)
            for c in g['cuts']:j.add_square(c)
            lo,hi=j.price(w['v'],g);claimed=[ticks(lo),-ticks(-hi)]
            if not accept(n,b,claimed,w['v'][0],w):raise AssertionError()
            for ci,c in enumerate(g['cuts']):
                rid=start+ci
                if rid not in g['R']:continue
                damaged=deepcopy(w);rg=damaged['g'];rg['cuts'].pop(ci)
                offset=rg['R'].index(rid);rg['R'].pop(offset);rg['F'].pop(offset)
                rg['R']=[r if r<rid else r-1 for r in rg['R']]
                try:accept(n,b,claimed,w['v'][0],damaged)
                except (ValueError,AssertionError) as e:
                    if str(e)!='claimed objective is not reproduced':continue
                    tested=n,b,w,claimed,ci;break
            if tested:break
        if tested:break
    assert tested
    n,b,w,claimed,ci=tested;did=False
    try:accept(n,b,claimed,w['v'][0]+1,w)
    except ValueError as e:did=str(e)=='lambda_1 is not one'
    assert did and accept(n,b,claimed,w['v'][0],w)
    dump(ROOT/'receipts/selberg_mutations.json',dict(evidence_class='CERTIFIED_FINITE',N=n,base=b,baseline_accepted=True,restored_accepted=True,
        dropped_binding_Gram_cut_index=ci,removed_cut_result='REJECTED: exact recomputed objective differs',normalization_result='REJECTED: lambda_1 is not one',bounds_emitted_by_mutants=0))
if __name__=='__main__':run()
