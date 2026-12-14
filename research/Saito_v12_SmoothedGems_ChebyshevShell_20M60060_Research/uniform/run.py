"""Check an independent phase-uniform finite-difference bound on the five window families."""
from fractions import Fraction
from pathlib import Path
from argparse import ArgumentParser
import json

HERE=Path(__file__).resolve().parent
GRID=(100,250,500,1000,2000,5000,10000)
RATIOS=((1,4),(1,3),(1,2),(2,3))

def windows(n):
    length=2*n
    u=list(range(length+1))
    yield 'W0',1,2,[0]+[1]*length
    yield 'W1',2,4*length,[x*(length-x) for x in u]
    yield 'W2',3,10*length**2,[(x*(length-x))**2 for x in u]
    for a,b in RATIOS:
        width=n*a//b
        ys=[min(x,length-x,width) for x in u]
        yield f'FT1_{a}_{b}',3,48*width,[y*y*(3*width-2*y) for y in ys]
        yield f'FT2_{a}_{b}',4,600*width**2,[y**3*(10*width**2-15*width*y+6*y*y) for y in ys]

def build():
    rows=[]
    for n in GRID:
        for name,order,variation_bound,weights in windows(n):
            diff=weights
            for _ in range(order):
                ext=[0]+diff+[0]
                diff=[b-a for a,b in zip(ext,ext[1:])]
            variation=sum(map(abs,diff))
            assert 0<variation<=variation_bound
            mass=sum(weights); worst=Fraction();best_d=1
            length=2*n
            if name in ('W0','W1','W2'):
                assert mass=={'W0':length,'W1':(length**3-length)//6,'W2':(length**5-length)//30}[name]
            else:
                family,a,b=name.split('_');ramp=n*int(a)//int(b)
                assert mass==(length-ramp)*ramp**(3 if family=='FT1' else 5)
            for d in range(1,2*n+1):
                start=1+(-n*n-1)%d
                hit=sum(weights[start::d])
                discrepancy=abs(d*hit-mass)
                assert discrepancy<=d**order*variation
                if discrepancy*worst.denominator>worst.numerator*d**order*variation:
                    worst=Fraction(discrepancy,d**order*variation);best_d=d
            rows.append({'N':n,'family':name,'order':order,'window_mass':mass,'discrete_variation':variation,
                         'variation_cap':variation_bound,'largest_observed_fraction_of_discrete_bound':str(worst),
                         'attained_at_D':best_d})
    # All phases, including a one-hit zone beyond the tested shell width.
    n=21
    for _,s,V,w in windows(n):
        for d in range(1,3*n+1):
            assert all(abs(d*sum(w[1+(r-1)%d::d])-sum(w))<=d**s*V for r in range(d))
    return {'evidence_class':'CERTIFIED_FINITE','theorem_class':'PROVED_EXACT','rows':rows}

def check(doc):
    assert len(doc['rows'])==77 and doc['theorem_class']=='PROVED_EXACT'
    for r in doc['rows']:
        assert 0<=Fraction(r['largest_observed_fraction_of_discrete_bound'])<=1
        assert 0<r['discrete_variation']<=r['variation_cap'] and 1<=r['attained_at_D']<=2*r['N']

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--write',action='store_true');p.add_argument('--check',action='store_true');a=p.parse_args()
    dest=HERE/'receipt.json'
    if a.check:check(json.loads(dest.read_bytes()))
    else:
        doc=build();check(doc);raw=json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n'
        if a.write:dest.write_text(raw)
        else:assert dest.read_text()==raw
