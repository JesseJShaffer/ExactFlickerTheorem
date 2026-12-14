"""Type-supply prices on coupled adjacent caps. Replay after run.py."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
import argparse
import json
from capacity import PRIMES, product, round_up_ratio, sqrt_up
from run import adjacent_atoms, micro_low, pin

HERE=Path(__file__).resolve().parent
HEAD=tuple(p for p in PRIMES if p<=23)
C=product(1-F(1,(p-1)**2) for p in HEAD)
# Each tested divisor is a union of genuine v6 W=2310 type classes.
PRICES=((15,F(1,16)),(15,F(1,8)),(15,F(3,16)),(105,F(1,8)))

@lru_cache(None)
def plates(divisor,price):
    required={p for p in HEAD if divisor%p==0}
    assert prod(required)==divisor and max(required)<=11
    nu=product(F(1,p-1) for p in required)
    cells=[(F(1),F(1),F(1),True,True)]
    for p in HEAD:
        k=F(p-1,p-2);optional=p not in required
        cells=[v for a,b,h,old,new in cells for v in (
            (a,b,h*(p-2)/p,old and optional,new and optional),
            (a*k,b,h/p,old,new and optional),
            (a,b*k,h/p,old and optional,new))]
    _,_,v,c=adjacent_atoms()
    capmass=defaultdict(F)
    mixmass=defaultdict(F)
    for a,b,h,old,new in cells:
        assert not(old and new)
        u=1-price*old; w=1-price*new
        a*=u;b*=w
        cap=16*C*(a+b)
        capmass[cap,u+w]+=h
        eta=(a*a+b*b)/(a+b)**2
        mixmass[eta]+=h*cap
    # Unpriced head mass on each selected type is 16*nu on each arm.
    assert sum(capmass.values())==1
    assert sum(mixmass.values())==32*(1-price*nu)
    poor_coeff=sum(h*mult for (cap,mult),h in capmass.items())
    assert poor_coeff==2*(1-price/divisor)
    mixtures=[(eta*v+(1-eta)*c,hcap) for eta,hcap in mixmass.items()]
    return nu,capmass,mixtures,poor_coeff

@lru_cache(None)
def spill(divisor,price,alpha):
    _,_,mix,_=plates(divisor,price)
    return round_up_ratio(sum(h*(sqrt_up(v+alpha*alpha)-alpha)/2 for v,h in mix),10**15)

def solve(mean,supply,tau,divisor,price,alpha):
    nu,capmass,mix,poor_coeff=plates(divisor,price)
    deduction=price*supply*nu   # one arm, normalized by the physical pin width
    free=tau*poor_coeff+spill(divisor,price,alpha)
    needed=max(F(0),2*mean-2*deduction-free)
    rows=sorted(((cap*(1+alpha)-tau*mult,h) for (cap,mult),h in capmass.items()),reverse=True)
    rich=F(0)
    for gain,h in rows:
        if not needed:break
        if gain<=0:continue
        f=min(h,needed/gain)
        rich+=f;needed-=f*gain
    assert needed==0
    return rich,deduction

def run():
    src=json.loads((HERE/'receipt.json').read_text())
    out=[]
    for row in src['rows']:
        h=F(row['h']);K=row['K'];t=F(row['threshold']);L=1+2*h
        edges=[L+i*(2-L)/K for i in range(K+1)]
        pins=[pin(x,y,h) for x,y in zip(edges,edges[1:])]
        def block(i,j):
            d,m,s,*_=pin(edges[i],edges[j],h)
            return d,max(m,sum(x[1] for x in pins[i:j])),min(s,sum(x[2] for x in pins[i:j]))
        i,j,*rest=row['pair_price']
        d,m,s=block(i,j)
        if len(rest)>1:
            c=F(rest[-1]);whole=block(0,K)
            d,m,s=(c*y+(1-c)*x for x,y in zip((d,m,s),whole))
        mean=m/d;supply=s/d;tau=t*(1+h)/d
        best=F(0)
        for divisor,price in PRICES:
            for alpha in (F(1,100),F(2,100)):
                value,deduction=solve(mean,supply,tau,divisor,price,alpha)
                if value>best:
                    best=value
                    outrow={'priced_lower_millionths':micro_low(value),'head_divisor':divisor,'price':str(price),
                            'tail_alpha':str(alpha),'supply_type_mass_per_arm':str(deduction/price),
                            'mean_deduction_per_arm':str(deduction)}
        out.append(dict(h=str(h),K=K,threshold=str(t),physical_pin=row['pair_price'],
                        mean_over_width=str(mean),supply_over_width=str(supply),
                        normalized_threshold=str(tau),unpriced_lower_millionths=row['pair_lower_millionths'],
                        best_lower_millionths=max(micro_low(best),row['pair_lower_millionths']),**outrow))
    return {'type_modulus':2310,'head_cutoff':23,'rows':out}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    result=run();path=HERE/'paired_price.json'
    if args.write:path.write_text(json.dumps(result,indent=2)+'\n')
    else:assert result==json.loads(path.read_text())
    print('Verified adjacent two-arm type-supply relaxation on all 12 block, pin and richness settings.')
